import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29255 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 1144013269854748702) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 138004279853160) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052578913616040) (lf 936852081955274774) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7379454317793767374980) (lf 3359091) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824083) (lf 9150666020136072118318) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573265) (lf 127558584352872) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194345) (lf 122056797847588) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812127763) (lf 11678048302) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 125358150811726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570696) (lf 882783596853772302) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2023655) (lf 8560118003799113007142) (lf 2023655) (lf 2023655))) (node (node (lf 34636696870935) (lf 17046741118) (lf 34636696870935) (lf 34636696870935)) (node (lf 97926681115941660810297348) (lf 1022424876948422668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 738678309751390228) (lf 123709890896033) (lf 123709890896033)) (lf 3195157))) (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 34637904994319) (lf 1117010363385823262) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629957) (lf 1022424879364341808) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941675) (lf 747685509408800794) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 9150611980239078457396) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933395) (lf 120955674476556) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 120958628397112) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 13691297868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107381) (lf 16107044948) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 747685508603494414) (lf 121510733373595) (lf 121510733373595)) (node (lf 9187586568371679461560) (lf 990896384243122236) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88253503491431971867082756) (lf 98961684070428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 1022431474152505358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139018789) (lf 6936768486617095995412) (lf 57731139018789) (lf 57731139018789)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 918833285130780716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300559) (lf 1130507972691607612) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693613) (lf 990888685379911706) (lf 7315693613) (lf 7315693613))) (node (node (lf 25840603750411) (lf 1089564) (lf 25840603750411) (lf 25840603750411)) (node (lf 135252682408114) (lf 9371927876426256826426) (lf 135252682408114) (lf 135252682408114)) (node (lf 12618104419557713788998) (lf 122056529248268) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023603) (lf 120959433703492) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 1080981567373705302) (lf 10805780629) (lf 10805780629)) (node (lf 17114325179) (lf 131956025983066) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195735) (lf 7674638246268285353998) (lf 123710025195735) (lf 123710025195735)) (node (lf 9408965512754617893054) (lf 999917877283455038) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503515811) (lf 1117005965339246620) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 16845635606) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 999917874464882708) (lf 57731273252903) (lf 57731273252903)) (lf 3522861))) (node (node (node (lf 598057) (lf 3408231) (lf 598057) (lf 598057)) (node (lf 16174686377) (lf 102266258800686) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 1022425980218163268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 990900780007997466) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 139646432690183) (lf 3288473613) (lf 3288473613)) (node (lf 2039993) (lf 117661435084876) (lf 2039993) (lf 2039993)) (node (lf 1108007568553951430) (lf 8560136003903971360780) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547829) (lf 8560081973902582349860) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073868947) (lf 15435874309) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515681) (lf 9372063008604333998182) (lf 1515681) (lf 1515681)) (node (lf 23623114840) (lf 990900779202691086) (lf 23623114840) (lf 23623114840)) (node (lf 3383707) (lf 122060556337232) (lf 3383707) (lf 3383707))) (node (node (lf 12416524455) (lf 1035953265466703900) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 124805576917028) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 107762877497366) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)))) (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 26941055131685) (lf 1008918473160097822) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 846766896543399972) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007727) (lf 936853181466918934) (lf 1007727) (lf 1007727))) (node (node (lf 1812062219) (lf 3252619) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286629) (lf 139649654702126) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556881) (lf 990869992742436876) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 120957420437542) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 981886982408585274) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 139651802185806) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 120955808694286) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 66527500640313) (lf 8560118009296671146032) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10551816850382935736334) (lf 117653515780124) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412634141899923931268) (lf 124809334849548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272225) (lf 846764700808478740) (lf 15101272225) (lf 15101272225)) (lf 3211543))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 1144034160575987742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 936845487771353136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 855771900465889306) (lf 1958059) (lf 1958059))) (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915996881045) (lf 126455917625396) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 6789095450437302304780) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 882808891795603516) (lf 811091) (lf 811091))) (node (node (lf 47830836371475) (lf 1008919575289135182) (lf 47830836371475) (lf 47830836371475)) (node (lf 69823216705583) (lf 119861129461846) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029675210) (lf 855771899660582926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089211) (lf 990899682778054716) (lf 2089211) (lf 2089211))) (node (node (lf 810740302977712260) (lf 12080021532) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023044291) (lf 1044959917650018318) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132933) (lf 8560117993903508357140) (lf 130307766132933) (lf 130307766132933)) (lf 3178789))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (node (lf 8781505959233624260750) (lf 13690830892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945487) (lf 972880880249536572) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676941) (lf 7674692296060883664922) (lf 15906676941) (lf 15906676941))) (node (node (lf 113809185431691) (lf 113258757996574) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515577) (lf 131953878499386) (lf 1515577) (lf 1515577)) (node (lf 122610110882003) (lf 999889286625263628) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 122059079548998) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 14362402902) (lf 14563942553) (lf 14563942553)) (node (lf 1564861) (lf 131956428636256) (lf 1564861) (lf 1564861)) (node (lf 140202833862871) (lf 7969822180245194080270) (lf 140202833862871) (lf 140202833862871)) (node (lf 2040049) (lf 8560226106682844512324) (lf 2040049) (lf 2040049))) (node (node (lf 2751782949) (lf 125351037141020) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 15235514390) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288199) (lf 87971265200150) (lf 135805324288199) (lf 135805324288199)) (lf 3522863))) (node (node (node (lf 1384583) (lf 3359083) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 1008901980485746734) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 124809469542470) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 999913476820959258) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715087) (lf 112155286667271) (lf 10805715087) (lf 10805715087)) (node (lf 16711622837) (lf 131955086458956) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769431) (lf 999906878811570188) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 8560118002699601379364) (lf 8121147495) (lf 8121147495))) (node (node (lf 119859250946194) (lf 16107044869) (lf 119859250946194) (lf 119859250946194)) (node (lf 5570617411) (lf 139654620758136) (lf 5570617411) (lf 5570617411)) (node (lf 15101321437) (lf 999913476015652878) (lf 15101321437) (lf 15101321437)) (lf 3260681)) (node (node (lf 15637749925) (lf 1080990361923141660) (lf 15637749925) (lf 15637749925)) (node (lf 5167996939) (lf 138001058627640) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205353373736) (lf 14765260822) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506491)))) (node (node (node (node (lf 548883) (lf 3359055) (lf 548883) (lf 548883)) (node (lf 33538124849165) (lf 1080977167783411742) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 124809469263908) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 1044939574134423574) (lf 811051) (lf 811051))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337364) (lf 1026919677798547508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855378520966094717072) (lf 6789068428839538032652) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177937) (lf 936845490254381104) (lf 16175177937) (lf 16175177937))) (node (node (lf 1220629) (lf 12482723847) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 1035953265466703956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558312547387064346) (lf 6493947546356924235790) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 13872496542763149099064) (lf 999903582692556848) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3422855203) (lf 95660598984732) (lf 3422855203) (lf 3422855203)) (node (lf 1630279) (lf 1022401787338113038) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 120957017686036) (lf 843875) (lf 843875)) (lf 3326231))) (node (node (node (lf 106501) (lf 3490135) (lf 106501) (lf 106501)) (node (lf 97318524477583) (lf 15435874334) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 1044959919931719728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056363) (lf 972865490777735194) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017453136398098436) (lf 117656804573212) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 9002857885867424759956) (lf 9372062981116543303732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 747685508469276684) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 120958896832572) (lf 2023669) (lf 2023669))) (node (node (lf 10256777031044749778950) (lf 688133) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1432213954964701214) (lf 126458199326806) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 9224371956382669815962) (lf 972865489972428814) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1720444884832141422) (lf 122060556173372) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1026919682362613892) (lf 1026932871938015260) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466154191170060422) (lf 1022413882368851988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 7969840197942238478356) (lf 128108474179749) (lf 128108474179749)) (lf 3162407))) (node (node (node (lf 204807) (lf 3514795) (lf 204807) (lf 204807)) (node (lf 62125695688721) (lf 15301640236) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609439662223) (lf 138003474776124) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 8560136011600552755226) (lf 8523751535) (lf 8523751535))) (node (node (lf 927820697673220230) (lf 125353386082334) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1405189058262892568) (lf 963882476215369804) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 135804250415303) (lf 999895883695128588) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 122060287508568) (lf 8121131109) (lf 8121131109))) (node (node (lf 50029859676187) (lf 1080987064797626464) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564849) (lf 9371981942711529554020) (lf 1564849) (lf 1564849)) (node (lf 140202699612367) (lf 999902480899211278) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162371) (lf 1044957172494827588) (lf 3162371) (lf 3162371))) (node (node (lf 3288670245) (lf 688156) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 124805308432410) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394310) (lf 972862187813158934) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309873))) (node (node (node (lf 1384581) (lf 3539307) (lf 1384581) (lf 1384581)) (node (lf 1482931) (lf 9150548926545760272430) (lf 1482931) (lf 1482931)) (node (lf 101553901283135817486237712) (lf 138003474939984) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718415) (lf 1044956070164627482) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 131948911886343) (lf 11879456909) (lf 11879456909)) (node (lf 33539064487979) (lf 1117005965339295822) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769417) (lf 720657313769357326) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798679) (lf 999902482375606308) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 1144046255204073479) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 124803965173772) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 1044956069359321102) (lf 123710025179297) (lf 123710025179297)) (lf 3195149)) (node (node (lf 1400875) (lf 16107044892) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 124807724400708) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 891803990382395414) (lf 136905372803301) (lf 136905372803301)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 123151745450014) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1022418282294476848) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 120960238354454) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 103915996995749) (lf 119858847760436) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 7969660049559096819724) (lf 1728595) (lf 1728595)) (node (lf 16175145137) (lf 846777895753318456) (lf 16175145137) (lf 16175145137))) (node (node (lf 83418980732527781374738436) (lf 963882479503720524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064504365) (lf 1080990361923141716) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610379350227) (lf 7969687072256372719630) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712114409) (lf 8560136028093227171896) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013838499) (lf 136347495268380) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1022413881966198798) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 6936714443421567451156) (lf 1892579) (lf 1892579)) (lf 3391773))) (node (node (node (lf 1155205) (lf 3359067) (lf 1155205) (lf 1155205)) (node (lf 105015105872015) (lf 16643981342) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758551622) (lf 138003474743352) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194661) (lf 6936714446720102334490) (lf 7584194661) (lf 7584194661))) (node (node (lf 112159850864772) (lf 126452897726492) (lf 112159850864772) (lf 112159850864772)) (node (lf 16577405095) (lf 113262180548666) (lf 16577405095) (lf 16577405095)) (node (lf 12544308436063486509076) (lf 855771899526365196) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007219) (lf 972881983854805054) (lf 2007219) (lf 2007219))) (node (node (lf 5972893719) (lf 139647037456468) (lf 5972893719) (lf 5972893719)) (node (lf 1564847) (lf 123159932829786) (lf 1564847) (lf 1564847)) (node (lf 15034196186) (lf 6936723447322287325198) (lf 15034196186) (lf 15034196186)) (node (lf 14093884496544902529086) (lf 7969930293024530235454) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10846892702916925472774) (lf 963883575726948380) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 972858890016981012) (lf 4899528773) (lf 4899528773)) (node (lf 8707908163813707907236) (lf 990896381558767636) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309863))) (node (node (node (lf 204817) (lf 3457381) (lf 204817) (lf 204817)) (node (lf 11216124826914660876304) (lf 17046683692) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191291231262545068174) (lf 1044959920737026108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 999903581216161818) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 245765) (lf 1187857) (lf 1187857)) (node (lf 1515701) (lf 1117004865827668044) (lf 1515701) (lf 1515701)) (node (lf 999917878962176198) (lf 7674692288364302270476) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 7852564533) (lf 6789194542823244169252) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738740763) (lf 1080989262411497479) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 139653278580836) (lf 1548465) (lf 1548465)) (node (lf 1144037465621446862) (lf 999903580410855438) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326211) (lf 122060556255302) (lf 3326211) (lf 3326211))) (node (node (lf 7046832169) (lf 1144031961552699420) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1130506870898262042) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 96767761055766) (lf 1908841) (lf 1908841)) (lf 3211577))) (node (node (node (lf 1646737) (lf 3441009) (lf 1646737) (lf 1646737)) (node (lf 1532083) (lf 123156980039726) (lf 1532083) (lf 1532083)) (node (lf 132505178595533) (lf 122060287008856) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 846766900637040676) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 918829990421299246) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550665770) (lf 117661569302606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930391) (lf 87970459861006) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783975) (lf 1044956070835716132) (lf 17114783975) (lf 17114783975))) (node (node (lf 1279038238836817932) (lf 16643981319) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 1022413881831981068) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961617) (lf 720660612706942996) (lf 123709890961617) (lf 123709890961617)) (lf 3244303)) (node (node (lf 3959775267) (lf 360478) (lf 3959775267) (lf 3959775267)) (node (lf 13893198019) (lf 15235514528) (lf 13893198019) (lf 13893198019)) (node (lf 9150666052579048063144) (lf 122057602236438) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293509))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 12550758563) (lf 12482723870) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1022408385884373028) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 120958896013334) (lf 893003) (lf 893003))) (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 131953073193006) (lf 1482805) (lf 1482805)) (node (lf 132505178595473) (lf 5682236762817187397644) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 792724804620124198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422773267) (lf 1144009971924451374) (lf 3422773267) (lf 3422773267)) (node (lf 105016045559979) (lf 9150621001731984375886) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008925627905540248) (lf 891790796242731022) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023639) (lf 990895283255083046) (lf 2023639) (lf 2023639))) (node (node (lf 34636696870927) (lf 17046683655) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840311491) (lf 1022425976460066828) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101304993) (lf 747685509006147604) (lf 15101304993) (lf 15101304993)) (lf 3293461))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 14362001438) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 1022425978875985968) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 792721505682587674) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 125356405981236) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 122055186104332) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 122058140024888) (lf 974947) (lf 974947))) (node (node (lf 98966046916740) (lf 13691314252) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685099188) (lf 16643981396) (lf 12685099188) (lf 12685099188)) (node (lf 122610245066955) (lf 792721504877281294) (lf 122610245066955) (lf 122610245066955)) (node (lf 1040507) (lf 999903583497863228) (lf 1040507) (lf 1040507))) (node (node (lf 88255274378863047984037892) (lf 1026919677798285340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 1022435872199081998) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076773038304280644) (lf 990888684977258516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359007))) (node (node (node (lf 122887) (lf 3539291) (lf 122887) (lf 122887)) (node (lf 8781442908838841073806) (lf 12080021548) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945543) (lf 882808887701962812) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315497005) (lf 6936804518712649908250) (lf 7315497005) (lf 7315497005))) (node (node (lf 43433863667727) (lf 229383) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252279705766) (lf 123157785346106) (lf 135252279705766) (lf 135252279705766)) (node (lf 12618104419557713788950) (lf 1044923083876270092) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056403) (lf 122058945331268) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 1117010363385823237) (lf 12416393365) (lf 12416393365)) (node (lf 17114325167) (lf 136354072559706) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195727) (lf 990888684574605326) (lf 123710025195727) (lf 123710025195727)) (node (lf 2089209) (lf 122060556189758) (lf 2089209) (lf 2089209))) (node (node (lf 15503581351) (lf 13825064988) (lf 15503581351) (lf 15503581351)) (node (lf 5973286981) (lf 124806381305878) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 122060555845652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359023))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686353) (lf 112161863598126) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 124809335308356) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 999907979262738458) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 139647037456414) (lf 5435957261) (lf 5435957261)) (node (lf 16711622825) (lf 9150611993433217990732) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 990896381021896716) (lf 1777753) (lf 1777753)) (node (lf 136355885383860) (lf 6936804524210208047140) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 120409073868939) (lf 15436128358) (lf 120409073868939) (lf 120409073868939)) (node (lf 1450145) (lf 139653412798566) (lf 1450145) (lf 1450145)) (node (lf 23623114832) (lf 999907978457432078) (lf 23623114832) (lf 23623114832)) (node (lf 3178761) (lf 122060556402776) (lf 3178761) (lf 3178761))) (node (node (lf 15637749927) (lf 1080989262411497500) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 124805711134758) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 108862389141526) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)))) (node (node (node (node (lf 286731) (lf 3391821) (lf 286731) (lf 286731)) (node (lf 33538393350181) (lf 13690830878) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386436) (lf 1022420480512458788) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909387) (lf 972881979022753814) (lf 909387) (lf 909387))) (node (node (lf 2885902347) (lf 3375481) (lf 2885902347) (lf 2885902347)) (node (lf 33538930286613) (lf 102266661453876) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579089) (lf 720657313635139596) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177961) (lf 828759099197292592) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013756563) (lf 1080966172666970119) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 14362001492) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454455960) (lf 122055320322062) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543863466164312) (lf 990895283926171696) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123156108083344) (lf 131948911771676) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026930679425286276) (lf 124809469067276) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101206689) (lf 855771900063236116) (lf 15101206689) (lf 15101206689)) (lf 3227927))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 91277957943849737030778894) (lf 15033171998) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 1022435874480783408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 882793498230161434) (lf 1859787) (lf 1859787))) (node (node (lf 42334217805837) (lf 139647037456389) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 9150666023434607001652) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569923) (lf 7969687071156861091852) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 891816091050360892) (lf 811059) (lf 811059))) (node (node (lf 10256524826167014998022) (lf 13825515598) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216705567) (lf 123159664394326) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956933029675162) (lf 882793497424855054) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056411) (lf 990900782289698876) (lf 2056411) (lf 2056411))) (node (node (lf 1026913085091496068) (lf 12482723868) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023109831) (lf 124805308383252) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 7010609506107596963860) (lf 130307766132901) (lf 130307766132901)) (lf 3195173))) (node (node (node (lf 1171591) (lf 3440993) (lf 1171591) (lf 1171591)) (node (lf 1450033) (lf 14362001452) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 1022435875286089788) (lf 122609439695047) (lf 122609439695047)) (node (lf 131957302001868) (lf 7969840201240773361690) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 113811198713999) (lf 5637390343) (lf 113811198713999) (lf 113811198713999)) (node (lf 66524279119913) (lf 9372026955618059157562) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441748167) (lf 6789194529629104635916) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 120960239009872) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 1144031962157006934) (lf 14564139161) (lf 14564139161)) (node (lf 12819308705) (lf 136354475212896) (lf 12819308705) (lf 12819308705)) (node (lf 140202833862863) (lf 7010609502809062080526) (lf 140202833862863) (lf 140202833862863)) (node (lf 2040033) (lf 999917877686108228) (lf 2040033) (lf 2040033))) (node (node (lf 3288670247) (lf 126450682986524) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 16846127126) (lf 7047159881) (lf 7047159881)) (node (lf 128108608413863) (lf 792718200033984534) (lf 128108608413863) (lf 128108608413863)) (lf 3178801))) (node (node (node (lf 1646727) (lf 3391851) (lf 1646727) (lf 1646727)) (node (lf 3959840803) (lf 1116988373153251374) (lf 3959840803) (lf 3959840803)) (node (lf 62127843434513) (lf 1044959921408114758) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718439) (lf 990910675612794906) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456911) (lf 113258757996588) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 136353133035596) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 990910674673270796) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 7010609514903689986084) (lf 8121147479) (lf 8121147479))) (node (node (lf 119859250946186) (lf 16107217008) (lf 119859250946186) (lf 119859250946186)) (node (lf 13356277955) (lf 138001326563388) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 990910674807488526) (lf 123710025212065) (lf 123710025212065)) (lf 3293449)) (node (node (lf 12416589993) (lf 1117019159478976540) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 103364831240252) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404901) (lf 14899478550) (lf 132506789404901) (lf 132506789404901)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 13825064990) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849485) (lf 1044959919126413348) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007659) (lf 122058944577558) (lf 1007659) (lf 1007659))) (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025196665124454420) (lf 12080283700) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855446076609906966672) (lf 6936642381429482881036) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177905) (lf 972874287273410608) (lf 16175177905) (lf 16175177905))) (node (node (lf 46731190542357) (lf 12483354682) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224218816401005428890) (lf 1080989262411497556) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558312547386998810) (lf 6936669404126758780942) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 16712130793) (lf 7969876242132420296752) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422871587) (lf 98959536521244) (lf 3422871587) (lf 3422871587)) (node (lf 47834058006599) (lf 124805308334094) (lf 47834058006599) (lf 47834058006599)) (node (lf 811075) (lf 122056529313812) (lf 811075) (lf 811075)) (lf 3162395))) (node (node (node (lf 172037) (lf 3178841) (lf 172037) (lf 172037)) (node (lf 105015240155279) (lf 1144040757645852702) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 846777891659677752) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 120957017735194) (lf 1663147) (lf 1663147))) (node (node (lf 79174300680324) (lf 123154362794012) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002839869819446395028) (lf 139650057355316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623812) (lf 792721504743063564) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056437) (lf 122058408460348) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 1089620) (lf 1253401) (lf 1253401)) (node (lf 1564859) (lf 131955757547606) (lf 1564859) (lf 1564859)) (node (lf 123709890977997) (lf 120957017636878) (lf 123709890977997) (lf 123709890977997)) (node (lf 14093884496544902529086) (lf 1044956072446328892) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1368103) (lf 1035940071326973980) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 1022418280415428628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307497435301) (lf 990895282047123476) (lf 130307497435301) (lf 130307497435301)) (lf 3211559))) (node (node (node (lf 335879) (lf 3375461) (lf 335879) (lf 335879)) (node (lf 11215841098488869093392) (lf 15435874348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405532684431) (lf 122058407960636) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 7674701303260138422298) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 126450682544135) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308765289616048152) (lf 1008918473160163404) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631495) (lf 6936804511016068513804) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 14899970208) (lf 8121131093) (lf 8121131093))) (node (node (lf 50031738724379) (lf 15033475168) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 131956697071716) (lf 1564833) (lf 1564833)) (node (lf 140202699579599) (lf 7674701296663068655630) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195139) (lf 990906280519008326) (lf 3195139) (lf 3195139))) (node (node (lf 3825541157) (lf 1008923970718318620) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1022413882771505178) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 120956614033430) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227955))) (node (node (node (lf 1646725) (lf 3285391) (lf 1646725) (lf 1646725)) (node (lf 12550840499) (lf 117659421818926) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298454544) (lf 124809469624400) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718383) (lf 747687708834709540) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 1089580) (lf 14026940557) (lf 14026940557)) (node (lf 33539064422427) (lf 13825114190) (lf 33539064422427) (lf 33539064422427)) (node (lf 103971162662587912732344344) (lf 6493920524759159963662) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130791) (lf 8560136017098110894116) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537051025429) (lf 1144046255808168048) (lf 33537051025429) (lf 33537051025429)) (node (lf 8338874188302428700867) (lf 1022401787203895308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321425) (lf 87970862514196) (lf 15101321425) (lf 15101321425)) (lf 3244301)) (node (node (lf 3154485291) (lf 16643981340) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 124807858618438) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899593) (lf 122056931065878) (lf 136904835899593) (lf 136904835899593)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3260753) (lf 1138823) (lf 1138823)) (node (lf 26941189349391) (lf 136347495596062) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960662733) (lf 846773493613166640) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 122059749982230) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995733) (lf 123157382692916) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839167571) (lf 990873291277369356) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 855785095008075832) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516071190675) (lf 1008918475643289676) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064504349) (lf 1117019159478976596) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610379350219) (lf 990876589946519566) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712114393) (lf 990910677626060856) (lf 16712114393) (lf 16712114393))) (node (node (lf 11476983971) (lf 360476) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1022418280012775438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 7231862348601457147924) (lf 1859779) (lf 1859779)) (lf 3440925))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 131403384938639) (lf 1144050653250650142) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920481182758551566) (lf 124809469427768) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194637) (lf 990883187821690906) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 131948911755271) (lf 1171471) (lf 1171471)) (node (lf 16577454247) (lf 12482936890) (lf 16577454247) (lf 16577454247)) (node (lf 1761367) (lf 936836692819181580) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 120959031050302) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 1026938371845161046) (lf 3825410069) (lf 3825410069)) (node (lf 2089151) (lf 125358956118106) (lf 2089151) (lf 2089151)) (node (lf 123160135155916) (lf 990883187016384526) (lf 123160135155916) (lf 123160135155916)) (node (lf 17114783967) (lf 990906279982137406) (lf 17114783967) (lf 17114783967))) (node (node (lf 10847144904496058220550) (lf 1026933971449659420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 124809334915092) (lf 5436416071) (lf 5436416071)) (node (lf 9003056068993060733092) (lf 999903580813508628) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375405))) (node (node (node (lf 335889) (lf 3506533) (lf 335889) (lf 335889)) (node (lf 11879702697) (lf 810743596075876398) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 972881979761164350) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 8560145018799807512602) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 1089566) (lf 1140973581) (lf 1140973581)) (node (lf 16711622837) (lf 13690896460) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 7969840193544191967244) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7852433461) (lf 6936768495413189017636) (lf 7852433461) (lf 7852433461))) (node (node (lf 85231410240267290920763402) (lf 1117018059967332359) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1548449) (lf 9150666050922397696102) (lf 1548449) (lf 1548449)) (node (lf 1144036915530088654) (lf 8560145012202737745934) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3416479) (lf 990910679236673616) (lf 3416479) (lf 3416479))) (node (node (lf 7046897705) (lf 14630469660) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 124809334964250) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243941) (lf 101165807632406) (lf 62129454243941) (lf 62129454243941)) (lf 3227961))) (node (node (node (lf 1384601) (lf 3457393) (lf 1384601) (lf 1384601)) (node (lf 1466531) (lf 125356003328046) (lf 1466531) (lf 1466531)) (node (lf 123709085573321) (lf 124809469689944) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 855774099891798052) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 963865986829303854) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 119860592590926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509721) (lf 792711602964185102) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783959) (lf 1044957170347343908) (lf 17114783959) (lf 17114783959))) (node (node (lf 1279055281468424212) (lf 16644104312) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 55531042086981) (lf 1022418279878557708) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305049) (lf 6789095454835348815892) (lf 15101305049) (lf 15101305049)) (lf 3260687)) (node (node (lf 3959775243) (lf 837765192095219742) (lf 3959775243) (lf 3959775243)) (node (lf 14698537163) (lf 16846127264) (lf 14698537163) (lf 14698537163)) (node (lf 8855486620552901755048) (lf 846777889042399254) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 155655) (lf 155655)) (node (lf 12550758539) (lf 1144016568389681182) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921869) (lf 1022413883442593828) (lf 44535388921869) (lf 44535388921869)) (node (lf 892971) (lf 122058407641110) (lf 892971) (lf 892971))) (node (node (lf 1006739467) (lf 3424627) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286643) (lf 9372026949020989390894) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178579145) (lf 720654015100207116) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194321) (lf 846768000148668454) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403094675) (lf 12080685108) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 131955220676686) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454570648) (lf 936826793187524622) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 990906278371524646) (lf 2039929) (lf 2039929))) (node (node (lf 34636696838159) (lf 17046757502) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907840344261) (lf 1022431474018287628) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 792721505279934484) (lf 15101272273) (lf 15101272273)) (lf 3326229))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 1144031961552699422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 936845486160740400) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056431) (lf 828750302701617178) (lf 2056431) (lf 2056431))) (node (node (lf 42333143932939) (lf 3473791) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025317) (lf 8855473082258443518004) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698602707) (lf 720660612170072076) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 1044936279357980728) (lf 974931) (lf 974931))) (node (node (lf 98966248267908) (lf 1144026464598868044) (lf 98966248267908) (lf 98966248267908)) (node (lf 1564735) (lf 1144050653250650196) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 828750301896310798) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007707) (lf 8560145037491505184828) (lf 1007707) (lf 1007707))) (node (node (lf 88255274414891845003001860) (lf 1035926877187244060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151171) (lf 124809334865934) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280612) (lf 6936804515414115024916) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408159))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 8781505959783715651726) (lf 12482723884) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 891816086956720188) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177957) (lf 990893083426488346) (lf 16175177957) (lf 16175177957))) (node (node (lf 81604190059559036492267526) (lf 1105948) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135252682408102) (lf 125356808634426) (lf 135252682408102) (lf 135252682408102)) (node (lf 12618104419557713690646) (lf 6936714439023520940044) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056371) (lf 936857584882286662) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 1117010364392734806) (lf 14563877013) (lf 14563877013)) (node (lf 12819341489) (lf 139652607492186) (lf 12819341489) (lf 12819341489)) (node (lf 140202833862875) (lf 6936804512115580141582) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089201) (lf 7969930296323065118788) (lf 2089201) (lf 2089201))) (node (node (lf 8486285992611741450374) (lf 117653516222492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 103360737280022) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 1044956069761974292) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440943))) (node (node (node (lf 1187975) (lf 3457383) (lf 1187975) (lf 1187975)) (node (lf 1080961229026295952) (lf 113261375242286) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53331750412365) (lf 1022435875957178438) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 7969930273233320935450) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219409) (lf 98959536521223) (lf 5436219409) (lf 5436219409)) (node (lf 12416622761) (lf 125358016593996) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348821) (lf 999903580276637708) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 7969822192339821985828) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 15436144742) (lf 102264984453258) (lf 102264984453258)) (node (lf 855787295642878112) (lf 136355548954736) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 193520556769360) (lf 8560181040999756775438) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211529) (lf 1044956074325377112) (lf 3211529) (lf 3211529))) (node (node (lf 11879653541) (lf 1117018059967332380) (lf 11879653541) (lf 11879653541)) (node (lf 5167996995) (lf 124806382223408) (lf 5167996995) (lf 5167996995)) (node (lf 66528037642281) (lf 114359947362326) (lf 66528037642281) (lf 66528037642281)) (lf 3440955)))) (node (node (node (node (lf 548875) (lf 3457357) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 1144026463994478622) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 1022425978070679588) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909355) (lf 120959030247446) (lf 909355) (lf 909355))) (node (node (lf 5033385995) (lf 3408249) (lf 5033385995) (lf 5033385995)) (node (lf 31339638464533) (lf 112162266251316) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609906966728) (lf 6124985642184786214924) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856721) (lf 846773497706807344) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161240211) (lf 12482723845) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 14630469716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 1044913185855029262) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 999902483180912688) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2617548835) (lf 245788) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 1044959917515800588) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8302034753247350751392) (lf 936836693356052500) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277079))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 97318524510351) (lf 15301640222) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 124809335144496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859755) (lf 891800697484918810) (lf 1859755) (lf 1859755))) (node (node (lf 81000833945388945089052676) (lf 112159246352412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6936804533563976614036) (lf 131953475846196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569875) (lf 990876589812301836) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 936852087324147772) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 13825531982) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216607263) (lf 8486529212276024311894) (lf 69823216607263) (lf 69823216607263)) (node (lf 9224371956933029609626) (lf 891800696679612430) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056379) (lf 990906279847919676) (lf 2056379) (lf 2056379))) (node (node (lf 8412526037914533249156) (lf 1144016568389681180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 137999447916564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644037) (lf 7231970434992514236436) (lf 134705812644037) (lf 134705812644037)) (lf 3227941))) (node (node (node (lf 1368199) (lf 3473761) (lf 1368199) (lf 1368199)) (node (lf 62125695688749) (lf 14630469676) (lf 62125695688749) (lf 62125695688749)) (node (lf 113813078204559) (lf 120958896332860) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 990895282449776666) (lf 1957999) (lf 1957999))) (node (node (lf 113811198697611) (lf 9060384798) (lf 113811198697611) (lf 113811198697611)) (node (lf 66524279119897) (lf 136351925076026) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610110881991) (lf 6936768482219049484300) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 122059750637648) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 139653010145376) (lf 1564857) (lf 1564857)) (node (lf 122610245099727) (lf 7674692289463813898254) (lf 122610245099727) (lf 122610245099727)) (node (lf 1974497) (lf 8560262135479863541828) (lf 1974497) (lf 1974497))) (node (node (lf 3825541159) (lf 131948912214044) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 15235530774) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 846761396367736854) (lf 131407143297191) (lf 131407143297191)) (lf 3244337))) (node (node (node (lf 1187973) (lf 3457387) (lf 1187973) (lf 1187973)) (node (lf 3959840787) (lf 11677630510) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192781) (lf 1022435876628267088) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 999917874867535898) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940559) (lf 125351036813319) (lf 14026940559) (lf 14026940559)) (node (lf 34638710399027) (lf 139651667968076) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526426865737) (lf 999917873928011788) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800679) (lf 7969840206738331500580) (lf 8523800679) (lf 8523800679))) (node (node (lf 981886983751221386) (lf 16107044871) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161584323) (lf 1022395190134030348) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 999917874062229518) (lf 123710025179345) (lf 123710025179345)) (lf 3326217)) (node (node (lf 15637815465) (lf 15435874332) (lf 15637815465) (lf 15637815465)) (node (lf 6107521091) (lf 124807187529788) (lf 6107521091) (lf 6107521091)) (node (lf 136904835916005) (lf 127554087092246) (lf 136904835916005) (lf 136904835916005)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 1144027563506122782) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 846767996055027750) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 120959567183894) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 1144013269855010868) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855446076609906933904) (lf 7010429357724455305228) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057660081) (lf 120958091526192) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801187861) (lf 927853682484691020) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 1117018059967332436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 7010456380421731205134) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16712130777) (lf 7969930285327948841008) (lf 16712130777) (lf 16712130777))) (node (node (lf 11208532131) (lf 113254932512796) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1022407284896333838) (lf 56630687899719) (lf 56630687899719)) (node (lf 811043) (lf 1044923084413141012) (lf 811043) (lf 811043)) (lf 3244315))) (node (node (node (lf 303109) (lf 3211609) (lf 303109) (lf 303109)) (node (lf 131403519221903) (lf 16107044894) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139655) (lf 1022420481854636088) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023323630321834) (lf 122056529362970) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918813498284261508) (lf 125351036682247) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857884217955877012) (lf 112162668904506) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308436063486623764) (lf 828750301762093068) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007267) (lf 1044938478381236284) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 688135) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 136353804124246) (lf 12819325103) (lf 12819325103)) (node (lf 123160135155916) (lf 122056529264654) (lf 123160135155916) (lf 123160135155916)) (node (lf 1720444884832141374) (lf 990900782423916606) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 56628003282983) (lf 1117004865827602460) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466157489704943750) (lf 846758100450377748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229124) (lf 999902481301864468) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227943))) (node (node (node (lf 598023) (lf 3391845) (lf 598023) (lf 598023)) (node (lf 11216124826914795126800) (lf 16107044908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 131406606491791) (lf 124809469460540) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584210991) (lf 7969849208440028119066) (lf 7584210991) (lf 7584210991))) (node (node (lf 927837190414786694) (lf 126452897726494) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1405189058262794264) (lf 1026932871938080844) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804653068487) (lf 990893082486964236) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131061) (lf 127558114082920) (lf 8121131061) (lf 8121131061))) (node (node (lf 50029859659795) (lf 15033491552) (lf 50029859659795) (lf 50029859659795)) (node (lf 1548473) (lf 136354743648356) (lf 1548473) (lf 1548473)) (node (lf 1144037465621479638) (lf 7969849201842958352398) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260675) (lf 999913479773749318) (lf 3260675) (lf 3260675))) (node (node (lf 7046766629) (lf 1117010363385823260) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 846761398985261082) (lf 14027399365) (lf 14027399365)) (node (lf 9076843046387410583718) (lf 122056125661206) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565))) (node (node (node (lf 1253521) (lf 3375473) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 119858445107246) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461164236816) (lf 1044959922079203408) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040714415) (lf 792723705108496420) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879587985) (lf 1105964) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 8265105228598277226574) (lf 34638576050203) (lf 34638576050203)) (node (lf 103972048137830297584074776) (lf 6936642382528994508814) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130775) (lf 999903581887250468) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025421) (lf 16643981317) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 124805308317708) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 846758097832820756) (lf 123710025113761) (lf 123710025113761)) (lf 3162383)) (node (node (lf 3959791659) (lf 1144050653250650140) (lf 3959791659) (lf 3959791659)) (node (lf 14698520779) (lf 124808529707088) (lf 14698520779) (lf 14698520779)) (node (lf 136904835899561) (lf 846773490995822614) (lf 136904835899561) (lf 136904835899561)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 34637904994343) (lf 688158) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 1022420481317765168) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 14899970070) (lf 2056429) (lf 2056429))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 99517816152213) (lf 8486529193584326639668) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 999880490532110348) (lf 6107603027) (lf 6107603027)) (node (lf 16174948529) (lf 936849888300892216) (lf 16174948529) (lf 16174948529))) (node (node (lf 810731505810817156) (lf 1026932871938015239) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064438813) (lf 15435874388) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610379350171) (lf 999883789201260558) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712016089) (lf 1044956072177893432) (lf 16712016089) (lf 16712016089))) (node (node (lf 1351717) (lf 139646432804892) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 846754801915494414) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 990882087907393556) (lf 1859747) (lf 1859747)) (lf 3473693))) (node (node (node (lf 1351813) (lf 3440987) (lf 1351813) (lf 1351813)) (node (lf 131404458745999) (lf 17046683678) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920480632667160590) (lf 1044959920468590648) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194605) (lf 6936768489915630878746) (lf 7584194605) (lf 7584194605))) (node (node (lf 25840603766799) (lf 136348502523932) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465954128038) (lf 117660227125306) (lf 104465954128038) (lf 104465954128038)) (node (lf 48934106587207) (lf 972865489838211084) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 122058542678078) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 1035945571099918422) (lf 5972893717) (lf 5972893717)) (node (lf 17114325167) (lf 9150621008329054142554) (lf 17114325167) (lf 17114325167)) (node (lf 14832845004) (lf 6936768483318561112078) (lf 14832845004) (lf 14832845004)) (node (lf 17114718431) (lf 999913479236878398) (lf 17114718431) (lf 17114718431))) (node (node (lf 11745435815) (lf 1035941170838618140) (lf 11745435815) (lf 11745435815)) (node (lf 5973286983) (lf 1044959918052671508) (lf 5973286983) (lf 5973286983)) (node (lf 9003074083391570215076) (lf 990906277163565076) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440941))) (node (node (node (lf 598033) (lf 3539301) (lf 598033) (lf 598033)) (node (lf 11879702673) (lf 98967723868206) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 138003474792510) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 7969876230037792391194) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473615) (lf 245767) (lf 3288473615) (lf 3288473615)) (node (lf 1515689) (lf 8486466156383682871372) (lf 1515689) (lf 1515689)) (node (lf 1108004270019068102) (lf 990895281510252556) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712114405) (lf 7969786163542802956324) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590831888008332066826) (lf 15301910628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416589985) (lf 131956831289446) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 7305793436785970806798) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 999917878491414608) (lf 3514795) (lf 3514795))) (node (node (lf 11342766245) (lf 1144034160575987740) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 138003474497562) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 103364830920726) (lf 66527500755045) (lf 66527500755045)) (lf 3277113))) (node (node (node (lf 1646745) (lf 3482023) (lf 1646745) (lf 1646745)) (node (lf 1466515) (lf 8855473078959908634670) (lf 1466515) (lf 1466515)) (node (lf 132505178595529) (lf 15235530972) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992432) (lf 972867690203643940) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 1080959575597105159) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 123159127523406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043081) (lf 828740400520019982) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089207) (lf 6789194543922755797030) (lf 2089207) (lf 2089207))) (node (node (lf 1279055281468424204) (lf 1144050653854679160) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 97926090784102505085681668) (lf 846753702403866636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961569) (lf 990876590349172756) (lf 123709890961569) (lf 123709890961569)) (lf 3326223)) (node (node (lf 11745452195) (lf 11677319198) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 15235530912) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 122058139172886) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162439))))) (node (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 837765199679471754) (lf 927853678659469342) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 1022418281489170468) (lf 42336231399437) (lf 42336231399437)) (node (lf 909411) (lf 1044938474622779414) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 3506547) (lf 1812045835) (lf 1812045835)) (node (lf 31339638579221) (lf 136351119769646) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353741) (lf 6936615359831718608908) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194289) (lf 972868789715271718) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013707411) (lf 12080701492) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 136353267253326) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117012018962432152) (lf 972855590743359502) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66528440164409) (lf 6936804530807277813808) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1288063580369010702) (lf 5637390364) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 918844288368394372) (lf 1022435872064864268) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709622460577) (lf 828750302298963988) (lf 123709622460577) (lf 123709622460577)) (lf 3162391))) (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 91277957880799342247591950) (lf 14630469662) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 1022431476434206768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 846764701211131930) (lf 1958091) (lf 1958091))) (node (node (lf 42334217674763) (lf 3506559) (lf 42334217674763) (lf 42334217674763)) (node (lf 134702591025301) (lf 9150620987438333214772) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 6125012663782550487052) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 855787294031331388) (lf 974899) (lf 974899))) (node (node (lf 47830836387863) (lf 963883579015348302) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576082975) (lf 17046683732) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610245001371) (lf 846764700405825550) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007675) (lf 7969876248729490063420) (lf 1007675) (lf 1007675))) (node (node (lf 125906229436579) (lf 1080962874132037660) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486173379) (lf 138003474399246) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076771388835266596) (lf 990893083023835156) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490079))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (node (lf 8781505959783715618958) (lf 1144016568389681196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606508239) (lf 936852083230507068) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175177933) (lf 7010609509406131847194) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370651179753903570950) (lf 112159246352414) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 135252682358950) (lf 126456320278586) (lf 135252682358950) (lf 135252682358950)) (node (lf 12618104419007622332438) (lf 7969732107153134878732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 120959567921222) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 14362386518) (lf 12416458905) (lf 12416458905)) (node (lf 12819341473) (lf 126458870415456) (lf 12819341473) (lf 12819341473)) (node (lf 123710025162959) (lf 7305739393590442262542) (lf 123710025162959) (lf 123710025162959)) (node (lf 2089185) (lf 990906280384790596) (lf 2089185) (lf 2089185))) (node (node (lf 1384489) (lf 123151745450012) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 124807857881110) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 1044957169273602068) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457327))) (node (node (node (lf 1253511) (lf 3309929) (lf 1253511) (lf 1253511)) (node (lf 1466419) (lf 963865983540953134) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 124809335324742) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 990906277566218266) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 112159112134700) (lf 9731956877) (lf 9731956877)) (node (lf 12416622745) (lf 126457528238156) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882133) (lf 7969876222341210996748) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 990893084097576996) (lf 8523817079) (lf 8523817079))) (node (node (lf 119857170497674) (lf 1144040758250029158) (lf 119857170497674) (lf 119857170497674)) (node (lf 4765294659) (lf 139654083887216) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 990906276760911886) (lf 123710025212121) (lf 123710025212121)) (lf 3227913)) (node (node (lf 12416524453) (lf 15301640220) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 124806919094328) (lf 6107537483) (lf 6107537483)) (node (lf 108807751456828358694338600) (lf 118757993938966) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473723)))) (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 1008919572671741982) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301387) (lf 124809335046180) (lf 121510062301387) (lf 121510062301387)) (node (lf 811083) (lf 122058541875222) (lf 811083) (lf 811083))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 113261777895476) (lf 33538661720085) (lf 33538661720085)) (node (lf 8265082710607389065360) (lf 6493920523659648335884) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057856689) (lf 855780696961564720) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 945853788618653843) (lf 12483338298) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9224227824150620029082) (lf 15033172052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558312547387064394) (lf 720660612304289806) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 13872496543863466033208) (lf 8560136023695180660784) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2885984291) (lf 139646432690204) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649892996) (lf 1022398488803180558) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 972865490375082004) (lf 827491) (lf 827491)) (lf 3293463))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 1117019159478976542) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 138003474677808) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056395) (lf 936836693758705690) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017446539126980612) (lf 113258757996572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424759972) (lf 136351522422836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369477) (lf 738678309214519308) (lf 48933972369477) (lf 48933972369477)) (node (lf 111830139851395718072385586) (lf 972880884343177276) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777027746147745798) (lf 1144027564110495822) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1432179320012783646) (lf 125358687682646) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9224362949183415074970) (lf 936836692953399310) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 990910677894496316) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682161262724) (lf 112155823800348) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486430125394151096454) (lf 1022407285298987028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 7674692292762348781588) (lf 134705812644005) (lf 134705812644005)) (lf 3309861))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 62125695688745) (lf 15033172012) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609439694991) (lf 124809335242812) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211047) (lf 999902481704517658) (lf 7584211047) (lf 7584211047))) (node (node (lf 783705509597364358) (lf 117653515780103) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1405154423310975000) (lf 139650460008506) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 135804653084887) (lf 990888684440387596) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007157) (lf 120960775880792) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 1144034161180262490) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819243169) (lf 126459138850916) (lf 12819243169) (lf 12819243169)) (node (lf 140202699612375) (lf 990895281644470286) (lf 140202699612375) (lf 140202699612375)) (node (lf 139654621692128) (lf 122060556238916) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 7046766631) (lf 136347495596060) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 16846143510) (lf 14027399367) (lf 14027399367)) (node (lf 135805189808295) (lf 936833390257324054) (lf 135805189808295) (lf 135805189808295)) (lf 3260721))) (node (node (node (lf 1253509) (lf 3506539) (lf 1253509) (lf 1253509)) (node (lf 11289668610479358230546) (lf 8855401021365870575662) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 101553310987325458780586000) (lf 124809335406672) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 122060555894810) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 126450682658823) (lf 10805715085) (lf 10805715085)) (node (lf 34638710399003) (lf 963883575726997582) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865689) (lf 122060555780108) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800663) (lf 990895283120865316) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983751221386) (lf 16107233392) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624729795) (lf 1022398488668962828) (lf 13624729795) (lf 13624729795)) (node (lf 15101321433) (lf 122060555796494) (lf 15101321433) (lf 15101321433)) (lf 3178765)) (node (node (lf 15637881001) (lf 1117024657037197340) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 138001327063100) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803303) (lf 122056796831766) (lf 136905372803303) (lf 136905372803303)) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 117653516222494) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 1022424878693253158) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133264657432618) (lf 122059078811670) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 101716973740197) (lf 9150548929844295155764) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609772716176) (lf 7231790286609372577804) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175145169) (lf 122057603153968) (lf 16175145169) (lf 16175145169))) (node (node (lf 83417800140907063963435012) (lf 112159112200268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 15301640276) (lf 1548349) (lf 1548349)) (node (lf 12765696388194831515674) (lf 7674539167076483022862) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905775456473) (lf 990895284463042616) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11476967587) (lf 126450682658844) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 1022408384407977998) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876195) (lf 6493992585651732906004) (lf 1876195) (lf 1876195)) (lf 3277083))) (node (node (node (lf 565253) (lf 3227993) (lf 565253) (lf 565253)) (node (lf 96218744414351) (lf 1144046255204073502) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 124809335210040) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 1044923084815794202) (lf 1941613) (lf 1941613))) (node (node (lf 112159649513604) (lf 125353386082332) (lf 112159649513604) (lf 112159649513604)) (node (lf 9002857885867424645268) (lf 8855364999165921312826) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 846764700271607820) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007251) (lf 936853186835775550) (lf 2007251) (lf 2007251))) (node (node (lf 3825410071) (lf 1106004) (lf 3825410071) (lf 3825410071)) (node (lf 17114325179) (lf 139652339056726) (lf 17114325179) (lf 17114325179)) (node (lf 123160135155916) (lf 1044923084010487822) (lf 123160135155916) (lf 123160135155916)) (node (lf 1720444884832075838) (lf 999907981678657598) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 56628003266595) (lf 13690830876) (lf 56628003266595) (lf 56628003266595)) (node (lf 1646665) (lf 1022420479438716948) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 8560136008302017871892) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260711))) (node (node (node (lf 204805) (lf 3424613) (lf 204805) (lf 204805)) (node (lf 11216124826914795094032) (lf 16643981356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781650092566125297862) (lf 1044938474623098940) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 990896381961420826) (lf 8523735143) (lf 8523735143))) (node (node (lf 927837190347636870) (lf 136347495153671) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11511308765289616048152) (lf 1035940071327039564) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571270) (lf 7010609501709550452748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564565) (lf 127558248300648) (lf 7852564565) (lf 7852564565))) (node (node (lf 50029859659787) (lf 1144037459715145824) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685025441) (lf 9372063007504822370404) (lf 12685025441) (lf 12685025441)) (node (lf 1144037465621479630) (lf 990896381156114446) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293443) (lf 999917877820325958) (lf 3293443) (lf 3293443))) (node (node (lf 3825606697) (lf 14362001436) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1022420479841370138) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 1044919782924828694) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178809))) (node (node (node (lf 1384593) (lf 3408241) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 8855446057362144362542) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573325) (lf 124809335472216) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 828752502127525924) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 139646432804871) (lf 14027071633) (lf 14027071633)) (node (lf 32439015923739) (lf 9150548944137946316878) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622509769) (lf 999880490666328078) (lf 123709622509769) (lf 123709622509769)) (node (lf 2040055) (lf 999917875538624548) (lf 2040055) (lf 2040055))) (node (node (lf 33537050976269) (lf 16644087928) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042021443) (lf 1022407284762116108) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321377) (lf 122055722975252) (lf 15101321377) (lf 15101321377)) (lf 3211535)) (node (node (lf 3959808043) (lf 17046683676) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 124809066578008) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 855780690384781334) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 139646433132574) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 882802290632196144) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 127558247841814) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 103916265447589) (lf 8855464075059188760628) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933443) (lf 846753699786309644) (lf 5704933443) (lf 5704933443)) (node (lf 8892402629997261095088) (lf 972878685319921720) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83572884127876) (lf 1080976068271767559) (lf 83572884127876) (lf 83572884127876)) (node (lf 33538661785629) (lf 1117024657037197396) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733439131) (lf 8559982882616152113166) (lf 121510733439131) (lf 121510733439131)) (node (lf 16711884985) (lf 7674701321951836094524) (lf 16711884985) (lf 16711884985))) (node (node (lf 55528894341157) (lf 11677319196) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 1022420479036063758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 6789194534027151147028) (lf 1876069) (lf 1876069)) (lf 3490077))) (node (node (node (lf 1613957) (lf 3473755) (lf 1613957) (lf 1613957)) (node (lf 7010555477762724118670) (lf 11677319212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945547) (lf 855787289937690684) (lf 122609573945547) (lf 122609573945547)) (node (lf 7315693645) (lf 7010555466210603302938) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863553039) (lf 229381) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287270054) (lf 119859250413626) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 48934106488855) (lf 120957017620492) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 1044939577892864062) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 1080981565829988359) (lf 5973155865) (lf 5973155865)) (node (lf 12819325103) (lf 126458467762266) (lf 12819325103) (lf 12819325103)) (node (lf 15034196172) (lf 7010555459613533536270) (lf 15034196172) (lf 15034196172)) (node (lf 17114587327) (lf 990910678028714046) (lf 17114587327) (lf 17114587327))) (node (node (lf 11745419427) (lf 1080977167783411740) (lf 11745419427) (lf 11745419427)) (node (lf 7047028807) (lf 15235022870) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 990910675210141716) (lf 1892455) (lf 1892455)) (lf 3457325))) (node (node (node (lf 335897) (lf 3359079) (lf 335897) (lf 335897)) (node (lf 16174686383) (lf 8043618181331607306286) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 1044959920871243838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735087) (lf 990899680496353306) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 1105950) (lf 5435957263) (lf 5435957263)) (node (lf 1515673) (lf 9150548943038434689100) (lf 1515673) (lf 1515673)) (node (lf 1108007568621101254) (lf 999902480764993548) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16712114357) (lf 999895885305741348) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957988797898440714) (lf 15301927012) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515697) (lf 136354877866086) (lf 1515697) (lf 1515697)) (node (lf 193520556769360) (lf 8560172033800502018062) (lf 193520556769360) (lf 193520556769360)) (node (lf 3547567) (lf 8560262142076933308496) (lf 3547567) (lf 3547567))) (node (node (lf 11879653543) (lf 15033171996) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1044959918455324698) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498665) (lf 104464342564886) (lf 57731273498665) (lf 57731273498665)) (lf 3309881))) (node (node (node (lf 1646761) (lf 3506545) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 126455514972206) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353743) (lf 127558584336488) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 120957286219812) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 11678031918) (lf 1812111379) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 9150611994532729618510) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043033) (lf 846754799297937422) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 8560081975002093977638) (lf 16577781975) (lf 16577781975))) (node (node (lf 17044242358287) (lf 17046683653) (lf 17044242358287) (lf 17044242358287)) (node (lf 97926681079912863791333380) (lf 1022420478901846028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 999883789603913748) (lf 15101305041) (lf 15101305041)) (lf 3178773)) (node (node (lf 12550791339) (lf 12080021534) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 127558583844968) (lf 14698504387) (lf 14698504387)) (node (lf 9150666052579047833768) (lf 855787287454646294) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p29255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3484dc4a7095200ba84cc6570b8911060768441212d0dbe1b783aea12f026c068509583fe0cfc12250938e4a1c9c55f50918c82067c109508f8e4a1c8c5a2508d8b1e16445a7508b87c6119421d4b318dda1bbc598508989fe1372836c66707e2117279ec4ff09b13a068368029038a0b1a715ce811b260a347514de19ab23cf421b8f369a5734ac6f0817f1c55421e7198de902fe34ca842c01b003a059a841cf7510a51efe43e87bea1030fac7bb4f8982e22f42710ce231b0a05c46594d8383ee3e22658ce21196205c46c14e7b807a39ea40ac87d102932de65b81711c4d41ee36f907a9f773eec357507b807600f4138907aa0e741cc03140b180c641cc058507f85c241f619982be90c7198c2e948399072227c423855e8b6b165c2da481390c6224440945f184f20afa2dac6dd0be216d242cc87d10b141ee17082b2a0f3195c2e1476791121d9c031447388e6417682e8062845f08bc0e2507790661e1e44b8786a0cb051c83248839136220c3575075897e249a41ac8350f0322643c050738ee21d92838c0fd025941be3ed87cca0db0134163506b8db2221644888850d5d1dd644b8774a0d31bc4260882f0b851dc644c8770a0cf0524832c0f50101418e02682c2a0c31cac29c505f903e12d282ed05d0ecd20de41b905d911220623d6c8890f59416e0d982c282d7052c040416982d6008c0b450598cd2091282bc137027e130a28bc2fd20aa145a1b8c4a506e20eb282ac7eb0fe6210a829c5630eb71d6c41c482d912220b2828c7f30fd5219643e88648e671c8c39986a705f1413e33e824b048141362518510a0971c9c0ac85129017202c44d88489023227c4084ff18b223fc2824c6ed0cae1cc2823c0eb01a1411631586c70a5d410e0ff900aa0830e642e14fb18c8602ac7d84ff784f23fda81fc47908b540f61f884269ee71cb47b783131ee609fc14090148f27225c3c947698ed2018a7b7c72d0c66080c1028f6e8fb722243ed47df908a1f7a81dc5cb0bf940e6328873090db21b430b501f87f6407a81bc66904813e6639686cb04fe0a047cc8530a06b12ac01750338e5a14ac3658314a063119c33f502f8e5a07fc19a8310a05b07fc31a502b913e20e239bc7230e6d40a6396820502c60c4a813c07900fa062a812c3531e85408e1d58f6aa043197439b4f87818634d2427c0c31ab11d763ae884e9efb1cb47c345058e5a3df2280c50100fa141226fc72d06823d9a26cc4df0d7e136280fc6670c690fe61fe83f9005d407639186ed0cae1cca2e3c5910b8d406e2cc866d07561bfc2eb501983c607742db48698b3216740e247618ec221a430b48418eba210280bc89b107540562008f98a027027c0b08f9987fe00ba1fbc72d04f23e621f9c3f707e600ba808c7310927124c41d500f9ffe228a806c59b0b3a00ba805c3330e5a09e418a50098dde1cc2406c87d1019103631e846707c602ac20650079eea21d23e1c63d1ffa19f43e1889f10e9401632890038e461cca800c6490c691f263b087c8913b07fc12247c9913a1cc23afc75f0f913ffe44888629ffb07cc12682249ff7228c398486b90d6185a7f8c3990b8d20be432887d105d1ce639c8ff104493fe630b883f10fa21b27fbc6290c4a3e627d7cfaf0e71086e30286150cfe086c21d4ff589361302398c7230e611f1e43e87c69fe71c8c0fb832904561ce47f8c7c710fa22927f7c6f705c21c827f6c2d500c61f743b4c8730ed13fae1b583ae856f00f40ee819503590ab615686b9056d3fa6252852a9fcf042408386cc9fcb09cc1864fe384e20b0208ec03b04e209f408e4fe180761b7c0924f6b8e023daa267c4c9099e1b32762c3bd078e3b127efc03b028602022e6c5990b9a18d27eec195035606a47edc6e105613f660ca81aa9faf013c1b783f107593f560cd82068897112c7b483b30762110c1b584269ed30f341e784268897112c7b44e73839607447394fd3820a04727e8c1d7059d3f3e0b281670616149c31a4fcd820a050c08e4fcb87ea18d27e4c4d509a61b327e3c3cf088612527e2c697092d3f0e02783d301013f0608282a3023902ce01c80b28f5722643d547fd912e1ff23f1c7e311361e927dfc3270186061a7dec3dd01013eee44288910fc93e5639585431f293ee6391832b1f423e3c39c4fb780ea140a437c80f0c2e1d744374fb5893613942604f7b894a1cac7bd853107fe0eba3f0c89f0fc13ece7cd855e8eb7227c42344938eb62282246c48d00f2124a7d8c46507c610327b6cf6d0a613e2e3218f8a9f5f3e3c17e4f858b1e1b643208f849f5b09cc15a4fab89ca157a7d4c5970b693e9e38186cc9f4b1cac1fa852e9f471c8c32e83eb0e621a942874fa18e460cac0a7831d03ea0bf27cfc15906013e7613c86cc9f373dd44234f9986660c327cbc72b094a15347cac3fb0a513e4e39584a50a9a0fec2984f918e5a09e41864f8f91423e3644d87e29f1702ac10b4f8984d20be27c3c27903fe0c327c2c19f0b4d3e0e232855e9f030f642ff4f7f82b207dc28886ad06013df613c830e9ef70fec25285309ef31c8c32f81f30e66185c450886b913621aa7bbc725093a143a7bac89f11393dce29786cb06253dc6055817c9edf14bc7b6c4ab095a00ba7b5c5990cde070c2eb4f6986de0ed27b3c6fd0e8117e61f18399087117de2fb807f0bf1) (ReplayFast.packedGroup 6 0x208445051598dfe1b328abc47722ab0fc4888c66d2221454e3708fa8a2a3183c287514f811e00ba892c673224929f632f8a7ca2830cd48a0514d82a227c28a5c4e70985452627384b2a28f081418851458bb2174a825c15906021854825514383e61d828a0c1ff221d08a60618661045144fe3b38778a27b01fc03d850aa2770fac0618661087544e6077842aa26f2ab418d8ac8a26b19240d5513380ee01ec0c55131955a0c7c52a512f80f20e22896c075092d44ae0a782faa25309cc158512786a21d02892c33d0e81448e24d90eaa24311942b1511f83ea0bf288ec6750c69446e37784e50e6a44667cd8560a22f09cc366505d903a208c44284b5050e1c3a238d05d08e1445604c80d6a227024c05950a387ea428a3cfc79f02f944461d58456a21f0c847f2510d86da0e1a885c33521a9442636d8884a20f3e3c39a510589d215823f9c7f31031440e7ba850f0c161cc2880c37b0c7e1b5c24d84b3104a207c42c881b0b46130487fc5d90722174287ec8410a2143ee2ec84e30e1506660cc81a8a1f30dac1d650f78cd61be487ac5d70ba2078c30050f38f620dfa1d1c3a309ee1362878d0170a1d43be7ae840919d943b61be87f100c543ae27384c0a1d3225c38590e79056222a872c649070a3ea2871c723065609a480190e19106228286fc1ff0491437604b80cea1b71b442ee870ca1b31f443b250d78286048286ac1ff0619434e04b80d6a1a33f9c09050cf8eca1f4412b50cd8bba413631f904ca197076c0e68886a17b054485e47778ea61dda864c7870eb1431e04b9046a18b025c06850c388ee0fc422b50c184ba096c04050bf84d20c0285ec5110eb6158285dc5a3217312cc413885a8bf311942fc50b781da035285ac4eb0abd42ce07b818aa163133428450af87ce143a851c5330a5142660eb8feca11307940d8507f83da17ea83cc3eb0a1d41c636984eb0e1541a63b287d104b141962a084a50a5141361bd85a2a08313a43854ffd83ee0c027f9c82d09813f7607580d49eff02f47bf44598c4e11627e0c36b07613e7e2ee870a9eff1d443ac4f7b89ce1c2a7bbc3e71eed02c601880b08a2f1c9c28b421b8cc2086a39cc7230e713db61938f7e9d03012c8514d8384fa3a0244fc59120d11f0e12687c291371cac7b64899807a3f7244bc6f12081224632f8ff28897013c225488f809e3dea444c7271f3d17e632c85f8910f164484c48818e4e360a43ec04520e121ee2c89078845f0134117487383d64192438c27920fd21b6391904c90cf1bd4844485f8caa3ff242ac1431f810bf639382fc8b47163c2d141178066045a2e1c5910b85068e01a81a2834b00d40d241a1806a06821bfc03706fd0df601b837c870300dc1c040af806202ba056c031015904be022812e825b01140964131808a04c2095c0450255031602180c4818f010c06341bb808e06ea0dcc047037104660198118873b01241ce439f80920e7a1cdc04907350e8602483a08e6b1c8c39a45c58b2217123ccc89b0f31208644d882090a3226c42a476b913e1daa415c89f10bd206e44f882a8f47227c3d1475590e61d523dbc8730f6d1f3e43987ce8ef721cc3bd480390e6206a400c873100509be444826e8f6b22243da478b91121e2a3f9c88910011f063f987c08f431fcc3d0483190a220c2413c851104d203e428880e8f4f21443d3479f90a21e7a42bc87d10d9211643e887a9047224444747d591221f5240ec89110451fee44888568fe31fc43fd48078fe220723fbc7f1100d1fbe42288668fa721143f747d1908a1f423dcc8450f711ebe42287ae8ea722643a947b191321fda3a8c8970ea11db644b87b08d5f221c357476b91021aba30bc8710c2d09be3e9826e80c71db403147658ed6018a3b1c76500c51d663b1806280271d6400947558eaa004a3abc75700251d4e3a980129f5f0ca432f872302a607dc7d747eb8fd61fcc856c8a9200542ae195815905f61ab439182fd0c2a1a9c30690031077228444d883b0a294086391902085f31c9c17c43018e4e0c0217dc72705f50bfe39382fe8a271c94289450f8e4a143a288c7250a21145639285148b4b163c2d245a78b1e169a1b7c04f06dd425e0259096a08f012c82348638b32218a836c47920d90dc60278370a15303c405950198b2e40627f5c04f1fd5429e32e90089fd31cac7f44fe58e5a3f927ecc1dd1fb13f3601d8fcc9fa700ec7e941c5809a07121d8c04f07610ed602783b4875f013c1d743ad809e0eb21d9c04f07651d0639487409ecf1ca47b341ab807a06aa296c72b0a5914ae395852a862b1cb418a45318e5614c2294c72b0a5114be395852e816f00e405b43738b360dca091c03b0245047e01d811e81a7012c06940d78096035a2ebc5990bad035602580d4819f012c06740d18096034205ac039016902e601c80b8824300ec0904125807604922dbc5970b6d16ee2cb85ba8bab16642ea45d38b32174a2e8c5990ba106a601e81a8836300f40d841ad807a06b20d7c03d035d0e2601f8388870f00fc1c3438d807e0e321c5c03f07150e3e01f838e861b1cb4186430f8e5a0c3a188c72d06210c4e39683128b73165c2dc45bd8b2e16f2220c04b088116d632285b4a08b1cac8224869809a21a23a8c751002542960728feca147033c04c90a1813618d284fc51d02d1427631682050406)) (q (ReplayFast.packedGroup 6 0x4af601180b4a57716845f84bc7809201145e352b9804604824f4c6bd0d8e16642cd84dd09b6110c1d749e38b2e16644f485dd13c54ade35e86c90b3216740e2834305814ad62cb859d03d206b285dc63f06f642ea959cbf109622fda955c4a30a214a9e2cb859b0715418e3f7876493df16642cd84cd0761279620a83d50711273635e86c920c5272e01d92a69393165c2cc89e513de176c4f549a7828604924d2c5970b3227344e585db1391268e2cb8599134e26942ed89a293434aac4d052b183c647aa909c0f32425436686c8252a55f03cc24752ad83ce06b2955cbe717c20a345d552a998d231ec25f8bcca54f0414048900ca54b0fac28952a387ba1a6c07c8494a54319443739002a0770f4c81d47f38fe611ba94fc7650fbe3f4294ec6190c42091281dc1e32075256e38485a112b54a6e1b5838aa5330fec22e5297832a06a28e9c4a323a54a5613c870105814a4e13f820306194a462de81e91f5138e671c8cc502e2366291fc163228d3c36368923e9de3337c778820d1e194a3e07880f9085544e607b9138a51b1a741b2523789d61b9c91b8560a51734d46f581851d794a2607490dca06b18cc10190350a514a1e1fa85330a593e663658f98a50b18cc1018205113549661bd9258a50707c41fb47c98f92222a940c1e70361225e2c88896a4ff061469350b58d9614642928f6f06291d6e3ad90b4a4fb170c385839109c6135a93dc54f0e8149e68068f9ca1d3194c2c885e121d149de3388f66a4eb0c4c1a483149f3314c42008f98a4e7129426b527187561bfc26b526f8dee3e72936c5e30e1549ae0488310a4d30dd42d14f9d8e5a3e72933c8a310461c2a932c3fb08ad498e2a090a2a4c3208c43c525f8c220bdc441525d8e1212ca92dd1c3200549662d1840b101e216a92bc1e9036149562f68720a4a70e6485388a5102a10e2928c7290dfa47ea927c6510c7611b433d524d83ea0be24c8c1f51321492e38086cca493194437385e32466400a81ec4772079491e36082aea47b48f445252458a82135a921c2731f5a0abc0a1811ea483214443b51d7a3ae228a91fc5e30b4548f6422867ca4771afc39052398dee0b6c7f152379f361cc291ad0070e6148ce803867aa463123424b80ed08c148be0148023238d48b67f39220a4570ec41d68fd7234d48a604780e7016500460088009086e031c1cd877d8fee1df2913c66f048148960b29141019d1db63b6875888631864313842a885310c430f8428a447109420986348f07045c16787df0f05482e1dc83670232482c1be52218282047a3b6c76d03720864067521f8062038c3ac44d18b9213441d8521d8c4218cc216468387ba125c34686830c691e4637085bc88bf1fdc3c8445988b2117a90dc049008a385a90cc66b0e81485e03d8508a42b01d42845213883a125a908c0f30929483e095800f0371483630c86270859482e3f88784a4130524284520780fe01dc24a52058e0219bc0e185d2a407104420f8634858b074c01a8045026e1da215ec2c50d820af2900c10b0d9947fe33687010ba547f607e8118a3f709c436645af8af2140a155c1e900523f9c15585af035947e62d886008b0b161428551f7820a047a8fac5b1071547ce04880b4a3e302740b351ef84fa00ba8f6c08f01ce0342399cf750fc21cca8f5c6c90d7a0b0a8f4c8570fce229439951e7a0063e3c17c51e583ce06aa8f1c6f7057d47863b480630f1a1fdc09780110735477e2d8838ea3bb023c05951db894a136a8eccda11b32083464951d790461c32418c83111294756251849b1619474e37584e9098147463b5888aa39f1a9c17c51cd81ba3a428e5c0df1a45366e0198037006a366a8e4c7010bad2c960c681ba95631ebc3b245e98eca1fbc2f44a95952a2ac436d8b24952b1b4c36a8a94a38f426c26d487b8dda4074807887aa38b1b2c26d4fc1879a3f028e1c823114547065de828f182546d639b91b39f36158a8bbd1770ad245ac28e91b316922d9c8da8b32a36715a48bb874f0dea46ca8dfc72d04f23e9a8dec145024946ee0a4850300f2062a8dac6ef04f20ccc80581ff150645f4453875d236a46e617091b78dee0b028dad10516c946ce13c833305c20b028d8c4e5022a46be24d84b4a35b03bc05c51ab81d203528d4c66d0382175a8d3c66d0c6946960488166a347025c0b351a181ce02e28cfc65f200546760bf8d28a2ef15a429c854f0e761cfc8bb8b48a33709e4160517796661d0c5b284e90dd61584425882316421b4c387827922ed46663ae8560a32f09e4199830ea32b09e41a0830ea32713942b045a78c7e169a8c8c6e70e69463e27484e5163d46360e182c6a3171a94305850ea31307cc114517b9086210482888a722f5461e03a811e8e73197c39c51858cda1bfc1d585d0a307067c36c85a4a3031854180517f9f1a22228bec32d0e6945ee19587370e6a18343538300a2f30cb48bc4fdb85b209c47ed51798cbe1cda86ac2e10dee21c419982790e5a3fdc18690d506ca18b410181df0d9a071438c85d0a2ef0b241605175864e39528b9c6e9110945c613d81c4a2df0c9c0fb8888a2db09c416d82aea2d715a429c516982b20bfa8b3c361058145962868538a2c705448b0c49d0a21169e1bd85a6a2bf3f2422d515d860e1b323afc4930a25185e3af8616a2b71f343ed82d69043) (ReplayFast.packedGroup 6 0x14c29e8c401005d4f3e25583ff0a514f2e91e92a1049e094445293cb0f8e011c021822aa79b3e3418053cba542229442c8f0d1146208c91e85e30dce4f1c385813f25b21f747e853c98cce150c22e461787d6185c11453c78bc64f168eb92a0a7871b44591523d8ca218e495085e324794f060f99090a09f19bc90281c30bb2413a28bc1590e6e1cd4306860b0d4a145a9b8cf6b240a0f4c1d6535f8cbe030c9af9002a4c71294931526b804a00a40b34093816e024c935525fa3864a82895c269063644aa926c26906324932588c5e316210006022800080070ef400150ed877243b281ac20520691e0e09d8782a1d31bc4874509d8e5a42727b6c7271ed9492e434924a8023037c008522f80de48ba929c65d24a5184e309925e8f8719543e1489983ba2262097c139025d4d5e20e9370a5f3037c97c52f181c24bc297fc3ff26ad104620892fea1b71ba486d43a38a860e8a996c1e926594efe22490b6a3f307a48fc53018b0e4c02786c6391e19225e32c889689a30f7c26851a98e0246a2960c1e50355473606f91cca39703948e550cb8dda432a443c6ed110d21f609a887c845f077c11748718dee21c242ac03b10a91f2e06e825725821f2a9d8c0e727614ef60a091f6a5370f3494d53bb87ae4a9a90cc6f9243143e61e690f89fd70f347f54fd9807a3f629c7c277271d046609e8118a77306cc15f53b782a6144a21ec0c30cc20cb480188a50f8e20541158615087907ae1ef850a82d707ac0b542a782860a9a9a0c38726820e2a9dac3c701ca1d629d9c0f301710ece1e7844307654cb61ec932c854f0a9c152412f897e040409753b1811e47b49d7c675019d4cfe33a90dca3c31bfc2ea4003809212fc000d1e10006000499f53ad808a04e43b351538352454c0d553ab8dba16da9d4c201047642829d3c0ed089243129d2c61f08b94e8e33a845aa3bf0f648ef53a1a656047a9cfc0f126154e7607590dca73703cc20e91f2a7331bd4270539788324c727dec1ed1f794e5604f809d0c694e4e07c81ed0d3609929c8c0f7092d4e3e13a802ea71b1124076848ea717199c1f893898c8e18d29c3c89b270b058401751178e5a445a116c22d270703ac740440b87c6102a9c0c6a509654dfe1e783aea42b1dd43c380c7001204aa123c079242908fe1238629047d4df62c8864f0ec14dee13c91b8a6f322a439b537786720b029bac52d0a5e12942ac4d6d9ada12fc6b1537386a611329b8c72b083e024482292faa6df1d0c2ac536d86a60b029b5c4ad0a514da638184dca6bf4d7c0c353678b36165c03e838aa6cb3ecc81c536381d243129b0c4a50a9e14a29afc7a7114d4d7635f82c0a6b71ac436082b0a6b30b647f15357804e00ac25581650a5d4d5635c82c0a6a70d8c34f535184f20d6c885534f81de4c2a9a6c6f109ce43a27aec72f0e9d3d5e6b68f5d086e3d5a9a5c0b308514d261b08720a68f0e642ee889ea3fb04d48fe4fd788b23f0498e8fd70cda11729a2c6450b6d2a5e384828d152d4d0e987812aa0c7418c2f35201821a48029a0c6490b6d4cfe3c6812ea67b00dc1e08768a6770f4404052f981124be299cc58903154cde2ba818aa0e71fdc03149b381e626ca056c171010e038c83980aca66b1a343005333851a0b5a998c57d0292142a997c12f08bf117c1cf524b8052071413e924aa65b16c42fe532b804602ca994c51d0a714c6e0b8931aa64f0f641c5532587a60ec2991c0ef2643108c05a531f81de02ca98ec36b079a0e1a056c0e3081202b298dc08701594c6637d855308994c5e1dd839aa62b07bc0405313826e076c988c12b05aa4c3e3ef878ea61b07a47e1530b812202ca984c10525c14c1e00b801d01014c1600a801b01010a967f3811e852f0a9414b86cca60701d403c850aa6030f6c07b848ea5ff15d421f92ae9fc304847f08fe6a1db01241b390ec9f8b0f742bf8fc4a5fb07bc2fe52fb8126025431a51f587b247d294bc1dd252d4be621b80c6a5ef01dc03f80b525eb009c1c352f3807203bc040437d87720d9c1cd837d0f621ffa226c6710e8108d622684530c6908b611682350c694bc610680ae874f00b41d381c4a5df01ec03e85cb0bfd4bb60e682cea5d70f4c2e5836ea3f30f648fc52e98ad6062a973c76525cb1f7c16748358f7206ea08cc119106a13ca971c44f212d4b860a2811e9f6f01e47db52df88a24312001c8010ed2000c1cd52dd8c8e10ba96dc3cd08a243e27dec0f91f794b6601b83c30ed130d604480c4854f0a9c4d34bb390a221825d7cbaf180e30d41478bb2a5af3dd439a52d58cf22fd24d2c4b113492c462f08b1095430a2c09d8116953f04d407e812a953b165c2cc8a9d1542178454f52d381ce023c06752cd8ed21c2496652d1828a142a967c11f05614b0e35e86c905812aae2cb85990e124b0a553caab154d2ebe9678bb705122eba967c28b051a302a966c7dd05a526ce20e80b4936326cc2ee89b0a597108c1c652c98036019405a52c785464ab2962c2d925592e5e0238043172d27be1e889eea49331bc33c8c2c963718e492449c98b2e16644e44b158282049256bcb150bb62c6a56acad915ae177456a49e3825a41dc27949e1820a048a4e4c9c913c617842f189e0a5872a9c5508aab8bb62aaa4e5cfd300ce272a960c77501894ab62cb859d25594afe61b870918ed))) (q (q (ReplayFast.packedGroup 6 0x9e437e87290e0a14e4a6389df15360454a6485011656139c63b8dbf054e0b02a64c70713be531c54d811516720d0498c8afd2102210c3d08b39149e277ca638a9b063e28ac0a8817a99e709340618cf2a8bf517c6c154c78682424aa2fc2dd058145168a2822690630d0413c86fd22160d54160470786761bf436987050e0e52dc56189df15fa1d145a4945f0a022cac9f584e7145620c40a78a79064e030c72a90d31aa9517e37e94b715fa194c4ef8ac30a9e47bc93d9093243229e43138a9b168e07dc8ca831b04d21ba42f0814d05fe1f9c3f288651046517c2e1546783ae4a7a849c6fd26b11c1e8498b391586277c24e815328ce2a6c18d811522c21abe13486d3107a210c420881d0faa414425a829105fe1c1c30886aea8cf2ce456189df02a61bf43a28b490a721c1413882d9057e519c2808b2b09ce05a4735546783662ce456189df02a614e498c8afd02d228aca338e57107e0c9c4328a7928c2070c5a354998dd6139c24d882d1046130487f8f7a90631bac273849b240a52642ec8831098142de85b94c5864e030c6aa483190623dea9f5cb4915fa2cac9a68b468b6f06a49f585b6a98703a406854c183be0992a5fc6b50b2e3f64157422983ea0c9c1268228a3df153ca15427b84f647ba93cc0b7259e02542975195894a153c298502984f240a48ca83410dfa49e49f454bd8a7e3e5aa5dc03d00760ad2a5cc67324f552de2a8844ca4f71bec93d54b58cca3d9a808d0111eed52ce2f591848f5309b413587510f520682a58c15922f614428a8c885202e4542a57c66708f21a7aa56cf752541520623c9481284152ae0ee81c4a95305648bd9160a94f124c8b054a582b245eca2b502d8cd240b2057c08501b602baa51c3d70a15129e26d84d9094e0ebaa50c16302c24032a4fd42b0aa24dc2a4ec3090c69526e2f5869ea843191c23c9420a0ab41548b0549987220e647b58b46a92f11e41f8842a994b05dc652475b88d21d6c840485d83d60f7c42e54958cd617428e8c6eb23a23deaa49c3d7071d21be437840aa923133c280483988ca20e47bb548f807e00f42de50b98da60dec85c9442a91b03a4740542f893650ba8a5c49b2295522e8239489837e404aa43c3f508594976826837b24b945ce2c89172a90b139c7bd94710965520e36186c727154276381909ca90348a422d547fa5f602daa0ec62b0d994056a0e82fe84eb09d480a547d8c9210b2a3dc66d0ba11aae9c786cc85f3184435582f8a8f30fec29649dd82b2053c4ee51db89f21bd48ed54778dee1b7c16d8720a4771adc91d547582e232fa93cc1610a4a49e2a39c67508b951c62ec83751f5151be37985d0a8db04ec25a546b8d721b0439053ab8c924eaaa34c17f1add519e0a99412895f1c2c2578f0ca8bf1c2c1c884e328bd1ede2ec92048baf013402785d6837306e43db878ca50b193c942546580fe0712a31c1950389518632785e10dd21712a2fc6fb24e551762f086e90e19516e32485b889bf09e426f545986824fa2a2bc15928251f0e0d987c2a8631644a184fe79fce048aa2ac3fb0a8614b2a29c467081551469008164a2db1b7c8b6537da6fa21d2a27c60b0a2951362588ecea89719042d1489991320ab2a24c4a50d994a46016838325213dee3698f7aa88f1c042ea53f98da64fe28a4c49b22914f9e36993e6a873194ca1c54458cea0fec31a544386f63c32a20c1c3057d50fe38081c305851f062f187c0a7bb48149ee8f6aa87b1e840bd4f7b8dd63deaa1dc07d10bb01ec30047c18c7a169442e87fb0f8221e4109860d0cf91f4e3e9878ea873119c33d54378ca6178c31c837b08ce3c34920d2410cf550d628a860f110928a60a98a28a867139c59954318de22212112c7c7108a089433e9145836645129f3c5910dd24f9aa17c4e7096950b6393883d10862214828861106013fe6393815907ce3fe2a15c67306863d9aa14c14f02b2276aa13c4050cfd5096013802b02c9508e1b69422a2971bac8a5542387b20e1aa10c3f10859507e015816ea83b1aac42b4fcb8c8e3f2aa04c0ab0c8608527fccff92811506e2738b36a83305dc7585417828647daa0ac1731c49504e24e83eb0a2940c63299030a50b178433e4f99a50a3e64189541196ca503e5a985dd16b950362f18b5e89bf0d0418a862909bd502e422867ea81312741f38514a80f4bec05a540581e202e2a01c6550cf9500619f8f7ca7ff388c0ba8cb2a7fb0f1c9fdc063100e11ba9fcc6eb09ce1c3a831c3c920c507860f081c4a7ef03cc98553f58bb62d8a9f9c241047e19d486252278386489a9f8c70123192d462f08b50a06740cc319852ca7df48a486280ed2419411e1209047049149ae13f926b062916de2ff85b6a7db42a411f53eba52201fc1ec93eaa03340640e253eb835216da9f4cf910c523d9a873c6e90c9e17842e290e70e194f9e392849d11054f962db8f810b794d36369934ca7c74a147cc8314a52316f494881a8a7c309e4821816309560b1c0df802ea7bf191c33383f120da115c914929b085543c680484a321e22282967c091016d479613992cf020a3eb48f282b0a59f09cc92181ab00f6079c96753dd83de0f4c30052478d62491a9edc859108a1694105867ca7b3070c3809205057e1764164870ca7af176433e53d58c1a400a9e9c3f50a5940563658277202a) (ReplayFast.packedGroup 6 0x546c2308b2f072243aaaa7c6b12a9b0ce49ac4b018dc22c0436f8b552a862d6437391e5158a279c32e8fb914a1552e06188910366552616c82c2aa8f03a406755438dc21cbcaa151d793fa09344fc4b1fa3ca2b3258cc6e723ae532a589c0e528cd2c465898b1f0bba2c6256bcb1115ad55165908b230bc62c5aaa1c74716b155062f085db16a954fe1e883b0aa7b025c0b2553b8dea1c82919c651246640e2a9cc7450aad4c561ee93149f5711947d555378dee1c82918c37307aa48c2907c3f523291ed63c587b5241d54d604280c482d70f5c01f804b01d605aaa99c1411fa554c61f88479084d54be34392faa23b07fc88e5079894641e2a96c8450fcd52fe1f388568a2f0cac28b4cf38c8233caa4fc6c9297d40b6396902ca3df47bca4f52918c924a42935c20324d5511639594449f971cac7e553c988fe4f22008c3bb002148be033922ea9371914a4d51598e5645622d3c6d70b4d171e37685c6a3b715048ed54978c8e525a826c6d720994f0e36b93c2a30719048c1476d808e1db282ec6d520b954ae2ec85dd0ba22d8aa94c0770c0152560148206932307dc4c846f98df25252a93d2291f82525aa92c47908ad548e18c8a58aa431664331869f2a3f4bec8544f87950628d47c38b049017202c2af551986f654622f5c5eb0b71547603a848ea663409c998551b8a8212941fd8f9724e215e488853b58ea24ed2437c3e310dd5466232840aa4c3178c93692612a2f194c234867aaa2b28c42f08a34a06318ec81854f58dfe53d21b5c36b071146067c690172301544e2748b0aaa23199c22d550f88d219faa86c46d0c7619faa85c6510cf5292631d8a48aa1311a4574549b8cc6526a934c69f084e176493449e38272278a8c0d1810a29541e2c7863f2a0154161fd95038a8614c2a80c7270cbe07dc42b526d8da249b2a7fc6d127b542ae0fa8a3e8a2f42ac7c78516a9fb414445487e91082128ca279002a9f7119c57954f98bc2225aa7bd2fb016553d61d584e0a9e719748014a658cbe29923cfc79f0fd153c618d8a5c94cb197453253b58cfa19ec9da870aa2af151c8ab5189849a4622a77c63104890e0e32483f3005e0e0c21354858da65212a76c31f29d707cc1269408a9130fc4a4451598b324562148c11506360a42a72c01d29c94f6e2f193daa9d3198ca4c54e782a2529c398542f8da650baa72c0670241538e03a8264a48709cc15a81052485538603b93f2a9bf051c0c54afd95fa4a828acc4a522b1537625792a0a9af00a40b250ff87c619ec87f84389fd3129429894d71fd1536e3f58300a9b31d449da54d787ea14fa866c6d3219953568698d5890db21b4a69c493201153463289008a2a31c9439888a322a22282a67c14103154f7e23c93dea02b0c740fa863d20294746369849b23a122061938880a99b3f64161547b8e0251eaa42c49b2909479619991e4a9971944a64c6e70e6152f619492a0a913199c23c94812536109aa38c32b249950d63318701293150b60cf831f1b311dae375876aa773139c24d86d3103a208c9dc84b6a7d7406416151e78652197c0fb91e6a77351c47bd51bf8656441c7d0518d894a46fa82fd39502c91dae369849b09ce1dac82f516f910a20f428744af8bc6163c37387230da622944518859104612bc4424fbb9fb20af26dfc27105b20afa62dc1590e4e45bca1694350fc92d1e93d862726c12bf64508f8d24991c1e3838b4d0dce532454d8afd064a0ccca658ac295fb2bf451546af893a0454369826902a60c6c35785150c2a183c7dd82fe9657097c11f4afd98b6532454d8707169a1b4c382832b065a2b0c53c904313c2277c08a93b915fa140459584e71b8214746df4afd92aa410c0b0895302c640340ff82790dce1c1438184a5237e1b8c8c68afd228a2294451886510464f645a393eb208e0afc33482c928ba2d229f5c955208605844a98163201a1cb40d981bf28c2404c5a48645205946368c694bca7732d3429c94d11b8621042aa8557114e408ca664c5b9456533c56194c915361c1c5a686e70e461b4c38293eb114a228c45087c7202e277c08a94d127721404595849b09ce316c82e53b9949e2a6c4ef831f04f22d344aa89530e06522453c865f03e64ee44f08dab06aa0afc0d9822b01862bf42a68dbaa773293c53c81f30e0609e41878f9315fa030c115835527715226252870304f21cb4885904302c605848068f9d0e9e0d543718645057e522481654d193be458c59c54cfa9922a6c3838b4d0dce532e4ef8a2b27d63e3c89554c98e0e2d3437389df29960c941998339158629e4a648a2aa9971c1c5a691e51586532c1958a2a9fe73fcc45154cda0922d1aa65d4cb1455532632f94c92005532e3838b4d23ca2b0c4ef86e727d653264508f8d1f42293a9f5c73516993ea63228fa8a3cb09e49ac832105b2450488786b10e024a4c18791e50c42406415e53d1a79e4f44294518d83fe1c0c252872b1f3a511432486e2a28b197439848878bba221a87dd18521f649c2679c5dd2305171e32b85c68f8b0ca48cf47078dfa1c1c13c83410e8a293c5a4863d299252dc57e935913be194c54d811519e62cac9f5866b14564634a4c8a790f8a21e412681f30186451433e4cf38dfa0d049ac94b715fa1d145a48a4f0a9e47bc26f93e914f228ac86989e106b233caa64c7070682)) (q (ReplayFast.packedGroup 6 0x503c385496990de2c0406484c5017a1c1c17686b90d6248f416c87cf114a21944b48b5d20b6221a4b4cb010192131405e870705da48f416c86e70d721ac4a208a8303ee416c39c418790de2c0406484c5017a1c1c17686e70dc21adc35884e309ce061c91e8b330f9e22943d3885910ca2d74a07904d0cae170c574839124c6135c5a08547294a2c123e7c0c90dce400c8be8657150651045ae41878192131427386cf05062c0405e870705da0bc4599886f0dce1cd445288a310ca208c3d38b5d21b6432c0c347a79142405c4528b0128822d6c5418b0528ae2d049318ae907c6541a0c3c8a70f4e229442c84e7166625b44b484ed0e123f4482687dd15d21da493180dd168205640c342f18dce532c31c865129ba4f1c58d88a505e2075c7e880e527b64f2c3ee87cf04a521be58080c9098a02f438382ed0dce0a0c36788d911ba2c7c4378a34963f032405e84c509e31d3438342ed85da0cac2788b138e9a28d2437c43d247a4f1c58d84ed09de2c4a278c4af2995131650e91e515760cac0648931126a1b9c58082830d9e1314590843d247a4f1c58d813f078e2c4a262c0bd0e9a2c3a21ec6e72996470c93640bda3ca3c0c4378b1f11423e344518823105a22944228b010dc21b7c55d8f5d1eda2c7405e86630cda2c84aa28af30c72545a05ec1f70656032437386b1017a17642e985d103660e44448843d15e6461458584e9098a13040bf9562817b07dc1958931126a032437382830d9e1c3438582c9027e13c47fc81b30e7222440eb80bd253d3fe635c86b105853db64378b1f114a228c411886501922c0435c86b1110e436c0d982c905853d7643280c916021ae43588a6d1eba2c7444390db03660b2419c82be9ebb51045364f03819221bc58f84eb22312c7e06486e720921cd48bc832b158e5104530486f90de229c3ae80c9143a2c5e275856090df032437390490e62197c518944113f9202637789d48b4f13948d744b3864e0bf21f4cf0b1a9e087c78143e581e247ca0c4c7370e6a18348e740c98dbe03245b487450311032635880c9064a4d62064c6df163e1b7c4378a870d721ac451c83e5166a1bbc064954b160d032636f886f150e28e41f28b350dde45f406483e91686228c40e8b23096614cc88d8b4a8967062423c83f50c8e1b7c59186cf0d6e3e542138b4b06ea12ca1f4c6df10de2a1c51c8b2310120fa44f943e58dbe1b840c4880910de032451c8a87164627cc0a783e916860f94583935f1f7e1a9c9e687a487d3053c8b088431082414445388890d4e45f21f2d2630a9a2c5a064c6df14720bac4378a870cbe2024591897912ea25dc4bd81891602163c14186cf0d622bac31f8ff916863d7458383fb13e60f9459a8f970a9a3e4c29f93c921ba03240b280290af6471a1f2c65f0e46163c377849b22fa3ee445288a310b2541c44285a7209a0fa41f281d50f5112ce24d84b29ebb0f8ca838ec3914a45e2540c0ff04da3ff2437c6df147245045668a5728822d7c37686571f7227ca259c4e50965203e391865d07c647a2404c6df14ae07d456681f322822a1a0c4c6df03122c8a30bc4e51669062636f8a810c2e1b7c5a195651eba3b0c58086df10122bac9318b35214e229443281892ace2d7a0c4d5651eba3b0c36f8b0110122bac9318b35214e229c3d388a3105a2294422885909361bbc35b85331f4a053451c90a30ca218e4391858f0d9e1ac4407839110de130c0c485d90cf6169433e843510ae082452b486f872228e421984bf1ed62a1c86980c30ade35aa407d5650dde1b7c37086b9101e4f74a1f480f8dbe28e421995650d721ac454390d3087a0cb406181b31aae0d3416141898dde17442ea866f03662a1c21e832d018612fc0c448098ca218e4391858f06f6119c1f1945310de20244078f75102221fc824843904362d7c1c88f6b150d3b0e3288b010dc21b7c35b86b11eda229442c92830a863e548518aeb06f641342ec85db16be19b42e8929b0b063b0a941c6df160d3db636f87310dde2c1c36f8f6d2a362cd27b6d0490dbe2d7a7aec6df16c92a067ae95648c2f559436f8f5d2aca1b7c5408b2323ca2b3430b8b5f0dda28e40ac832b294e400a30bc6df0c2e47945668a812aca51045ad8a87166a1bbc51c8329200622847c690171ed92d6e33686e10dbe1adc358854724e20eac27b90f49503559436f86570ca2197c5ad94411501185e36f8b232aca2c042c786df0d722d9458386392ad62b3451c9141150e0c841f586530e460cb49419413029a0c4c52b81f1049a185a941c723107e4a0c42b556b8dbe529451c55698ca21cdaab3c5db112d559687586df16d1558e3568300aac319a47e550fb8d9e1adc87d555f87f614c2a20c2d906725102aaec3f50a61556e215853eaab30cec90c54418d721ac4a205557818606cc44855558092011c2e3555386664d62aa8c7470e0d553e190830eaa8714cc7d254a98cd2097c34f4b018dc22c045ac90eb8d622cbe19d9358962f3e5c9ef853e96031b84aa78a7b0cbe1b7c5aa8b17160248dc3834b018dc228b437091e5158a550c5ac8b17160252a459d4b018e9a1b8436f8b55162e550c8f28ac505b2553c53d81f716b2197c580854307f60cac4f3814f0dce1ae43588b532542229445188a10f8e21944168f8d06021ab416181b30456518405d8b4f0cda) (ReplayFast.packedGroup 6 0x170c4308fff10ca214443c88932886169433e867b21b6074c07293fa822708242ae808d02fa2d1424e908f147a25fc4c180a316ce12e40648b0105061b3c4fb815121722bb42438b0902f2044c4498f7b24da2cdc374915716c5044e31c858f10b2168c2d28379022505e624e860b0c9e14545b1883d22ae208c7bd8b36822721140a8849d0cfa19ec0e880e508de206440b87ad0ece1dc40c7811310ae12d41f7882925e21e840bc4487968a1274847863912fe260c2c782830ca60fac8408487107e20f43888859108a215c40e85a30b4a19f433d818f09e20de40e986b388d62ac2243c88d202e218a0bec17d0413028c36f874e82fb05f458080a3011a2d9c31c84b901921adc29992631f2a2cdc58486eb269a3dec3298b631126222c422881b0cfa448c1c88f6b03432a241268a5882fb2c04051808d16ce12e406486e10dbe1b3c576904d06f605f4a1b88590e0e2c2444985431ef62cdc243951b0bee3d420c7c1d10412063c0d044f189de51b438840a3811a03243678b010972028c576817d09e1130603b80ce890f1b8494d949305d905f68268859112613ac83886a52175028e26088990d660dd424380a301921c1c231818709721b3c2af884d1096212442c881d10463e3483887110d4a1a9c16484b5022205f242dc197040d05f604689f7011a28f40f884b916021b3c3588a590c8216940ce82ad062e05f4aa98ace82fb053c17f40a3811a28f406488990d660dd424381870e0e1304319864709722c04367842b01461c2c8cc889481471c1c4fb81870d4a1584426884b1092216440e88230f3212d438881110592028c156819d0b4a190452c40a381460c5c0be814f06422b3a359c0c90e9a061c38384b9011a2c043678a592896216c42c882711264e0483845c58dd249f2260c08d10de1ad4359938b011a03247e5864d0cc613043838b6305b21712260c08d01922c049318b0916c6130459b45c581921ba425c86b90d6241c4449886520b61712243c647090e20e244cc08d10df28f40648b450e9a12743838187217a27da431d081168920e61fa8533084d202e31984268f9f1bac89144b981920234593890d030e1c1c3588b010bc62d9c2ee8b6309722cdca7487a39096158225cc6b7011a2c0406485dd16c61ac44378b27121a1c1c2ec85e316ce1b8494d818710722d1444c8b0910161f3c1fa88630d6a198c7e586470d9e1acc1d48a3d0f4613344b48fa513ee1584425881d162610744b685a1097239740b88ce69627191ca90842a92db0234370869d083a29647ec8edd1cfa331c107835b1dd925a61fa851d085e4fdc21347a383360fd44c089850a62053404e93870ac22b3c42387a31f7e070c544480b811a2c9c580863f2a32119440548998192023459381870cc62c0435986b1230a2cdc375889922022bb241cc6b10cc6023459380c916021acc41c8b09230a2cdc4b487cf1133191c23c9521292d20e624e86b110c6198c36786b9210220e441e902b0f9e20744238647096a157c08884630d3e0d7c1ac889892d3139c3759100921b032458085e3011a1d345b3486f8bba178c5b38b630cc654aa3e7c08d21d62bb23d4c32b2005131637384c48323064480e4605865227f2262d25f24d912be07280e30429124e972878e86ef40ac881426fa102124c8a24191a10643320c3c4eb0e0d040e1f390f0817b53ec56d408d963e1314302849d030e03243738b010d9e02f4488890d1592532c31c86510bc610f42578b19114a228c45084ef10b2211441190171e1a16948b0850f06ee074c0c8808d02064ed205ec0c90dce1ea42628605030e032405e8b010d9e228480b9161093a143c30586030b1e1b9c39188a3110a040c8408f77114a211442c828304de453451a426f8bc610f433d867d0b4a13b4072846f032209bc40c47a9a9961cd451a832d22822a0a302c6cf1602032426280bd0e0e061c58f91e515922afca6585e3087a12bc58c88a51146139c3568859103a2af492e926315691306273849b268d0bc61d2845685db1adc358924483f7151c87d4187819202f426287070dce2c0435882ed030e27f419c94411b7e28c40d985dd0cae17147ff88a329962c4a0c3c32b030e4644064418781920bb419582f1029e061c05e84c50e0e2294450885910ca3e3417e8fa105f618140fd84c1160203242f187a90e9a2a0a3d4c0c91602178c37094410e9a503a260c0c916020a0c36785a30b4a00dc1bb84c12aaa221c0e487a88983130451f47a7820a0592260d44114a50bc606486e716021ac44cf8339288236fc4f681b30bba195c2e2900f20050bb60c380c9017a131438386e71602163c35b865f03ee0ca480188a511423e3417e814d05da053ca149543136e18fca83880f07c2540c4e142ed960203240c386e70652197c80188a103ee3e3417e814d114a216405e84c50e0e1adc4c68faf144e550c50594431625061e06480bd098a1c1c3a68b01019213140c384ef087a0324262818709de21bc58080bd0e0e0bb43e7896d11461e9c4168b33024e452a0c3c86f1602032426280bd0e0e0bb437386e10dbe0a0c36786b90d62061c4b482f105b21f3c45288a310b220b44b694410f4e2a0c599849b09820e4416181b3112202ec0618b050cda43d42e8847b0bb2116c82683f115d125b63e788a31046032437386e10d9e)))) (q (q (q (ReplayFast.packedGroup 6 0x177e26b85de95eb10b489745df97e20e4431586230176118c22d83910d7a1b1c9dd84dd13724aa495d8c77097e2f2226bcbf11606135c2ef8bf90b2e166c96545df97a2010c05d86bd0c4618ac2cb859b0d6a2dd40188f8901b605d49dd8bf917da2fdc4f2935322323b145fa845b17e60e349938be70e4210dc2018bff027e1c242ef44d781762fc4311862b256640ac9dd89e526a6116c26b92a7204e15742b592a918d22bd226bd35327761af436384d7257715ac95d537786b64d7e9af817302e22dfa9afcb6f02ea2eda9a9c59725354d1e311861b26a54ace9a392b317e14d1e5f885970b364b2c63e512f8b2e166c1c64b0396064d1c5f8912f18f94d1e5f89347205740ac953534781762fc4311862b0b32279422e8feb268e31a6639843718d14d1e5f893bb0b323fac36386bd09ae4aa457c4af58b062bd2897c5970b360244211912f26414cee1ea92a6a61b15b4972c0f725ab05240c54b0397e24acc58152bba04e4a9a959d2a70aee409a8b5c5970b364c9a581cbf915ff14748b545df8b2e16645818aff0bb6177c23852ad8d7a1b1c02784dca53f0404096514f8096453a947c3db0a054a0e077818aa4fb18ac30d955aa4bf08843e5525d883a14fa929c3db25a126c62cb8599136149268079048a48b1a5c2fb523d883a4eca8e7c0232441318e03d91f693bb012c4ee48398b32166c41c4bf197e2473c2c18c62a39f473c35e86c906a644cc15f886990d21af43649376a3d3077c1188868a3b722343854233846643728e7c36117e146be2ee85db16c946562cb85990e961d342fb51818c56186c947842b260a42a2514cbbf02fe2e4a4eec03b0b3a166c04b8105005d263e4ee8a29131d4536567952315652676884899ca28f451c5f949e58b2e166c4f2514797c617045ff4c618b32166c1d8854d075d303663085a118192e065c08b8709622dba891d307023d447e9598baaa2330a844d34b5196a22ffa5b0cb6118554426567831d13ed440e98280b2a17b2f941058bec868b0d141aa834505b22acc956862d0b2e0fdc85e510180f2121405a50fb96ea2f941068be0a1eb078c0e250db97c22f9c1448bec9f133e245d550cd80f201dc3d250bda19a2b3a85dc1d303ae30121a2d0bb068a436c85e50f186660b027bbc25f1eed436e36486bd064a0b0285ecb570692317a85dc62d07ee1ad486d86c9055e29645598597159e42ec85e50eb8d7a1ad434b8720982f21a48f54c039806168460b50b98d7a1b24130825f10d242e286dc59720810d161a2859716b216645b185dd0e922da2117c6bd0d9216642ce82c1045e47aa5a8d2bb17c10d162cb859916ce0d149fa8b58948f01ec0924345948e1af436482c106662b3c1a48b51068a548c62c50cda176296485ec31918150d161a28b51948e2d5a1a2cb5116ce188c316859714b20d14618824d15120ce412082451fb248a4609820d17190d1652386bd0d920d141604b5195661ad452386c9055e2d9c35e85970b3a2964a4f81ab057e079419c8c31049a2a22523c2d915660d542cc859705c217dc5b38b5105b24ab4609862d07ee31648e0834d06be3f3462f8c3117be082c1778a46a1772d640cf8a58a1730d4415f4b578d7a1b2416091eb06722d5a610c34905812d865d884b118412d5e0f1886896a316645a885e30bb62d825a8c5970b322d445ab50a58b2e1674960505ba49231fa826cbff25aa2f92820cfd923d540fe60785a118c540ae31585970c36166c1ea842d07193fe60eb90a49fe3303463585a118c13f16145828d1ddd3ebe9818fa787b612527cfcab313ee04545934f778cd242522e3d049201e171a7b6ce7f1d2a083465f4f678e0e2d2a7aec02d03820eba7acc61927493d46460831f12093c3613d8fa68bf317e440988969e073d846b784371eb13bb623b84589dbb199c027804b07e240fa73ec3e324a539763748f9e9b831974a644ce79d8e10dc7654cc78cce0fec395869f2706116a2f7c5ef28dd2d6e01e930c963f476c5b24b1b809e13823bbc777018d2c4e027933a960309ccaa7479f863a02ac3cf88929563045464e496d822a37024b4d1950c4e49ea486c67111330cec7b34893863a447a437cf291b6612c479748638dde467a29ac51d0a69218606790dd228d214625194fd23020c0445093d490930fc4a394839879e0ec2414c6ef2005193e378864e8d570234395862b08021aaa40cc72b283a14c240bc49d22111fae2a9942a896707dc25947ad81e63f123d2c5990b2e17f23d0c72b29ed1d9e0f481aa8dc309fc10183148dbf06ac15746b39eea40ac251944f2011193e32c8ff08b471b6c08a829289df1caca2444ed8672090486082df057912e635686a506521fac7fe44b5811a00f401d82b28913023415782a70569121e69881851bcd0de61f8952484131d1451a418fa17a270a0bec5dd112d05e61a682ac811b43ac04640a382b20fac7df87a5202e3e3428a86ad1ff90236051808d164d044e3759040819314cc1fa8839085e122498540a3897202340648b010b1e0a0c36780a316ce260c4bf863902fa423c5a2811309da13bc0bc865307d6218c41f8859108a215c2d2867d0cf6063c0e886b282f30234064811309ce2cdc27784ed09c608242ae8b0101462d9c31c897f130612e436786b70d622c242a3927109ae2d8c1c886e90c9e) (ReplayFast.packedGroup 6 0x8d670983cd06d5034e0218d0b008e37cc90d8bcf179a034c03c8235046e08ec065836f0c6908d60218d0b01a601dc03c80471be6486c5e78bcd046a010c68580d301d6011c6f9845301da386c03b921b0c52066c0e285cb1c3e1a7c41a88fd06660cec88a890b12e20eac44886ef127d114e0698077008e37cc90d85cd0336114c2e781c48b9b010c68580d300ee01e40238df324362f3c5e68235846a3d740e285cd0136035a229c0431a16034c0758df901da386c0738ca300ee011c6f9921b0c52066c0e285cb1c3e1a7c41a935911e24a5c1068dee81a7010c68580471be6486c5e78bcd152e034c2298e80906b20d433c8df881a7034c01380250132026c2e69465075d2a5e0218d0b008e37cc90d8bcf179a08dc9d4823501a10dbe975920506dd279604c863490730f3c2228490906b0d8c6f5469b8cf20f24867463f80ee01ec95c80b2876b037c99e437da37a0234152435d851a36da119c63f24b1017629f955d0a71003e02e800f0d7a1b249b6405d86c2003a02ccc2d01ba2e92007c0d900b2003c5fa80df01ca2e4c5f2823318d5003e007805900b74e6c5fc4059801e05ac1ba85970b3a016c02e8059172603745f292c10d362d445e88a290b2e28b2054c44313c9017602d800f004626cc5fc405b801e2fd406f92291725016601c859d0b36453a007ca9701c20ed45528add13d220e40078c231786038461584bf17ca0364a6780e101b62e6406c816b06ea2ec45b089c502e202a45e9837d08664312007c22f152e036c00791e906ba2e4a007c22f15ba1a6c55289e91072016402e805b02d62bd41ae8bf717c6451c5f98367097e0e7c9978805001e20d257ac22f06ba2efa4f4c6bd0d8e27a426e4add95ba2a5a552ca97154a2b760718bf501c20d8c6134aa5876a036496a8aa4955711249034aa587b60ed454b80e101b603645c98be517fa112434e8494876b2a5c1da8aa50b0e15e45fc4aa581c616245fa43b5952e038c35e86c7076a137426d854713ca15dc5fa43b5952e0ed45528add15ea2aac5df858117912bd65fb858118ed2b760b583750c56186c2bf842e9557157407080db00b201740b585970b32162c5c98be517e61a6c8f48367097e451c1cf8add165a1ff41bd883309e52a9654b80e317ea31bc2b58c72876b2a5c06d80e30b32166c41c83b5174211446394a97952e2e2c57a8b7493d30f3c4f44a97952e2e0c2cc859b17162aac41c8aa507692aae54b8b83171627bc5ba85990b36409c1d789e9154b11445c280df16d92a5e5ba8b8b152e2e140728b7915562a9457ac56b17112aae0a3822e954b2dd406c818a952f2e2c5ba8a9716da2a9402c80d90aea4e9c5b98aab08064b545b88b6f01fa05ac1ba8b8126ee482a555c575204e4e3254bcb8b154a2dc45ba80df01ba2e145bc8aab152e2bd45c44a978d362e345b786bd0d921ad403e8147029227a48528b7b05661c845c38a9716ed2bd65ba80d925d12aae06f8b8517162dd42ba84bb097e2e1c0a4928e954b2a945c280e516f20d8c5ba4aa782824ba2552cb7501b22e2c0a0933688bf117c43e418d831a016c41a4a9d82d60dd460685c1180527962cc859b26fd1a6e1ee869a93c70d9c1cd41b9837204aa4dfc5970b3249120d6c5970b3a071c0e881ad181d1b7e1df876889af165c2cc87a521d617ea1c6c3c708de20dc279416b97e205ac26b838d0dbd1dce224953909291b7e9b380e90c4618ac2cb818b0b1615dc36f929b08ad1b7e315861b23da2bd21c6c16b09ae0e345f8877306b61b7a3b9c9e5268d1b7e2c1836106c61af49dd86b50e421b242cb859d0ee64a9c58a807f0dbd1dce36486b5056226fc5d785df0ee62ef24dfc5970b3a44cc0d6477398b230c4609922904162e340bb89928bbf166454e85df235e178c55244d7871a05ac26b8bf10ee62e949dd89e517462e3c5d486bd0c461b2430d86b506b60d8c1b08b9f05621a7c5cd872105162aaa3b9cba527762ea42cb859b13ca4b2c9de8b6d172226fc0ba835b173d1db608089e2871b45ac5f8416b89ae2fc42cb859b17264c9c99d8bff154e2f840ea803517ea0f240b593bb17ee1db45f280e5071a4eb45df438d93ba2f443b98bf90b2e166c965838d16ea100c04392f08edb0d7c117416b97fe2fd41e48bab18d22dd40718ec50eda04ec09e8be702d62fda3b6caa717c247a45f1818d008e2ffc0ea80350b2e166c3b187710eda2f4463a931a8edb47a45f180eb012e1db2762cbf518d22dd40718bab17fe0f245538be103aa00d4311861b17ca413434f90fb11e22efc09a906898eb100c1c64c6ba3d21af436482c698d346842118bf8954f2ffc9628be726761af435a93bb17ee1c8438490a50c46186c826869f16c926e615492b48bbf16645538a9c89af2fc426b85df13722fc495383d50b3210cc7f5859b0b2e4c9c4dd93bb137f1af435a9347269227224ddcc75086e31aa4dcc59908663fac5f984371371177e26b85df17e24cec5f885970b364c9c05d86230c564d4c22d8c6b0b2e16644de89bb0bb617744df87491381177e26b80bb17e2188c31585970b320e442ef89b922d64cec22d8c75137a26ec2ed9347137d1a6e2cb85990d352c0e2c392d493734cec5fa469b8d3641fa2efc39109ae02ec311862b08c6116c2ef8bf127762fdc1c886bd0d8e2efc26e84bf1371)) (q (ReplayFast.packedGroup 6 0x9e4163405386ba3c641478da8807b0234928403b8cce11fc2a1926480330154029803b00320924036803d00e223cc13281fb1ea23b6a0fdc03d06b639d2029c01912d6014c476403b80320924036807104ca00644b588ed00a600ea0bcd051115255a201dc03b003223b4397817912ee1d3c37381fb080e21d20fdc2ad0dce00644b588ed0cbe1c8c01f867d0cfe17643b088bb03f62484204840511e6307c8a142ad803225ac149c63d11e507ee15689330d9e222c40f867d0cfe17642f088bb12c624842049031125645240fd894682f300644b588ed0cbe1d2c149887502f2257436e82ad807a00fca4785bb0c6e4f5a149c8ed1eea45e446d41798c7224cc4a9806f007e01cc33e867f0bb2176c2d0846912c624ac8c289470a061394789403b918200644b588ed007600e401e817905260d641af82ad120a0d0e147828d19a50a4e029803b007200f41498ccd11e60c747a8890f053f02347d6429380720d54665828d00aa24120bcc01912d623b401d80390526324c0bc890f0bd63d444794179807200ec649803d06520c6c64a817912090a4e01d803906b2323c029c24d11e500664768249007600e400c807111e60a4c02a890500a6230414f820d033e25741a18933038a0454646821d0692325214fc05311da0d241ad829f1cf5014e3a48053052623cc037803900e625dc3fd820d0e9a24cc285818719b51fee476805300aa24144bb86e707c2243c01e83331dd60a7e19688da80a723cc18b829f00a50a4e14983170ff6014e02989048ff70a4c479829f85063d42149c8ed0cee092400c803d007e01c402a8905053e0a4c4ae89770c8a0d0c2dc86e70daa16f40e285d90d621ae41f0890f06660afc164870d1116101e7ba917d11b50f8613491e6853f015448288ed11e607cc32f87230c82067c848829f0f7a1fec7c283e1007a0d6c1ac8e7487c30f8401c803d007e3b6c662869d0d26101c215892091db092447f435d85120d7245dc03d007e516a3f0c115285d17be33185ee868719141a145eb807600f404683211f590d0e01e803f0bd506263f08f7506560622124c933049200ec01e8343066a450448288f3117625744608115285a23b418391b891db410c1a148bb84921b7445d8921068623cc8a08905126600ec01c88c1022a02ac64d874b0a7d0d0e499824920f60d0c48288c1022a23cc4608905007600e401e8323285a324c4ae80ab0dba22ec49048e9914a2114a8548bb807a00fc32485bc906b194433e45b583fe0cfc9134343849241ec48283172802243c18c88f2852700fc4ae85b512d509264798977106a24841a18249114622ea124c93312ee20d449088ed121e0cd402a890506861b9c369803d007e01c403987fb10460a4c13393d912c633cc4ae82490c9216e43a688e8852724cc4bb8055120a20d449088ed121e208c47788c1022a0c5c3ea833503fe0d0c37386d300e201cc149819f04f2257445d93d90b2e092445089630cd23f2c9f3894c91df25dc41a892111da500448748ed80aa24141a188bb11423e34926832b11b523a62ec907112a522ee01c803f299637044b59497125520e60558115193520d641c883511e520e6037807312ee24cc20180391072142c0c3853f19d520e64bb8933007600e401f883909ce251c45d8c9d096233a245dc34312ee1b9c49985470a8224ac4a6865d202120e641c806f00da00e400a807319de33ac28385710ada151c266892b01a2339c6444839807215ec2b48cec906b02ac460476192ba178c4b547119f063e6c6e046e984f24fc2347c58f20d51a361078ede8bf7363c65e81711c6117360bf8dea8b6739dc1478e98896b38a48ce8dde86870d0c3a18980882f3644a3a8e32879b3b04a268d90868726041a1897686df0e647fa43438e8a25ac499955112660d0c4258b16868724cc41183430dd21784838434389d61b4c1a185d9240a258a1a1c3430e220b244b1836b83860af214fc58f0ec21eec8484249807a00fc324948f0b721b742ff423b8e06023413884ee846b0cfc0b240d38b1239aa02ac27105b212d2029c08d04e252ea003c04d009618cc3138248800b011c021921b1be6342c0698005000e328c02a86470c923f640298def1c3e08d46fc820d11e223b441a85a11c36105c709423581d6530202ac0d32436015432282350476386c0238df301a601543228fd91bde001c651840911d2247410685a11bf21a3c70f423b808e37cc06980550c8a3f646f780071946486c1e786950d1a0dac6fc8e1f1c2608342d088ec80ab010c685921b00aa386c073c0ed1071015602a8e1f106a039a02ac055000e328c00280d30086342c0238df303c616a42d58e131bde1024474820d1bf203ac13240e7800e328c478891f015622ea02ac0071946011c6f9921b1fb2014c6f78e1f106a256448f85a1079a0dac709405383c60f4c2e585fa800f010c9148d0a800b010c68580051946039c2e6400586de08ec0218d0b008e37cc1188df901a6001c002805100aa014c1068def252e3f64141829f0552167c2d98dfd1aee384c7e887830fb202ac87945cd8086477468543cd879e0f3470d84091c2508ee11d8e0488a70414a9e423b808e37cc0218d0b046237e411d836f808e37cc0e1942b009223dc2e388ee8477034c0218d0b008e37cc105820f1bde328c7ec86492341) (ReplayFast.packedGroup 6 0x12524b3c0b70172008c8c349638c921cb431a8205252200ba4aec2e10dee256613c90f092af02440b2495585020fe244bc897201e429a4a9c74b12e925460d98870929f1e6445046ab830204dc479930f1fa1056e080818102b5005600a86aa929b0054589494b802a3c324a3c01527c513b600a84ec870700541c1493f802a3e6213dc01504f524e600a93d0926f005484e4933802a40a2497c01527c109d600a8274925700549c74929802a4e1a492c0152069248600a8fbc923f005485a491d802a471a48dc0152135245e00a90c090e70054439490f802a3dba486c0151ee50fe600a83f8920b005480943f3802a0fca481c0152019226e00a889a91ff00547e1402f802a00ba040c015010123f6396872b02d123e6199816491ef197437787311f363eaa479c137025523c620c92f691df1904a7f48178e4a205a1cdc14907352146377885081470c9c05148778cce21da22ac9a502d5027604e845491db1b0c149416f88ce05ba473c72d22390ed602183b489af0f7426b44b98cbe12e2471c6d322910a4636d8290822f04d408b475981fe1d6246dc3b913c501561fe80548dd30cfc37448d18dfa2cba466c0db2a69232604691288dc7023488b42af811a0aba15ac08d05690ac604682b084b702343714005808a00120dec33904b606f411f48c78c8e49a245dc32718b522ae393901490f34e547e7487787e25202435c64729111f0636887c0909f02349214811865a213a148c26905211abe39286ae8ff71bbc8df45ef8dce4f12001c139000512ce01b90ec872b18eca2941ed802a0f7c0f6906687170aa494b411781fa045a1b6c36d264d0d767ce945084471b6c8d841b7802a058c31383fb291506d600a94a1208904a60a784b2818325540608129036a4124453875d1292464c49b41b586ba04a4027804b08b215541fd845b0cda2592094c35d1f2e0e2c46f40c186ba03047cb85ee81831fec313804b009e0d741bd80c1124a109c333866d0252238c025806700ca013400e801b0316421c43881648253252c4b3897312ae019c034806b12fa3e0428485e109d23d92060c35d0ff619b44b3866712e619d448188ab11c6255c23682231f2e252c027804d0082012c70c8f051ea6359c0938129036e06d41ca839701823dfa111c35d0ff6199c4b9863b12ae11b433689670cea240c326804b009e01344a7872507ce3c147a98d670b82088c9be867a8ff7012c027835d08b60fec2f7c8e30717019c032804b03164214843437b8c32187c22d435d86f624bc47188bb06f6013c1c58957125e11a44b985ef12ce238c408804d00961fec2ac835d10ee358469d871d0b8235c21c5c37b125e238c033804b00d625f449c850b030e0d746b5437b90f221ac010806b125a2324468838b118e0e2423288cd06f63d1a464c92d00ce0194025818b06ba34ca460c1851bc90e2e43c806500360084035838b269522ee0258d6706bb013c673804f009622ec21b835d1c2922ee027804b1c320d760c2835306b922361998f4290f321ac43c892d102225ec3a4896f08d222349b2804f009a1bbc376894912ca17b48f0488d809e138c43b85591292386c25f8f5490ef013c252887690f324b440888790ab21fea43cc70500ce013c03584a50a164da2435c86b125121de37a84dc90d7019c032804f0096062c6738d329037013c25293989023155c40848139c2e10dc70d48118ff6012c4648d6f1c3a06148128ed29003013c0258ecd1a6a10dc76447fb809e012c78147d388ee430c22c93b124191d86854949a88ab00541019384889f115422786348eb305cc55042b3811a0aca33ec67d030e2d2c2728a208cfb286450b84e91435198622080d501a2125424780990cd24e222f5c01526290e6e8138508801b1dec40080c7001a0e6a2f1c5a109622a422b2c03101b61d62171c2e323c50cbe09587d3065d152e048851d02cd11fe03c80770bfd101e3758653073217842e188130871101615e917105810df637386ed16790d7679a8d57086e3cea156c0330062322a149c14506f909de00a94a109dd092631c86eb09d24982109c653108a205423390fe82df0f8c329843882630b54066d30f0261028631e81f3049a084a039c027283d01c609c81371e3501be0468277056901b609c812c80ab080406680a0807f0cfc334803983fe090200ac05506ba25ac156874312ee10140368073002a0d741568747092a1d0c0b7824900de01c401c88f9123611a42858917030e0994473824d1e2900e614980390bc6176445d895c807305bc49089050daa10140368073002a0d741568747092a092401c803f086223fc4a984692a2e21e443a88231022044c4a3833b11b649ec89d894c880b0054495416f802a24ac47688f3055a0d740b7846708ca1d1c4a8416f880a09340b744058c8607cc036835d049201c4132866107c601cc00a8403092230a4612886b10ee19fc4b54019849a4f0200ac019002a26020b7c35d12d5005e0c28dd8802b09240378017002a01cc47f88db080a0b2419d9319128e1d0c4bb86fd05821d1ca5b827912a614244a6816f121e13a40ac9174880b241400a824900da033c338890d0a9615442a98953129a251c251874312ee1b5427486eb0e1e22344458895202e206c3ae90af23a624841c883f108b6118c2b2435d8e8a0ab600c898083f7))) (q (q (ReplayFast.packedGroup 6 0x2440b4936b02c9316e2d485f681b7316c06d4d679c5e35bc6c64a099412359a6cfcba10c69365e13f802e941328246cf82891b2d28a65148bd09b6f05c40b98cdc9a2f03746db42e985d20aba682cd051b9e345c0c28e529a0b37d470a8d049beb060c0bf8e089a7b34f471e817f1be938667008d4d02fe392270bc467138522ee25188ba9b87370c758419983ce0662284c06b00ce14226f2ce231a4605fc6ec4d2f9bca34bc0bf8e2e815b3a8474a81d7015938560c08d529c2737a40c28d328acb323c76a8ea11bd234cc65f81db242a15926feceb71bca06047174df99d1e06047114cb39d1a32cc0bb8d849b6f04dc0054ce786aa0aca5e7cbcf19cd33867288db702e233826fbc61b0c56109a6f9c61b0c5610ba6c0cd811d6937c63558f0a9bdf09c41584deda52e066415f410f8d921b1c0874ddf82e638ca665c92b0561283e3a187470a0128266b3828f05163b62503ca071412119c5074cbb86921d02634c04518d1329603c80750a0d02b66c88cbf1d423b2c7198ec11d8e04ec02480ac9753332c76549bb93762ea25e7c17719752f365e68bcf194a35e26e5c07f242d37267c48b749b8732fc0ba8e329b5337a475d81811c6527be4f78b989a4308741108d209b033a3433c8eac9aef35dc6c848838daa220c8ed4d77a83232fa661ceb51b2a05dc6614d719b2a330c0b88e369adf05c465d4d419a821be26b5c3f908b5359e76d8f07051a36826b0c3412335350626692189a6f48642ff45b38b6636046c382891b11292631e8a48969f5504a068b4e992f00cc01b8031192d279697189e501a131a60248c689917322c6b981371b0d28265038a0899130fe422b4c1d991203940708cba980b19e47664b7982d62de460e8c31162e3012686cd371a1a37b269dc3d1216134360c28ebe997b32f40e981db1df1202e310880a92071bf4202410f821e240a681c1811c4d332e74a86791da92f0e0228cca896b12d45e18d0f030a3722673cce71b1931d66358c7499db4c6437d921919d933e668286791a1933b67f584e098d703946354ce983a6076c7704ce79b0a19e46ca4cd19d1619e47524ccb8092011c6f84cbd9dce075478e4c8f808a323a65bc04d03be02022d9c5b305160a3473c4c95992a38fc0c28dca992b060c0bf8df6991f010c67c4c8d83b6309a645c13b026a376a644ccb301c63a4206dcd2301b632ca642cc851911281e2368469140d23064608d2e990b038c06f8c84991332ec06d8d2e9183230475b4c75a39a472c6a04b83826e2e0a129c1d70276094a639c2012142090a129d15b04a531ae06e8d2e98d3010c6814b13841a2c4a62dc0dd01c23212615c2e90e9d30a609e81351bcd1b7e02486de984f0f2c9664c2581e6125a355c1010d55308e323953098430d546104c1f8d8a1aec16043b5876a1e32056c3c10159303e394872b0aa9303630d862b08551df621b92f90efa236a601ccbd02ea38c25f9ccc11c6a05d47594bf1811a0a7436641cd839a2fc40ec81cb1e012fc60e68efd039e3c220e6c1cd03b6075c77f4a9f83a64cca249c13509262a7a49bc279126d1a9e24e86a697c71bfc26e475f8ebe53224aac3352216239c949895497a7349c713817f1bb92f3e0b9817519152f3665b8d88978712d40c1818119f1002e10f800a8b9b38d42e68d34977f17842e24bb1811a166438091fa8bd7051c07b85ea974b04148d24ba1832e06a25cfc13d027e361a5ccc62b0c46116a5c8c1490a052e3e03d94e2971b1f1c8c448218052008c10345a7a9a220842d34b8789ca3ecca684b85a2563e3c4144b83827635ca5c0c98f14092dee0b88d8a96e71d0c2aa4b7199de39bc0b88dc296df0fc45b6c66d08b52d8602682bc967b056482a9168965b01340f180809437458c0a8943d10851a360bb8d92890336ec7918ce502ee286a23dc48108f60202108cef10d1a082c1088cd08d1b1a346644a1b9b763c8c77a8a1b16592cbe65c8ea702ee362a596c28f13252c5e1088b138b42294257ac0fd26252b760a986a682db4c14983816c8bd316841e285e8956f11b48d94aa586360f8244fd0e90bc21a8444f42fd83ee0ca417e401587fe0052550c489011a01ec0f382a50561170e2ed9182897b1bac7ff882322e6170c25e870a952f06ac1574a9182a2414c2894a7da816229250cc07d2259285e0f481ef0565284632b865114f9278e38187011f8104be022812f077a4322444c0e925bd1fa631d8845284e215a3dac13909ea41dc0364779894a1534a7a41b78c16181c8b7400783fe410c19f8007036d1cd62cb86dd0d991a9e87e860c8d37183439a87371082462a0dcc271055d03160ec869a8017072c3da8779018a002400581b88c1b229c39a88a70e6e2a4432e860d0d4e229cab48a190aba1cbc4f187e90a1a285c508855711123d0c19f8ab6942f2a44453901d2ad228645ae86ef142d2a4645395691432197c5414a198e92229c8c88a18943733941088ef494331cd4377901d20421cdc32f89a4942f408c59949e38aba45924d2cb5f166a2a1c8118b06930304fc973497d82220b241584977834e40624b9c1dd28c51a0e1ee849687fb1c0433685d720360eac8c281c103c653d4361891b07fa444423083dd01da02640408e810d063cf4324933492e33f0422d496f849a500a392c725297d25ae07c92a321ca) (ReplayFast.packedGroup 6 0x1afc36586b7090611f47788aa10912020417386971f525332778c4490246377c775d08713192b2e56585e923ee1cac3488685272a3bac6bb88f793ee275c4e189d111ee26da775d101255d2b2e23e848315960ce476c928c9a833b144fb419193ee18145d8819095972b2c3488d409597120c23e866707f61cac5654ee1a92a18d2565c69d1db22b2a0c8c9d1136e27dc4f389f3032227b276fc2af248e1b2c00a852e9db718d497d885a9db30b7c16e80809d8b26344d589f3133619844d44acb86ca1a446768e91272a5252302c60514061f261968a608c0b0cac302430184d23ff485583008e1b1b9c3e4870c9547267ca788a6094f728b45628a7b15962a8a74ec65129a614525c3c9e1259e35da4c4cb8713113a462ac866710f138b62728f2e9bc71944436471189d61c426e7c27105b645b437b94cc9acb14bc29583fb0ab1358679584bf1c0501c60388de88bd301f4a8e41d583aa17a26afc10520bd350639583fb28f2199c294810d20bd20ee1f5883b29e52c3e5a58707161d34fe69a81851bd533b63428cec9a6f48a405b93b3012a1172696cd93198205c471a4a41851a0834520480b8c8e18cc102880b085e122c0594661865649347c7919081db03b43304bc197820f141dc8d6499f73874a348e6e99db1a4431a4cbd830606146e9480f87be0f6c34f44618cce1182266ce9501c232fa1f0ccbd252e073213bcac9155a0f8454141b58daa1b4c54941ad8e9233b44078743035a09dc0da8f9700ca3e9c0604277835a33b4407862d0d921ad437a8349062a09dc28e881a835b203c676874306420d6429c8c2d035a133438f8c3699db1bd45e3c32306924d62266c16b006e12ec63e84cd0aae003c5e48bc718ce10cc09b83b920e6236a674d05126f13256025804f08b130e639186ed21c24122600c647295d203e3a18749101d2f2e01294d6901f0d6c37a80ad164227c45e5872d06420a4c5568115101d2f2e0568b6715920c8c18b823b146a145c5a0480f946a36448bb8d928d47197432181f5249a203c82886a321592b2e25c90e2950b0cac51a44c995920ca45414431959628dc1938a84815b0d641a48355258602b220fcc95083d02b621880ad0cee13245e5874f06920f7c0f5932900f634da5e5c677099202b43a7834912d214e25b7c3ab16dd281e7c9853693cb054c353436786ce0ee41cf48e190fa04b40808d7891a734b46f1817f1c5913867f485388863132467484310a7e02b2218c67709921d3c218854f09c12176a8a8a3889c314e405644318cee1324056874f0692350498c86fb086213841e888d3075d138642e84e091a7009c98180b2886319dc056874f0df60d243a0843119da217625285388e3707540ed81cd056e3b622d4c8e12aaa234a277ca5d15660ca454544c9815a14e438d86f509de0d249ac827906450b5e2528fa4815b0d2405682d70b3219dc2cb85f70e9e4c647d7905a815b02b416b867706922d1c3a7414b84f60b02056c0ad1a7e1bec39484c906b633ec16b8293069216a40b48ba903d6052c47645a9882e48a425a40ad9a7e13241ad8cfb05ae30e40f5814b069202b44768168815b19dc1ef81eb00f617fc90c84cd2632052c42e87290df60a4c4f28bcb0b5616a48f68d9b0159279698187290e7a279425a49c79ece271a335caf50579132669f86fb0e5230e41ef835b19f60b5c33b81eb26062174149807b029617fc335834926324864264898d26aa300420b8ecb29ee19245034d3f85ae344261cccfb1871344633b874e99f70b5c674c6771f5e0d2498c874e98730d6c5d442d786b60b5c38e8ba8984b1b2c1634a9f82762a7a4b7c63d12dd2c960e48b2495eb026474849ef81de373a497c9ef1abd23b637e8d60919b075c674477382824a0a1bcc66706f1159635f88ec844b195411244f18da613c227fc33f125d031607280c485af0b5c27ec35b17f1107e69f8cfb0302344216bc2d701da23347cb84fd0ee6107a16bc2d7083f0d6c76942d7919a13fc752835b06921c7c27e87050cee111c16b80f3184a107c9d093f7096a0d6c57a94f685af132438d926f119a0d6c1a48f97086630e4266835b09fe3a9438f86f509760b5c2b24c3982d212d22b2cc8b0ac9233627e8677091a3a749088ec5119a30e2691cac70bb62b12466c72b0dea0a4c1a488cc802f3a3c00b8d22919b12ec75d8e131d2a100c4664179865605e261cc6771d8a30e270ac1a9268130e63a185571da53006600816882f305e417d4bcb8e7e12d44c642d78e0a05148de811f050603ec70a8293179630e409b812d03ae4c3c16b4ec587b63b0607b84949d4b1c740f54e9d81da3e9a6afc62b0c461172600c72d22b923366c88cbf1a6637a443e87890f1a1dc43bd80af049a23325f4c1cd252e33a25e0cd5f077e35722b2ced501b63b1c1df8564975b1b1436482928b4b49042d24af5975a2f045f48af5180133be7b08cef08123d3a748c2371fa920d68029007106918667488e66848318643108240980b3b5c6028e9699a3334474e4dc59b4619e46e24ddf9b22377c7584e919c8219e47384e7b92ae35da6ced39f1aed0a266d98da70512367273bd2350cfd387e31c863d14a1386e18e89f8823b04741604e15985e30b41494e09804a02ca188d113062125c61f8920d12e210a26fac0ed21b9373e95e92209adf)) (q (ReplayFast.packedGroup 6 0x75c10780b08d6b1ad46c54ad987a64bbc596471b83b21c6a568c16b06ea3032562c91f0a5d2a8e7508d91051a39fa30bcaa309d6185a55cce491e3e06047004aa3aa262c8a486c0330062324a3c9caf109d22bba3acc90d0eb11dfe03e807509290d0e649834319891d6656884eb15bd1c863908d571c1a05fc72b4721997a346c0c08d088d6b33c40c18d788d2b38c475c81811bcd01ce46480731995110622086951c1605fc6aa46958302060c683446d954628640c08d0a81630394058846d20d1057e35a86bd0e4103fe07f875905de1dfc3c9815e8d130f5488644419a3239540c28dd0845b110434a868904592a8e0c18a18954302240c1925e949f23dc4ff40b181ca075c0584243a52e090a50ccd591cb205fc70749d39cde38740c08f42939f115c99f8458938b1bdc533499187b22cb24b5c6210c521a7a486c4e909ca2b6247bc9f90632280a474cbf903230644769430186562bf20c8c30111d206449148dc313bd23a61808191210e28aa180c19111d215542ac845106020584914940106664e741b282d921ae35dc4ef4301860223dc4e98d611e5d23a60c888e906661e9c51548f793be293c18e8ac291d3155429288fd1d62192c53386f7161d1e9e7098eba8d1f1764386468385b23eec0dc435d86ba0d92325ca9b149e0c64561463789ca2752296c637139d03e607c852c8be704e42f9463789d227122fac0f30a5917ce09f8dda8a5b4ecc8899202891338d40c08dea83230644769436d89163b620c8c1910aa9065e1948ffc8323065c0c8872b06da1d3c2968ddf1b86259c1fa8fa50d6e1b2c35f84ab054e3f9c15287211542122403a91f52696109c01291348a5b06443a78eb1032e24341d38c2b1dbe0e9c6b286cb0d7e48ec0468fe31b9e0b0c19c85ab0bda25da1d3c9ab13520c644cd436d832e064439582770a5e14b435b86bf06da377c152807d00ea286424a84471b864d5c059436d832e064413b852d0ab21124775435d85c21d3a0cbc19705c22b12171c6b126a9065e0c88ed30e9e14941b686dd24de0db417181971d763b4c0c8874f1d621b7429285270e561bdc7f785f30bda299c8a68559284a0d7430283b1012e4e8a1b6c2e306ca3b4c29281910e9e0db40b181612526156401790d510e250040ef83a686db0b8c1b28ebb1da606443a78eb10a4a1cac37b8a670d9e1a3c8a642e383220b8c3a74301a452025c3d38d7685c73b4c19285251d621cac37b833314ce4534367956911423e3419c833306a20c94758814d15460c041268e94834f18f44cd41978322065c1b2874f034e500437b80f90d061cac17186dd12d6192433a8b3085c7065c1b281910e9e069ca0080f90d06373c1b6863713c236746e781a72802118c4d582e31e42174447b8b268ba30cac4c642e384964534367868f0ca229f4ab441a781f24e4c132946b03be0b8a0cbc1910672065c1a885d10e9e0234138947722da1bdc2f685ab034e4faa2e8c3330e561d3c37b86dd1fde48042fa864b12ae059401289e1035239ec108899a832f0ce41998191064a118c3a78dcf032e17643258f310d9e387c2e8464b8e9e1bdc3958719240217641928463170e21e431b8eb10ba3453447486ce832f1d3c6e786f704ee48eca9b81970a5109de1fa83fb0919065e4f08325029a1cac2938b870ab2110c2e882771572188432592031aee26ac4c8819713ed2ae643c93951dc110be18d8ab886db0fd437b872b16622e1c6b78529085e0db491d4b87888e1562598d425272a052a341c6f70d0651ac1604a7b8e321c4c36646cfa26e27c20cbc6cf1422065c4508f8d1daa42346918b31217e29ec2ed8aa884ef2d745b386ed13e244dc13b48e991d255a2565c0f323e52b160c8874e94e301e4a94468fa1121c8c5358a7115162af45628abb0dde534424d84e5033e228c34782851dc929c6195831913fd29ae4fc832b14890c0652183011489132637b84048863132421842439742090a533c08d23f5267609f8c8c90d704dc6f3444b889613ac2728a70889729ac2748a66832f284439b41918e56065c76985590322191c225948683230644486886b032227dc4c683331d760cb4173d401133d065e0c8890d032e0644486816105ce24941fb42e783222434173886ba3ca2e1a173c191121a4e9c7bb8749133e27cc4fb89d1131a13ac19683331e7d064639582e71da606443239487089615623b0d52f2151112e323866710d621dc97d8761089506460c88e911d623504565899c9a8306446a08e919bbe259c6e14d4183220b9c3a4872b1aca1b2c35f8d41154212249ac834d06a20b0c0ca8fd9293607126a0ceb11d8a26720c8c19104be4b3c6a08d77282e0ce41b24d418e92350412f83391c5b0b641b24acb9356263419c832b1d7506461738ed3259e06445c38d7723ee041403e80750ab214943958667284a417c86e837b17620ec20c8cacb1da61494395819095971d246a0447d865a267a0c8c7491da627dc30281911d7619147ed81051d210b9e173847908fa0fd49ba45e9804a454a23ec2e7032f11f4242848b0c8e0fd439593cf0a521a1434b8ced0d6e12b49ca802f032e4c2c9a092dc88fb11e42ac42e78e562b2c17385e91c5a14ac35b86bf054a11f2716c2e70ab123de71689d888fb377c47b42e795961cac1fd847d28f214bc97f8387095a) (q (ReplayFast.packedGroup 6 0x4becab08663038a2f4c00543b5864604242ac8bcd23da377c5e6853f0846332c6c38b9f097636140eb8a4317a637746938ea9076a23826c2cd851d19002e5218c8b001504264f0810890d717cc4358e9e8213373431c81c10246539429f802b004604242978e1d1b3d39360eb81d11dc5392e4b585c92a2138de12d91589b9b1d3c0e08b15024604940148023020e01ec1918a4306ca2fb46e686631f960ce41034dcd83821cac19c8207191a4e2c2ac4dbd8b321cac1fd91a69b3f0fec6c7c14b0ab136360828956815b02b45074ca981ea533a601cc031d5d199633286670aad32360e28a098e060b0a410c82102451c867b483ae873703bca6f41c182d21c841ad8361073607042aa873b0e7e0f8472643e9974240040d843e1828204721cdc72106c20d8c0e0839b204e44cc1ad85550e7e1cf43a28c0f0ee648a4648931f148600940d483e1256e4a9c29c83e887c344cc98f8025035203bc8d687732452062c2fa92fb0c9250ec1f047218e420d640b48a090a72370a504c72106be0d640e085550e7a303c71b8e3c8e531ca4481472186461c823e5c6c918411ca603d811c8e4307042aa873f02d2282464641c19c96070438dd30325a90706725836106a60d8c1ad8dbd0e8a1cf481385530df607048d594c306d6009c1d78dcc8383070481385531d821bec39481690e360b0415e86b90d9632a45f18ad90a7236346b9471ba04e3b0437d8729226617fc1608903057a06fc35c929d048616dc3648d9f07c31c6c39041c18aa647b46488773204e3b0437d8d8f05820af40e086cb17c614e43e583e10e41363e8f68c912266240a648c24504024c7a390c1690a721c846c68d8e919b32444664dcd9b9a0b02718c6cb26b936f6725836106a60d6c6de81691c62393629c8a431ae538c60a0818b024201947264dbd8aae1d3c725836106a60d8c0778dbd0d2e38c26dec0ef0aae44cc9148e1f235a2dbc6de4e4b82d214e47258e1d1b86105c1aa8e509c970c8c72544939b52124a728c12329ca393601580230295392e29c81690c72377a71eca431d6138de29d822f1c1938c660080b89c5f1b9c92d870e9c5309048164d879b0e3a626bdc9e1237a049403e888e82971c0c0a5442f88d210ba654c5990dfe367a648cc9102ea05dc6bd4c91992205cc65447cb8b9643d231cc125024601d4995432f86aa0d846bb413b9d4204ec6c8400983ae0bac31c8de91a661f2c004832e9c473c5c722817519a9387e88990589c3b0d4c705c3491b85223e25284d909b61bfc4474cb59c1632d26c3d4151b0d382e0ba8e249b9b1b2c26e4dc5a19e038406e8c869b7b1c0c2024db1827e04ec6d84d4d81ba03946a64a8f82762a3a57bc34915ed36be0218da69b5b1cb4a4e41c99ce63a0c0e48e749b4f08848674a8f826e35d2098c137026110be2178a8e87d336cc78b8fc507d1363e6d98f0b1e42353c7978f331c9a00cc09e804301ba088461a83cb227d363689b861902e637146de491d89b2013c48e4d7399ba382c7264d179e2e369c0b98e44985334cc7448de91d42345c74a44939bd22a8c75084931b212b7e6148adf027235ca41bcd8d106e3d7c1e28f4495b32b642e5847e9b0b36147114ccb99963ab26c6c3c71b192e7e5cf8d8e9b3300cc01a8d989b1f3a7c09d8d8e9b1b0f041e48f4c906f0f0c1e58f4889eb0f1c237883709e90ff62cc83fc99ff01140218cfe99b7392c66d81711b6134e66c4813d1d5d327e1e383c11e4d011e02380431a7128264d383648b4335d46e68171193d014e50488cd1c720d0c2d0805299b339246d7817119b10d0e1a1820d1c7136160b98d848efb389c6938ea90efa3aaa005cd271bba3a140058e8c999738bc0b98d8c94b7332c75a46399aee34dc69983590c7121be0928123237a48ba27ac3c709e916861468a510b4236b21f4c86f07d2296a6dace4f1b6a05c466f4e0d81e2444c9114e0b82e236ca6cfc14121a133366d08ccd02e238f20f4d25703d219246cf4e0782823f821b7c6f106dd2ade55b94d08f2713943c9446588ca5422700c875148b3dd4a654a43948a290c5454a45863e0c6c522463984423a522d2c6390b4937462518e9c9b57401c8534d95815604542738c98956302ac5584d8b93c235da69bc417060a3aea644c667245241b469b465b8b22196c392447b88f632226bcc0a50ea135be559831f14b1359633782449ac321044538dc0842b18f412681f3042935562c8876a9873164461c4d41903a238a691d32508b12d3e5a7941094870c6c18e8a429a331d4c3ec476b84d21daa441c269110529a612592848ed704543b5470796961c1c53442fd86520bf236bc1e1058d08ce36b82328de71bcc33782138c76084a684c4671cf9214613488509a0f191c836952706f133c6924888699af01742954cd38de61b7492a440f881e33b2665ce3702e636521bdc37b1993051469d4cc58f8a3e3c0cb4cb99dba4b225bdce2916f632e265ecd87196a05c4712468d8d1a3aca17ed19f1f1e0bf2346c68d1981323629c8dde981b1d0c280405380a63c925c3c0ab19912cc67238dab02e2335a029ce511e323c3c7038ef300a61aaa466ccd31b4a05c4721471b919a1c6c77481d11e112bde18a832295df1cac30f862707ea501a244c4891d7913ae57784eb15ed2bc65b0814a95bf30a46c740b18062) (ReplayFast.packedGroup 6 0x104636b82c087d3027c2938166875b1e9c614400180160004364862d075a0c3499484fc87c350041fb87031b0647c21cdc51d073614d2000d32900010eb6199800a87371cb419b830b05bf4e2c2ab424381ee3f1a000c2df048600040058f7d00160d84899929306870af494a81c485bf0d4c121c0011b1507ae342869110f100061ad800083933a3c33c8ebe8383005c33c8d0c82770d544764001800200261aa874f11da002a000c00b06121cb44f0932903820d641aa87451d2a1334750813b0aaa155c0eb84bb086607ac765800908a23b1c6f483bb00010026005932906b2278474a83550cee0c1400441c193c2002c184872d0a4e0d641aa8ced039207020f5c43f19d9070628e8ed51d2a3b2c60e800b060a3aec1568c8b07923a846f48045018a519c10e81c083931a043458dac80133aec7508c8b0f4e00220e0ce89252e2a8a023cea71a063772005c1c10016072402381eb195218e46e1851b048646f460183510e9e153c2a88125024619f403a802301a212d2121cca90e56097c343869314862fb4410863483d727840e4c00b06c60704395800b008e0724121814b1bbe15443a2873d1482332c0f58bed1c1a50120f5c1eb226d090e0e0800b008e052c3a7872b280a191c5218bed0ec1072600581c1008e4e7c0a5cbcd0a3a35da023c3590017002c0a5839b134e0d0c0a5800b03820b741d680470a9e15443a291ed06aa1cf46ef8d85148648f47538bed1d5a349c02182210a0234e40e48243253a08fc3d08d99038611fc0628a5a839307240f58ea71a4e3abc110844b0e0d07ae217864a83932d9489b8ea71a4e3abc1108a7709d229ba023c74f029648a41d6800b05be0b741a181c10e5619dc1aa8ddf1b0a290c28d8519247a3a9c7568c750392296c0ec83c903d634e40238645250236646d78d26808f34e49148ddf247a25ac82c8a5b1d5a3a9c6c295210d3e199c2ac83e1008e348406289fd00661ad21f0c70305ba10440e284dd00f23d720f5cead294634eca888559097612d43be41c9a452377c91e8c7514863ab45f68ea71b0a19dc39586810d1651fc31a92fb08460fa40f58c9f1b3634e40e4821919fe433c0e88e788393081c0cd8e2703922a8469343cb8b96014a1d6c34d00150d0e0e0800b06aa147471e414b8016269c1aa8361065e427c5e641098c0a4532005c1c10e56002c2a7855111c244cc81385e3021247b41a9873d19224c7c8d68027075a305c48192fb0c9243da084c1c10016154447085e30b72153c1ad83530e76290c1f090271d82482489988cd19b6333466c8db1078e039408485ff199a2cc46f683430796530c8d58201244d04260a58108868723340eb890d00860884a33834321b1290620e848c8b73070400585510a9e5094293851d11c2409c1d68a410bc60d4c39d873d0b72024457845b9a04e3b049b1953322662f2ca128a8f0df206a45218f170b7248741228902951f54cc81391331796509430081a914863c5ca3e85b894830d6c470c00b06461a5e39f83648bc71d1400543b587720f0c632414b999a19e4670410996ca44dc66d870919c1014e5f18b6d0ab1002e3a7800b204e44cc0e0872b076a014c07792d5245204240a5851b0a3246b4889864706a6387c34b85e30ab11a5e395951118c24e2a2f1c411057916ce6a58dff02fe391a208ce09038a54842e58be28297411457793750a5e02e48899482821303bc8138411247a4dd423c80b881db497c55080851955014e1da86770016409c89981090382052c4668a43199a24340eb80ed19b203942d980e925aa2a3c66d83c706a6014c10c90cf008a1682029c5e3019e014c01281a88bc74d7c5eb4053819e026401380d50cce23343958e811f961a2c3228ce107121c240298aae8b67290c6668cd901ca23340eb890d0cee0f2c2d980431b62336c1e38da706a62cc22d9ca43266235ca1e5ccf5190e05c468940ed82960ed400590270212070439590b302920f2c224855913d203b21e5ca432166052466d88cd151e33340eb890d0cee33fc1a9869719c20f2c2d982191b8916ce4668cdb19c21c24598860516d10ed61da934f00150ed65e581c10a3a50940059027226604240a58a431e2e06a41da85b30b730e1c7778db31e1633747948f2d081229022d9c647290d0ed600590b300ce052c81381c10a3a290c0848f17261a509439586910d2e0d4c34283b526ce0e1c9ca84791b1d0ed62dc8eef1b663ca47978f33051a178a0a5c35b001704240e0814b0a3a0ed40e0800b02961d3c4ab801d0a3a15342d9930b048e0c8c0c845b38a3a05ac1ba8c2323e62b2c8d0807918c22e62241c50111d1052e084814b08e30c8c5e641e988f214fa0a5c74f0016052c23c84830171052e084814b0646377a0a5c00b0cce19dc0e083fb0a9a10cc084872b24520c8c5218c751b0e36146658bed03ae052c2018423180207a42808d99173e327c67f847082972fb46c39229016e02e4a3f8025048e1a2c32281af1d5e296c6cc8cff0b662672005c74f0382002c28e810902960ed61918d7682970704005855927ee255c00e8091284a052c4ab810b076a00a41b2930b067201dc64643b5a93638da0a5c3490295002e3a7810900160c8c5e6925d1bbd002e19183b5227a4c0c08481c10e562f346ef8ccb23da14fc8e58647148602cc8898bed004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c215872b0e8a0b7c14e82e522b24cb44b5800a85cb014c0388dc3000214fc323853907ea031c215833100121cac3a282df17e21cac19c8bb113c615649968cc6818f0004029807109ba0cc46e180090a721cac3a2853f082a494c601848b090a0b9432585f3081e0dec5f89197018d0dee02982df00010b960a182e522450b7e16c81b8818f1cac0eb828304760aec5d88339059e15641d987d70fba10cc2248bc30eea036c96c8d2b10b6020c0638d0100063572038c053000238b4199807083d7133c66495110ab101c616f8331020a23f40f58745000205a411d810502ca025c060805311d201c41bd85588663014c5e693291aed0b7e1cd909e854301ac03487a485331af43e5405380a61af41a49359000103361388fe3019a0af2029c35b00a5096e5d885fe84af023406085570cca095c97d8fc9074a24aa0f4c4a503d1095e2ab866510ee51fa0f4cfa524f10256a888e4b264a25aa038c0ed012901b63c6806c80a701c402986bb00020a6c610405384ae0004038829b00a607a4000808d00121b3439d800b0e9d07a612b81e90002014c12d88d10e9d096e3a2938b0255081e000800b840e191c00542578a7e0d641a481e9000201c415082831d2a3a8475d8de90d5638ca0f4c001064205a4292803d00020c840b4823b0e9e0d642ac88fd00020c84038810500a6023414d81690a4a1b341f49425213e114c150834919da54448fb807d0762173c1d6407180e20716468800080e30d640384095981e172a038c00105b201c402980950a7e109429c874f00021cac00540958e9e014c04a81c502562fec9c541c580020d243a7805311fa071204ac34900e248a4000874f011a4b3c05b93b31d2a3a8404a81d703d215542ab951117f63f2414c849283d3000429786bf26b103363809463056501c6000807103d203343a741e980e241843a281e8840f0b7c29d41e980020d240298355038b3f8c36081c480e3014c0008321082e05a4292834906aa0d64038803d0e9d01c620b8ea1170605a429388fd284a000404682830e8a33b460e80c100e2025c0b2892b240207161598703057a172c3228fd880e319dc74a8ebb1a6608840cd40538c5218c4310800106420234038951f245217d4889947f00f201d40e2829b055236340f4800908464b4436685bd0e7601dc03c86330e9e25ac2fe85c900a507a631881e9040e1cec15242078c6618a4318812b22be15520f4c6330c62096c29741c5800223440e280712226000498183490c5218c4310951f06420d543a78677245212d456f86290c6217d463a86210c660a0c13893590e060acc76d82190cfa3a7c0cd8e92838b01c431486310c4251fc2fa922925f618cc0008321011a427c0b2842724021cec31986290e06278c22d855880e30004468807081db18a431886211abd0336004803c80e3000419080cd05420d243358349000202343188071019a0a6ca4880090d9a0aa4150832106b21d3c15e87030012427c3198621000202342ac80ed03d225ac9d189e30b7a40ea0cdc1d704ae41bc16740ed8866066c33b80db096a18c4103802701060cc474d8e8b1762071403f81c70762497c0768cfd0006351a198c19b040e020c01384b501b6178c219819b0c62188404682831762071487a901900fe071c600838911b20ec41678c690fae4b9c3ba80c717810336000832100e2427c141874f0cee0d245bd835506b232f471081d7019a026457a8cb1043a0cc412b87cd0fb62e0c976433181b2307422480d0819b01c429c807100020c8484f8349096a08ec280867d0bf501c63188001011a0a0c198841705420a6c75083e10aaa12ec2678de900e20d241ac8da91d2a03347e843e18c6614bc1e5c6bf18410cc631486310c42000419093951796059410380fb04321d3c33b825f06920d54750866b1d2a075c06d87a704ae1f343c588f31bd10c4e3c984ea84b71afc152400b8476172a004c5190a7100060058001001216742cc861b0b2e1b24316862304b60c4c18689cb035e4d3c9cf930b27ee01e403b85fd0d3e0d345d785df17fd0b5e0b58375259e4fdc6fb425b8012000431686c9001649d491486bd0c461b242cc859d060a4e7c44e84108013002412d413b863e27fa004c00b0276002c000874f001248a47bb83490dc20d54805911300ee0d0a12dc009232e002a0c8c6c1175904ae2ab82d70ab10026000934f0002002c914833304f200243a7873b18420fdc994800b25260004048930b00ea1cbc7e9806527ee4b3c175930315be06448f880fb1d761e9c19887ed0f1604ac6f4419182c224cc1c1825a8013000400593f726164e7c96780910e5a48a43a286470012191c03b83331fee0fdc34f81910a3a155c2aa8b6f07c10646319929300ca01dc03c827910164c0c0c889370e06246c2d685fd07960b1a004c30909fa172a000c0090d920004005862d24e913769ff8e8c80130004005919700121d14005800109ba465a325ccb51d31178e09b813f1bcd172e2aa901f0ab116e66fc8dd881db03b46a444dd89ba000400583490dc20d548218a470685137600584dd0ab213f613c8703184113761ad8001082e14e4000800b0cce3e4c805862120860d6c1aa8cbd06921b843968343252a0af403b8dcb21ea3a042fd8d71096a1c2451c444b9c4a34940bf8dda885f2dd45f681771755) (ReplayFast.packedGroup 6 0x4741d9807f028242cc14c814280ff04740af92c70766016c1a2859d0c3605ac1ba829922a601fc9688597035e0a0c0e38fd9009214e41bd84270c561b1c29889dd172e05ac01b8c811876309c63d415f8532057c1a2804907c1057e08e85970b3a057c15481ae82bf016c08e83b30c36188c1a2804902be1a7c929835506f60a6421385390cee18ac363853113ba05ac01b8c81182230ec63d81dd0e12075208ec11d06c6095c08e859705320d141058b79085e083c364820b056a18b41038a4306a60c321a2c29900b626fc0a14299823a03bc02483b30d8e4c2c02e425786b60472117c05b0d7a188c893874e840f165c528805b0b32264c4cc89970bba47020afc05b0d7a188c65d874e82872b441d9853e823b01245fe410f80b64332024c049045e0d7c02440ff81521b2420740a980b61b242cb859d00024b0415a404981fe01241b081410d7a0d4c08e404981fe0ecc02d86230c36012428092d10a72153c407874e80930a641d9805b0c46165c30d814302be043c1bd86770d3e02a41da8207247a109c820816b006e165c12b804916f20e2421742078c36188c0a1805b07660a640af810f0d3e48f499481ea82bf050c14c80ff258e05ac1ba859708a5050e5ab805b137e0ecc1cd859700b6166497e807901fe050c9d040ff81fe081c0a483b30c46186c0af880f068a42cc34f434580b644cc3d2415f868a0ecc02d85970b3217dc105815e868b0d6c103420b8d92165c2ce8425035d06b6962815f80b61b2415a8001139230c462c8c132382082c4c9410f8d2e1d3a07fc207035a057c1d9805b0c461b2430d853f0a724ca428683610562043c000808306a603fc34f8745180227a42ac40ff80b6104c4e48bbd18be30f407f8bde840f057c1d986c90b2e16749948207068a0ac44d481af175d0d161d9815f035a4ca4103853f0c46186c1a2869f090a0db21a2c05b083906b60af83b3035a016c3648361056200041a241ad80b626fc0af83b30d9214fc9948ad1040e06b41588345a56a0fa20d6c05b137e081c2cc85970bee176416492fd00f20f4c3a2834500b6188c2cb85990b3a02cc4f389f32452008c9e1870d1ad6195c32e89bc82bf0ecc99486bd0c5a1b241aa8349062a057c36481ac85af016c2cb859915ae0b5a212c42505610ece2c183b2883b27245ff440f856a0d7c1f4cbaf13510ece2b48bfc85af016c2cb85991621077602d816b0b2e010c5d18b9b12b62e520afc15f03ba0afa02dc05b05ae0eca1f0cc5502d6165c6408b8b162e3042058c57b0ade31f202dc29907c2016ca4f91ea80b702c48de874907c2167414c8597035e2ebc058871d00b6268c5ff43e18e3e02c21c4d069041f082c1078b7685a7165c2cc804d11722a7445b404982d60dd42cb80491fe222d20d6c2b3064506ae27c81ac82bf165c2ce81aa816302c43a58bf926522ff2058cbf901620b841c4815e81630b84117840f0d920b4c170837b02be016c2cb859d07c22fb41f48b750ece0abc5fa8be721b62f8485e8be511ca02c21f4c2d305c21b241f4815f0b2e16743b382af0c710f863a5805b13bd0b4e02d874b05c2057c169846321d6277c26b92070d8e017429c89e907c215445148345130e26244c542d386b21d2c0b583750c56186caad86c905c218b41f48af70506057c4dc8257083a103c1bd870502d600dc9148b9300861da43ee82d317cd0fa6170815f0b2e16743b3805b05c21b2415983e91341114e5f08b51217a2942217c16b0b2e2dfc6058b1318b1109e5f280e116e910960b583750c3616740f39152883b2fd40728be4876b0ed40b544139896316422a8bb684af095c85d81d1180d0dee1bd8bf6881f05ac1e083c318d90fa60b58375223d016e1d9805b05af1c7c3a586c922660d4c43491e280b70ecc02d829907d1016e16b8299085e016c10342d787661d2c20781ad05ae0fa698481eb028a04941f4816b06ea1b2430d859d0e3e0abc9d0807722a5103e207816b06ea18ac30d842b0e9614fc5fc440f87660b5c0a2874b1f6e4e8216bcbfd07661d2c209840f035a081c99482d6882705ac1ba862b0c362fe46e4842b0a69103e1d9874b0e861564914892e87d31c741d943e182be43ac55584d687670b845ab815e875b10743d6439b82d60dd493e4389a562135a1bdc13f17cd095e85d8c18840f2fb45e88173175507ae5f68b7502ea2f420f4c06b00ca125a005c7450015024e00e8067023d002e04981e90016014c8cb41e98e5603c629c8bfa8017002c0f4853f03d603c4889820683d700040f48539047607a40058053000214fc32385390a361564716866706723b6c16f41e980160e2402980931bbe00040f4855712ce191c23c82568127002c1bd8001011a024c5d2918d012604141f4854b0e5a48a4000827300a602342ac8cb927ee07ac47440938e5a48a40008273011a024c9cd851d0aaa155c29b8fc908265442049c05300020a7c9cf88c903ce0d347f2929301264fdc0d5880b0b6225aa1c4c0530ab232e4241437b801602440298001213e05a40b2801d0476120a198cfe303720af438094aa85cb05a48f88fe4818f3f7425a400b80a60004005825f018e0a7634182d90c8a023434181b926b20af43808976818f0d44005c0530002002c7164071863a280a005c05300e20cc46e18001011a14fc323853907ea)) (q (ReplayFast.packedGroup 6 0x28745058a0313f202ac0fa82170f7a3ffc41181cd1ef6481442e423d835e0d2416c8605019a07220ded1a1016e06f494e85e8839b09c416c82b3035e0d641a482830e56033464b813d183a147c5d885a912e607349738cd0819b02e403b80cc84731c8c11c823d0c0a481412d832b159a2a2c55d8ac7022a17846e3425b9472288c4ff8a1d14063554518413d979a359c6b88359027908f611c83250a7a081c11e820f04f24814a00835518420af435892970b762d3c76b423d93f228e451189ff143a3654505423983d63af2103d2cf05ad07265978eb706b207220f5c351180907760e48eb682db1a341f28c04827b19e4710410f8a7a043c3a5856902da04f40ee416d894a136c26c86ff07a617fc631888e827b1d1c087874b0ad214f439581eb027a147c8fb807b00fa096a09ec00f03d602343958275027a0feca8286bf054a0a9c03e807b0bfe19b40b68456827b07ac13a872b027a28f42e68489069a0d441a482af040e047c01182a8840f003c11c413d801e081c046872b027a1734244834d06a20abc1a286bf054a08e603a943b01a203542d5823d047231ca1a2c5cd0a621004154c33901ad04f60b5813c840f0aa41e5872b0a62187c3c88bb10bed07ae092812313c2269c03e807b00ea00a401184ad0bfe226caaf90970b9a28d451e865105ae081c1b581ea840f05ac192820720050b5e49f8349128d0b4ea198b64827b28d43288731027a282a0eec74713ee04bc2ec89f10ca2077215ad1a103a9043e29e810f0a8214f4150c4a505331c0c26d415f8ca2150c0af8730821f17643a5810f0e8e27c44fb8651025e077639888a3104627cc4e88f7b13ad04be3738808821f1d2c2b48747021e06bc08781dd0a7a0d541ac8321025e4b3c64b92cf284a14f4290851f0e5630745cf828304e22ec450b847f264a17fc4e783b7218a31a4129cea328ce3a5a097c275025e07549148d2c825f285c5cf8283025e325c2fd8d67197a388460e83c728ce233c46b84e7119504be8d080b7017204bc013847f26e203320eec34d069237ba087c10f03ba094a12bc6cf1d65094e967868c84174a4ca00834283bb043c1ac83490646082c29e85210a3e0c2496781dd1d7a083c117cf9f14b22bb40d680ab1931083e1968a6d14ba298c5588a3e841714f41918a350a42147c18481dd144628e450e91d709ce3a4a103c8a3103a27fc5118a390fc228720eec1630dd211fc9f98ad9037e0dcc494416b8dce1bbc510410f8a7a07745e691a1021e04be1fd955f08ba3d642558629025d043e5e691a119961734087414395c2119c57c410f8a7a2f34a02800f127e081c5e691a10bb20d94164820b041e4a74087823f038611fc577410f8a621b2c08781b327e2050c326816b152a28ec51b90e7146505ae0b58b65036a1c32107c4310c0a28342338a148417081c5218ea6840f0ce40f5ca3d14721b9c50189fd154a27fa0eec3490a7a251c19141d59d7a38d40c18d34836f38c429841af85b237ba0d6cb6928362c9a0b6cad9058505ae50984671415057e4db89f10c7622944228e170cf5050e007872b28fd04f6452880d146a2634509840d13f104be6de8d22823b0534236411b958a40ca03fc6bf00fd016e0eb805a821f1afc61240b18162454207fc28b04a502c630481b6811f04e4097407f895a13fa02dc2c917d101666ce8dde80930cac5c2400f801e02c407f805b0e35003e02480ff02d60dd4315861b001e37cc89c810f00b2488458a811b274101660248c7f02d60dd46f98df7080631dc07f862b0c3616642cd8bbb00fe12c409e8c230e42319c34e816d00b2023ca61410f82d60dd40248df700b626fa007c04918ee03fc0b58037021e31fc0a18b150506003c5e48045133a04720a1c04918fe31dc0b58bbb0962016c07f8361257e2c8a087c049016203fc0878143299e2eea0a1c049035a2e2402d816b028610244df8c6e8287012463b816b096206b45c4805b0d7a1b1c56989af0eb205dc627805309b504761b08c36816303fc024816b06ea465463f80b1028637dc2ba811c828705ac07f8049035a2e240a181af009203fc9de8bdb162a016c0b583750b2e057c0ba8c4f22320aa495f903f15c5050e0248c7701fe05ac5dd84b1028606be204858b18dd06b68d680fe82db01240b582d709661a740ec8c2c82bf26c402d89b48287016c2cb859915a904760248c7c81ff01245fc407f80b616642cb85f7009205ac63b8c7f177612c416b404980fe01241b089cc80ff01241d9807f00b60a8402786bd0d8e165c2cc8b1b0a124aa44a2893b127a1774640407f823a012400d807f13660ecc024805b00a607ac054c51d210901fe1d9805b00920a8403586230d92186c07f92d100fe000402982b101521a7c0d6407f8096013c5cc805b0542165c2cc88bd116e22e403f88ae81ff0ecc02d80490542019c00e80690c46186c95681430d3e057c07f81210d92165c2ce835f152d03fe02483b3255a186c311805b0542050c34f815f0b2e167496080fe82bf012c0278b9900ce01a4035805b02d60dd42cc80532302429445888b9116622bc45682d30bf1050e02483b300b60a840338065009e0134025806900d618b42cc874f0e7e0474000910f028628a48a388d4828714740b6411d918a012203fc5dd1375012603f8049076608bc1af90b880ff) (ReplayFast.packedGroup 6 0x517428a826b04da432c16783ed07de34620f3c74d03cd095e3a5816b028600143a681e7114a228c45088651046405c1039157146228e450e8a3527ce5184369826703665174164820f8e0641f20f3ca39299628d20daca39040e3584509413d82d605443a58143000a14cc0da81691c6a05442a381e71082229c3a6813d299645ec56641b582d605443a58143000a1d3410781e71082229c8bc9049036a532c6e08b04841f054425d84030aba10cc8ab91e5041e229445188a1108a208c80b851122c2144c35086a5126a24c45918b1d15262c84301945d0bc24a14a8582cb059a1c2c07293fc841f45e482489a529962d72103ca1d2102284a0f3d2a522c22bca0eec6e70dda28ba0e6c7030a6605a48ab837d03ba0734424886f245211c20eed17d14221ea452f41c983661c0c2f8416d82a214420b5c74b16d200142998b45028615a43a68b6702da2b3c381815302d63e7c43781691afd05ae5a28acf02a62c9c0e48b0907d6420441f884320a205aa0e4ca3d159e455c5b185e1039a2a240e4910914b107260e48a58839b1c0caa641c9825254b44b7416d8ad21c0c8f2886f1f3e364a0b5c653115629620a1c0050e9615a4299908f0e9a05ac0b68b0d16522d0c5a0849b09ce1bbca65843d18f2050c451416d82da28e450e8a230383139c768416d82a205b45b28b33039a182c436416d82a219440b68de30dce539c585416ba11e06b45b48b45166e2c9c51e86eb23aa054463c8e6d255605a441e91e520ba2aca0a1cb3b103a208c82e8649290a023454c413d908641448bb81c9159104ee328865716b900ee8bb8a34800b001429e931d0276001401d931d06ea1d2c3a689b713ae27cc4e889f111c62094413880d112a0e547bd89c30bb21784a3d89ec827715040f3403b8e8e00ea05ecb5f07322cd201dc005263a14f43a58569017a0dd40b58a1d0076079c511403b9472238c40f88271eea22548538f7b14260fec01d84570cda2172087c13b13f102f63a680bc805b009c01683ff113502f62b480bd000a4c7429e874b03ce4c7429e8375028604f45b28b2115922ccc373810f11c504f629e81c104e60344244813d011a09d41a4834d2846477c92388188383096c0e04143853214841fd8b67159e2bb40d68b09029e119c73240bd801e00142b4931d0a7a1d2c16b829f04ae14f416b8521263a0dd414c91e5017a2c8455682d312d902f629e82d70a424c741ba86510666081c15086e703ba1cc476688a3017a35040a141dd88b2115c4e786750cda03ac23f820f03b90a865918aeb155e2ac452b429f8a7a058c98e80d1282e47dc1418321228201d442780cf23e6477c7688ea3190a31a476b899d0e1225d214ccb6715da2da45938b3711c62094413880d112a0e547bd8b090bc2115c3368b6283cf1c0c93941c1a63a1484a12838700f20f648f989cf218a079c346835903822302139c5cd23422f341a4848884b750948fb807d070d095e176918c84a70c84464423d82a250a455f42398cae17742e240058e9a0012117cacd063a295a10bc271058507ae5d98cf2839b28d40a886e70a26210c4209051114e45f454181c9159241243748b5c839328d40decfa114a906d65af86e9150d05b659a8de316d1016e0a88b80800b001402d80cd8e8e27da002c00f000a016c3a5853d0ad20334088853d131a03444c6812f23ca27cc4e889d71356057ea17810f86564b5c40f405b800a043c3a5805b0ad22d9451a816d282e057a0b6c5cd1dae48a4244834d0692300c384864a81a3049409189e100ea008c256955f01a2173202dc00f000a15a429e80cd00b61d2c2b48747035a3b420b5c7471479057e751816b1dad016e00780050ad214f402d80cd847635ea02dc74b021e00142b48837019a04f408291f713c2505c03a813323e6016c7518ed7190a076c0af816b8e123b420afc97912ea3fb209ec1eb09110336088816b14722874511942f103e209c7ba8895200a4fe47bd83250592545494a92050c09016e04b9224800b00144f88005019a1d2c087805b035e0d64602405b8a7a146402d40cd800a27c4002874713ee14f43a580050ad227cc06682a10dce06d4328898d13a2275c4d489ab0936139c63c90e2819b14f43a580050ad227cc16b82070a3e0a644db89d113ae139c8778f4a80b7003c2a2872b14ce2ec437289f70a8a15042a1805b02be17844f6405b936a27d44ea89c11a1227aa002c10f027a1d1c0028569039a0a0c41b81af05b20d241ac8b9f019a307464b8a3500b62d9c1958ebc80b7242c12940058e9604f4087856902da20dc5b28a35037a325c346835506b23a8c60e805b1d462e7c76b8d93000a0af438492e7252e0a3477b41bda3424b3c0ea416d86920ccc12b413d839214f408785690e961d1c1508837042e04f414181af05b20d241ac8b9f019a325c4c18c1d04a5033613882d9056606f4066413d845e0c8c0b681eb027908be51d8a01144a287c502811509ce1c9c5dc876a842f14f48f28207045d04f615a813c83cf0d441a48cb3198619e45e78eac80df339c03741cd864209cc14f82b103ce0d3488792930c42454a0e4c74b0a7a043c2b482a10e5e20dc11c8283035e479413882d906920d645cf82b3039a08f40de8c9703923074195891104a5073613882d9056606740d78a49062e479429e8a391446))) (q (q (ReplayFast.packedGroup 6 0x8d42c5848a846b007c64a804b0b9a1604a3c40218036007c64a801d0096059c2c585cc803f01940358461003e1254033818b009e0e1c26c84dc803f019c032801d0036012c00f80b509b6007c035846100ca12440108235122a006c46280b5070e0d4c254834b194602ac475434b870e013c02581851ad908d61c3804f003a006c0258f57081a12fc6b1817f030a398c47c84a8804301ac2308065003e1244027838709b2007400d804b1232249c4a0840d08ce35a4061817f030a23ec73482351bc1007e025801b003a007c0b3804f070e1364010834b1cda37547318d1d097e061449380c314320ce447d434b918a05440a789088043006c00e801f02ce019446280670096173400e801b090a2c042c1812101662dc200fd0a30d961afc00d84cf0a663b4c03286b70126118400f802100d201ac1a585ff0b160d6c1b0934b056238521a5c461009e0134034806b069617521c3c459070e019c035850b1036140a1c3c38700d6019c22c92630a0e133e00e801b250e133c0b2445980ce019400e801b0096059c99c85cc870f019c032804f00960e1c26b818b0b0e15f422c8f031229136e26d85cc870f0e1c26bc01b00ca02d402584d70b990e1e00d8065016a019c010806b0316161c2be838719dd13ae0c28dd489cb0a4c15844dd809e3b246f58ed1100241d226dc11f0915135e049848b918a007400d816500961a34182928a88c31d1426b897b130a012c2458f771202197c47a804d003e01a446f832d0666118413c82c716c22594358870305920b644a48907035220a436a88a510b233cc4af868f2689135e24584cf809a21c2245c8f509162404462801b12260c740fb801d0096059446f814f064e04a43f387bf099e248c76e892d0186344c68a83471a1d133e4628065003602cc026804b01565024641821f194d122e19c848a8967194473b44ad94fa4a82255cfb30e6112a60278f371c1e12fc7a04497971a2292249c1f30cb5122e026804b16550b6e3249486842f013437b82db042d121602583530b99120e19980d688f7013c02588d288c3013c02686632391080e329950e813b3e4c0b1816107f6153439586670c8a0554150809d04060e941788df508c111c60858d9702c911b63739267254111768eb8a3488af461480d81e30dfe19b42eb91a929ea0ff425484fb08f51156046892b027908ce2ed823288a7061c31b436b8cba030c1b540d78866035c4084423884627ba227c6752129079e708817f1ab501560f38054854b0264152443d81d2533a21dc83f114a3e8a218c743161d0ff681183fc84f7413c7b58201075209ec9f8442f87ce37421a5c43106960b0c37b842e88630af416382e1085f1c042ff4427878e487a212c3c7027e1d92151c2a3252d0f761ee8b2c883b076c36f4413a39e530a207c44321f110364098d0a844b07cc126822487f3054c56e860d0d4a1ab442093b70c2a182ca6d43ef9ec6014c79741ab835654ea1b8c3710a550fb68c78b48874f290c1d343e987b616121d9c3bb08121fcc46d41c18ad60eca0ccc7350dba16eca3581c103310dae21d88151d8507be0fb83271f7e1f8c85f41c38c7650e20a3c66f0386174c8e4836b03de0f4c439814711fe03a411f43e589ca46621f0c0050b19026e88a809b01ad0c660fa826906322cf21ecc327065a26b21e5c6e72322470c83842d1826e4d0c16841b985b20cc20cac1b9032a0cc21dbc52505990ed6377900909463fca097c12f13b21bac4fa400d81be10dc006405b931e26b402d8ac08767159c002439ba5321164336953e872b3bb49d790c2871320bc1b7437d92e60b0a178c3f905e200ba1bdc3190d450dde54087828137026c0aa40058afe00121b9d4ad10e900b6a12802c86db05440a98a02801f003c7144345801e5232076c00f01d9002e007800a85db003c70342d3801e4342116c00f04590b3e0078bf0859b003c4e242cb801e558207cc00f01f10ad600787608567003c53d42af801e299a155c00f20bd0aa60078954854f003c4b142a5801e113a150c00f11cd0a7e00785648477003c11d4293801e0a4a14cc00f12950a5e0078cc684eb003c7f34273801e40b2136c00f272909ae007938284cf003ca22425b801e3f2a12bc00f054d083e007938a840f003c37141e7801e4bea0eec00f2401073600782a48383003c14b4193801e48b20b5c00f245500f6007803c82af003c1554155801e18d209ec00f0d9902c60a892a4800b0014299813d0162276a0a1c1f7217d02c63a3813d000a15a43a5874d13ee27444f989f1131a1b4c373849d117e230ca65837701622294450881f10ea222c43290172102144428789c302ae055430183ed0382275c8aa89ed28c21784942819309e2542c38581cb29b104f63a380050a6604f4513816b0e960014299813d16861b9c0a181cd15f645144508f8d03ba2afc195912b0e062a6416c82711fc60ce4504955714e907760028533027a050c58685690e06479454c886f022a364a0e6c533161a455c2a3874d03ba2afc0e688a11f1a3e8452641dd96822cfc5a186d303ba2294451886510465184a2e81b3059209e410741dda0922cfa09ec13d0e9605ac0a180050a66095c3a681e7114a228c4508865202e081c847915703ba208c40e8a39143a237446c8a03146a28c442e849d0da6054c357917309e2) (ReplayFast.packedGroup 6 0x1fd43fe80370b2616440c68c4506ce0e7462984bb086615c46068558831b1fc43fc8bc5008a01442c883d1129a071c03180e5183632dc0f28c15031a30220b8c1490ff21ee415c87f50ffa1fbc2c8858f01ee0f6c2c380210a162e440e387050976179c1b38c57188a2cb40b842b98b220f0c1e083c5077231246238c57188a052407b83dd02e32d6c60a8b25181102263f887850fea1ff401b8bc5008a16542c9859105722ed407e91fd0ea202245ea817116fa02145ce936301d210cc1ce8c4525be314a0b8c2b90fe21e145e28bb523fa164c01b87f5008a165407e875101124d3c5ea4089976a05c4044830085731fd401b8bc5008a16542c9922101f604143a8836b17a907b63fa8bc5008a16542c9810106d61d4209ac3c3026906ee2ca858f051a069209ac5930b1e12c41c0405f87b616ba02bc1cb039e306c0f68c5680a32fac0288c4902722f12028c05700a2017c2ca85930b222f1409a8137176a30cc15c8c1503761ecc3d582d317aa04043a9836b8112021c180cb9d24522df2169c5950b1e54cc42a82d285732f1409b8c33026a2ed45b582b905250b4e14181a518110a6e0dd8c1484672dcc29783fb26dd084e360829b05a506662ec87c2827b1c0413e813c815b270c05681990426194c4fb89f313b61b9c80889d08427274405689f7033227cc31d8e1713860f8c388899b13be1b9c1098461133e001c374840706064192109c0ad13ee06644f9899b1356084c11d89a906022632109c63b1c2e06644f989c30ca602b44fb8711133626ac238899f13be275c9a6830313da4bfc9b8419993a21d2c10989c307c6385c0cc89e7046627b20ccc4030a7e02b433b848d0426270c242847b0dea194c70b863b13be27b421f86ed20923d8463885d9095622942ab84e3101a129420583750331084e242847b0dea26344e18e170e960f8c329863b06d6267c3378213114a1cdc4ef832508aa09ea242c0ad13ed11ee05689f7131a270c70b89d707c6429c73e836b114a27b4379899e880f27b420389d6815b02b420183030a7d02b6056874313e502b64e18705015a27443a389c70eb6276a056c9d10e0a385c20186770e8e12340c38f5b015a140479686fb094a4d845a38015066e0e9a238c329049a12b2230c24d0965116642f899e889719242254457836647fa22ac87f0eba4482229c58100090e562a3839524e1112e1f882a0888f51c41958ce8887f11a4376923282a30544955440d867652d2049c16301250fce58784530a590f861a98e5887570cacab443a9a1ea0af21c3c703055d0e0e16c82bc869752c4356832b2095044e08991c3209107a637e8dbe819b0eac2a3839509b10196066874d070e1b9c4e886d309c627c40328547069627b42f0870b148a222a032c9d1070e1b9c369806509c6270c8a288a310461c3c38582c90bc227b437f895880cb1d1c4fb8383072a1d3427d84f709f201944cf89f113e626ac4cd89c306524a8445287c723122632032c0651ed60ce49f8922709960ea435c86c5040207a21cac54706950e0e3a68383070f13e44f9438393e227b44e889ab0da6138c2f080cd0ba211b21a5c3ab08ad0c1674b80e119810c0e2b4857f0b0615ec154409d8e8e28aa00dc01b01390bc600d847085af006c22a427b803609ea0a3c01b028d0aa600d83e08383006c0e042a780360bc2016c01b0059001600d80048533006c16b4265803617aa08dc01b023501ce00d8072846b006c474422580360aa210bc01b054d07b600d81ec802b006c00a41e980360a620eec01b128d047e00d84ec81f3006c1c140c1803624fa05ac01b127102a600d893680ff006c03f4093803624a2040c01b25e501ae00d892480d3006c49040678036247a032c01b122d013e00d890e809b006c482404b80360fca020c01b1fbd00be00d802e8043006c040401f83ba0b9200ec63d0449006e46f8041009a019c03280210316007c00e801b009602cc02784b5210a149405480b502421cec103404f809a1cfc00f404d80ce0194010818b0096024c02680c101520d4425a404d812601043968021003e1184032804d009601a40358495088e03e402790df04c9024e033806500d201ac881804100ce0194010818b0096024c06080a9066612d2054c0a9003d024e020806700ca00840c5801f08c20074025804f096a421428e80b502420c846158364809f008423081e900ca01ac24a801f087e111c020872d00ce23140c5801d009e047c20d81550606024a08fc04f1c3a2312027c02100ca007c033818b003a421428e804e8083007400d816500ce0194010818b009612d4020801f0e7e0084230874e8083019c46280650042062c025801d0036059425a83490082024e08f8bcc8083019c03280210316012c00e801b02ca12d402083511bc9010600e801b02ca019c03280210316012c04993211a5600dc23d846100d6484c69783bb0e0a12d40208c6b069a085c225812117064262049c06700ca00840c5804b003a006c0b29086809f047c05a4021803e006c2b48065003a008411a816500ce01a403580932206013a11ac8c500ce007402584b50692047c6ef40b5918a007400d841702ca013e462804b082e35dc18287a6804315dc00fc021003e325403380650096062c2e680931da64e6c2454021803e3254027806500360e5405a80210126)) (q (ReplayFast.packedGroup 6 0x252051c6fd0e51023e39388828097012c10b408996822b240518b04810b0cac3e440839e4636ec0bb8ce480c3381472781811e450106564831d14a900de0108bdd17f61cb45d386310c4a0d4c1b1835b18ba30bc1228c510306088417789fa806b52a43a74021a4520082012c23d008100860418353004200dc0418025028200d40118383024100d601080851c8200dc04180251c76395c10e8dd3039632b407080e9299e530c21980611cce48846e98035026e0d847224035805601140188bdd006a03141e383bb1ce239ac73084d1052501862198587088a0184735403581c21574022803121b202ac9fd80351ccd02161b18082804b03a40a0808506ae0d3c11880cf004a008c0dc8120810b03a4a678cad01a600c46e980e90282533c72080e10b16399c2ae804502720f1c0428b2d13220f4c72f8e61097e0ecc2198412810b399c7208e710c3207640628473043210cc8d54083804238ca030c0031cc100860108e0b004200dc0748339239e033a010c02106b601847678355010632fa030c02106aa0184010835b006e2fec6f48ebb06b23a540c882930d620a7c0a28ea10d560a0c0908085046e2bda042c0230982492a041c02106b20184010835b006e37a40228ea1026e04046d488f30f121dc404180870f0e109c765838b1cfe00c43c787d11d2a13347b692f1011e09642018ec70cee039a041c1d3071639fa010c0371b862c54141808300c20084118819481070d846e1406187060182010ce2300a200840ba8df11e4101860308dc300d30d5415e4061962a00da02fc6bf0399015e67581751e5d014665081751c0501061b68a26806f105c01b835b1ae636dc0ba8c9a806f35f465681771ae60d6c20b40358aea39ba010cca1199e32b467186ab19a900361dd800c80273134009803718860f5420a92f5002600dc62183d500ae2fac20a93910cee03dc247843300a2312401a8bc500822ed407e8021008a2dac2ca85930b224c8c5be805f188a0e843ff88050ea61f440418b9d0892033c11684d90432306c57080e1014e095202fc1710025015e028801308a63132028c01318a615b49728bea808303d400940358976004c01b8c43178a12fc629840f1889008601b8c43002600cc5da8035181200c45be8021189203cc20c859112c20f545e2939711e21a241c791df188a01045f18c57097e30cc66987091285008607983d5028a23c4010401397d600dc621801318920f5c6238bc5008a01442ca85930292017c5ea810100c22df401880e3010e1d4c3a8876f00d22e740748021038e015c3b18bb50776079498d4069978a04040bf808480af164c2ca8bc500be2f54080806116fa00c402280870ea61ecc62380e3006e310c0098c4907ae014403b81c70ec6015c1e48c5680c3004c62480611899017e01b8c43002631249de8bb5006605241eb8c47178a011402885910b1e314c2b892830a162df438280e30e3e3a940448c3280272f145f5801301fa04040c68bb480272fac0968bc5034a2fac096813517aa00dc621936325123134009855d18a6427c11284210a69004e6238beb025a01a409a8bd500a207445da922916fa4d8c2198c4d01c606ec5e280450b2a164c08c805f0026029427a8583030d0296052858313bd017e1e3803718862f1440387f708de017c0f2c403263a311208cc0e3078e16542c984f302320e346bc8832826b2f140c0813483a32f1462693bd17aa05fc6298b9d01d22a9a0ddcbc5006600c45da8b7d24522e740bf818c80d304b45f58bc500d206965ce8185026b0d4c61f412d97d6311c01b8c43178a011402885950b2604d45da8c4d277a108c9108bd516fa03ec01880870ea602143c48b9d025a01a60348c52810b037c01b8c43178a011402885950b261d4c0428789086610dc0968c45097643e20c6d3bd17a904d601b8c43178a011401980fd18a604d425d84bf00d231145ce90f901be10cc0428083189902162ca85930eed020e01b8c43010602149918b7c826b314c5e280fd00660f1c01b8c43008a16542c9859110fa117c3c48c450ea6020c626932316fa02140438b9d11122f52034c03718862f1425d84bf25b6311202fc5930b2212fc1cf40378b26163c01b805f18920f0c09a837f176a100c0c68069188d063601b805f189204d45da80f581ea05045f540f5989a03d45f541718886314a07ac5812165017e01b85930b1e03d46238beb0b0e017c1bf84030a7e313202fc0f5188e0f6c5f5814901ee00840e3805f176a0f141dc82b918ae31143d9826516b61eac61981bb181103d601b85930b1e0f041bf8409189a2df40308bea8113315c0ed906280c303bc2be92d480bf2fac2c78593006e018462b83c506fe100c0a289ef277a2df42048c47189a161c9808a0700bd01860a28b6b00c2311c149871707d101862c78593006e01841bf840300d310245be89ef17d501861ef81450b2a163c03083c10772311c622806918362fac15c80f70f6600845ad87ab181206940d18283041a18fc5be4037806e2faa02bc5950b220514596829a806f1fe43dc80370572022402b8c4909622ed40a091f703da2f5202bc7f90f720ae43f887f5006e2f1402280510b2a164c0b880d901ea03a4077806318362e745be805703ae07440428c15186630243a882a301fa2ed20b8c171188e05243fc87b90572) (ReplayFast.packedGroup 6 0x27c44cd89ab131a53444508f8d114a1f1c19594711352057e13886f705c248e4161833903661162089c6d10bba044a097c4bb02921d2409789ab03aa062418b83a7035e04444e889f302be26320c4c1d50e9226ac4c689df09760fcc0c488470ac107564fb81498e8607544d5814902d226342ae84bb141e27cca1484e90a7239aa0a4c55d097608c45078677131a26ac4f9833b0dfa13a4a5b89c3015a05240fe822913ce27b44cf93f123de08b435c929084631d144f8422988660864a6290d323561a520fec9f1073219644ef89f309d2227a0fbd20513d90736380808d0e56073200ec1c9135219dc4d580ad11a227dc031866d045a1c044cf94bd0652229400e899a83cf50bc4be93f883ab1d1c4ef41c985060e9a031c9ed0bc21b9c0ea8063135626340fb899f066a079c4e19145112e22944eb8b1910ca0b240e4946083ef45f4452884503ed079e03181e7135500e6432884528c24a140d9824b0071079e2f086e70ca21cc44528865108a51840d981e7133e07de4b7899a83cf0cd433a8039034e29a20eac6d313a1018e2f08591118622fc37386510e46069c4c6832b106a401443d85ef048a11b40eb88a5114622841de80e5027e3e344c0806328e209a43fb90d922e612f4a808369086a4c5a0e7c3e11da5049e52b81e716d227cc54381e70cee049c11781cf03aa1eeca758aeb0e9e28e43fd8517166a498c5a141cf959a049e0f386770e9e2a1c0f389f323ca2abc18f8a39065a0ccc0938b35049a003478883591e45049e33b8a39065a2abc18f81f30caa093431e82370dde20a4259874f106a1ce445288a312ea25e458383c90aba17640d981cf0f7e20b48ff94ed095e2d7c5a78aeb27f617040b5812723aa131a0f3ca870676424c557824d0dfa07dc59181e7147107de3a38acd13e60004a2c835b06b23a5a0f3c327063249345a187e7296e1f1c1148b0683ab07dc194865f0e6506561819454830713a451c415782ae434c18a415783fe445208dc16905ca041412940a5819a0ff2051cd05083e19e405180a51a3e060467c40a5830a060c6eb40a3883e341433c81e703f900562918014809f013c370811b062a0ffc2008281005d01b6758851d1d6501263a3833b0dfa4864024844d01be0cec90c86fd014a028c036813984f23084a2c406d86760c8c03640a3a1ae028a06fd0d3091101b60ea89570d19012689983610809010e036865114e627f452e8a790dde0124530874b00862a1c39888a310464fe4536406d94da01b453080df14ea18144f240df80da29b453089fd0c0a0eac88d88a114e63e3411d912b14b901b6536865104f20ccc91b806c80870ccc13c804300db46e4543404386660b24a6588a3104629b47bd85e1252a29fa019c19505110046751899d1da100362a08231144e0044006814d046215241f5851304da358451e40118462151c509400d8aee07046f48577038215cc765856f1d9e0f1c0108d3301be010c7198037046212ec2ae8139001a040494f876d1d8e1ed43c684d509a6200c3bd8c350022377c6c883cd00664c74201847506b2051474a401184ae3a8438482c51daa39fc0ab82cf02450036006801100d908c60e0829b0462008214dc2310aee070484342318a8205a4118829389fa5002118c1c10a8e08c42bb8541210e05a419987a6806f23f401b40e78e5a47b406a90d3222a370c20b807501ce0c52147c021210d09b63a58a3884cb190c24942598ab23b3212ac3890c9d066680d8199230908560f987bf0fd20852128c6ed0b86420c81c424f84d20cac17d42499bb634940c28e9a848b19441b9867a80ff01fc003852884870ccc93583a882b30cac0ac8850847b559c5d985c2846f0cb424b88628463434c010422d85b209c4a1f42258daa09a445d421d8e8e2bb210bc2690daa221208ec11d143213ac68e42138e2a1c7c27240d1962a0342106c3e5114d07f672d8e530cf238fa0f6c35b035d07a631294ee80ab19d402a41e58d021a2c0aa41d98c863de20e9c11514350746103802d05ad072e000898c82d7498c2a183fb0e5614cc3249287214640f43e98477085a4f3c048810d070a05ac07c8fd703fa4b4a0e3c6770efd04c60eb813083772a240618b0883731c0c8e282c0834b15d485941959f8a3b9c1478f1683230c0c3a741079f9a435c083830e831b03dc58141778c8e10aa087d293179502661b187490e9a002c7698099031a0d8c3a48177021e0d64759418d84be0d641a8829c81330d441b1874902ee097c04c939d031a4c24768939f03220a0c6478cc100620d7c34c869d1d463b5c642899c832302640c681051f9a09841ac86870d26082c079418d81320d8c3a48177273e0d8c1ac868c81330d8c3a4817701320d440ea40998606097c13180cf1fba0264333853f04b614e20bbc1c1001505d6075940121b9015e02b8e6a82e33c8470181851a9d019e03382068047008c0148703123905264e189f3049227c20a3c69b11423e3430688410695051612782510ed102b64db80ad13e104d67188528825b303c1db8554824335bc4fb41199a6e35da07ac6930569010602089f081e723f4155405f8d6e017a073c6b90425024e3688e5c809b0134049405584da0152071d47906e1038638081468013070400440d3867607a2062c5750485029e2bc8452814b09f4a2f40958c66)))) (q (q (q (ReplayFast.packedGroup 6 0x23c58280c3112208ac56481f12015023e01d8a8300922d9c32f8b33146a1bbc196900311423e340478aad23ca0304564408f813227c401d8a8300922d9c32f8b33146a1bbc19690031142405c0478b49154a2b2406985430531034e4f881511681026601d8a8300922d9c32f8b33146a1bbc19690031142405c45287c7011e2d2403481b301a62b2419991e514aa07cc11580c3160a2ab44f88b2113c2126c08a80990a8636ea069c9f100762a0c0248b670cbe2ccc51a86ef065a400c4508f8d011e2d2403481b305d62a94448812902d22ab4061831705b22c146f7854326124ef4065c0051da5023e4f88a3500762a0c0248b6716661bbc0478ac901ba1f12047c04916ce2ccc377803b150647945568a3522fa228c40e82231641012619d86fd146a27c49ac87470e8600ec000804880d301a45b3833b0e862d940698aad0dfa00ec541808f16820b1c13c8ac906761d1c59986fd296e2c143a183ed00762a0c51a822901860c9c118824701aa34a2047cb330dd61bf416382791592089451a406996661bbc01d8a83011e16fc4f880cb155a28d4552917d065a2b2445288a310e201a442c87d514aa2d943588cf316a627c40758871066628d415e82c905ba3f341b080fd0c924b3c75e9177023103f65568b650daa27c489893e5033a0a5407dc115164103ae43883330dc2402c31085b705ba0af2065c9f100762a0c32f8b330dde28d48f28ac91f722952047cb5d0e02023c1389548811f2d743808069159200ec5418b330dde2ab455289f080d30ccc0fd403b966628d40758aad011e2d9c377803b15920cac52a910728e100ee07d8b33011e2d9c0758aad06721ba482181ff16ba29540b0816313e225745b280fd00d206cc590812309ce045412a8b050196099c059864915d202ac41c803b193901a619c8069280103f652a8aad01fa0adc84494e1036103f65a9819f16ba2d945a785f7022633cc77d8b4910a6150c415817d160903ee5998a35011e2d9c0758aad1682056456486e9208604ec0a6886d1681023e075942b0e861d1c04740eb81d623445b340eb845a04ec5998a3516ba1bc48f28ac90656400c06ec8a11f1a03060de89f081332d040b689f0811f00044f84071829e27c2036c4690866434c7c340578e9a0d6404c898d04be267c1a8836300da10342448ed31d7a14e41ec91e500ad01b604c898d04be098c1a8836300da2bfc29c853f011e12d43958647054a033a036c3590132263412f899f04c20d441b18ebb06be1d1411b405d821a307c15e82e32495015e0368121065a3af428e8eba80a30d4c1ad902700ba01443a1871b13a6015c33e8f6280af486498c86fb094d01461ad805d01820d6c02e8363004233ec1b080570e0a01c47118f3101ba01446e940dd826e0374168931105060a2c0eb8b151b45037607d810101fa48846be4071804233ec1b1877301de345c18881091e62008403880eb1a3635f472080dd044203fa075c2ef1405015e1ad805d004233ec1b083630e361d3c02b877301de387c18880eb02133c846dc81731cad03ae6f781b9021219f47974057804233ec02b81b90cf903064e9898c80bb138429c80c10026017435b86c30d7e064c07580ef1b6a4d6452140eb8a7214fc1fa94df036d0306060834703b902969148eb3179a021e0439229062e2fcc0438317014a03ac04b810502ca0d948f28fcc81d7025c082831702ea0592052c097020a23e2043c43d277a160c010407380e64d6c0e840298052021c24490d324ee4b4c43080eb00ee0d947c891e517423acc09082150d1a11f4240408790c203ac96980771f2247945d0821113f100a6014848925a63acc75e8cc11c6a2fcc6f5808705de04040ad87950f1623cc75182d9149d00a696990d32a7a0414014868d002500a613e80290e06029420841918cee064212bcb5914b2067c5594245896a427c3d3423784160f62118c589237502be67a8c9323b202ba054c0a91f21085608383a6840730749d380da83fb027451e41d58c2e2c3a0c1c00704e5032e12e80cb089d04be552898c813b027442281d513fa04bc51a81fd025e28d43a38a2b0306284c2348743013a211440a81d513fa19542ec885d0df20e4421c860308ba080a0c1c74314720cec37e8747145604bc33893191446060c10a885d143a52643d14215825e28d404e884503aa27f40fec96f13f1027604e812f146a07f42348a130ce215740c4898c84131bf43a08743160200020fec55d109a157c3a18a39030e28720eac747131a071633981898e86057e0e2889882931edc5184025804a2632097c6770411031e0a9898c8027004c4eb40418e8627dc00989d7131a26ac02085170476276a020c749135601044cd898d065655a445287c702bd023e1b180c6803b277c88d89d0802704bc3a5808f0292075437789ab0e4e004c4cf865f0652467c45288a11f1a27c44cd89f3049a26dc00e82f90429004e0a489f103aa004c116806380c627ca009c1d5135626a41d38323002627cc134872713a2018c3db91d0811f05240ea86ef135627c44e8849b031227cc03184e703fa267c116920513520e9c19185d90026023a0fec4e70da60754328899b13560ca4a5e8afd1c5e131423688a3114226a44f385e51f1a02343248377277106263a5812e82931d34097c149025e1d3c0a489f7025e) (ReplayFast.packedGroup 6 0x5cc2ee8a2d01d6054c0ad89f91c3606740fa88931f16181450581d100ce1054280867d07dd06d61388a0303fa049451c86e7143a3dec2ec920513fa0bf418b81e682ab09a447b82fe8073052445181b503fa28c432b872d105a22945118125147227e401c820d0bb2177451680eb041e019c51584e902aa284c1b78a1c82ab288c0928a39145613a40fe8a310cae1b9c07e83fb02aa12ac2318057037d083e0fe886d144d08360928a39104608267bd8a1c807328c44228865024a28e4a7c81730c7a284c4b789fd067e19d401c41b5866605240928a391446228c50e882327f20b2494a414983fa049451c86e70292280c82487311462197c37489fc8293081c0a48a1d040e07f40928a390dce1f144fe82eb1446293c11681b4840f09a44ff81fd024a28e437387c513fa41241168a30829305243f281fb85fe071e0fa89f88293288c0fe812514721b9c8f389fd143a208c0928a3903fa1c8c369849b1ef645cc0a441b58936049451c86d303fa30e4518413180ce28aa092c2e1036a1cac37b812504e230849ac8dcf0586084c174833919a625ca092c1fb131a386c50e874b1456042417581b503fa27fc19186db022a169c511810905c21cac37b870502622c544f0812504ea3e4c0e3871905c60d446c041319b4a35d46c48363026236820fdc95d140506d6513895d143a1d2c51581fd021206d4511820d29a106d6501874b145607f40848651036a28c40fd8a13087611a484083eb102a210421c860d07223dac30241fb94061d2c51581fd204618141fc898c836b07f482488a1202e031c8b04183836a289a00fc677003d00ee0c1803a83e719dc62d41e583ca00ea0bbc177007502b633b80ac83df341c01d401b803600ea0f0d4350075077681b803a80af015c01d40c58cee0312007c00f0075025604a803a83b30a7401d400b801600ea0e9c6771d810746a54803a839f322401d41c5aa2200ea0dfc96b007506f67bb803a836f0b2c01d40f581ea00ea0d8c67714e1064e82c803a82fb19dc1ae41758cee4e420b9c67710b905b633b8b8e82cb0de401d403f807e00ea0afc67708fd056e9a2803a82b319dc7d741539f5200ea0a8c2970075051ea59803a8287231c01d413ba7be00ea09cd421007504a612d803a8247083c01d411f8cee47e2089d06d0075043633b85fe82131d2401d40ff8cd200ea07ec667007503ee323803a81d7191401d40dd88f200ea06bc7450075026e33b860080cf1d3401d40338e8a007e00f86fd0271007e4188743066e1d1c01986fd133e0004580872d00a600040468067003d00ce019835f11d900ce04d835b0e8e44cc06b9197066e0d6c94983610e861d1c9de8253000206a44d48aff0065035e04d835b28b1026e1a0809a81633af41108d348137026c949827f0dfa308204dc6fd03f61d0c04d8219016248640f088ec81631cf43a3815f1319026e04d84b50dfa02c49f48307184102c625a8aff0f4d026e01d809b049a1d1c10c86fd01621cf49df80d7041237f44ef8469132a154429c8da881af1d0c37e90d30aa2468c08682070002266a058c489089a434a04dc74704320274058873f01ae005c2dc90d30aa2468c085809a81af1cfc3a380d386b60d84060d133041502c63a38e9706b644cc19b83610415026e37e8157296e14e474a4099849a266a044c32b028d017e361805e80e30f9c32f87371142405c28786a90d4a0762036c6d10471012610c80d6807727c403880490076026404d8b67263228d40368089038a2a0a036c9f10132026c5b3803b26322c140248b4100e228d4058883f102a2d24a63874302be00043398ff709be2a0c1ad806d2275026e4f88a3501362b240248b4123ca44c455681d31641026e0388b4900922d0454283f8813327c41928071169201245a0833306762b241fc8b6680e301245a0803b0e8e0c0c5b38071159227c40068153146a05a419581ce811f0d4c76940718e8e2d9c01d8071146a0cb41498a8280e300ec4f8800d06062232034c3031f2d0126034803b047615044f8800100922d9c2a68b050cba28d44ae8a5501322ab2034c069160a01245b38a35011e2a0c0388ac90532058c2414071946a023c541803b04762ab40248b6704d2026c0388cc50dce2c7a04dc03b04762ab451a8069160a023c54180c3094a2d2404d8531014f05340f7409b8e56187c31383f504ee026c2328d68811f00ec11d8aad00922d9c0348b05146a1294047853120860fd45648ae906560dec52a408f807608ec556804916ce01a4582865d146a29540478099888e2b22047c14d00d22c140248b6728021ba44f8831716ba1bb401d823b155a01245b3914511421e6407d817a80d301245b38a35007612947c994f5029a2d740348ac9065640744508f8d04762ab4367824e80d301a454181ff00763e4c0b081630cea3e5c04783a3014e047c0df82a6811f500419f8f9302c2058c1fd82a10cea3e5c2528359048206fc01782a7074a106c918406980763e4c0a68a3500922d9c25294f516ba1bb48be88a11f1a01a456489f1065a1c0c11d8333155a21bc07d8dba80d301245b38a35065a00ec0a1823b1559012601d86fb0a9e44945418a3511320cec3388969160a434c0618d59064e2b24a2c835b1f0d00ee599803b150601a40d9804916ce1bbc32f8a35065a400c45287c70132)) (q (ReplayFast.packedGroup 6 0x6940e9844902ea04cc0a08d3d00aa16cc20181d709de0b5426491b7057a1f64a3d8cd30d960adc3b8886704660eb471c828d015d016e1d380250e562f64620808500b500e61d3800500020d6c1b08027021202d43a183530e0a0d8c0128081007210f41768713014502061d3800500020d6c1b08027021202d43a183530e0a409c8998363004a48a4040813319fe34f470c80550b6611041e3808512fe3fe201cc02519b2336c666890d119a2cc41e3813f010a260c7fc402786b600140009027074e009401c80b9034a03dc0e9844902820d4c2d980270b4206140c08d1281730d4c1d38005000200e405a870506c60d8401280b901d210f40c58133157248a466d890d078e168402288cd1ff2333205cc3a7000a000401c80b50e0a0d8c1b08025047e02fc0c594cf026633fc69e8e190882353401380c680ab37ec721817f1a89009e0c58363253a07a43a1902701724c7c889802700aa35940068559075e04ac28c8866818f0f1c10c890d119a4a5c0eb8425018e38e205fc363047e07a40028361074e000401c80b504321c1406c80ef252e02fc38982ed19b2336c666890d119a38e41e38e4d1b6233fc21280c7a1b21f7c54f91d8817f028c01240b586c6009496a80e906a61c74051403980720012053c10900ce002a006c557001a156a04ec7130e3209d2044c52f1bbe0a7c11a4065a69e06a410840238e86014a002c9a9000a035c08489f3135600944fb8661133500160118005135226ac009802500ca02fc4fb40658a9e1bec8929373133e02b44e180a7241d008e00289a91356004c01281692852276c0e4851713ee1d1c4ef902701120c8c2a989c303a611a47244005800a02744d48013004a008c2a489f7135609a4a1481c902f1008e04e801300ca032a002c09d00261504252870300ca0aa40119273000a0f3c05a8bcb01c50276009809d094a26a44d58025017e27dc2a786fb0e8644944f9899f0daa072432a88810fce1f944328823177e55644f640bf935626a40128651088e266a044c025135605a44ef89a92852276c05f808913ed02fe4d580130df644944cf81c9064e393c1a48e58813b26a419181c90a723ac204cc23b0025024e04c899e811b0c14751819b1d2d022e7cb854d003604ec29f403982120002012c1fd024a28e4373808d0e62022c03380930116015c0128a0304f200e43818a2b013a17640df8c2107ed0276451882303fa049451c86e720e22872049c08b00ce229c3ae8a2b08c6158a045c025140609e44518823114a219401c8703024a28e4045833f0dd228c4a3081b3057e0b248f2945d0daa27fa045c8a5108a023401c812503fa27f44fc91d70c7a25bc33f85d902e64614509846708d2282c5159263030500964508f8d114a21140fe812514721b9c17580250116289c04e809313fa18140cb86ad1076284c4fc8039024a25bc0cc8172813b022c513802505d607f40498605143a07f435381308127071c01282eb11423e3401c8703067205549ac89fe811726344508f8d004a00e411d815313fd009601c8125029a00940638a2700ce129411d81cb19ad0096012812514722874369814d11461f544528845114200e40fe86e711ba236404986110116184c17b81f505ea07e4179849d0942127ca6e87570eaa289c3d7879704763e4c0ae89ff017e284c14885a31416070c0ed81a2804b053417588a30072183c012803907c60f9c5098f93144d024e50e814d114a211404681fd024a28e437381010b2228c4049809d2022289a04ec03903fa049451c86e704763e4c4ff8a1303861764902812f13f9024e0a68039024a282c04984a504760272080c8a503fa1c8c046814d05d6228c01c88570c7600965058025017f287401c81fd024a28e4373872313fe09a410b88170932289c04ed543131a00047f4402584760092049c2eb0049023601c81fd0cbe197432b89fd1426408c5184039943a07f404686571462197c4fe92050bb200e40a690431406181c511812514721c8c7bd91d111163dd4103408d8072288c0fe812514721b9c46e88d9011a284c85388a511461f1c40a8845105a208c0498a310e02287424d914b0f9e4fe47bd81e1293204041c8839320ae23cc2ec866f288e1e344fe81b3028a107405f846b0436089a049c09303fa288c0468a13214e22944328125147253e4033409383fa288c0468a13214e228480b809320f2289a049ca1d1446049451c8a2b09d202742ac81fd1426429c451882d007205341b787111462282c0f0819127a502360fe8125147228740468093246e28aa049c039029a0652046c08d141607f45118103144d023650e808d145a288c0fe812514721b9c7fd81251472139c0fe86e71046024c93681e11461023651181fd024a28e4373809d0c922874046816b14564024451882d10463ed47bd83910bb251ec0b980dd006a0542046ca23024a28e450e84e709361b4c2cf83f1080600e40a681fd0dce1c8c04e8a2720120ed44518391103a20b441184c327f23dec08088f30bb20efc3c4947b0f021ec4518817328620e5c06e80fd02ca0dfc22d85550ad212dc0108287022d00e601c8a03029222847c6898d011a054e134831b03f502360a488a31046288c0928a3913fe08245118149114620744118039036a28c4046898d140622847c688a50f7e049451c81fd0bb2) (ReplayFast.packedGroup 6 0x27dc4cd8019021226ac009809902d227cc0fa832b2852276c02d86e70146270c2a380a593be1a9c4e840a3865653cc41d88a10d5a45fa050c01901ad026e07a814281270064033406380320422025c1c100d1010600f809a8033006402589ab002601043a58747047627cc4fb89db0dce018c012822d019a0caca14899f138612e441d4041808227dc19d804b002601044fb93191386024c4cf87431356009406183270142276c4b4854f29a9028628680a28127012c3a1801313561fac19e94b901450106025872f0081012e8f28019814a001400f89a913ee266c00c89f300c6012c4f3819f0f82092c2da8092809700644f98005003e27dc0318d11014202a40ff833500960d6491340a98bb2001400f89f71336267c700896e8143001400f89f7003227cc031899b0142532c4cf8005003e27dc45287c7004a0cb48c4885f08ae270a050c019000a007c4fb920500c50066002899b0e96006405080ad016a279c36e80a9003e27dc2f6904913d902d64ef8005003e27dc32889a90db2067c05a85d90b4a11a44e19049204627b205ac005003e27dc4d4825103ed02b6002801f13ee028419a80190ca2266c0d389a9114a216442280ad13ce170c13d89ec815b229442280a1000a007c4fb874b13be069c05685d92a2e493c4e1844b136d02b636e800501420064054d40106aa06aa050c005003e27dc4cf80a1114a1f1c05640a1a2f2009200cc005003e27dc3a589df0ca2266c05289a913ae534445287bf108a02a44cf8093003202844b7950d13ce06742ec93ab136d02a6002833526f50296002801f062e02a409080a513ae3444a6888a50f8e5004056c99b133e02b41968024815b254442f40a9862e001417380a9000a007c090802522f20cb445287c7015a266a054c0a5000a007c68883170242266c05a89ed230a1c6405440b5800a007c68889a904a2279c36e80a9866602a2059c54100d10296002801f0e96048432889f300c6266c37380b313ae029405a40b3800a007c09086e71336194418b80b3016b279c47788a50e6102ce4cd804b133e00948be832d114a06643e380ada312270a052c0050e96007c09089f306660c0c18b89a9000a4a4c282814d014a276c026806902c60584056857301f1029636a86e70e46128c3598dd129a2222c30788a3110a274414293f88097001419a910b205e19bc94986b90d96042c0a6804b015a26dc026839513b610bc4eb408f861603b203ac2cd0009016602c8fd31b85011602680ad00d217642a08545009a01140478b26808b01a42b981c10a8215140268045043a2c243a58467035a3d6a022c0690ae607042ec807f004a1504026874b015e4b3c02290c500ea052c08887a7064a55a445288a3108a2074052942f15c2070c57c407586921e9a022c07501b247dc6f48ecb1aee2b7c767832f008a0d641e38ea11d2a0ab46c8811528cd02be1478024814b2bac0e18b06811f2b6c5858af31b56070a03fc57700d301a4035c00500aa016c9de81ec80d3016c0b0827906660154181835b00d60c32026c74700ce06543a5854303224f3c7ca86cb011e01a49de836106b6043c158804d000901a6047854300ce1d2c0c893cf032a01fc03480a505520e6c65290dc814b00946fa928a811f150c033874b0322023a03fc0670e96150c0c88f9500fe0ce435f93590009026604c8004810b05a404e403d807a0212051c747004a029405180af161e028c3ad83eb08d22a444e840af961e2bcc24e8187031d02960128b0d01461d1c0c3833b014a19cc0c489da814b2bec59c846914ea0c9c06180a5216e3ce2052d30302b203546a940a38e8e049c339818913e5016e04e8051004a1624051805b000a0b640dc8013023a0c0c01040a386a6027602a8050808300140208d10806f14ec01b405b8e5a0094805833320861884314805b068a0472028c09d00a214e4769409d80a2009414c809d0026016c2e683490149027614c809b84760012048c03d0009021600f800480f3121c75c4077804a155494540659a623a1c10f8e9280bb48e419c827106fa0b7a02dc4890049011e03b8ea6804f297418f8a3e800b011c1a9804706b6011c013800502d2009402e851d0aee00041d3805b02e101761d38047004e009402e936300c33c8c70281851aa1017693b804706c2009c02e8303004e2f2c023836322663c8c0328a6b14b101760b483fb0269011e191805d000a018401381690a3a0c8c023805880c3009c0b4851d00c20c8c002802506ca3f341979229048901de93f8ddc80c30c8c0138169000a018403b89e1029501de0138957021623f4048816900c2149428e8351000a02049fb80b3016e2ea403c80770566026c08680010c9203242d6813c81030424033800080c30c8c02ec3a71d65016e013953d021646e202ac3031da5011e4f080268073025c067807700b9008e3a38022804f0c8c01c8027004a0e9c02a8eb30e7e2f4c1a88325000a389c5f7814f2452370c1818047000204245678651236a118c04e8d8080ab009c1d380051c4e3624012814f1516045455d404780720c940138005004a2b0c54d814f225638d4828873f000222a45a69569021100e601383a7008e0092013c353004e0e9c1ad80610049009e2bb800506c20e9c01283632266409c0008705004e0d6c08483530e86016c01c80c5031a))) (q (q (ReplayFast.packedGroup 6 0x146415782cd00a606bc910843d032200ac04a8122800f1294395802500020e1c00240038006010406b40038862035c234800d000e149435f86cb00061cfc0128a0f0e860c4c34a873f22cd001e06b801f01221d0c00180d7161e11a40038b0f0626283c7b140038006003601e80d68007154435f8003000f147c02d40038aa24dcc7694001a3ca000c02d8013000e257400040078006402c1029197066600341aa8006801b15dc02d4007a0861b8400640038666001c069895d0026479400380010666000c75e40078666001c1b0800306063aea003c95d23ca0ccc0019295057a001c0338303001e006c00b81e30031006e009922913c2046200bcebd002e34342b9867911810066009815f021a4c2c03e8fd30231003e19982bd06b2077c105400780264794a99934f0666000c1ad85770105000e012895d064a009c00791e50006001c9454003803a0fdc3108ff700061cb41358027001e0c94019817d23ca006c00c401d804e003c001832500661cb40098025003a0c244ae80532516434c7698d11024614fa00ec0250026003c1908027000602740008109051e007429c402786b60c941b080c1001f000c014800f00b64a24009802500d20c94019835b06c2046c0308121065a009a014c00f00a900661928028801f47943a5857300ce0c0c2bb8003001e006400983250076041c7e9807b041500ee01283251aee4b4c3d3401986b20d540128003064a00cc94a87a71752018c121400f804a000c19286e12016465c1028355001b0d0c26084b4800f00040094003a8020d6c8a0904313c2003c38291410026001ca00821900660d64006800300020064688803f252e322c715808c80330d54a004003800e50041ac800d06aa000a006c01324520062001d0432802004c012800706b20c0c0198ea11d2a075c769800d040615bc709843308a23b3c76380031bd1003e003800f00265004821810502ce025c1ac8018801f50041ac91410026001c007874b155e25e400c803b1b260454591403b802648a44a990430066003410181c10ae6114474a8ecb1d8e0eec1978c8b21323a8200cc0250066113c0068d3e801f003c4ae8b4a801f0c948a081ff000e49aca0090430aba0d6400c800f252e53840d440198066041427e91a300ed003ea00855d2282004c4ae8aaf00020d547154007a28207fc374802520860c94019816300324d44003895d16d2295c5578b5f1a2201a4026804b016615cc5838b35209208f405e88a516aa171c40a81b302de411c57593ef27da0b6a003d14103fe004c0038057037a003c0db8109007648a494b8aeb14ae2abc07580ab16aa067c657401d80322574093401980261c14024806d00261c1400c801d009201c4192803300c6013402580b3009e058c021807f06b205b485491e500b1010e8f2804280ff06ec0d08d4280870cb402140718aee01b68f2800080c7004c03191ab2a8e0134029923e80c7004c688804d0096039a024c705003200cc024401d8e0a0064019801d009301a4688401da2821c1400c8325002600040e0804d009e058c2b9801d218e48a4a6190c51d963a542b786791daa06c416d8044803b1c140099141000201fc0e08e12803300cc192801300ae006400e81ff228206f40ee92970102004c52c81b715da02ac9148ab31ade01a402d8b4d029a3dc43ce8859101a3ec4584826701d62d6412b8cf3195e03845b1401d803200cc192801304f2479400e8d6f156601a402d814d1f3e0344593817b0f3620743f08b37011606ec0ab8cf680330c94009832d003228fc8f28027003a016c031804921a64a2401480fd19820c24055812914c501260348a79147e004c945804914c602ac1ad8cde8093044c024406380d229e40e7804994ca48dc536401da3ca006e04080128033015c0ff81dd22824a5c0d981bd245207fc0db801320861ba4a00803b029a0c5c0758067003600645468aa91ee2253c824401b94a633c452840198e0a004c0298019033e00745c38ae680331c14009805315ca02ac1ad8cc0802700644cd80a113ee0094009807100360c941968063133e27cc02b81ff22820774374803b135206cc4f680eb13ce00760f58886803700640338049003602842ac801d00b5012600c80710166007403180a113be27dc4f986e70036270c32e9003114e1d74009805713a20f2c0c3855f0bb2118c049401d93be007405089f700c627cc373801b1386197480188a5102a01c4009801903fe06f40db80bb211626da00ec01d002601c40b180a113ee009400d89c3133e434c06180490a3a355a00ec3330025006e03189f300e2004c05089f70032464445288a310ca208c00e89d7094a006c2a6877913ce27b4381806c803b02844fb801900ce007204cd191114e1d748824093837e402a038c07100c627ca038c0a113ee276c3738071138609bc4e8407193b6004c3968019014227dc0128071065a267c0ff8123136e0f9c02b85b513da195c821814d0ebd01c600c80a113ee276c009872d133602640a6805b0126155429c9191114a026c09189b700e2267c82180128137216400c80fd00261cb405089f7133607c431981ff133e197c05189e70b1e19043688725136e04e406e809a8147004c0ff899f040a0064012899b028e27b413289b7027248a498f9086813302844fb89db01260292009c0250142) (ReplayFast.packedGroup 4 0x15cc2b7801702d200840b484b50049005e0298017008a2ea200bc025002e48a43d34017a90e10a40f98ba880070094000835b010a01a400c80030dfa1bdc688400380321c04012800106b60214034800504760d641aa834901ae3b4c00d81ef0006096491e80168037016c96780179d46016c0028283004a4a2c6f5953d007204dc00b4019804a00045e3401784320232008c053000a08ec1388b0f00222da459b91051096207441181e7164d0046002823b161e004400b8abd004a053c195879f1495005e58780050476004402980250ab20fec55b800b204e0d8c11881af028210f40e690b3038a0d4c1c883b103b208fca1281b30882171c2748b5e80232ad45758ae1004a0cac04c400f80223b5a003c0170009000e00180510a3e00940038001000a1cac231800f059a0fd40128001005a0014028851f0e56064407d81b701fe00d4076820101e60bc400c928b245205dc8fa806e80330d341a48072800f001c00180510a3e003c009872b002e001414180750a02064402b8e9701ca00641a683491bde3a8c1578eb310d6066c15d808703aa019200cc50100ae3a5c0028283004a0b645d88ea303de178c0cd80df0161005e0008024801f00940008005000e000c23182d9001a01449de835b1bdd00360128001000a0d8c009872b0ab2)) (q (ReplayFast.packedGroup 3 0x23440088559001a25c2002c00723ca00042bb806a800300048f2800500d20212002c00123ca009400182d90e96019c18182df035e15cc2b780af1b1a04140b4953d000a2ea476a835100f209240238709045d001608f84290089000600180250002001416c81af11a2002c0078017002a03c401282cd00120a3a00ac6f70e5608ec00a82cd0012022200bc00502d208ec096400f800a016c04288fd059a147c769400b800a0a0c688805700160d9402d808f11fa50945e58d8d020a54f40178cc1191e036c04f803125c20794007400386b6000c05383490006008c0128001000a09c41ac835b18421bdc38080530322) (q (ReplayFast.packedGroup 2 0x1c0008003035e05048f288d1000a1dcc859800902d2016c2aa805f070e187431780370a7210b2004c0070002000c0d7814105b2073400486f700b9002600280070002000c0d7843d11a24794004805b179603b41b182d906a634440c983308013001400391e5000606bc0008141039a08ec859843d0ee6) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29255 : (runProg 6 (evenMask 217) (s29255,get4 s29255 0) p29255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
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
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h16 h46 h47 h62 h64 h75 h78 h79 h86 h91 h96 h106 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29255 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1065 117),(R Z4951 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),(R Z6344 u16 16),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2718,(R Z7251 u75 75),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z174 68),Z3833,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1280 121),Z5307,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2065,(R Z6702 u47 47),Z2065,Z2065⟩,⟨(R u128 Z2890 128),(R (R Z7408 u16 16) u47 47),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4248 u62 62) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1473,(R (R Z5741 u62 62) u126 126),Z1473,Z1473⟩,⟨(R Z2289 u106 106),(R Z6909 u75 75),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7586,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z717,(R (R Z4730 u62 62) u126 126),Z717,Z717⟩,⟨Z1736,Z5998,Z1736,Z1736⟩,⟨Z2495,(R Z7068 u16 16),Z2495,Z2495⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,(R Z5026 u79 79),Z1137,Z1137⟩,⟨Z1967,Z6462,Z1967,Z1967⟩,⟨(R u117 Z2741 117),(R Z7294 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,Z3882,Z225,Z225⟩,⟨Z1326,Z5405,Z1326,Z1326⟩,⟨(R u57 Z2093 57),(R (R Z6760 u46 46) u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2917 57),(R (R Z7440 u16 16) u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4506 u62 62) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1527 96),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2330,(R Z6933 u16 16),Z2330,Z2330⟩,⟨Z3102,(R Z7737 u46 46),Z3102,Z3102⟩⟩,⟨⟨Z885,(R (R Z4789 u78 78) u106 106),Z885,Z885⟩,⟨Z1791,Z6078,Z1791,Z1791⟩,⟨Z2576,Z7108,Z2576,Z2576⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨Z1177,(R Z5076 u86 86),Z1177,Z1177⟩,⟨Z2007,Z6536,Z2007,Z2007⟩,⟨(R u53 Z2760 53),(R Z7339 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z295,(R (R (R Z4042 u62 62) u78 78) u126 126),Z295,Z295⟩,⟨(R u91 (R Z1390 u75 75) 91),Z5565,(R u91 (R Z1390 u75 75) 91),(R u91 (R Z1390 u75 75) 91)⟩,⟨(R Z2210 u47 47),(R (R Z6790 u16 16) u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2938 121),(R (R Z7464 u16 16) u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4608,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1592 91),(R (R Z5833 u62 62) u126 126),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2428,Z6976,Z2428,Z2428⟩,⟨Z3263,(R Z7788 u47 47),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z958 91),(R Z4856 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1831 4),(R (R Z6176 u16 16) u75 75),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,(R Z7164 u47 47),Z2623,Z2623⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3786,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1226 96),(R (R Z5233 u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2029,Z6602,Z2029,Z2029⟩,⟨(R u53 Z2822 53),(R Z7379 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4119 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5678 u62 62) u126 126),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R Z2241 u75 75),Z6846,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u121 Z2981 121),Z7510,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z644,(R (R Z4701 u62 62) u126 126),Z644,Z644⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5867,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z7018 u46 46),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3341,(R (R Z7837 u46 46) u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4889 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R Z6294 u16 16),Z1871,Z1871⟩,⟨Z2671,(R (R Z7194 u16 16) u75 75),Z2671,Z2671⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R Z4995 u79 79),Z1077,Z1077⟩,⟨Z1937,Z6361,Z1937,Z1937⟩,⟨(R u53 Z2727 53),(R Z7259 u75 75),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3854,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1299,(R (R Z5312 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2071,(R Z6727 u46 46),Z2071,Z2071⟩,⟨Z2895,(R (R Z7419 u16 16) u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z422 65),Z4392,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1481,(R (R Z5752 u62 62) u126 126),Z1481,Z1481⟩,⟨Z2293,(R (R Z6913 u46 46) u75 75),Z2293,Z2293⟩,⟨Z3072,Z7641,Z3072,Z3072⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4742 u78 78) u79 79),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1761,(R Z6014 u46 46),Z1761,Z1761⟩,⟨(R u128 Z2499 128),(R Z7072 u16 16),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1153,(R Z5035 u79 79),Z1153,Z1153⟩,⟨Z1972,Z6471,Z1972,Z1972⟩,⟨(R u117 Z2745 117),(R Z7298 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z243,Z3886,Z243,Z243⟩,⟨Z1331,(R (R Z5410 u62 62) u126 126),Z1331,Z1331⟩,⟨(R u121 Z2125 121),Z6768,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),(R Z7445 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z506,Z4528,Z506,Z506⟩,⟨Z1568,(R (R Z5794 u62 62) u126 126),Z1568,Z1568⟩,⟨Z2342,(R Z6937 u16 16),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7744 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4797 u62 62) u78 78) u126 126),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1805,Z6094,Z1805,Z1805⟩,⟨Z2598,Z7126,Z2598,Z2598⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3759,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1181,(R (R (R Z5136 u62 62) u86 86) u126 126),Z1181,Z1181⟩,⟨Z2012,Z6549,Z2012,Z2012⟩,⟨(R u117 Z2785 117),Z7356,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z311,(R Z4080 u79 79),Z311,Z311⟩,⟨Z1394,(R (R Z5582 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2216,(R Z6803 u47 47),Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R (R Z7471 u16 16) u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4616 u62 62) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5848 u62 62) u126 126),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2433,Z6987,Z2433,Z2433⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7806,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4862 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R (R Z6218 u46 46) u75 75),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2647,(R (R Z7173 u16 16) u75 75),Z2647,Z2647⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),(R Z5270 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,(R Z6642 u47 47),Z2038,Z2038⟩,⟨(R u117 Z2836 117),(R Z7385 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4143 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1433 96),(R (R Z5703 u62 62) u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2248,(R Z6860 u47 47),Z2248,Z2248⟩,⟨(R u57 Z3001 57),Z7520,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4713 u62 62) u126 126),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u1 Z1674 1),(R (R Z5872 u62 62) u126 126),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u128 Z2483 128),(R Z7024 u47 47),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3355⟩,⟨⟨(R u68 Z1012 68),(R Z4894 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1881 53),(R Z6308 u16 16),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2692,(R (R (R Z7198 u16 16) u46 46) u75 75),Z2692,Z2692⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3680,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1093,(R Z5008 u79 79),Z1093,Z1093⟩,⟨Z1954,(R Z6390 u47 47),Z1954,Z1954⟩,⟨(R u53 Z2732 53),(R Z7263 u75 75),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3861,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1311,(R Z5376 u106 106),Z1311,Z1311⟩,⟨Z2079,Z6737,Z2079,Z2079⟩,⟨(R u128 Z2899 128),(R Z7428 u16 16),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z440,(R (R Z4415 u62 62) u126 126),Z440,Z440⟩,⟨Z1497,(R Z5774 u106 106),Z1497,Z1497⟩,⟨(R (R Z2318 u46 46) u47 47),Z6920,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3078 u64 64),(R Z7657 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4751 u78 78) u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7078 u16 16) u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3722,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1161,(R (R (R Z5049 u62 62) u79 79) u126 126),Z1161,Z1161⟩,⟨Z1976,Z6486,Z1976,Z1976⟩,⟨(R u117 Z2750 117),(R Z7302 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z254,(R Z4016 u78 78),Z254,Z254⟩,⟨Z1337,Z5416,Z1337,Z1337⟩,⟨Z2151,(R Z6780 u16 16),Z2151,Z2151⟩,⟨(R u121 Z2930 121),(R (R Z7449 u16 16) u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4581 u62 62) u106 106) u126 126),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1576 u27 27) u32 32),(R (R Z5809 u62 62) u126 126),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2347,(R Z6941 u16 16),Z2347,Z2347⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7763 u46 46) u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z916 u86 86),(R Z4843 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1815,Z6122,Z1815,Z1815⟩,⟨Z2602,Z7132,Z2602,Z2602⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1192,(R (R (R Z5181 u62 62) u86 86) u126 126),Z1192,Z1192⟩,⟨Z2021,(R Z6556 u46 46),Z2021,Z2021⟩,⟨(R u53 Z2808 53),Z7360,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4100 u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5663 u106 106),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2223,(R Z6826 u47 47),Z2223,Z2223⟩,⟨(R u57 Z2948 57),(R (R Z7480 u16 16) u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z603,Z4658,Z603,Z603⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5856,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2441,(R Z6998 u47 47),Z2441,Z2441⟩,⟨Z3317,(R Z7815 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R (R Z4866 u62 62) u78 78) u106 106) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R Z6234 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2660,(R Z7183 u75 75),Z2660,Z2660⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3809,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5282,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2053,(R Z6660 u46 46),Z2053,Z2053⟩,⟨(R u117 Z2846 117),(R Z7393 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4175 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1452,(R Z5714 u106 106),Z1452,Z1452⟩,⟨Z2259,(R Z6886 u16 16),Z2259,Z2259⟩,⟨(R u57 Z3013 57),(R Z7528 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,Z4719,Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z5962 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,(R Z7032 u46 46),Z2487,Z2487⟩,Z3373⟩,⟨⟨Z1023,(R (R (R Z4899 u62 62) u78 78) u126 126),Z1023,Z1023⟩,⟨(R u117 Z1900 117),(R Z6318 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2703,(R Z7220 u75 75),Z2703,Z2703⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R (R Z5014 u79 79) u106 106),Z1129,Z1129⟩,⟨Z1963,Z6450,Z1963,Z1963⟩,⟨(R u117 Z2737 117),(R (R Z7279 u46 46) u75 75),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3868,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1319,(R (R Z5395 u62 62) u126 126),Z1319,Z1319⟩,⟨Z2083,Z6743,Z2083,Z2083⟩,⟨(R u128 Z2903 128),(R Z7434 u16 16),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z462,Z4480,Z462,Z462⟩,⟨Z1505,(R Z5779 u106 106),Z1505,Z1505⟩,⟨Z2322,Z6927,Z2322,Z2322⟩,⟨(R u128 Z3089 128),Z7695,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4765 u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z6054,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7085,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3452⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1172,(R (R (R Z5054 u62 62) u79 79) u126 126),Z1172,Z1172⟩,⟨(R Z1998 u47 47),(R Z6520 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2754 53),Z7310,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4032 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u91 Z1376 91),(R (R Z5540 u62 62) u126 126),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2162 u46 46),(R Z6784 u16 16),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2934 121),(R Z7456 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4588 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5821 u62 62) u126 126),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6961,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R Z3237 u47 47),Z7782,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4850 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),Z6149,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2609,(R Z7141 u46 46),Z2609,Z2609⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z5192 u62 62) u86 86) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2025,Z6562,Z2025,Z2025⟩,⟨(R u53 Z2818 53),(R Z7367 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,(R (R (R Z4113 u62 62) u79 79) u126 126),Z334,Z334⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5669 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2237 u75 75),Z6842,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u57 Z2955 57),Z7501,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z615,Z4679,Z615,Z615⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5862 u62 62) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2452 u79 79),(R Z7006 u47 47),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3327,(R (R Z7827 u46 46) u47 47),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z989 4),(R Z4875 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z6256,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2666,(R (R Z7190 u16 16) u75 75),Z2666,Z2666⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3828,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5296 u62 62) u126 126),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2059,(R Z6677 u47 47),Z2059,Z2059⟩,⟨Z2878,(R Z7401 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),Z4206,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1469,(R (R Z5723 u62 62) u126 126),Z1469,Z1469⟩,⟨Z2274,(R (R Z6902 u16 16) u75 75),Z2274,Z2274⟩,⟨(R u121 Z3036 121),(R Z7562 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z4723 u62 62) u126 126),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1726,Z5982,Z1726,Z1726⟩,⟨Z2491,(R Z7053 u16 16),Z2491,Z2491⟩,Z3385⟩,⟨⟨(R u53 Z1041 53),(R (R (R (R Z4919 u62 62) u79 79) u86 86) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1909 117),(R (R Z6334 u16 16) u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2714,(R (R Z7235 u47 47) u75 75),Z2714,Z2714⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4977 u62 62) u79 79) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R u53 Z2724 53),(R (R Z7253 u46 46) u75 75),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z175,Z3835,Z175,Z175⟩,⟨Z1288,(R (R Z5308 u62 62) u126 126),Z1288,Z1288⟩,⟨Z2066,Z6715,Z2066,Z2066⟩,⟨Z2891,(R Z7411 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z404 1),Z4252,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1475,Z5744,Z1475,Z1475⟩,⟨(R Z2290 u106 106),(R Z6910 u75 75),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7593 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z719,(R (R Z4731 u62 62) u126 126),Z719,Z719⟩,⟨Z1744,Z6002,Z1744,Z1744⟩,⟨(R u128 Z2496 128),(R Z7069 u16 16),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,(R (R (R Z5027 u62 62) u79 79) u126 126),Z1141,Z1141⟩,⟨Z1968,Z6466,Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R Z7295 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,Z3883,Z228,Z228⟩,⟨Z1328,(R (R Z5406 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u57 Z2095 57),(R (R Z6761 u47 47) u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),(R (R Z7441 u16 16) u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4508 u62 62) u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z5786 u62 62) u106 106) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2332,(R Z6934 u16 16),Z2332,Z2332⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7738 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z887,(R Z4793 u78 78),Z887,Z887⟩,⟨Z1796,Z6082,Z1796,Z1796⟩,⟨Z2581,(R Z7114 u46 46),Z2581,Z2581⟩,Z3460⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3741,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1178,(R (R (R Z5086 u62 62) u86 86) u126 126),Z1178,Z1178⟩,⟨Z2008,Z6537,Z2008,Z2008⟩,⟨(R u53 Z2763 53),Z7343,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z301,(R (R (R Z4043 u62 62) u78 78) u126 126),Z301,Z301⟩,⟨(R u91 (R Z1391 u75 75) 91),(R (R Z5570 u62 62) u126 126),(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,⟨(R Z2212 u47 47),(R Z6791 u16 16),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2940 121),(R (R Z7465 u16 16) u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4609,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1597 91),(R (R Z5835 u62 62) u126 126),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,(R Z6978 u46 46),Z2429,Z2429⟩,⟨(R u128 (R u96 Z3297 96) 128),(R (R Z7791 u46 46) u47 47),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z4857 u62 62) u78 78) u126 126),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1833 4),(R Z6186 u75 75),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,(R (R Z7167 u46 46) u47 47),Z2634,Z2634⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1228 96),(R (R Z5256 u62 62) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2030,(R Z6614 u46 46),Z2030,Z2030⟩,⟨(R u117 Z2833 117),(R Z7380 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4120 u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1429 91),Z5695,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2242,(R Z6852 u46 46),Z2242,Z2242⟩,⟨(R (R Z2998 u106 106) u126 126),Z7512,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z645,(R (R Z4702 u62 62) u126 126),Z645,Z645⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5868 u62 62) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z7019 u47 47),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3351,(R (R Z7843 u46 46) u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4890 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z6298 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2677,(R (R Z7195 u16 16) u75 75),Z2677,Z2677⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1087,(R (R (R Z5000 u62 62) u79 79) u126 126),Z1087,Z1087⟩,⟨(R Z1945 u46 46),Z6362,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2728 53),(R Z7260 u75 75),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3858,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1300,(R (R Z5338 u62 62) u126 126),Z1300,Z1300⟩,⟨Z2072,(R Z6733 u16 16),Z2072,Z2072⟩,⟨(R u128 Z2896 128),(R Z7423 u16 16),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4407,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1487,Z1487⟩,⟨(R Z2294 u106 106),(R (R Z6914 u47 47) u75 75),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3073 u64 64),(R Z7648 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4747 u78 78) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1762 u106 106),(R Z6018 u47 47),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u128 Z2500 128),(R Z7073 u16 16),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,(R (R (R Z5040 u62 62) u79 79) u126 126),Z1155,Z1155⟩,⟨Z1973,Z6474,Z1973,Z1973⟩,⟨(R u117 Z2747 117),(R Z7299 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z248,Z3970,Z248,Z248⟩,⟨Z1334,Z5412,Z1334,Z1334⟩,⟨(R u121 Z2126 121),Z6774,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),(R Z7446 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4546 u62 62) u126 126),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1569,(R (R Z5800 u62 62) u126 126),Z1569,Z1569⟩,⟨Z2344,(R Z6938 u16 16),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7750 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4824 u62 62) u78 78) u126 126),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1808,(R Z6110 u16 16),Z1808,Z1808⟩,⟨Z2599,Z7128,Z2599,Z2599⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3760,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1182,(R (R (R Z5163 u62 62) u86 86) u126 126),Z1182,Z1182⟩,⟨Z2014,Z6550,Z2014,Z2014⟩,⟨(R (R Z2805 u86 86) u126 126),Z7357,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨Z317,(R (R Z4083 u79 79) u106 106),Z317,Z317⟩,⟨Z1409,Z5583,Z1409,Z1409⟩,⟨Z2217,Z6818,Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R (R Z7475 u16 16) u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4620,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1638 96),(R (R Z5850 u62 62) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2435,Z6992,Z2435,Z2435⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7809 u47 47),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4863 u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R (R Z6220 u46 46) u75 75),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2649,(R Z7176 u75 75),Z2649,Z2649⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1253 57),(R Z5274 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2040,Z6646,Z2040,Z2040⟩,⟨(R u117 Z2843 117),(R Z7388 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4148 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,(R (R Z5705 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2254,(R Z6874 u46 46),Z2254,Z2254⟩,⟨(R u57 Z3002 57),Z7522,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4714 u62 62) u126 126),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z5914,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,(R Z7027 u46 46),Z2484,Z2484⟩,Z3357⟩,⟨⟨(R u68 Z1013 68),(R Z4895 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z6309 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2693,(R (R (R Z7199 u16 16) u47 47) u75 75),Z2693,Z2693⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R (R (R Z5010 u62 62) u79 79) u126 126),Z1098,Z1098⟩,⟨Z1959,Z6394,Z1959,Z1959⟩,⟨(R u53 Z2734 53),(R (R Z7269 u47 47) u75 75),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3862,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1313,(R (R (R Z5380 u62 62) u106 106) u126 126),Z1313,Z1313⟩,⟨Z2080,Z6738,Z2080,Z2080⟩,⟨(R u128 Z2900 128),(R Z7429 u16 16),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z453,(R (R Z4416 u62 62) u126 126),Z453,Z453⟩,⟨Z1498,(R Z5775 u106 106),Z1498,Z1498⟩,⟨(R (R Z2319 u46 46) u47 47),Z6922,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u128 Z3083 128),Z7662,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4752 u78 78) u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1770,(R Z6042 u16 16),Z1770,Z1770⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7079 u16 16) u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3725,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1163,(R Z5050 u79 79),Z1163,Z1163⟩,⟨Z1977,Z6493,Z1977,Z1977⟩,⟨(R u117 Z2751 117),(R (R Z7303 u16 16) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4024 u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1338,(R (R Z5417 u62 62) u126 126),Z1338,Z1338⟩,⟨(R Z2157 u46 46),(R Z6781 u16 16),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2931 121),(R (R Z7450 u16 16) u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z546,(R (R (R Z4582 u62 62) u106 106) u126 126),Z546,Z546⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5812 u62 62) u126 126),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2376,(R (R Z6942 u16 16) u46 46),Z2376,Z2376⟩,⟨(R Z3233 u64 64),(R Z7764 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z917,(R Z4844 u78 78),Z917,Z917⟩,⟨Z1816,Z6126,Z1816,Z1816⟩,⟨Z2605,(R Z7133 u46 46),Z2605,Z2605⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3775,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5185 u62 62) u86 86) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2022,(R Z6557 u47 47),Z2022,Z2022⟩,⟨(R u53 Z2809 53),Z7364,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z330,(R Z4103 u79 79),Z330,Z330⟩,⟨(R Z1418 u27 27),(R Z5665 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2226,Z6829,Z2226,Z2226⟩,⟨(R u57 Z2949 57),(R (R (R Z7483 u16 16) u46 46) u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z609,(R (R Z4666 u62 62) u126 126),Z609,Z609⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5858 u62 62) u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2444,Z7003,Z2444,Z2444⟩,⟨Z3319,(R Z7819 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z984 4),(R Z4869 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z6246,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2661,(R (R Z7184 u46 46) u75 75),Z2661,Z2661⟩,Z3557⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1268 121),(R (R Z5283 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2055,(R Z6662 u47 47),Z2055,Z2055⟩,⟨(R u117 Z2847 117),(R Z7398 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4182 u62 62) u86 86) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1455,(R (R (R Z5715 u62 62) u106 106) u126 126),Z1455,Z1455⟩,⟨Z2264,Z6889,Z2264,Z2264⟩,⟨(R u121 Z3027 121),Z7529,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z658,Z4720,Z658,Z658⟩,⟨Z1706,Z5966,Z1706,Z1706⟩,⟨(R u128 Z2488 128),(R (R Z7038 u16 16) u75 75),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3375⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z4901 u62 62) u78 78) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),(R Z6322 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2706,(R (R Z7224 u47 47) u75 75),Z2706,Z2706⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1132,(R (R Z5018 u79 79) u106 106),Z1132,Z1132⟩,⟨Z1964,Z6453,Z1964,Z1964⟩,⟨(R u117 Z2738 117),(R (R Z7280 u47 47) u75 75),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3875,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1320,(R (R Z5401 u62 62) u126 126),Z1320,Z1320⟩,⟨(R u57 Z2086 57),(R Z6744 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2904,(R Z7435 u16 16),Z2904,Z2904⟩⟩,⟨⟨Z469,Z4486,Z469,Z469⟩,⟨Z1506,(R Z5780 u106 106),Z1506,Z1506⟩,⟨Z2323,(R Z6928 u46 46),Z2323,Z2323⟩,⟨(R u128 Z3090 128),(R Z7723 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4766 u62 62) u78 78) u86 86) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6058,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7087,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3454⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1174,(R Z5055 u79 79),Z1174,Z1174⟩,⟨(R Z2001 u47 47),(R Z6522 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2756 53),(R Z7328 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,(R Z4035 u78 78),Z281,Z281⟩,⟨(R u91 Z1385 91),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2189,(R Z6787 u16 16),Z2189,Z2189⟩,⟨(R u121 Z2935 121),(R (R Z7457 u16 16) u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4600,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5826 u62 62) u126 126),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z6967 u46 46),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u128 Z3243 128),(R Z7783 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4853 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),(R Z6154 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2610,(R Z7142 u47 47),Z2610,Z2610⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3782,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 Z1213 96),(R Z5198 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2026,Z6581,Z2026,Z2026⟩,⟨(R u53 Z2819 53),Z7368,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4114 u62 62) u79 79) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1424 91),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2238 u75 75),Z6843,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u57 Z2956 57),Z7502,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z620,Z4683,Z620,Z620⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5863,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2453 u79 79),Z7007,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3331,(R Z7833 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4881 u62 62) u78 78) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R Z6278 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2667,(R (R Z7191 u16 16) u75 75),Z2667,Z2667⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3829,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5301 u62 62) u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2061,(R Z6678 u47 47),Z2061,Z2061⟩,⟨(R Z2880 u64 64),(R Z7402 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,Z4220,Z387,Z387⟩,⟨Z1470,(R (R Z5730 u62 62) u126 126),Z1470,Z1470⟩,⟨Z2275,(R Z6905 u75 75),Z2275,Z2275⟩,⟨(R u121 Z3037 121),(R Z7564 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4724 u62 62) u126 126),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1729,Z5986,Z1729,Z1729⟩,⟨(R u128 Z2492 128),Z7057,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3386⟩,⟨⟨(R u53 Z1043 53),(R Z4923 u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1911 117),(R (R Z6336 u16 16) u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2715,(R Z7238 u75 75),Z2715,Z2715⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1069 117),(R Z4978 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1928,Z6354,Z1928,Z1928⟩,⟨(R u53 Z2725 53),(R (R Z7254 u47 47) u75 75),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3837,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1289,Z5309,Z1289,Z1289⟩,⟨Z2068,(R Z6716 u16 16),Z2068,Z2068⟩,⟨(R u128 Z2893 128),(R Z7413 u16 16),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4306 u62 62) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1476,(R (R Z5748 u62 62) u126 126),Z1476,Z1476⟩,⟨(R Z2291 u106 106),(R Z6911 u75 75),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,(R Z7619 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z722,(R (R Z4732 u62 62) u126 126),Z722,Z722⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨(R u128 Z2497 128),(R Z7070 u16 16),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1151,(R Z5028 u79 79),Z1151,Z1151⟩,⟨Z1970,Z6469,Z1970,Z1970⟩,⟨(R u117 Z2743 117),(R Z7296 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z237,Z3884,Z237,Z237⟩,⟨Z1329,Z5408,Z1329,Z1329⟩,⟨(R u121 Z2121 121),(R Z6764 u16 16),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),(R Z7442 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4512,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1553,(R Z5787 u106 106),Z1553,Z1553⟩,⟨Z2334,(R Z6935 u16 16),Z2334,Z2334⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7739,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z888,(R Z4794 u78 78),Z888,Z888⟩,⟨Z1802,(R Z6086 u46 46),Z1802,Z1802⟩,⟨Z2582,Z7118,Z2582,Z2582⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3756,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1179,(R (R (R Z5113 u62 62) u86 86) u126 126),Z1179,Z1179⟩,⟨Z2010,Z6541,Z2010,Z2010⟩,⟨(R u117 Z2780 117),(R Z7349 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z302,(R (R (R Z4044 u62 62) u78 78) u126 126),Z302,Z302⟩,⟨(R u91 (R Z1392 u75 75) 91),(R (R Z5575 u62 62) u126 126),(R u91 (R Z1392 u75 75) 91),(R u91 (R Z1392 u75 75) 91)⟩,⟨(R Z2214 u47 47),Z6796,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2941 121),(R Z7468 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4612,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1634 96),(R (R Z5837 u62 62) u126 126),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2430,Z6982,Z2430,Z2430⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7803,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z966,(R (R Z4859 u78 78) u106 106),Z966,Z966⟩,⟨(R u4 Z1834 4),(R Z6193 u75 75),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,(R Z7168 u46 46),Z2635,Z2635⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1231 u86 86),(R (R Z5266 u62 62) u126 126),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2032,Z6634,Z2032,Z2032⟩,⟨(R u117 Z2834 117),Z7383,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4127 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1431 96),(R (R Z5696 u62 62) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2243,(R Z6853 u47 47),Z2243,Z2243⟩,⟨Z2999,Z7517,Z2999,Z2999⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4704 u62 62) u126 126),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1653 96),(R (R Z5869 u62 62) u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z7020,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3352,(R Z7844 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4891 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1877 53),(R Z6302 u16 16),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2684,(R (R Z7196 u16 16) u75 75),Z2684,Z2684⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,(R Z5001 u79 79),Z1088,Z1088⟩,⟨(R Z1948 u46 46),Z6374,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2729 53),(R (R Z7261 u46 46) u75 75),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3859,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1302,(R (R Z5361 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2077,Z6735,Z2077,Z2077⟩,⟨Z2897,(R Z7424 u16 16),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4413 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1495,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1495,Z1495⟩,⟨Z2295,(R Z6915 u75 75),Z2295,Z2295⟩,⟨(R Z3074 u64 64),(R Z7649 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4749 u62 62) u78 78) u79 79) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),Z6022,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2502,(R Z7076 u16 16),Z2502,Z2502⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1158,(R (R (R Z5045 u62 62) u79 79) u126 126),Z1158,Z1158⟩,⟨Z1974,(R Z6478 u46 46),Z1974,Z1974⟩,⟨(R u117 Z2748 117),(R Z7300 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z250,(R Z4004 u78 78),Z250,Z250⟩,⟨Z1335,(R (R Z5413 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u121 Z2128 121),(R Z6775 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R Z7447 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z515,(R (R Z4548 u62 62) u126 126),Z515,Z515⟩,⟨Z1573,Z5802,Z1573,Z1573⟩,⟨Z2345,(R Z6939 u16 16),Z2345,Z2345⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7755 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z914,(R Z4825 u78 78),Z914,Z914⟩,⟨Z1813,(R Z6112 u16 16),Z1813,Z1813⟩,⟨Z2600,Z7129,Z2600,Z2600⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3761,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1186,(R (R (R Z5170 u62 62) u86 86) u126 126),Z1186,Z1186⟩,⟨Z2016,(R Z6553 u46 46),Z2016,Z2016⟩,⟨Z2806,(R Z7358 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z323,(R (R Z4084 u79 79) u106 106),Z323,Z323⟩,⟨Z1410,(R (R Z5584 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2220,Z6819,Z2220,Z2220⟩,⟨(R u121 Z2945 121),(R (R Z7476 u16 16) u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z599,(R (R Z4642 u62 62) u126 126),Z599,Z599⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5852 u62 62) u126 126),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2438,Z6995,Z2438,Z2438⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7810,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4864 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R (R Z6222 u47 47) u75 75),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2658,(R Z7178 u75 75),Z2658,Z2658⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z5275 u62 62) u106 106) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2044,Z6654,Z2044,Z2044⟩,⟨(R u117 Z2844 117),(R Z7389 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4167 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1448,(R (R Z5707 u62 62) u126 126),Z1448,Z1448⟩,⟨Z2256,(R Z6875 u47 47),Z2256,Z2256⟩,⟨(R u57 Z3010 57),Z7526,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4715 u62 62) u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1694 65),Z5954,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,(R Z7028 u47 47),Z2485,Z2485⟩,Z3359⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z4896 u62 62) u78 78) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),(R Z6310 u16 16),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2694,(R (R Z7200 u16 16) u75 75),Z2694,Z2694⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R Z5011 u79 79),Z1100,Z1100⟩,⟨Z1961,Z6409,Z1961,Z1961⟩,⟨(R u53 Z2735 53),(R (R Z7274 u46 46) u75 75),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3863,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1314,(R Z5381 u106 106),Z1314,Z1314⟩,⟨Z2081,Z6739,Z2081,Z2081⟩,⟨Z2901,(R (R Z7430 u16 16) u46 46),Z2901,Z2901⟩⟩,⟨⟨Z459,Z4472,Z459,Z459⟩,⟨Z1499,(R Z5776 u106 106),Z1499,Z1499⟩,⟨(R Z2320 u46 46),Z6923,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3084 128),Z7673,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4757 u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z6046,Z1773,Z1773⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7080 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3726,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1165,(R (R (R Z5052 u62 62) u79 79) u126 126),Z1165,Z1165⟩,⟨Z1978,Z6494,Z1978,Z1978⟩,⟨(R u117 Z2752 117),(R (R Z7304 u16 16) u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4027 u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1339,(R (R Z5530 u62 62) u126 126),Z1339,Z1339⟩,⟨(R Z2159 u46 46),(R Z6782 u16 16),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2932 121),(R Z7451 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4583 u62 62) u106 106) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1581 96),(R (R Z5814 u62 62) u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6943 u16 16) u47 47),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7778 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z924,(R Z4846 u78 78),Z924,Z924⟩,⟨Z1817,Z6129,Z1817,Z1817⟩,⟨Z2607,(R Z7134 u47 47),Z2607,Z2607⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3776,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1206 u32 32),(R (R (R Z5188 u62 62) u86 86) u126 126),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2023,(R Z6558 u47 47),Z2023,Z2023⟩,⟨(R u53 Z2810 53),Z7365,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4104 u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5666 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2232,(R Z6835 u46 46),Z2232,Z2232⟩,⟨(R u57 Z2950 57),(R (R Z7484 u16 16) u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z612,(R (R Z4668 u62 62) u126 126),Z612,Z612⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5860 u62 62) u126 126),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2450 u79 79),Z7004,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3323,(R Z7820 u47 47),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z986 4),(R Z4873 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z6253,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2663,(R (R Z7185 u47 47) u75 75),Z2663,Z2663⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3826,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),(R (R Z5290 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2056,Z6666,Z2056,Z2056⟩,⟨(R u117 Z2848 117),(R Z7399 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4184 u62 62) u86 86) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1461,Z5718,Z1461,Z1461⟩,⟨Z2267,Z6891,Z2267,Z2267⟩,⟨(R u121 Z3028 121),(R Z7536 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z660,(R (R Z4721 u62 62) u126 126),Z660,Z660⟩,⟨Z1712,(R Z5970 u16 16),Z1712,Z1712⟩,⟨Z2489,(R Z7043 u75 75),Z2489,Z2489⟩,Z3382⟩,⟨⟨(R u53 Z1032 53),(R Z4902 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1905 117),(R Z6326 u16 16),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2707,(R Z7228 u75 75),Z2707,Z2707⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,(R (R (R (R Z5019 u62 62) u79 79) u106 106) u126 126),Z1134,Z1134⟩,⟨Z1965,Z6454,Z1965,Z1965⟩,⟨(R u117 Z2739 117),(R (R (R Z7287 u46 46) u47 47) u75 75),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3880,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1322,Z5403,Z1322,Z1322⟩,⟨(R u57 Z2089 57),(R Z6745 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2905 128),(R Z7438 u16 16),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4491,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1508,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1508,Z1508⟩,⟨Z2325,(R Z6929 u47 47),Z2325,Z2325⟩,⟨(R u128 Z3095 128),(R Z7728 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z864,(R (R Z4767 u78 78) u86 86),Z864,Z864⟩,⟨Z1788,Z6061,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7091 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3455⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1175,(R (R (R Z5056 u62 62) u79 79) u126 126),Z1175,Z1175⟩,⟨(R Z2003 u47 47),Z6526,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2757 53),Z7333,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z289,(R Z4040 u78 78),Z289,Z289⟩,⟨(R u91 (R Z1388 u75 75) 91),(R (R Z5557 u62 62) u126 126),(R u91 (R Z1388 u75 75) 91),(R u91 (R Z1388 u75 75) 91)⟩,⟨Z2191,(R Z6788 u16 16),Z2191,Z2191⟩,⟨(R u121 Z2936 121),(R (R Z7458 u16 16) u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4604,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1588 96),Z5829,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6972,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u128 Z3245 128),(R Z7784 u47 47),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4854 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1827 4),Z6162,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2611,(R Z7159 u46 46),Z2611,Z2611⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3783,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1216 96),(R (R Z5206 u62 62) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2027,(R Z6588 u46 46),Z2027,Z2027⟩,⟨(R u53 Z2820 53),Z7372,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4115 u62 62) u79 79) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5675,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2239 u75 75),(R Z6844 u46 46),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u121 Z2974 121),Z7507,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z621,(R (R Z4686 u62 62) u126 126),Z621,Z621⟩,⟨(R u96 Z1649 96),(R (R Z5864 u62 62) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,Z7009,Z2454,Z2454⟩,⟨Z3337,(R Z7834 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z999 68),(R Z4882 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R Z6280 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2668,(R (R Z7192 u16 16) u75 75),Z2668,Z2668⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3830,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5303,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2062,(R (R Z6690 u46 46) u47 47),Z2062,Z2062⟩,⟨(R Z2881 u64 64),(R Z7406 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4239,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1471,(R (R Z5736 u62 62) u126 126),Z1471,Z1471⟩,⟨Z2276,(R Z6906 u75 75),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7567,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4728,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1734,Z5989,Z1734,Z1734⟩,⟨Z2493,(R Z7064 u46 46),Z2493,Z2493⟩,Z3390⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z4935 u62 62) u79 79) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),(R (R Z6338 u16 16) u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2716,(R (R Z7245 u47 47) u75 75),Z2716,Z2716⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1070 u86 86),(R Z4991 u79 79),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1931,Z6358,Z1931,Z1931⟩,⟨(R u53 Z2726 53),(R Z7255 u75 75),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3840,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1291,(R (R Z5310 u62 62) u126 126),Z1291,Z1291⟩,⟨Z2070,Z6721,Z2070,Z2070⟩,⟨(R u128 Z2894 128),(R Z7418 u16 16),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4308 u62 62) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1479,(R (R Z5750 u62 62) u126 126),Z1479,Z1479⟩,⟨(R Z2292 u106 106),(R Z6912 u75 75),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3062,Z7633,Z3062,Z3062⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R (R (R Z4741 u78 78) u79 79) u106 106),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R Z1760 u106 106),Z6010,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2498,(R Z7071 u16 16),Z2498,Z2498⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1152,(R (R (R Z5034 u62 62) u79 79) u126 126),Z1152,Z1152⟩,⟨Z1971,Z6470,Z1971,Z1971⟩,⟨(R u117 Z2744 117),(R Z7297 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z238,Z3885,Z238,Z238⟩,⟨Z1330,Z5409,Z1330,Z1330⟩,⟨(R u121 Z2123 121),Z6766,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R Z7444 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z500,Z4520,Z500,Z500⟩,⟨Z1567,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1567,Z1567⟩,⟨Z2336,(R Z6936 u16 16),Z2336,Z2336⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7743,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z899,(R Z4795 u78 78),Z899,Z899⟩,⟨Z1803,(R Z6088 u46 46),Z1803,Z1803⟩,⟨Z2585,(R Z7124 u46 46),Z2585,Z2585⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3758,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1180,(R Z5114 u86 86),Z1180,Z1180⟩,⟨Z2011,Z6545,Z2011,Z2011⟩,⟨(R u117 Z2782 117),Z7353,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z303,(R Z4076 u79 79),Z303,Z303⟩,⟨(R u91 (R Z1393 u75 75) 91),(R (R Z5579 u62 62) u126 126),(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩,⟨(R Z2215 u47 47),Z6801,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2942 121),(R (R Z7470 u16 16) u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4614 u62 62) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1635 96),(R (R Z5845 u62 62) u126 126),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2432,Z6985,Z2432,Z2432⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7804 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z970,(R (R Z4861 u78 78) u106 106),Z970,Z970⟩,⟨(R u4 Z1836 4),(R Z6206 u75 75),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,(R Z7170 u47 47),Z2639,Z2639⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1235,(R Z5268 u106 106),Z1235,Z1235⟩,⟨Z2033,(R Z6638 u46 46),Z2033,Z2033⟩,⟨(R u117 Z2835 117),(R Z7384 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4142 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1432 96),(R (R Z5700 u62 62) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2245,Z6858,Z2245,Z2245⟩,⟨(R u57 Z3000 57),(R Z7518 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4708,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5871 u62 62) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,(R Z7023 u46 46),Z2481,Z2481⟩,Z3353⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4892 u62 62) u78 78) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R Z6306 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2690,(R (R Z7197 u16 16) u75 75),Z2690,Z2690⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1090,(R Z5005 u79 79),Z1090,Z1090⟩,⟨Z1952,(R Z6386 u46 46),Z1952,Z1952⟩,⟨(R u53 Z2731 53),(R (R Z7262 u47 47) u75 75),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3860,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1305,(R (R Z5371 u62 62) u126 126),Z1305,Z1305⟩,⟨Z2078,Z6736,Z2078,Z2078⟩,⟨Z2898,(R Z7425 u16 16),Z2898,Z2898⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4414 u62 62) u126 126),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1496,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1496,Z1496⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6917 u16 16),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3075 u64 64),Z7650,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4750 u78 78) u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u106 106),Z6030,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7077 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,(R Z5048 u79 79),Z1160,Z1160⟩,⟨Z1975,(R Z6480 u46 46),Z1975,Z1975⟩,⟨(R u117 Z2749 117),(R Z7301 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z251,(R Z4008 u78 78),Z251,Z251⟩,⟨Z1336,(R (R Z5415 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2138,(R Z6779 u16 16),Z2138,Z2138⟩,⟨(R u57 Z2929 57),(R Z7448 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4552,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5805 u62 62) u126 126),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2346,(R Z6940 u16 16),Z2346,Z2346⟩,⟨Z3211,(R Z7759 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4839 u78 78) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1814,Z6114,Z1814,Z1814⟩,⟨Z2601,Z7131,Z2601,Z2601⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1189,(R (R (R Z5176 u62 62) u86 86) u126 126),Z1189,Z1189⟩,⟨Z2018,(R Z6554 u46 46),Z2018,Z2018⟩,⟨(R u53 Z2807 53),(R Z7359 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4087 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5586 u62 62) u126 126),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2221,(R Z6825 u46 46),Z2221,Z2221⟩,⟨Z2946,(R (R Z7479 u16 16) u46 46),Z2946,Z2946⟩⟩,⟨⟨Z602,Z4648,Z602,Z602⟩,⟨(R u96 Z1640 96),(R (R Z5855 u62 62) u126 126),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2439,(R Z6997 u46 46),Z2439,Z2439⟩,⟨(R u128 (R Z3311 u126 126) 128),(R (R Z7812 u46 46) u47 47),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4865 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R (R Z6224 u47 47) u75 75),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2659,(R Z7182 u75 75),Z2659,Z2659⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3808,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1256 u27 27),Z5281,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2052,(R Z6658 u46 46),Z2052,Z2052⟩,⟨(R u117 Z2845 117),(R (R Z7392 u46 46) u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4171 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1450,(R Z5708 u106 106),Z1450,Z1450⟩,⟨Z2258,(R (R Z6878 u46 46) u47 47),Z2258,Z2258⟩,⟨(R u57 Z3011 57),(R Z7527 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4716 u62 62) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1698 65),Z5958,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2486 128),(R (R Z7031 u46 46) u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3372⟩,⟨⟨(R u68 Z1016 68),(R Z4898 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),(R Z6312 u16 16),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2697,(R (R Z7212 u47 47) u75 75),Z2697,Z2697⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R (R Z5012 u79 79) u106 106),Z1101,Z1101⟩,⟨Z1962,Z6418,Z1962,Z1962⟩,⟨(R u53 Z2736 53),(R (R Z7275 u47 47) u75 75),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3866,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1316,Z5387,Z1316,Z1316⟩,⟨Z2082,Z6740,Z2082,Z2082⟩,⟨(R u128 Z2902 128),(R (R Z7431 u16 16) u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z461,(R Z4474 u106 106),Z461,Z461⟩,⟨Z1500,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1500,Z1500⟩,⟨(R Z2321 u47 47),Z6926,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3086,(R Z7693 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4763 u78 78) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z6050,Z1779,Z1779⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7083,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3727,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1167,(R Z5053 u79 79),Z1167,Z1167⟩,⟨Z1984,(R Z6518 u46 46),Z1984,Z1984⟩,⟨Z2753,(R Z7305 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4028 u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1340,Z5538,Z1340,Z1340⟩,⟨Z2160,(R Z6783 u16 16),Z2160,Z2160⟩,⟨(R u121 Z2933 121),(R Z7455 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1583 96),(R (R Z5816 u62 62) u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6944 u16 16),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7779 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z930,(R (R (R Z4847 u62 62) u78 78) u126 126),Z930,Z930⟩,⟨Z1818,Z6130,Z1818,Z1818⟩,⟨Z2608,Z7135,Z2608,Z2608⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3778,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z5190 u62 62) u86 86) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2024,Z6561,Z2024,Z2024⟩,⟨(R u53 Z2817 53),(R Z7366 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4111 u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1420 u32 32),(R Z5667 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2236,Z6839,Z2236,Z2236⟩,⟨(R u57 Z2954 57),(R (R Z7486 u16 16) u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z614,Z4672,Z614,Z614⟩,⟨(R u96 Z1646 96),Z5861,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2451 u79 79),(R Z7005 u46 46),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3325,(R Z7824 u47 47),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4874 u62 62) u78 78) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z6254,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2665,(R Z7186 u75 75),Z2665,Z2665⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3827,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),Z5294,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2058,(R Z6674 u46 46),Z2058,Z2058⟩,⟨Z2859,(R Z7400 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),(R Z4187 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1464,Z5722,Z1464,Z1464⟩,⟨Z2273,(R Z6898 u47 47),Z2273,Z2273⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7558 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z669,(R (R Z4722 u62 62) u126 126),Z669,Z669⟩,⟨Z1720,Z5974,Z1720,Z1720⟩,⟨(R u128 Z2490 128),(R (R Z7050 u47 47) u75 75),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3384⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z4903 u62 62) u78 78) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),(R Z6330 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2713,(R Z7229 u75 75),Z2713,Z2713⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1135,(R (R Z5020 u79 79) u106 106),Z1135,Z1135⟩,⟨Z1966,Z6461,Z1966,Z1966⟩,⟨(R u117 Z2740 117),(R (R Z7290 u47 47) u75 75),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3881,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1325,Z5404,Z1325,Z1325⟩,⟨(R u57 Z2091 57),(R Z6754 u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2908,(R Z7439 u16 16),Z2908,Z2908⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4499,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1517,(R Z5783 u106 106),Z1517,Z1517⟩,⟨Z2328,Z6930,Z2328,Z2328⟩,⟨(R u128 Z3097 128),Z7735,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z882,(R (R (R Z4782 u62 62) u78 78) u126 126),Z882,Z882⟩,⟨Z1789,Z6062,Z1789,Z1789⟩,⟨Z2560,Z7107,Z2560,Z2560⟩,Z3456⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1176,(R (R (R Z5071 u62 62) u86 86) u126 126),Z1176,Z1176⟩,⟨Z2005,Z6533,Z2005,Z2005⟩,⟨(R u53 Z2759 53),Z7334,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z291,(R (R (R Z4041 u62 62) u78 78) u126 126),Z291,Z291⟩,⟨(R u91 Z1389 91),(R (R Z5564 u62 62) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2198,(R (R Z6789 u16 16) u46 46),Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R Z7459 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4607,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1590 91),(R (R Z5830 u62 62) u126 126),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6973,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u128 Z3247 128),(R Z7787 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4855 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),(R (R Z6174 u16 16) u75 75),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,(R Z7163 u46 46),Z2613,Z2613⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3784,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u96 Z1217 96),Z5227,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2028,Z6594,Z2028,Z2028⟩,⟨(R u53 Z2821 53),(R Z7373 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4116 u62 62) u79 79) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5677,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2240 u75 75),(R Z6845 u47 47),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u121 Z2976 121),(R Z7509 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z624,(R (R Z4688 u62 62) u126 126),Z624,Z624⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5866 u62 62) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7014,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3339,Z7835,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4887 u62 62) u78 78) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z6286,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2670,(R (R Z7193 u16 16) u75 75),Z2670,Z2670⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3831,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),(R (R Z5305 u62 62) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2064,(R Z6694 u46 46),Z2064,Z2064⟩,⟨(R Z2883 u64 64),(R (R Z7407 u16 16) u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4246 u62 62) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1472,Z5740,Z1472,Z1472⟩,⟨Z2278,(R Z6907 u75 75),Z2278,Z2278⟩,⟨(R u121 Z3039 121),Z7576,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z716,(R (R Z4729 u62 62) u126 126),Z716,Z716⟩,⟨Z1735,Z5990,Z1735,Z1735⟩,⟨(R u128 Z2494 128),(R Z7065 u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3412⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z4950 u62 62) u79 79) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R Z6342 u16 16),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2717,(R Z7248 u75 75),Z2717,Z2717⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29255 ok29255)
