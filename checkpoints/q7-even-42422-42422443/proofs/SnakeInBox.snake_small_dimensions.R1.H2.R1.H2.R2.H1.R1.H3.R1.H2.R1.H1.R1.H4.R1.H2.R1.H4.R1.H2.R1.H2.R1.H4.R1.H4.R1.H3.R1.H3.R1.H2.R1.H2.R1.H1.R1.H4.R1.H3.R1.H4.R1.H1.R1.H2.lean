import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s31995 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342681) (lf 90117) (lf 90117)) (node (lf 125906229469349) (lf 1135024762163740716) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197967) (lf 140754333892628) (lf 13893197967) (lf 13893197967)) (node (lf 7584211047) (lf 6789194535126662774806) (lf 7584211047) (lf 7584211047))) (node (node (lf 1646745) (lf 98964972404780) (lf 1646745) (lf 1646745)) (node (lf 855780697633505422) (lf 8043708259921224646714) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 118211661586583) (lf 103365233893414) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 7305739405685070168100) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182836929063844724740) (lf 1135009369605242938) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437260579666500304918) (lf 9372081009808703979598) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 14967070927) (lf 124809469526084) (lf 14967070927) (lf 14967070927)) (node (lf 9335178535360133824700) (lf 140750240579646) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684894357) (lf 1144037459715145824) (lf 12684894357) (lf 12684894357)) (node (lf 56630687948871) (lf 9372081019704308629600) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 6493974567954688507918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277089))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 1144039658134208556) (lf 3825541159) (lf 3825541159)) (node (lf 16174932113) (lf 140752723296278) (lf 16174932113) (lf 16174932113)) (node (lf 1974385) (lf 6493974574551758274586) (lf 1974385) (lf 1974385))) (node (node (lf 1206988890464952324) (lf 123154362794028) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 131953274978448) (lf 8486466146488078221370) (lf 131953274978448) (lf 131953274978448)) (node (lf 103971162662587912732344344) (lf 1022425978875985968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023639) (lf 1153030367398641702) (lf 2023639) (lf 2023639))) (node (node (lf 1677910037) (lf 1144027564110495822) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 1135030259721961556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345490653) (lf 140752723869788) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249067233) (lf 999920076306743358) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805797007) (lf 1144046255204073477) (lf 10805797007) (lf 10805797007)) (node (lf 7047028807) (lf 1022401787203895308) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 140750105985038) (lf 132506789404841) (lf 132506789404841)) (lf 3309873))) (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 8043708256622689763380) (lf 15637815465) (lf 15637815465)) (node (lf 14698569923) (lf 1022408385615937568) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 7305703374689027883040) (lf 974965) (lf 974965))) (node (node (lf 2214731789) (lf 927840488210939956) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 9371972912422530613306) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350227) (lf 124809469427768) (lf 122610379350227) (lf 122610379350227)) (node (lf 17248887001) (lf 7969849220534656024624) (lf 17248887001) (lf 17248887001))) (node (node (lf 14563877013) (lf 139646903238740) (lf 14563877013) (lf 14563877013)) (node (lf 1040447) (lf 9298167937122211463254) (lf 1040447) (lf 1040447)) (node (lf 843875) (lf 6493974566855176880140) (lf 843875) (lf 843875)) (lf 3260681)) (node (node (lf 14966513807) (lf 1135006070465789996) (lf 14966513807) (lf 14966513807)) (node (lf 6107553867) (lf 1022399588314824718) (lf 6107553867) (lf 6107553867)) (node (lf 811083) (lf 1153009475469443092) (lf 811083) (lf 811083)) (lf 3408193))) (node (node (node (lf 335897) (lf 3391869) (lf 335897) (lf 335897)) (node (lf 11068532859376786292748) (lf 8855419039062914973748) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726246480931749908) (lf 140754333990944) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056439) (lf 8117423164328507850784) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 1144013269854748677) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 9371909873022863589454) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810651) (lf 15235530940) (lf 1810651) (lf 1810651)) (node (lf 2089211) (lf 7969849224932702535736) (lf 2089211) (lf 2089211))) (node (node (lf 14698373275) (lf 1135026961187028997) (lf 14698373275) (lf 14698373275)) (node (lf 13624713411) (lf 9298185953719744233562) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 8560117989505461846028) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293461)) (node (node (lf 2617548835) (lf 1080977167783411756) (lf 2617548835) (lf 2617548835)) (node (lf 1941701) (lf 1022399588717477908) (lf 1941701) (lf 1941701)) (node (lf 2056363) (lf 999900282278576148) (lf 2056363) (lf 2056363)) (lf 3342663)))) (node (node (node (node (lf 548871) (lf 3473755) (lf 548871) (lf 548871)) (node (lf 1026919682161262724) (lf 1035947767908483116) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14966972559) (lf 1022407285433204758) (lf 14966972559) (lf 14966972559)) (node (lf 7449927759) (lf 999895884366217238) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812045835) (lf 102263641554988) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176731336846) (lf 9298086856935755857978) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9076798002144061571270) (lf 1022425978204897318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549861) (lf 1153025969217847332) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876947) (lf 1144016568994218042) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 1035945568885194836) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 1022435875957178438) (lf 17114587351) (lf 17114587351)) (node (lf 1720444884832141374) (lf 140750777450566) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14832607393) (lf 1135032459349426276) (lf 14832607393) (lf 14832607393)) (node (lf 118210990497987) (lf 9372026978707803340900) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 1153009475066789902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1135039055815114796) (lf 7046766629) (lf 7046766629)) (node (lf 1843345) (lf 1022413882771505178) (lf 1843345) (lf 1843345)) (node (lf 1657386792662138928) (lf 1153018271965249562) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1215980696489771014) (lf 125353386082348) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3557187619) (lf 8265123232001670463546) (lf 3557187619) (lf 3557187619)) (node (lf 15101272279) (lf 1044959919931719728) (lf 15101272279) (lf 15101272279)) (node (lf 17249001705) (lf 8117396151526836600880) (lf 17249001705) (lf 17249001705))) (node (node (lf 2214797333) (lf 123154362794068) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029082) (lf 1144039658134208596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821471) (lf 140753059471464) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124345056) (lf 1153030369411907652) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 12819112087) (lf 1144052852273938437) (lf 12819112087) (lf 12819112087)) (node (lf 13490512069) (lf 1022413881831981068) (lf 13490512069) (lf 13490512069)) (node (lf 15638241449) (lf 1153040261392826382) (lf 15638241449) (lf 15638241449)) (lf 3473717))) (node (node (node (lf 319495) (lf 3539313) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 9371873829932193398836) (lf 3959791659) (lf 3959791659)) (node (lf 51132995625029) (lf 124807187529760) (lf 51132995625029) (lf 51132995625029)) (node (lf 974947) (lf 1153018272367902752) (lf 974947) (lf 974947))) (node (node (lf 10805715087) (lf 981883683739484212) (lf 10805715087) (lf 10805715087)) (node (lf 93091568007182266614972436) (lf 9298239979323086733370) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956933029675162) (lf 104466221916222) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153056760913527000) (lf 1153029268558086192) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 7969822190145161576596) (lf 1008923973335646294) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325179) (lf 8855473100950141190230) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 1153009474932572172) (lf 1892579) (lf 1892579)) (lf 3195149)) (node (node (lf 999887088542466190) (lf 963872580610506796) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1695947) (lf 1022413881966198798) (lf 1695947) (lf 1695947)) (node (lf 109412288176133264657432618) (lf 1153011674492731412) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3547567))) (node (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (node (lf 12819243179) (lf 8855446060660679245876) (lf 12819243179) (lf 12819243179)) (node (lf 12618104419557713788950) (lf 103365099675684) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056419) (lf 8560172043696106668064) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 927843786880041018) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 9371927887421373104206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980386013) (lf 17181728956) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366109) (lf 1153025970560024632) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 1144034161046044762) (lf 14698373275) (lf 14698373275)) (node (lf 8338874188302428700867) (lf 9371981937213971415130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1153025967607234572) (lf 1892455) (lf 1892455)) (lf 3227927)) (node (node (lf 11476983971) (lf 119852807913516) (lf 11476983971) (lf 11476983971)) (node (lf 1941645) (lf 1022408384810631188) (lf 1941645) (lf 1941645)) (node (lf 8389533805) (lf 972880883537870868) (lf 8389533805) (lf 8389533805)) (lf 3490127)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 10847144904496058220550) (lf 1026943867054456876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092016033906830) (lf 103364160151574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 855787293360242710) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 8926167084) (lf 2885902347) (lf 2885902347)) (node (lf 62125695672361) (lf 1008908577555513402) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061472918) (lf 140752723427366) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 1153042461892509732) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 1008919575289135182) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 1026940568519524436) (lf 12416622745) (lf 12416622745)) (node (lf 53332555800609) (lf 140752723689542) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304358756543) (lf 122060556173404) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14832607373) (lf 1144039658738401380) (lf 14832607373) (lf 14832607373)) (node (lf 127008023109831) (lf 9372081023002843512934) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 846773496498749454) (lf 62129454243881) (lf 62129454243881)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 837768492375031860) (lf 11342766245) (lf 11342766245)) (node (lf 1080987069697294480) (lf 1022424877887946778) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 17248952557) (lf 1153030366593335322) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892722831) (lf 138547391594540) (lf 13892722831) (lf 13892722831)) (node (lf 3959840787) (lf 9371927876426256826426) (lf 3959840787) (lf 3959840787)) (node (lf 15101272217) (lf 140754334122032) (lf 15101272217) (lf 15101272217)) (node (lf 16577798329) (lf 855787295105073200) (lf 16577798329) (lf 16577798329))) (node (node (lf 5972959257) (lf 126452897726548) (lf 5972959257) (lf 5972959257)) (node (lf 12685107381) (lf 1135039055815114836) (lf 12685107381) (lf 12685107381)) (node (lf 17248821469) (lf 8117206980551277395980) (lf 17248821469) (lf 17248821469)) (node (lf 3260675) (lf 1153042464174211142) (lf 3260675) (lf 3260675))) (node (node (lf 14966841505) (lf 927840484519739436) (lf 14966841505) (lf 14966841505)) (node (lf 1646789) (lf 1022424876948422668) (lf 1646789) (lf 1646789)) (node (lf 909421) (lf 5903633724897170210836) (lf 909421) (lf 909421)) (lf 3359035))) (node (node (node (lf 1368199) (lf 3473779) (lf 1368199) (lf 1368199)) (node (lf 1532075) (lf 1026919677798547508) (lf 1532075) (lf 1532075)) (node (lf 64327672078421) (lf 1022425977802244128) (lf 64327672078421) (lf 64327672078421)) (node (lf 811059) (lf 8560118000500578123808) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 1026919680013271092) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 981897974504915022) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810525) (lf 124807724630084) (lf 1810525) (lf 1810525)) (node (lf 1153056760108089528) (lf 1153040263674527792) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1270064574753816586) (lf 1135024762902249558) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228259873) (lf 9372081014206750490710) (lf 4228259873) (lf 4228259873)) (node (lf 64328477483045) (lf 846773496364531724) (lf 64328477483045) (lf 64328477483045)) (lf 3211535)) (node (node (lf 999903581216882830) (lf 1035930175722176556) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 13893198019) (lf 1022424877082640398) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 7010555462912068419604) (lf 1941675) (lf 1941675)) (lf 3260741))) (node (node (node (lf 1187973) (lf 3408255) (lf 1187973) (lf 1187973)) (node (lf 12819243151) (lf 9298185932829023305780) (lf 12819243151) (lf 12819243151)) (node (lf 119311441748119) (lf 1022425978070679588) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 140752387833888) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 981886982408585274) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 9298167932724164952142) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025162959) (lf 1022435875420307518) (lf 123710025162959) (lf 123710025162959)) (node (lf 1711436586065690716) (lf 999920075904090168) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14832378011) (lf 1026943869403299936) (lf 14832378011) (lf 14832378011)) (node (lf 11953868501719538221060) (lf 8855464099248444571744) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798886) (lf 8560280119092047478796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162395)) (node (node (lf 1351717) (lf 131948912214060) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 124807187431444) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 1153030366190682132) (lf 8389500973) (lf 8389500973)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 1144037459110920236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695889) (lf 1022435872735952918) (lf 1695889) (lf 1695889)) (node (lf 1958119) (lf 999920073622388758) (lf 1958119) (lf 1958119))) (node (node (lf 7453250302387237781643) (lf 117656804573228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 1135009369000935482) (lf 7583703057) (lf 7583703057)) (node (lf 53332287348809) (lf 124807187660848) (lf 53332287348809) (lf 53332287348809)) (node (lf 974951) (lf 1153018272770555942) (lf 974951) (lf 974951))) (node (node (lf 14429659287) (lf 1135020364855738446) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751532957909034) (lf 1144034160575987796) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556769312) (lf 1044959922616074328) (lf 193520556769312) (lf 193520556769312)) (node (lf 9445881521099197104318) (lf 1153029269497610302) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990895282853200012) (lf 1144040758115811430) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8486466157489772093574) (lf 124809066274904) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282160193960348811304) (lf 8117396132835138928654) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457325))) (node (node (node (lf 565253) (lf 3441003) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 8412553066105004310580) (lf 11879653541) (lf 11879653541)) (node (lf 6107619411) (lf 1044959918455324698) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314353) (lf 846768000148488224) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1187857) (lf 139646432804871) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9371954898024021098554) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388745191374874) (lf 1022424879901212728) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17248985273) (lf 990895283926433840) (lf 17248985273) (lf 17248985273))) (node (node (lf 12416393367) (lf 138547391594580) (lf 12416393367) (lf 12416393367)) (node (lf 138551150198964) (lf 8855419057754612645974) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345441441) (lf 1153002877862707212) (lf 141302345441441) (lf 141302345441441)) (node (lf 3383707) (lf 140752388292696) (lf 3383707) (lf 3383707))) (node (node (lf 12819062927) (lf 1008905279020367916) (lf 12819062927) (lf 12819062927)) (node (lf 1908937) (lf 1044959917515800588) (lf 1908937) (lf 1908937)) (node (lf 892971) (lf 6493974571253223391252) (lf 892971) (lf 892971)) (lf 3506491))) (node (node (node (lf 204805) (lf 3449251) (lf 204805) (lf 204805)) (node (lf 26941055131685) (lf 8855401024664405458996) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995510293) (lf 124809469231136) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056437) (lf 990895282852692000) (lf 2056437) (lf 2056437))) (node (node (lf 1450129) (lf 1035926879402246196) (lf 1450129) (lf 1450129)) (node (lf 103916265447589) (lf 1144027563506171982) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057749) (lf 124809066807384) (lf 68725987057749) (lf 68725987057749)) (node (lf 1040507) (lf 140752387964976) (lf 1040507) (lf 1040507))) (node (node (lf 1794203) (lf 1026940570734198874) (lf 1794203) (lf 1794203)) (node (lf 175926021586976) (lf 9298167939321234718810) (lf 175926021586976) (lf 175926021586976)) (node (lf 107598678076773038304280612) (lf 8117360102938608271372) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178773)) (node (node (lf 1297089471455625232) (lf 113255335444524) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14698504331) (lf 124809469083662) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 7010591491709087449108) (lf 1958059) (lf 1958059)) (lf 3211591))) (node (node (node (lf 1253521) (lf 3539327) (lf 1253521) (lf 1253521)) (node (lf 12819193999) (lf 9298239976024551850036) (lf 12819193999) (lf 12819193999)) (node (lf 135804250415303) (lf 140752723410980) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566549) (lf 8117360116132747804708) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 1035930177802911802) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7986470969) (lf 8855473096552094679118) (lf 7986470969) (lf 7986470969)) (node (lf 17114603743) (lf 140754334236734) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 972881985733853246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684845197) (lf 1080987064931844192) (lf 12684845197) (lf 12684845197)) (node (lf 15369543875) (lf 9298194964217533874272) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288167) (lf 1153002877996924942) (lf 135805324288167) (lf 135805324288167)) (lf 3293467)) (node (node (lf 88253503491431971867082756) (lf 1008923970718318636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1504262753983447054) (lf 1022438071625023508) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16980484325) (lf 6789122477532624715798) (lf 16980484325) (lf 16980484325)) (lf 3211609))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 810740302977712260) (lf 1144031961552699436) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14966972615) (lf 1022401787874983958) (lf 14966972615) (lf 14966972615)) (node (lf 8523751535) (lf 846773497035620374) (lf 8523751535) (lf 8523751535))) (node (node (lf 1646761) (lf 98965106622508) (lf 1646761) (lf 1646761)) (node (lf 1071961176731369638) (lf 8265069188806141919290) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609976533143) (lf 124807187578918) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072821) (lf 1153022670682914852) (lf 2072821) (lf 2072821))) (node (node (lf 10182981044251920580612) (lf 1135009369000722439) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512784544570687526) (lf 981902372551442516) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 17114587355) (lf 1044959921273897028) (lf 17114587355) (lf 17114587355)) (node (lf 2089087) (lf 972885284268736580) (lf 2089087) (lf 2089087))) (node (node (lf 14832378005) (lf 1035953267547095140) (lf 14832378005) (lf 14832378005)) (node (lf 98530627489893313900199942) (lf 9298194966416557129828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 846764700405596174) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195173))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 1080990361923141676) (lf 7046766631) (lf 7046766631)) (node (lf 1843401) (lf 140754333909014) (lf 1843401) (lf 1843401)) (node (lf 1657386792662171752) (lf 846764701210902554) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155211) (lf 125351036813317) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 8855401027962940342330) (lf 1466419) (lf 1466419)) (node (lf 12691760790363645214744) (lf 1022435874480783408) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783975) (lf 999920074696130598) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 117653516222471) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559963) (lf 1144037459110920276) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321433) (lf 140754334482524) (lf 15101321433) (lf 15101321433)) (node (lf 17249050865) (lf 1153042463637340222) (lf 17249050865) (lf 17249050865))) (node (node (lf 12819112091) (lf 1144046255673950320) (lf 12819112091) (lf 12819112091)) (node (lf 5973286981) (lf 1022405085738827788) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 1153025967741452302) (lf 15638257833) (lf 15638257833)) (lf 3375413))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 8265069185507607035956) (lf 15637881001) (lf 15637881001)) (node (lf 14698569875) (lf 1022413883174158368) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 8117360113933724549152) (lf 958563) (lf 958563))) (node (node (lf 3288473613) (lf 927840488345157684) (lf 3288473613) (lf 3288473613)) (node (lf 11363446580124630417428) (lf 8855473085556978401338) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610245066955) (lf 1044959920468590648) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248886969) (lf 8117423173124600873008) (lf 17248886969) (lf 17248886969))) (node (node (lf 12416458905) (lf 139646433132551) (lf 12416458905) (lf 12416458905)) (node (lf 8523341883) (lf 9371954913417183887446) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 846764700271378444) (lf 811075) (lf 811075)) (lf 3293449)) (node (node (lf 14966841495) (lf 1144013269854748716) (lf 14966841495) (lf 14966841495)) (node (lf 5302214667) (lf 1022405085873045518) (lf 5302214667) (lf 5302214667)) (node (lf 811051) (lf 6493992585651732906004) (lf 811051) (lf 811051)) (lf 3440961))) (node (node (node (lf 598041) (lf 3416479) (lf 598041) (lf 598041)) (node (lf 11068532857727317475340) (lf 9298140896832749518900) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1761367) (lf 1022408385884373028) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 999903581618815008) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 1144013270325116980) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 8265123242996786741326) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353243) (lf 127555966140515) (lf 16980353243) (lf 16980353243)) (node (lf 2056411) (lf 8117423177522647384120) (lf 2056411) (lf 2056411))) (node (node (lf 12550627475) (lf 1135026961791287386) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 9371972930014716657754) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1153022669072302092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326229)) (node (node (lf 11208532131) (lf 1135020364117164076) (lf 11208532131) (lf 11208532131)) (node (lf 1613965) (lf 1022405086275698708) (lf 1613965) (lf 1613965)) (node (lf 1663147) (lf 1153022669609173012) (lf 1663147) (lf 1663147)) (lf 3408207)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 1026919682362613892) (lf 1080983764853276716) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 16040714383) (lf 1022408384944848918) (lf 16040714383) (lf 16040714383)) (node (lf 8523735119) (lf 1153018271696814102) (lf 8523735119) (lf 8523735119))) (node (node (lf 2885787659) (lf 113258623778860) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176328683662) (lf 9371873833230728282170) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8191327264458147414166) (lf 1022435873809694758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 7969876235535350530084) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 113258758045774) (lf 12147925139) (lf 12147925139)) (node (lf 466997) (lf 1080981565829988436) (lf 466997) (lf 466997)) (node (lf 17114587343) (lf 1022438074980466758) (lf 17114587343) (lf 17114587343)) (node (lf 1720444884832075838) (lf 990910677894529112) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12684796045) (lf 1135032459483644004) (lf 12684796045) (lf 12684796045)) (node (lf 127008023060679) (lf 9372081021903331885156) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1153011674090078222) (lf 1908841) (lf 1908841)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 1144046255204073516) (lf 3825606697) (lf 3825606697)) (node (lf 1974417) (lf 1022418280818081818) (lf 1974417) (lf 1974417)) (node (lf 1657386792527921200) (lf 855787293628678170) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9961593089371192508422) (lf 126452763508780) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 483379) (lf 8486484160886587736122) (lf 483379) (lf 483379)) (node (lf 14564384969) (lf 140749300326448) (lf 14564384969) (lf 14564384969)) (node (lf 17249001689) (lf 999900284157624368) (lf 17249001689) (lf 17249001689))) (node (node (lf 3825410069) (lf 125353251864660) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 1080990361923141716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101321377) (lf 140754334580840) (lf 15101321377) (lf 15101321377)) (node (lf 3162371) (lf 1153049061109858372) (lf 3162371) (lf 3162371))) (node (node (lf 14966595735) (lf 1144052852743716988) (lf 14966595735) (lf 14966595735)) (node (lf 1646791) (lf 1022418279878557708) (lf 1646791) (lf 1646791)) (node (lf 16175145161) (lf 1153042460416114702) (lf 16175145161) (lf 16175145161)) (lf 3522869))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 3959775267) (lf 963869282075836468) (lf 3959775267) (lf 3959775267)) (node (lf 51132995624981) (lf 138001327063072) (lf 51132995624981) (lf 51132995624981)) (node (lf 974931) (lf 846777895753285664) (lf 974931) (lf 974931))) (node (node (lf 11879456911) (lf 981883683873701940) (lf 11879456911) (lf 11879456911)) (node (lf 11363716796102272647188) (lf 9372026955618059157562) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029609626) (lf 124807321976894) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153056760913526968) (lf 999907980739133488) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1269787) (lf 1026938371845161046) (lf 1269787) (lf 1269787)) (node (lf 2089151) (lf 9298194958719975735382) (lf 2089151) (lf 2089151)) (node (lf 1859779) (lf 8117315066942334484492) (lf 1859779) (lf 1859779)) (lf 3244301)) (node (node (lf 999903581619568790) (lf 981886979388424236) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1663171) (lf 1022418280012775438) (lf 1663171) (lf 1663171)) (node (lf 1958125) (lf 6789149498030877360148) (lf 1958125) (lf 1958125)) (lf 3178821))) (node (node (node (lf 1253511) (lf 3539325) (lf 1253511) (lf 1253511)) (node (lf 11879669903) (lf 9298167918430513791028) (lf 11879669903) (lf 11879669903)) (node (lf 12618104419007622332438) (lf 124807187562532) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056403) (lf 8560181050895361425440) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 102263507550266) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 8412724217184495861838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2072797) (lf 17181925564) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347548) (lf 7969876246530466807864) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805797013) (lf 1144034161180262490) (lf 10805797013) (lf 10805797013)) (node (lf 1613893) (lf 9298239996915272777818) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 8117450174931155845132) (lf 57731273252903) (lf 57731273252903)) (lf 3277079)) (node (node (lf 12013854883) (lf 123151745450028) (lf 12013854883) (lf 12013854883)) (node (lf 15906611397) (lf 1022413882368851988) (lf 15906611397) (lf 15906611397)) (node (lf 7584194605) (lf 990895282047385620) (lf 7584194605) (lf 7584194605)) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 1035951066443415596) (lf 11342766243) (lf 11342766243)) (node (lf 1695945) (lf 124807187447830) (lf 1695945) (lf 1695945)) (node (lf 1974511) (lf 140750106050582) (lf 1974511) (lf 1974511))) (node (node (lf 9597722763) (lf 5637505031) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 1026922976333430842) (lf 3288702993) (lf 3288702993)) (node (lf 9076798001593970114710) (lf 140754334040102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 6789194543922755797030) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 1026933973664432206) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716906541208) (lf 1035947767908483156) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520556802136) (lf 140754334302278) (lf 193520556802136) (lf 193520556802136)) (node (lf 9445881521099734106334) (lf 140752253845596) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 846764701211852940) (lf 1080990363466727526) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 7896134315035445444742) (lf 9372081028500401651824) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 7010555459613533536270) (lf 62129454227529) (lf 62129454227529)) (lf 3375405))) (node (node (node (lf 106501) (lf 3309929) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 7896044232040197341236) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 1022435873004388378) (lf 1728595) (lf 1728595)) (node (lf 141303419347121) (lf 1153049058291286042) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1171595) (lf 138547525812268) (lf 1171595) (lf 1171595)) (node (lf 12550840499) (lf 8486511182484352008250) (lf 12550840499) (lf 12550840499)) (node (lf 1008925627905540248) (lf 103366441852984) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577667257) (lf 882808892869345328) (lf 16577667257) (lf 16577667257))) (node (node (lf 5973155865) (lf 131950321729620) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021045) (lf 1144046255204073556) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101304993) (lf 1152999579327774732) (lf 15101304993) (lf 15101304993)) (node (lf 3416479) (lf 140752388145222) (lf 3416479) (lf 3416479))) (node (node (lf 10403111055) (lf 98961684070444) (lf 10403111055) (lf 10403111055)) (node (lf 14564270277) (lf 1022425976460066828) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 6789077440436839301140) (lf 893027) (lf 893027)) (lf 3391803))) (node (node (node (lf 1630343) (lf 3506547) (lf 1630343) (lf 1630343)) (node (lf 1400971) (lf 1080962874132299828) (lf 1400971) (lf 1400971)) (node (lf 51133264076821) (lf 1130512368859136032) (lf 51133264076821) (lf 51133264076821)) (node (lf 679987) (lf 1153022670414479392) (lf 679987) (lf 679987))) (node (node (lf 1187981) (lf 1026919677798285319) (lf 1187981) (lf 1187981)) (node (lf 101716973740181) (lf 1008919572671791182) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555817045) (lf 108864268427334) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153055660596461752) (lf 999920075367219248) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1269907) (lf 1144031962022789206) (lf 1269907) (lf 1269907)) (node (lf 3825606689) (lf 8412724223781565628506) (lf 3825606689) (lf 3825606689)) (node (lf 57731139018789) (lf 7010555458514021908492) (lf 57731139018789) (lf 57731139018789)) (lf 3244303)) (node (node (lf 1318945) (lf 1080966172666970156) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 1022425976594284558) (lf 14698537163) (lf 14698537163)) (node (lf 1958115) (lf 8117360107336654782484) (lf 1958115) (lf 1958115)) (lf 3293509))) (node (node (node (lf 1253509) (lf 3441023) (lf 1253509) (lf 1253509)) (node (lf 16040583345) (lf 9371972909123995729972) (lf 16040583345) (lf 16040583345)) (node (lf 122610110881991) (lf 1022435873675477028) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 6789149506826970382372) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1008908580172857402) (lf 14161207443) (lf 14161207443)) (node (lf 3825623063) (lf 9371954909019137376334) (lf 3825623063) (lf 3825623063)) (node (lf 15101321431) (lf 122058542178366) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675347548) (lf 1153042463234687032) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403094669) (lf 1035951066443415559) (lf 10403094669) (lf 10403094669)) (node (lf 11953940559313576148996) (lf 9298185957018279116896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 1153042460281896972) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195163)) (node (node (lf 55528894275619) (lf 138546787287084) (lf 55528894275619) (lf 55528894275619)) (node (lf 43435743043599) (lf 1022424877485293588) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 1153049057888632852) (lf 16175177957) (lf 16175177957)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1035953265466703916) (lf 1384489) (lf 1384489)) (node (lf 15101190345) (lf 1022438071759241238) (lf 15101190345) (lf 15101190345)) (node (lf 17114718415) (lf 1153042460952985622) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155085) (lf 119855693643820) (lf 1155085) (lf 1155085)) (node (lf 11216124826914660876304) (lf 1144016568389894202) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332287348761) (lf 138001327194160) (lf 53332287348761) (lf 53332287348761)) (node (lf 974935) (lf 8560118003799113007142) (lf 974935) (lf 974935))) (node (node (lf 14429642899) (lf 1144027563506122757) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 1026943867054456916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401323098144) (lf 140752723837016) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 9408965512754617893054) (lf 1153030369009254462) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990895282450497676) (lf 1144040758250029158) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1646665) (lf 1022395190134030348) (lf 1646665) (lf 1646665)) (node (lf 13282160193960214593576) (lf 1153022669206519822) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3506477))) (node (node (node (lf 1155205) (lf 3457387) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 8855274923874838855732) (lf 12416524453) (lf 12416524453)) (node (lf 14698602707) (lf 140752723329050) (lf 14698602707) (lf 14698602707)) (node (lf 16175145137) (lf 6789194540624220913696) (lf 16175145137) (lf 16175145137))) (node (node (lf 1140973581) (lf 139647037456428) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 8486529196882861523002) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191309338) (lf 1022425979412856888) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16443580633) (lf 122058408591408) (lf 16443580633) (lf 16443580633))) (node (node (lf 14563877015) (lf 138546787287047) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 9298140915524447191126) (lf 1564735) (lf 1564735)) (node (lf 17248821409) (lf 1153003977374351372) (lf 17248821409) (lf 17248821409)) (node (lf 3178761) (lf 140752388325468) (lf 3178761) (lf 3178761))) (node (node (lf 14966546575) (lf 1026919677798285356) (lf 14966546575) (lf 14966546575)) (node (lf 15638143177) (lf 140752723214348) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 6789122476433113088020) (lf 909411) (lf 909411)) (lf 3522875))) (node (node (node (lf 204817) (lf 3187075) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 9371909858729212428340) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135043605) (lf 1044959918857977888) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007267) (lf 122058408460320) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 1080962875541815348) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 8265105228598277226574) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101305051) (lf 120958896332892) (lf 15101305051) (lf 15101305051)) (node (lf 1007707) (lf 1153049059767681072) (lf 1007707) (lf 1007707))) (node (node (lf 12550627475) (lf 1026940570868416602) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 9371954915616207143002) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 1153018271025725452) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195157)) (node (node (lf 1319065) (lf 963883575726948396) (lf 1319065) (lf 1319065)) (node (lf 1663173) (lf 1044959917650018318) (lf 1663173) (lf 1663173)) (node (lf 1859787) (lf 7231952420594004721684) (lf 1859787) (lf 1859787)) (lf 3227975))) (node (node (node (lf 1384593) (lf 117656804573189) (lf 1384593) (lf 1384593)) (node (lf 12819161231) (lf 9372026952319524274228) (lf 12819161231) (lf 12819161231)) (node (lf 119311441649815) (lf 140754334023716) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 8560081973902582349860) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 1035930177937129530) (lf 1220629) (lf 1220629)) (node (lf 3825524759) (lf 9371981930616901648462) (lf 3825524759) (lf 3825524759)) (node (lf 122610245099727) (lf 1022425980218163268) (lf 122610245099727) (lf 122610245099727)) (node (lf 9445872513900345131196) (lf 990896384243367998) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832328845) (lf 1135030260460388448) (lf 14832328845) (lf 14832328845)) (node (lf 15369576645) (lf 9371981940512506298464) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 1153003977508569102) (lf 128108608413863) (lf 128108608413863)) (lf 3178785)) (node (node (lf 88255274378863047984037892) (lf 1026938369496236076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322920480632667160590) (lf 124809469132820) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941733) (lf 846764700942467094) (lf 1941733) (lf 1941733)) (lf 3227993))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 1026913085091496068) (lf 1008926169741606956) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16040714439) (lf 1022405086409916438) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 7010555464011580047382) (lf 7584211023) (lf 7584211023))) (node (node (lf 7379454317793767374980) (lf 102258474057733) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071953479747289230) (lf 8486430117691059191866) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 135804653068439) (lf 1022421580158320678) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007269) (lf 855787294299766820) (lf 2007269) (lf 2007269))) (node (node (lf 83418980840614172431630340) (lf 1135009369739460666) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512784544570687510) (lf 1008923970718318676) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 140202699579599) (lf 140752723673156) (lf 140202699579599) (lf 140202699579599)) (node (lf 1720444884832141422) (lf 990899682778251332) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12684894349) (lf 1035953267681312868) (lf 12684894349) (lf 12684894349)) (node (lf 98531217785703672605851654) (lf 9371981942711529554020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 999887087736193038) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227941))) (node (node (node (lf 1597575) (lf 3408231) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 1135033558256893996) (lf 3288670245) (lf 3288670245)) (node (lf 1974473) (lf 1022405086678351898) (lf 1974473) (lf 1974473)) (node (lf 13577312605488510992432) (lf 1153009475872096282) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187981) (lf 125353251864620) (lf 1187981) (lf 1187981)) (node (lf 434227) (lf 9298122885732774887482) (lf 434227) (lf 434227)) (node (lf 12691792317210438467608) (lf 1022438073504071728) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783959) (lf 1153042462026727462) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 117656804573268) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 1035953265466703956) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345490649) (lf 17181728990) (lf 141302345490649) (lf 141302345490649)) (node (lf 17249050849) (lf 140752388079678) (lf 17249050849) (lf 17249050849))) (node (node (lf 14966595739) (lf 1144046255204073479) (lf 14966595739) (lf 14966595739)) (node (lf 7047028805) (lf 1022407284762116108) (lf 7047028805) (lf 7047028805)) (node (lf 16175145189) (lf 1153029266276384782) (lf 16175145189) (lf 16175145189)) (lf 3391797))) (node (node (node (lf 122887) (lf 3457393) (lf 122887) (lf 122887)) (node (lf 8560118009301034123428) (lf 8855364995867386429492) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 981902380672499858) (lf 1022418281220735008) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958547) (lf 999895885037305888) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 98964972666932) (lf 3288604689) (lf 3288604689)) (node (lf 11363716797751741530148) (lf 9298194943326812946490) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122610245066907) (lf 140752723574840) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248755897) (lf 999903582692556848) (lf 17248755897) (lf 17248755897))) (node (node (lf 14563942553) (lf 139647037456468) (lf 14563942553) (lf 14563942553)) (node (lf 1564859) (lf 9298185951520720978006) (lf 1564859) (lf 1564859)) (node (lf 811043) (lf 999887087601975308) (lf 811043) (lf 811043)) (lf 3326217)) (node (node (lf 14966841487) (lf 927843783054671916) (lf 14966841487) (lf 14966841487)) (node (lf 6107521091) (lf 1022407284896333838) (lf 6107521091) (lf 6107521091)) (node (lf 1007659) (lf 7969732111551181389844) (lf 1007659) (lf 1007659)) (lf 3473729))) (node (node (node (lf 598057) (lf 3441021) (lf 598057) (lf 598057)) (node (lf 11068532859376786243596) (lf 9371927873127721943092) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48934106488855) (lf 1022413883442593828) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 1153025968949411872) (lf 2023635) (lf 2023635))) (node (node (lf 3422773267) (lf 1144013269854748679) (lf 3422773267) (lf 3422773267)) (node (lf 134702322458773) (lf 8855419053356566134862) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980386013) (lf 127558584074344) (lf 16980386013) (lf 16980386013)) (node (lf 2056379) (lf 999903583229427768) (lf 2056379) (lf 2056379))) (node (node (lf 14698111123) (lf 1135026961187028999) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 8855473103149164445786) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 855787292689154060) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162391)) (node (node (lf 11476967587) (lf 1144027563506122796) (lf 11476967587) (lf 11476967587)) (node (lf 1941725) (lf 1130491477332590612) (lf 1941725) (lf 1941725)) (node (lf 9224444023323630321834) (lf 855787293226024980) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3440975)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1135026961187029036) (lf 1368103) (lf 1368103)) (node (lf 122609439695047) (lf 1022413882503069718) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194343) (lf 7010591492808599076886) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 113258757996588) (lf 5033271307) (lf 5033271307)) (node (lf 1450033) (lf 963872580610719802) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 1022438072832983078) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 1153030367264423972) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 963883579015348302) (lf 12147957909) (lf 12147957909)) (node (lf 3825639449) (lf 1135024762163740756) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194702) (lf 124809469542470) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14093884496544902529086) (lf 122060287737944) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832279693) (lf 1144039658604183652) (lf 14832279693) (lf 14832279693)) (node (lf 118211393151171) (lf 9298240003512342544486) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 1153012773601722382) (lf 62129454243941) (lf 62129454243941)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 1144052852273938476) (lf 7046832169) (lf 7046832169)) (node (lf 16175079625) (lf 103364428587034) (lf 16175079625) (lf 16175079625)) (node (lf 17248952559) (lf 140750106083354) (lf 17248952559) (lf 17248952559))) (node (node (lf 1216014781417381894) (lf 126452897726508) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 417827) (lf 8855419042361449857082) (lf 417827) (lf 417827)) (node (lf 14564384921) (lf 140752723509296) (lf 14564384921) (lf 14564384921)) (node (lf 17249001657) (lf 8560118009296671146032) (lf 17249001657) (lf 17249001657))) (node (node (lf 5972893717) (lf 125351037140999) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 1135033558256894036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490593) (lf 5903597691702104670220) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195139) (lf 8117540278809540624454) (lf 3195139) (lf 3195139))) (node (node (lf 12819112079) (lf 1144052852877934716) (lf 12819112079) (lf 12819112079)) (node (lf 14564270279) (lf 103363489062924) (lf 14564270279) (lf 14564270279)) (node (lf 16175145129) (lf 140752387686414) (lf 16175145129) (lf 16175145129)) (lf 3408183))) (node (node (node (lf 1171591) (lf 3391859) (lf 1171591) (lf 1171591)) (node (lf 3959775243) (lf 981883680853753908) (lf 3959775243) (lf 3959775243)) (node (lf 46734814781461) (lf 1022421579755667488) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 8117396142730743578656) (lf 974899) (lf 974899))) (node (node (lf 1187983) (lf 1008905281503756340) (lf 1187983) (lf 1187983)) (node (lf 11363716797751741415444) (lf 9372080998813587701818) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9224362949183415074970) (lf 138001461510206) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153056760913395896) (lf 1153030368069730352) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 50031738707979) (lf 1035945571099918422) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228325425) (lf 9298239994716249522262) (lf 4228325425) (lf 4228325425)) (node (lf 1859747) (lf 1153012773467504652) (lf 1859747) (lf 1859747)) (lf 3260685)) (node (node (lf 999903581619568782) (lf 1008908577555300396) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1794251) (lf 103363623280654) (lf 1794251) (lf 1794251)) (node (lf 1941731) (lf 6789194534027151147028) (lf 1941731) (lf 1941731)) (lf 3195205))) (node (node (node (lf 1384583) (lf 3359103) (lf 1384583) (lf 1384583)) (node (lf 12819243175) (lf 9371954894725486215220) (lf 12819243175) (lf 12819243175)) (node (lf 122610110882003) (lf 1022421580024102948) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 1153040262600785952) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 102263641767994) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 8486511193479468286030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025195735) (lf 1022424880303865918) (lf 123710025195735) (lf 123710025195735)) (node (lf 1711436586065756268) (lf 8117450199120411656248) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805797005) (lf 1026943869269082208) (lf 10805797005) (lf 10805797005)) (node (lf 55531042021443) (lf 9372026973210245202010) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 8117459182130410602508) (lf 61029808136231) (lf 61029808136231)) (lf 3293463)) (node (node (lf 12013887651) (lf 125351037141036) (lf 12013887651) (lf 12013887651)) (node (lf 14832672909) (lf 1022418280415428628) (lf 14832672909) (lf 14832672909)) (node (lf 8389501029) (lf 140750106034196) (lf 8389501029) (lf 8389501029)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1080987063388209196) (lf 15503532199) (lf 15503532199)) (node (lf 1843407) (lf 1022424877619511318) (lf 1843407) (lf 1843407)) (node (lf 17114718439) (lf 1153030366324899862) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403029131) (lf 9060384812) (lf 10403029131) (lf 10403029131)) (node (lf 7583703085) (lf 1035930175722389562) (lf 7583703085) (lf 7583703085)) (node (lf 1777753) (lf 1022418282294476848) (lf 1777753) (lf 1777753)) (node (lf 1040503) (lf 846773498109362214) (lf 1040503) (lf 1040503))) (node (node (lf 10268893331) (lf 1026933973798649934) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 1080983764853276756) (lf 1531963) (lf 1531963)) (node (lf 1585320401323098144) (lf 1022438076188426328) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 9445881521099734106302) (lf 17181687996) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990879889287708812) (lf 1135033558861054054) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8486430125394151096454) (lf 16845865059) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 8117360104038119899150) (lf 62129454227497) (lf 62129454227497)) (lf 3391789))) (node (node (node (lf 172037) (lf 3359083) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 8043618184630142189620) (lf 12416524455) (lf 12416524455)) (node (lf 5839167571) (lf 1022438072027676698) (lf 5839167571) (lf 5839167571)) (node (lf 16175177905) (lf 6493992592248802672672) (lf 16175177905) (lf 16175177905))) (node (node (lf 13892706443) (lf 139646432804869) (lf 13892706443) (lf 13892706443)) (node (lf 12148170915) (lf 8855446063959214129210) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 124807187726392) (lf 1794139) (lf 1794139)) (node (lf 17248985321) (lf 891816092124102704) (lf 17248985321) (lf 17248985321))) (node (node (lf 10268893333) (lf 131950455947348) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 1144052852273938516) (lf 16980091067) (lf 16980091067)) (node (lf 17248821465) (lf 5903624713299868942348) (lf 17248821465) (lf 17248821465)) (node (lf 3514795) (lf 1153049061244076102) (lf 3514795) (lf 3514795))) (node (node (lf 12819062935) (lf 963869282075574316) (lf 12819062935) (lf 12819062935)) (node (lf 15638012101) (lf 1022435872064864268) (lf 15638012101) (lf 15638012101)) (node (lf 1007725) (lf 1153003977911222292) (lf 1007725) (lf 1007725)) (lf 3440955))) (node (node (node (lf 139271) (lf 3539315) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 1135006070466052148) (lf 12550758563) (lf 12550758563)) (node (lf 64327403610181) (lf 1022435873407041568) (lf 64327403610181) (lf 64327403610181)) (node (lf 111830139851395718072385586) (lf 855787294031331360) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 1026919680147488820) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995733) (lf 1080977167783460942) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725987057755) (lf 124807858847814) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 1153042462697816112) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 1144031962157006934) (lf 1269899) (lf 1269899)) (node (lf 175926021652528) (lf 8486511200076538052698) (lf 175926021652528) (lf 175926021652528)) (node (lf 64328208785445) (lf 7231916387398939181068) (lf 64328208785445) (lf 64328208785445)) (lf 3260687)) (node (node (lf 6509830169) (lf 1135009369000722476) (lf 6509830169) (lf 6509830169)) (node (lf 13893197963) (lf 1022435872199081998) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 999895884231999508) (lf 2056431) (lf 2056431)) (lf 3342661))) (node (node (node (lf 1384581) (lf 3473791) (lf 1384581) (lf 1384581)) (node (lf 16040468623) (lf 8855473082258443518004) (lf 16040468623) (lf 16040468623)) (node (lf 135804653084887) (lf 1022438072698765348) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 846773497975144484) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 1026922978548154426) (lf 12013756563) (lf 12013756563)) (node (lf 4228325415) (lf 9298185947122674466894) (lf 4228325415) (lf 4228325415)) (node (lf 140202833862863) (lf 1044959920871243838) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224653501) (lf 140752388030520) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684845205) (lf 1035951068658057312) (lf 12684845205) (lf 12684845205)) (node (lf 97926681115941660810297348) (lf 9371972933313251541088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 140752387670028) (lf 131407277777095) (lf 131407277777095)) (lf 3244315)) (node (node (lf 55528894308389) (lf 139646433132588) (lf 55528894308389) (lf 55528894308389)) (node (lf 1504262753983479878) (lf 1022425976996937748) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16980517101) (lf 1153006177068728342) (lf 16980517101) (lf 16980517101)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 1080989262411497516) (lf 2751782949) (lf 2751782949)) (node (lf 16175079631) (lf 124809469149206) (lf 16175079631) (lf 16175079631)) (node (lf 2089199) (lf 140752387751958) (lf 2089199) (lf 2089199))) (node (node (lf 9887652990688889487364) (lf 119855827861548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686377) (lf 8043744288718243676218) (lf 16174686377) (lf 16174686377)) (node (lf 53332287332425) (lf 1022421580829409328) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089207) (lf 855787294433984550) (lf 2089207) (lf 2089207))) (node (node (lf 963853893275631750) (lf 1144027563976278094) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104751532957843482) (lf 1035951066443415636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025212121) (lf 140754334449752) (lf 123710025212121) (lf 123710025212121)) (node (lf 17249067261) (lf 999917877283455038) (lf 17249067261) (lf 17249067261))) (node (node (lf 990895282853150860) (lf 1135039056419192944) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4899528773) (lf 1022398488668962828) (lf 4899528773) (lf 4899528773)) (node (lf 15638257893) (lf 855787292823371790) (lf 15638257893) (lf 15638257893)) (lf 3522861))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 9297996781644673400884) (lf 15637749925) (lf 15637749925)) (node (lf 14430134467) (lf 140754333941786) (lf 14430134467) (lf 14430134467)) (node (lf 17248952497) (lf 846773497706709024) (lf 17248952497) (lf 17248952497))) (node (node (lf 2214731791) (lf 837768495663366196) (lf 2214731791) (lf 2214731791)) (node (lf 837768498751226002) (lf 8855464078357723643962) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 104576584816600607743361050) (lf 1022435875017654328) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443580601) (lf 1044938479454978096) (lf 16443580601) (lf 16443580601))) (node (node (lf 10805780629) (lf 138547525812308) (lf 10805780629) (lf 10805780629)) (node (lf 516155) (lf 9371927891819419615318) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 6493947545257412608012) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211529) (lf 1153049062720471132) (lf 3211529) (lf 3211529))) (node (node (lf 14966841499) (lf 1035926877187244076) (lf 14966841499) (lf 14966841499)) (node (lf 1663051) (lf 140754333827084) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 846764700808249364) (lf 909387) (lf 909387)) (lf 3350935))) (node (node (node (lf 335889) (lf 3219847) (lf 335889) (lf 335889)) (node (lf 11068262641749675245580) (lf 8265123228703135580212) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 102762974726248130400632900) (lf 1130531060557086752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007251) (lf 1044938478381236256) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 1135006071070359604) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 8855401038958056620110) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305051) (lf 124809335242844) (lf 15101305051) (lf 15101305051)) (node (lf 1007675) (lf 855787295641944120) (lf 1007675) (lf 1007675))) (node (node (lf 12550627467) (lf 1035947770123173978) (lf 12550627467) (lf 12550627467)) (node (lf 4765294659) (lf 8486529214475047567450) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 7010591487311040937996) (lf 134705812644005) (lf 134705812644005)) (lf 3227925)) (node (node (lf 1319057) (lf 1008919572671741996) (lf 1319057) (lf 1319057)) (node (lf 1663117) (lf 140752723230734) (lf 1663117) (lf 1663117)) (node (lf 1859755) (lf 7969822183543728963604) (lf 1859755) (lf 1859755)) (lf 3260743))) (node (node (node (lf 1646737) (lf 139647037456389) (lf 1646737) (lf 1646737)) (node (lf 16040386703) (lf 9372080995515052818484) (lf 16040386703) (lf 16040386703)) (node (lf 135804250415255) (lf 1022413883576811558) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564565) (lf 1153018272636338212) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801122323) (lf 1080966174210916410) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228177943) (lf 9298239990318203011150) (lf 4228177943) (lf 4228177943)) (node (lf 140202699612375) (lf 1022435875822960708) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345000124) (lf 122058542907454) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832607387) (lf 1144037459580928096) (lf 14832607387) (lf 14832607387)) (node (lf 1026930679425286276) (lf 9298240000213807661152) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 8117261024846317568014) (lf 131407143297191) (lf 131407143297191)) (lf 3211553)) (node (node (lf 88255274414891845003001860) (lf 1035945568885194796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893198023) (lf 1044959918052671508) (lf 13893198023) (lf 13893198023)) (node (lf 2072813) (lf 999887088273063958) (lf 2072813) (lf 2072813)) (lf 3277145))))) (node (node (node (node (node (lf 286727) (lf 3440987) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 1026940568519524396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893165199) (lf 1130491477466808342) (lf 13893165199) (lf 13893165199)) (node (lf 8523735143) (lf 8117360108436166410262) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 102263507337260) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731369614) (lf 8855364999165921312826) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 135804116066455) (lf 1022424878693253158) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007221) (lf 140750106165284) (lf 2007221) (lf 2007221))) (node (node (lf 10182981059645284720644) (lf 1144016568860000314) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11437512784544167936022) (lf 1026938369496236116) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 14967038159) (lf 140754334285892) (lf 14967038159) (lf 14967038159)) (node (lf 14093884496544902529086) (lf 140750643232836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832377997) (lf 1080989263820882020) (lf 14832377997) (lf 14832377997)) (node (lf 98531217821732469624815622) (lf 9298240002412830916708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 8560009904213916385294) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309861))) (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 1144040757645852716) (lf 3825541157) (lf 3825541157)) (node (lf 1974497) (lf 1022407285701640218) (lf 1974497) (lf 1974497)) (node (lf 1657386792662171696) (lf 846773497304055834) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1171471) (lf 125351036813319) (lf 1171471) (lf 1171471)) (node (lf 3959857203) (lf 9371909862027747311674) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210304249880) (lf 124809469362224) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577781975) (lf 846777896827027504) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893719) (lf 119855827861588) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029098) (lf 1135032458745249876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025179297) (lf 17181925598) (lf 123710025179297) (lf 123710025179297)) (node (lf 17248952545) (lf 1153049060707205182) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805764239) (lf 1144046255808168048) (lf 10805764239) (lf 10805764239)) (node (lf 7047159881) (lf 1022408384273760268) (lf 7047159881) (lf 7047159881)) (node (lf 15638241481) (lf 1153030365788028942) (lf 15638241481) (lf 15638241481)) (lf 3424565))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 9298086853637220974644) (lf 1400875) (lf 1400875)) (node (lf 48933972369477) (lf 103364831240224) (lf 48933972369477) (lf 48933972369477)) (node (lf 958515) (lf 8560081971703559094304) (lf 958515) (lf 958515))) (node (node (lf 9731956877) (lf 98965106884660) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741530132) (lf 9371981919621785370682) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956933029675210) (lf 140754334187576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 15638143161) (lf 1153025970023153712) (lf 15638143161) (lf 15638143161))) (node (node (lf 14564139161) (lf 981902375571374166) (lf 14564139161) (lf 14564139161)) (node (lf 17114325179) (lf 9371972927815693402198) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 8560009903114404757516) (lf 1876195) (lf 1876195)) (lf 3178765)) (node (node (lf 855771900466610318) (lf 102260219002924) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 6107521035) (lf 1022408384407977998) (lf 6107521035) (lf 6107521035)) (node (lf 614443) (lf 8117306064141126238228) (lf 614443) (lf 614443)) (lf 3522881))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879669927) (lf 8412724202890844700724) (lf 11879669927) (lf 11879669927)) (node (lf 12618104419557713788998) (lf 1022418281489170468) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023603) (lf 7305793446681575456800) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 1144013270459334708) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 9298140911126400680014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843421) (lf 17181409379) (lf 1843421) (lf 1843421)) (node (lf 2072701) (lf 8560145035292481929272) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 1135026961925505114) (lf 14698111115) (lf 14698111115)) (node (lf 14161600707) (lf 9298194960918998990938) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 140750105968652) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211543)) (node (node (lf 12013838499) (lf 117653516222508) (lf 12013838499) (lf 12013838499)) (node (lf 1810573) (lf 1022407285298987028) (lf 1810573) (lf 1810573)) (node (lf 7584194661) (lf 882808890990297108) (lf 7584194661) (lf 7584194661)) (lf 3457359)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 6912548903) (lf 1144034160575987756) (lf 6912548903) (lf 6912548903)) (node (lf 122609439662223) (lf 1022418280549646358) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114734831) (lf 999900282412793878) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812062219) (lf 5637505029) (lf 1812062219) (lf 1812062219)) (node (lf 3288703017) (lf 981886979388637242) (lf 3288703017) (lf 3288703017)) (node (lf 9076770979996205891734) (lf 1044959919260631078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 8117540260117842952228) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 981897977524863054) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 1008926169741606996) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 1044959921408114758) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 140751985410136) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14832607381) (lf 1144039658134208519) (lf 14832607381) (lf 14832607381)) (node (lf 127008023044291) (lf 9372026979807314968678) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 6789194530728616263694) (lf 62129454243913) (lf 62129454243913)) (lf 3260711))) (node (node (node (lf 1597603) (lf 3228009) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 7600896326860307644468) (lf 7046897705) (lf 7046897705)) (node (lf 16175079569) (lf 124807187480602) (lf 16175079569) (lf 16175079569)) (node (lf 141303419363505) (lf 999903581216161818) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1187983) (lf 131950321729580) (lf 1187983) (lf 1187983)) (node (lf 3959840803) (lf 9298140900131284402234) (lf 3959840803) (lf 3959840803)) (node (lf 15101272265) (lf 140749300523056) (lf 15101272265) (lf 15101272265)) (node (lf 16577798361) (lf 1153022671488221232) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825475609) (lf 125353386082388) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 1144040757645852756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305049) (lf 6493893502061884063756) (lf 15101305049) (lf 15101305049)) (node (lf 3227907) (lf 1153040265150922822) (lf 3227907) (lf 3227907))) (node (node (lf 14966595727) (lf 837768490630152236) (lf 14966595727) (lf 14966595727)) (node (lf 15638012103) (lf 124807187365900) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 1153049057485979662) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 1400995) (lf 1008905279020630068) (lf 1400995) (lf 1400995)) (node (lf 51133264076869) (lf 1022424878290599968) (lf 51133264076869) (lf 51133264076869)) (node (lf 811091) (lf 999900283083882528) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 1008905281637974068) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447603) (lf 963883575726997582) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956382669815962) (lf 107764756799556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1108019664322756792) (lf 8117540266714912718896) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1270046982567772170) (lf 1135024762768031830) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228325409) (lf 9372026971011221946454) (lf 4228325409) (lf 4228325409)) (node (lf 1876069) (lf 6789194529629104635916) (lf 1876069) (lf 1876069)) (lf 3162383)) (node (node (lf 999903581619536014) (lf 1026922976333217836) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1663115) (lf 124807187382286) (lf 1663115) (lf 1663115)) (node (lf 1941707) (lf 846773496901402644) (lf 1941707) (lf 1941707)) (lf 3227973))) (node (node (node (lf 1646727) (lf 3383707) (lf 1646727) (lf 1646727)) (node (lf 11879637135) (lf 8855464075059188760628) (lf 11879637135) (lf 11879637135)) (node (lf 119311441748167) (lf 1022424878559035428) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 1153042461624074272) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 963872583899070522) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 8855446074954330406990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321435) (lf 1022425979815510078) (lf 15101321435) (lf 15101321435)) (node (lf 1711436586065756252) (lf 8117540271112959230008) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12684894363) (lf 1026943867054456839) (lf 12684894363) (lf 12684894363)) (node (lf 55531042054213) (lf 9372081016405773746266) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1153030365653811212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326231)) (node (node (lf 8338730055520019054755) (lf 126450682986540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062970471896088716) (lf 103364025933844) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7315693613) (lf 1153029266679037972) (lf 7315693613) (lf 7315693613)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 1135030259721961516) (lf 15503515811) (lf 15503515811)) (node (lf 1974479) (lf 1022425977131155478) (lf 1974479) (lf 1974479)) (node (lf 16040911055) (lf 1153040261929697302) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 117656670355500) (lf 10403045515) (lf 10403045515)) (node (lf 7583703081) (lf 1080966172667183162) (lf 7583703081) (lf 7583703081)) (node (lf 53332287348821) (lf 103365904982064) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 8560081975002093977638) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 1135020364721520718) (lf 118207768879251) (lf 118207768879251)) (node (lf 32439015923739) (lf 1135026961187029076) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520556802080) (lf 124809469689944) (lf 193520556802080) (lf 193520556802080)) (node (lf 9445881521099733975230) (lf 140753059151976) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282853200020) (lf 1135033558995271782) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8486466154191170060422) (lf 15235252347) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 1153018271159943182) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440941))) (node (node (node (lf 303109) (lf 3391851) (lf 303109) (lf 303109)) (node (lf 15637749927) (lf 8264979113515059462196) (lf 15637749927) (lf 15637749927)) (node (lf 6107603027) (lf 124809469181978) (lf 6107603027) (lf 6107603027)) (node (lf 17248952553) (lf 846766900636844064) (lf 17248952553) (lf 17248952553))) (node (node (lf 1695887) (lf 139646903238700) (lf 1695887) (lf 1695887)) (node (lf 12148170899) (lf 9298167921729048674362) (lf 12148170899) (lf 12148170899)) (node (lf 12765696388745191374922) (lf 1022421581366280248) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17248985305) (lf 972880885416919088) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805780631) (lf 138546787287045) (lf 10805780631) (lf 10805780631)) (node (lf 16980091061) (lf 8265123247394833252438) (lf 16980091061) (lf 16980091061)) (node (lf 15101272225) (lf 7231790286609372577804) (lf 15101272225) (lf 15101272225)) (node (lf 3547567) (lf 1153042465382170712) (lf 3547567) (lf 3547567))) (node (node (lf 14966546583) (lf 981883680853491756) (lf 14966546583) (lf 14966546583)) (node (lf 1777865) (lf 124809469067276) (lf 1777865) (lf 1777865)) (node (lf 893003) (lf 1153006176934510612) (lf 893003) (lf 893003)) (lf 3473723))) (node (node (node (lf 204807) (lf 3252619) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 1144013269855010868) (lf 12550758539) (lf 12550758539)) (node (lf 48933972254741) (lf 1022438072430329888) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 972880884343177248) (lf 2023669) (lf 2023669))) (node (node (lf 1319057) (lf 1035926879268028468) (lf 1319057) (lf 1319057)) (node (lf 99517816152213) (lf 1135020364117213262) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725718605909) (lf 118759873077336) (lf 68725718605909) (lf 68725718605909)) (node (lf 1024123) (lf 1044957171152650288) (lf 1024123) (lf 1024123))) (node (node (lf 1532059) (lf 1008926172358901850) (lf 1532059) (lf 1532059)) (node (lf 175926021652512) (lf 8855446081551400173658) (lf 175926021652512) (lf 175926021652512)) (node (lf 107598678076773038304280644) (lf 7305703363693911605260) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293455)) (node (node (lf 6509830161) (lf 1144016568389681196) (lf 6509830161) (lf 6509830161)) (node (lf 14698504387) (lf 1022438071222370318) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 1153018271562596372) (lf 1958091) (lf 1958091)) (lf 3162439))) (node (node (node (lf 1646725) (lf 3506559) (lf 1646725) (lf 1646725)) (node (lf 11476983951) (lf 9371981916323250487348) (lf 11476983951) (lf 11476983951)) (node (lf 122610110881943) (lf 1044959919126413348) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 7231916400593078714404) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1026922978682372154) (lf 14161240211) (lf 14161240211)) (node (lf 4228325399) (lf 9371972923417646891086) (lf 4228325399) (lf 4228325399)) (node (lf 15101321423) (lf 140750239850558) (lf 15101321423) (lf 15101321423)) (node (lf 141304224522429) (lf 891817192441036862) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832328853) (lf 1080987063388209159) (lf 14832328853) (lf 14832328853)) (node (lf 11953940565910847266820) (lf 8855473106447699329120) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 135805324288199) (lf 1153049057351761932) (lf 135805324288199) (lf 135805324288199)) (lf 3277083)) (node (node (lf 55528894341157) (lf 981902372551442476) (lf 55528894341157) (lf 55528894341157)) (node (lf 1504262753983479822) (lf 1022435872601735188) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1974509) (lf 6493974572352735019030) (lf 1974509) (lf 1974509)) (lf 3178841)))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 1135032458745249836) (lf 3288670247) (lf 3288670247)) (node (lf 15101190289) (lf 1044959918186889238) (lf 15101190289) (lf 15101190289)) (node (lf 1958095) (lf 1153049058022850582) (lf 1958095) (lf 1958095))) (node (node (lf 1206973497100812292) (lf 123154228576300) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16174686353) (lf 8265105217603160948794) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332377) (lf 1022424879364341808) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023655) (lf 140750106181670) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 1144027563506122759) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 1080987063388209236) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321437) (lf 1044959922884509788) (lf 15101321437) (lf 15101321437)) (node (lf 17249067249) (lf 1153040264614051902) (lf 17249067249) (lf 17249067249))) (node (node (lf 10805797015) (lf 1135039056553410672) (lf 10805797015) (lf 10805797015)) (node (lf 5973286983) (lf 1022399588180606988) (lf 5973286983) (lf 5973286983)) (node (lf 16175145191) (lf 990895281644732430) (lf 16175145191) (lf 16175145191)) (lf 3244337))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 9371783757939645825076) (lf 12416589993) (lf 12416589993)) (node (lf 14430134419) (lf 1022407286104293408) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014896) (lf 7231916398394055458848) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3288473615) (lf 837768495797583924) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 9298185936127558189114) (lf 1482805) (lf 1482805)) (node (lf 12765696388194831515674) (lf 1022438074040942648) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16443449529) (lf 140750106263600) (lf 16443449529) (lf 16443449529))) (node (node (lf 12416393365) (lf 139646433132549) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 8855446079352376918102) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 1153006176397639692) (lf 827491) (lf 827491)) (lf 3227913)) (node (node (lf 12819030159) (lf 1080962874132037676) (lf 12819030159) (lf 12819030159)) (node (lf 5302214723) (lf 1022398488803180558) (lf 5302214723) (lf 5302214723)) (node (lf 909355) (lf 999887088138846228) (lf 909355) (lf 909355)) (lf 3375425))) (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 11068532859376786292772) (lf 8486484157588052852788) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632852) (lf 140752723378208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007219) (lf 140750106132512) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 1135006071204577332) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 9298122896727891165262) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353243) (lf 14899708003) (lf 16980353243) (lf 16980353243)) (node (lf 2072827) (lf 140750106329144) (lf 2072827) (lf 2072827))) (node (node (lf 14698111115) (lf 1080983766396960858) (lf 14698111115) (lf 14698111115)) (node (lf 13356277955) (lf 8855464095949909688410) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 7305739392490930634764) (lf 128108474179749) (lf 128108474179749)) (lf 3277077)) (node (node (lf 1843361) (lf 1026933971449659436) (lf 1843361) (lf 1843361)) (node (lf 1810629) (lf 140754333843470) (lf 1810629) (lf 1810629)) (node (lf 2056395) (lf 8117396136133673811988) (lf 2056395) (lf 2056395)) (lf 3293511))) (node (node (node (lf 1384601) (lf 98959536521221) (lf 1384601) (lf 1384601)) (node (lf 16040583311) (lf 927843783457488954) (lf 16040583311) (lf 16040583311)) (node (lf 122609976631447) (lf 1022418281623388198) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 846777896021721124) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801155093) (lf 1135009369000722437) (lf 46732801155093) (lf 46732801155093)) (node (lf 7986274327) (lf 9372026966613175435342) (lf 7986274327) (lf 7986274327)) (node (lf 14967070935) (lf 1022438074846249028) (lf 14967070935) (lf 14967070935)) (node (lf 9445872513899808129212) (lf 1044939579771912254) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805747853) (lf 1144037459110920199) (lf 10805747853) (lf 10805747853)) (node (lf 1630279) (lf 9372026976508780085344) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1153006176531857422) (lf 135805189808295) (lf 135805189808295)) (lf 3244321)) (node (node (lf 125906229436579) (lf 1080981565829988396) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966972619) (lf 140752723279892) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 1153009475603660822) (lf 1957999) (lf 1957999)) (lf 3293529))))))
set_option maxRecDepth 524288 in
private def p31995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21643f95051892e3cda827c147047e413606c8084a0971f243dd5049908e20a27b1c6dd06863d8a823c33f0e15411612485c8a0870e442c0504190da1ec481fc6d90e0e193418c503d9026145281dcf7d10bd40e636e833d1ec540de21c84b6a06b19c42f2503390c6204a818c6910c0e1c12817c5db0cde1332816c3810add3fee1da8084906f201441b8ffa9fdf1b947a1832d1e8a0ae415d8fee8ee3216c3b8502b9f76019a7a1c6e50bc6095412b8f428e731ce43c950298c061c12813c83b0b9140963078712a0471a9438950218dae1a4c3844fed8dca19cc15c82bb1fda133a80ec6e5203a132280fc6e509ba058426584c90bc64076339832e8e671ccc430501b8e72217c376501984a2179280bc86f1005405636c870aa027182c3854f778dca3dda808c86110c61f02807c6950e11206636b886d10e21ce4399885f100a403a39ac7351031403e25d84b90b6e1914375500d8dca0d2438d500b8dca0d1419750098dca05a47f25007907e189a248c2130515122e248866509150f461ea83d10061401636c86eb20073f34800c6d90d22181c38345738a8215ca7ffc5490c2e0e4435385889ffb0d1c38a4ffb896e193c2e448358e7220d42e44ff98e6a202a7eec6e51fb93fde36c8ff30dd63fd642f8739100621b47c14ff38782182c36c86410c8a1c147af84b69fe3218c4024fef87b23fb61eb80309fd70f3c1e580309ebf3d7c4024fe9852a18927f3c54b0a9a00c27f2c43b09fe133a7f1c6930e093f86430886310813f7e7a6883e9fbb0cd43804fdb8c063f6636c87069faf0a543134fd58dca0d141288fc69fa7151c34485f90ac53f4605b8251068a0a1a7e7c251050d3f367e1886c9f9721644134f559eaa17227e4c43508cd1c1636c87049f8f055c1974fc590063f0e437885e9f83186410c4fbf81ce043a7dec6191f293eee41e874085e300fc11881e3040d0b9e173865f05e13ee63ad8fb790ba1df27dac43b09913ece07680eb0ce90c9e15983269ca3199c339848888eb11b423a86749c77394471d822f1c8d3946115822d1ca13ec601e813f01093e962bd83af1f493ebe2a4857d0bc939ae0f182049cd31a1c1754e679cce39ac1ce8e689ccf0e841d28e66881b10341b283929f5b185c7d5c3c90bc93e960288fa49c6b08b41148e349f53014411a80849f4f0f342f24fa5843200bc1cb4fa38756100c2184fa180a60ebc0424f9f8b3a081a7cec5490dc21a8c33a4f9b86263e6634382ee9f2f21743c14f9380a23e4a7cac23100a2078c10c4f938432006c0424001801e000c000806707061cec3ebc85b0fad3e4621180849f1f0ee40424f8d9f121bcc7c5c85f0e721ec442583190b8619527c4c5b30b72195418c8f87909e21643da4f8580f212ca7c0c435092e119a0b3c61f082105960b2816700613df643787b09ef73dcc2894f7190de20427afc73310e13d067a084ce9eaf0e3401847b390da21c439c873310be1ecc37786471edd3d2629f867f0bde3d7a5a4c30b06ad2cae15982ee94471b7c27587008f8f288c7b88b8d1e921ce44088f570f8e2d9427181590dbe3e0427f8b4916563d1e24b85128f8f288c7b88b8d09d61f1a53ac5470ac11f1e5c78a231ee22e347ab87c70dbe29d456181571e8e0cec7bbc3290656197c2e887009e8f2e3c7b88b8d1eae1f1c1a28efa94eb2e3c5118f71171a3d5c53a88710e661ecc36c82491e8e0cec7b1c2ab06313d863b488570ea53d1e5c78a23067e2e3c7b88b8d1eae1f1c77d4a7594461f1c36f86d91e2229d440587350f723d845618f4702ae0d141944f6184920cfc7b14a758db23dda3e3c6d9066a0cdc5618a7504920cfc15383190f661ee4399873510e2202c384870b0c961f1a7abcf71171a2e3c7b08f5716c93d8626886df0db205647c28f7d10e21ccc3d98f611ef53e162688f81879a132a7b8c5f1171e3d2439c885f0db23dc43764f598dc60f342664f498a1e2e3c401886d1f022e347c28f490e523c527a4cb8f171a3e1428786d91e922be4305870b0e0a0cec3258f870e520cfc6938ac31e8e3d627a4c6951e913e1e0a5815916ca135425c4f499f0a1b64384833b016e3d245b286e302b20f4c0e6818909953d2636c87050b7a13547a44f858db23df45b284d51eef3e0c57c850716921a4c21c8f769f071b6430583c10e0a192c25b4f7d8db213fc2808b4915f21a4c7be4f638db23d8c18c4f818f622e3c36c8f7f1ec30cd419b8ac314ea092419f8f609eff13ac7bc4f7d8c161c127bdc6df0bfa0f34380865d09993de636f85fd0d061c027bbc7050f8f16f425b47378e6e1f1a7bac3b30d913dce7a688109ee319e45954f6f8de216e418c4f6d86f200c227dc6e3087613ec1e984ce9ed719ec2f886ec9ecb1b647b2873910be3d743d9873310e21c2438586410b621bb27aec31b0c8e3d727b4c8711ecf218c3d94f658db21ec4436831b1ec719343844f61854e0c627afc1f70ab53d7618e85b90dd93d6e36c8803100a1ce4399885f10e21bac2d887049eb309441974f5789a62caa7aac863106d3d4e36d843709ae12da7a8c35f07521a141be4f4f8f7e3d36437886c9e9717c43784f49896e10dc5954f478d2a0ae44c987090e0a0cec2ff860b15f2094405b828b050e08cc10c4f45899a19cc1964f43899a3d06220844300613cfe03c807f0541) (ReplayFast.packedGroup 6 0x167c2c1826d211d3a0e33d85ed200600fc74188aaa14700f401f90a19d0e37b41608edea13f00fc45b8e83861607dc741509d87823d4a84dc03d007e42665f88c6b058232d284bc331165700f401f86871655421601e803f11c61a1c8424f4f9e9e0d5a84ac771029d424e1a090028ddf1b5c37748038b3e1a7c40150918be2400a847c59f0c1a18fa820c43909713f0e3768f279f86410278ccf270aa63c623f3c8470fcd406e80d87b0a11b21ac39b8354a0071b5c80186eca0fb115c83e508383ee420a845c2bd0ce942260c483eea10f21e4800508585660cc417750838bde14fc33f82a506161564840c2c51047208c42387a8a0ff092481c5073904221643cb5071854a0c2c1814f879f0e1952835c21d191d41168398066907709ac138832e906f019c83980a0904f183c38a48038c1a160a3f4c509204915c6210857113561f8e34e860f06961c52386cf7d0f7d1c2e401886f0dab204428946598a8e1b522f0c82710b21f922b8c417122e182c0208571077a178c2eb85db0bc226548188875108e1f9c41d83f7014e19644c486d58d0a16942b046598a7e1b6432c8345120222c42f790448cb300fc02082870c760d047938f190aa63a222f0c60b0db2167c34f858106fe0fd43f4881b10ee0d0438545718c161b6401d804108420fbc2b890310e0a265434785490b3e18342c1863f04ce17922b8c4d110e2218c40284e11272258c21b83c1096d108637285d50bbe178436a86e10dc61084386858b0b3e1964020803b0fc618ec20b83ef09a215c23f1c4210bda196401d803f00821c3437185df0c76105c1f784d1106e31ec3f14837807600fc3708c7b116d1f8e4458ff7113515c629f8963135624044ca88b1122e092434886070bde0f0441b88630fc620941fb8571014e08341424d27908e208a63dccb118f6096c5de40ad808a02b239fc8570e7e019a3d9c0670f6607e268ec82110b22192683c13901092d16239847b039d21363fb876590b61d92330c863109a195232cc4210e1a2d1421586610cb241c4366863b0b3e16b42a78cb11a3a41ac0428fb1023e0c440a1813918023184611803501ba03140238d2704320bc40178c7b06fa089468383a308ae1d063a080669a4f17842ea8285050607146934d1383b2344c3b4507da0ee040c83dc7f90eb721743ad507989ae2d6a83bc3a3094d41d6033809d20e7324c39e50718c761b1c83980d7198f331c8388cb0a0e71b1c31d85ad198e32c48358085028a41c61a98c60a0d7175402685e120d53ede06e81128e933edc3a4506f885e0212836c04d20d701441425067860a21cc3d7c8590f5d418e33f884f90b2213c32a47a590c61e923fdc8570ff534ae3bd874f90b61d3a689c8570efd324e42e874891f7051406a80848e1b10845a286690cc2175432c863f0d961c3411f80d911f6344c0428fa900a6160c649899691f723ec689c03f008234ac63d85531a0d23ee06c86590cc21b2c11f828d0e1a02147d485d50cd219842c180530cee17b432c86cb06121b8436a86e5192623ec4cd833f06aa40443764c939a56324c2b58d12968b198432c85ab15eb0edc364478381ae0212210c42119d51c3633086590d92051c36544218cc219643c186cd168a10840a28c6088432d1432c86610f061b2c2d585ad0e1a10846308af50312348a5a2c6590cc21e0c3658b45198d3eee1c0891499f31d2442e8766968b18ec1a98cb095eb1b8c57a86e309ae10ac4ad4af595ea13545884b25882e14324adc95b12b2021255fc06703f61ece7cb873c8f071e0c3638d1d0b3e1c342108abf0f66318459281891a462d1426a8af4968b1b8c5884b25964a348c229818118011ece68e86e30f662c94691851109ae109c5a94b25831e300422b83df1a0d1ece65886e10daa1b945a284d115262ca459283510f6640023a0c741020620f43af4b83894e019c7dd87fc968b3474691851115eb109c58d4abf8c761e0e38684210cc2175432c863f0d9203641db81471a561b8411f88290dca0ce415f82db05b2300463d82290f0633e455f833f11e92afe2f085d51f5202144c5c04d05151e0e01a86e304e209b45ef8c9303c2262c0fe8bbd0f0600ec0c8818510ba02146918c610efa256c26a80bd025207624c5c0450066021c05d80a903fa1d4c3c2c8570f0920a64c6899101091c363729063067119ae066808488431b543708b8b0dca2afc19f86610cb2108436686cb0b1616b42d5859f170641b434886070a82262c4c4870d10ea211c414902d168a12b421580848843419c3708b8b0dca2afc19f898b13121754835863f0b16090c2d5859f0d8e2e0c837808508422bd433581c31a4d41be2ea906b0c7e167c5c186c70b161b845c586e5157e0cfc09c866b20db105c57a466b8dc22e2c34886070a821b8c5b086d50cd619841e0870d10ea211c3f3882907ea40b41bf848f168941ae4c589890cc2196411f863b01b21b241db9064a0d33d3c1aa50678dc22e2c3728abf067e33e2832c1470109202e34984390972202c40d87b910ee0c742df870ca0c719a433086870b4a1b2c16c8562a0c3092418e505f8c260a1a82ec125026611a2375cf530cf216dc375505b844a07e282cc16f02fa398282bc2bb05723faa7fec6e10c3a3ff282ac6dd0686403a7b8cf711005414e124824b03f1411e36d90468fe7)) (q (ReplayFast.packedGroup 6 0x119c3f98806a18f088c39f50c5854e0c6a861cfc50de543062f886f28dd73fc439986eaa17f1d9439850bd8d1229d285dc33509d21bf285cc5fd0df142de30e87138d3a1c4a7b8cf710a2942d62fe90b389be1be2858c5fd0df5408e30d9022a0c317f437f505b8e6a144a7a3c4d91e8d414e2fe904189d61be227ac61b09ea1c4a81bc4dd098d40b611c820aa04f1a0c365500f848216ba7dbc4371f3f0f0425b4f8d88ba1fb44034f8989da3dbe21d84c69ebb1a7430d87128fcb1f943f984669e970d7c1cb4f459ff212da41bc033106d3d0611d8f9e90df1b5c7c648638dae3dba405c6dd10151bae36b86ea90bb1b8c7a045b58b6a3e2242dc6d71eb915862a3856090b31a5c81648578dca3d1241dc6e5107521560238fb68fd31b843f448538db24102428c03720a5212e36e9060908f1b6c81b4845806e416a41ec6d71e9520c609c83128923093c248482f8db2403a068c0d105410c7636e831c8aaf14fc2ab4101806a04022b7c5410add07ee01b81fa83fb00dc0fe41f9806e07e21b9c03906e50dc601c837086eb00e41ba409d8066027204fc033013d028601980a08227011c0894105806a0412054c045015102ae02280aa842301241084107806a041a1bbc03906ed040e01a8102870b012c1c2438780960e1a1c1c04b07051c2636c87088f2b218c3ca481f90c6207a3a1c86f0e85005641e80148fa320f43e8478f907a1e3a3a6c83d0e99206e41e88308eab20f43aa47dd907a1f72397c8570e5d1f6e42b882e8f9f215c3e7478d90ae1e323b4c8570ed11d7642b875c8f93215c3ed47ab8f921eaa3cec7c90f391fd640d87f48fdf206c3f74833908e409a410c84710891e9e42c87a68fdb21643f647d590b220823dec7bd0fa920063de88008fc31ef43f0480f901e20ca3d0c80f0f411e4640787908f0f203c3c3472d90ba1cb23e6c85d0f991dce42e87728e57216c395478990b61e2232ac8550ca920e642986548e8b214432a4743909619522e4c8390b91019e3a280668e7b1d0c033473b8e7a019a398c73b00cd005639880148e5f1cbc00a472d8e5a0052402c87110c6201425f50138db2404a18cc6dd06310c8636e832086371b7418d431f8dba0c7a379c6d70de51bc636b86f089771b6c25d44bf8db612fa25bc6db096d12e636d84b8897b1b6c25e45598a7e15622adc53f0ab50d96029836487fb014c1fe44218dc21082812c6e12049408e37090229f8301447e04fbf807a3efa7e8c61f1fa142be3058fe29fcb1b8c7f24fb58dc63ed2193c6e5064d1036029840c9cd708c47354fa5846e3e9210cc05104310e5e0298396872b014c1ca439380a60e4a1ccc05307311c5e37087168e2b1b8438a47198dc21c62389c6e10e251c6e370871a840b00fc10244cb8dc6132a264c6e309910cbe372832e899f1b8c26744c78dc6131a266c6e309991bf636f86fc83df15340f743698a960da22c4c5490b110476027811c821f00f408745638a8e158a2b2c5470ac9161e2a485868b0b15242c245838a92160a2c0c5490b01080e01f8202841700fc1054207807e081a104c03f04110df6020837c86531b94194432b8dca0caa196c6e506593dae36b8f6a8acf151c2b347018dbe1c0237fc6df0dfd1bee36f86fa8df31b7c37c50338dae40ca7bac6d71ee9218601f88608cb317cc32c502f8dc640ba7a8c0411ea11cae3958014a15b019c080875b0e7942ae1cb854b06ce19d2854c67501f2424a853c5dd04ae095433a90a5887a10fc01850938bba424a83ec12d007241f2849c5db01323f9a843ce951d4e0bec7014e819cbe3b7c1a98ebe9ce70c2c84181f71d0215ac73943fd87fa0d961b28394a10b196c33186c8a08739d41a88e36a0671b6c36e8aaea0371a142a385630d9608ec7444fc78d0a16943644fc38bde07dc12f4f758db61b645b746118d4218442a4859f20853bd6029848a96973bd41a98e708da71a443498b4a8ac31a147ba85608da31b4432b86d29f5f0f5478cc0b501313a2636486cb11f3051c189486d895a122a430c06d0046081a3ddc7bb0f92421a413c6d72035200e81988608f631b5c7e147398e721ec23f1c6770bda14fc36b881d0f46217c2ad82cb08b21bca383c6770bda1bb636b86ec8ae3152440144218d3a209a133c6130ae21b5c0208659084221b43f188f911ea2294124833f0d2a3d8c3dd87c910f2400438389830c1615242cf869f0b06423c489858104ce0ff47d748f98ae21f8c43685ed0cee3f1c1a086d70bda19dc376885f10de1ec401f804120063a2447c859f1e313f1e36b86ed10be21bc3d8833b200623e42a4869f214923e6455907f11f13a0e1248f628fc715c443684210fc61b5c0208659120e263445b85ed0cee406c83f486da12e15c474190a3210a010432c88d10bda19dc436869f2126235a436c57108423a0c851908504a21b5c020865911a219dc2f686ed10be21bc43690a71f8e01cc03a865f06260d0436590010b3e235a853c33b2002235c2a490a4a1471a747fe4e83857e01cc03a8e8306720c4c851509f8f521e6642387989d07108412883451d06199c7e3509186824242741c073057e01d418980410cb23ff4741898d06160d047744e839ffa01cc15f8075062609442b88421213e3a0c365865f1f8d3a0e2cf83411d05427e03982bf00ea0c4c84f50a58c26) (ReplayFast.packedGroup 6 0x3d4435f86851af236946cd82f11b160b042a988d2890f01246c6804b1b4e2f7c5ee8487027611ec1d6811d005a47c42bf8396890f121c6c480491b1a012c6d39257009236340258da717be2f7492d802d005603c410c848101060e5a92dc137009236340258da717be2f7408e8481035207ac6d18219046608d46cb834d1b35121e0258da717be2f74930848124b6012c6d3804924ae3632240c481090e19d2930c0491b1a49840258da703d6495c10c5261846608d492fcd9706a6366a92dc0491b1a012c6d38fa524b6497609c86d0a4b704747d2802b0da2496611a8218a4af15ec2bf86c89f7f04d47df525583c6080a929c20705e208f42c152518ace08f453a524f8bf60de42b3524d8d5a1ae433a524b809e01340e8485d9fda21723b0c599101e1d8226dc3cd09b6132a42ec16910ba0cba7f6c6731fd921762f1825504ae2172924c3cd098d491e11d820aa48b00ac10352438b16420a7adc69308723d6a920c4bf1ff221dc857523fa1ea1c1291ec1f7223148ee21c923a9eb713547ad48598a822162262d02f0bc9130633984c1098a3d0c197523b89aa48e637992379f8a3e7a91ac61b0a164032919c70b1f3d48c68818fe11fd148be152869b0e8548b6341871d21693fb626783d91fd948ae39986eca453162c3114fad8a923eb2913c4d71fed48967a69030a447412c43c8fd8a44313b47da521f8b1a18047f4503789da40da90ecfd90b7e0c6290dc29504bd3fa62f58fe8a433170c18b8660a23346341529118a42f08f41055215867e09248ca52138b3a1b3a908c381215e21d43f383f4a41f13547cf8ff910d21bc2386c70d06a9483614a8354a417092418c481f903e2102904c3b90861481e7a68fd8a40b0adc08582eaa4073f7c3824f3d8ad63cf2900c141096547fe0b091fd8876443a8fdc4d923f319e43794b778f8e2dda8b8d17123f227a426a89f2a3f3134c26c8a0ca3ef16b41338084a2e327ac50284d7142d1abe35d86af0ce9045e0158027022e45c28fac2c103f147ce08e91f181e603c433a51ef88ae037408251eda25616ba8eec39d06ba040c8ee8370a3d715ac10851e9818200cc09481070ebe1d348158003013d3eae1be85fb1f55479e16e810e83eb07d41ba51e58fc21dba8f1c73d0f420a6a870c3b9076e020c04090e0a3c3034c21851df810601fc25951dd8f7a1d8a8edc7bf06ad2afe01b858f0b1a2afa8ecc08300f610c28ebc58d06e547561d0873ea3a72d2480891d18bd2473e33d86eca39b1a2c38051cb87ba0fa42f251c981ea19d28e3c0dd02051e7e3ae879ea38b079c10351c38a5e12ca172c23d00563ecc17291c18aba081a8dfc101001602728dec5fb23771a142b151b988c612ca8dbc74b013946d62af837ca367037c08151b1a34602728d7c75b020546b6005809ea35703748d4c1030eb21d9442a51a78f0e1d828d2c35f1e9616741be51a1810e46828d1cc930ea1459e080916702254686055919b0ea1467e071815102261da43ba519d8ece466e649809ea07f3d347be903ea3331b748cb88330f6e21d481f51978c9219448cacfd923273da418c4f57a14a45c4244811b1ead464611c8206a31f08ec102518d854a462e18582c4a31319e426c86eea30f048c8bd80e30ea61da40894ffb80823fea8c2d185163a1354589518589b2135c5aa5183888a19d28c0c439086a2c5a8bfc5b11fb145f63268318a2f7023c05551799a12322c2b58d18a2ef114c08151758e7a203c2cd51738be219e43765171a14a12328b7c0f900613d2e1d48f4aa2db07840fc50058cee401281ac6e504a2187c81a832ca2d708641425169886a117a8b3c75b0ecd45961529126a277094489d5163845240aa8b0c6792181457e3a6875ea2bb0944197515ba0561ff425151598d261c228abc64b0b7a12da8aac30b054a0c128a9c87710d2405438485b10c821bca8a8c6170d4e0e442c0514f83ee19fc2ac514d8d421b228a5c2a5109d45262e38320a28f19e437751458b721bca8a1c0c1014145060fb82c4a27f10dc25c513d86620acc886513b86620c9a194c331065144e63798fcd0e1144de3538674a26b17ec899c68d14e944c62e084b6a25f19ec860512d812600c2895c69f0b1144a62f889f0a24f150434c884e86530acc19451258cf61bba891c75d020144863a1885ea23f1cfc3a9511d829612ea88dc2ab063544663d58654a22f162c2b151158eb61cea889c5b70de53fbe0b08feea2230584887c3cd09c21332886c2510659442e7fc88770e11442643887330de5441e2f686770de53dde19a8f76a1f710dc87d5037879a40da87cc69f21f1441633d8f5aa20717c43764f5b9eb612dc2db85bd0de63f3438251018d02213a87dc67909ae1bac7ad84b710e243ea87fc81310221ccc7a686f30b621c1287ecf4d096e43ee2de8704a1f3167487950f79ff212e287acfcd0dd943ce30c8580a1e3079c10147ef8fde21a2877c35f072543b682d8868a1d740ec18d44e589ca42e2874c4e90df1439e3ec87cd06e5439609f8312a1c73fc425b50e18d921a1c18950df86e21ef403350dd8bf21a2437c45618b4e15821bdc5fb06f629d286dc66110e14366128828aa1af3fe441c50bd8bf242f286ac68320a5434e12185aea07b1bac81e50d186620cb2867cf3f219b08fc18950cb850e0a241278218a193))) (q (q (ReplayFast.packedGroup 6 0x326c07682e125a619d474a840f8af20862107c46500ca01848f784570ec6200425140b1804e086c0158ebd0162088c74a869f043107d6013821b005607d475e8229044639d474a820721f208620fac2df004e3ad41758e0300ca086c015802d1932326c3638eb708ca07d42a790f904323a5410e8e75236a3acc1ae840f1b9e115c1ba87cb0fae083c1c3440f8d623eca0fac2eb1c06086c015802d1932326c1038e75043a3a5410c85690af23ecc6e792f706ba019423283870fb21d6c3e681f485bf009c01586570d7a02c610d8ebd04463a5410c8fc10b01009e10d802b004e3af41148e7501621a1434382068163086c01580271d7a088c74a82190d3e08a473a8c9919363ecc1018dcf043600ac0138ebd04463a5410c869f045239d49808c9919360afc16f843f01ee389c1d5806100ba086c06d802d25a20e4c1f880b11b22448c8bd402785d6380c032806104360064015802d1932326c35883af0d7a1b1c9818fb31d6e3a546e7821d1cea46d47598457004e16747a092cd057e47bc3ac87630e9e200497984a2804f3adc175806500c201740138021003200ac0168c9919360e541cb83f108c6429424684a30cea103c3fb80f51b221d3c97f5301a6021b0c75f53038af60862980c311043600ac75e8229040639d2979c05d005a326464d846325e60e4c75d857707e24afc33a8d9101ee4bfe8bd8e26a5fb0eac97dc403072507d6032806123de115c0fa52f9a5ca354297bceb325eb0ed41be52f3875e0e5a2aeceb70d8a3afa175c21b0aba3a9c09c82eb06254bc6010801907621e0a2aec2271cea08bc75e8c991936086c01582211d2a08642bc91f10d0e1572977c6bf23e10bae17580f31932326c9778e95043a4bc473a52ef82724bcc75e82eb01ce03c410d8c99193615e49778f9aa5bf4b7c6c85123a2461d4a979c2eb01e6326464d8229045e39d475392f18d3e0b7a175c21b00560bac75e822325d50bae64c8c9b05d61a1c8f842eb81ce03c432b86b105d54bbe079802b23e20b7c8e052eb84323a52952c0870151066e0cd81ab1c05066e7598145254a373c0cd84590242037425983ad23ba3ad2952c17f1aa205ac7138089254a4b9a0cdd2eb0e96037409080fb08c621543b3875b02061164759819b25cf06bc6c8419ba5ce066c713816d1aa24bb605d809e833713440a583e303354bae06e81210eba1da4081811308a611642318eb71d66051429392e9876612ca973c087011e35440b68e26a5cb022404f4d138246344c08952e384860212970c23506254b7e13d8eb0a5bb16942f9863ea5b702f40e28d9088431c7c21052d98d8e1b0474052d7847a3e8296acc930f9a4b5238cc61b0e314b561b8800f013d4b4e110821d1d4e0b7473a51d580964752968c0190042021200fc1e70579005e00b801f01090b7e16f82d10ce9209603c807b059e0c4a2b9c661104a15ca967c3b7080611cc1c952cd85a2081a965c10f05a60b8433a51b3825246ca964c3b7027611dc25951b5876a46d23a0c23124a9102e01a8740870b0d742b58384819f00ec06780848803100420585e4a58f186c38d503f867e092481f50238a0a408a13ac69506820c2c8348fd884d709ac13a85e4a58b037c22c91dca587119408952c181be0b04080426584b6027212ec25d0b7209922aec55d05e141ee01b8127008e0e9c8b144a1820641ec25052bf881e0e4a7c2c07d1f094af610e81e103f946ae09091aaa57710c495cc5f707dd3ee60ec8fb902054ade1d4840f21dd3e3e06c8f8ea56b00e41d1902aa567023c05452b1869e332a5facbe90ad62fd2957c35119314ab62a98b1aa55732641a98cb4a46710dc91952a9809e03bc953c1551fcd4a9605d80a8a5472f8c0968c54a54309c45e8529f9042202294ac55318d541ae94a906b18ed4a76098812917ed4a6e0609299811202728c8c5470a9a464294bc1af05154a56114822318c54a4e01c803718dd1ece0f087b2a5234a4439d51bf8e7e1cec3a5875b237d4a463ad8106a51f0b749334c7d98fa32a410f8c8e98fb08b41118c7c92df01244b78c8ea4e70eb4939528d8c76434a5f0cbf508ca2f82945c0df20f92136089884d09411d263a481d8a4cf151c2a69266a5133df43d152878aa6313a942c12302254a0e09c927ea50331142888cbea4ff198c33785490a96123c2468403072949f622c8a50a4f7341422b8d1aa4f3313c22b8c54a4ef10e425c52758a8e152c1be52738a92152c2398396a4e30bec602526f98ee2ff41608cc2a4db0ec41be526b80ce1ef41bb52698a8e15245948b330b1a2cba4bbccc306a632a24b9cc670aa632e24b7c5470a9225bc4b9858d12ed2bd6331865b07722bd2933c23b040d499633f85530589498e62f8cc506a632b260ecd0d1a2e119460e52618a8e1524040807f0b5d49761dc863b24b7036421852538d121c02243c047090e35ea6d2c5cb0ba20a1a6c5c13b08f60472243c04b1b4e121c2418dac91a71a1c7df457d86be0df2243c487009236340258da71f4a36bc4698da91b160204041811d0056039c2be82189b17234c6d4804b1b4e01246c68fa51b5e362c92e811c9b17121c0258da7005a00ac07383970afb35e40258da7009236342be86570d0e3d4434292531b4a362c22b85531259234e0258da7009236347d28daf090e04ec08e80e70d0e) (ReplayFast.packedGroup 6 0x3a46e780f501ee048c02380db250a1d9c3b58c930eb6040c067820f1d660f8c75d8d510182027c04381bb1b21083e01a80c7004e115c22c8eb71d7214bc8ec83e70b5a354475e80c1074a40aa067c1230ed600d402380271932326c1f880cf1b2202f4175902b1d660e8c1d281099d6e1abc75e40cf88123aea064c14b0192364406780c11aa2074c08880c71932326c08492db1d620d3c7538115846a0bf474a4109839609fc13c91ca819f011c09180db250a1dac0648d910ece324c0638083004e00b4689850f019e3acc01c902b073a0e9475a8ebd080e0e542d091d8819f0f8c97c40c9817a461c1f8808f01b64a143b587670f9a324c0918047018e020c013802d233e344c75d80c91d6a0e4c2398eb7256a144435e40c9811e027c6a883e307ce3acc75c835d073a134c1b840c781b6032407480e71c4e380c08a8e3d018e364405e808f019e3adc00c80d31aa20fb42318ebb0a463e12067c0cf022a38f40638d91017a03240738e03024603a47138047004e036c01681091d6a0dd475c83df1d6600e41d192b50e621dac3a7820e86eb02f409180db005a14440ec8d130ef6118c3a7839307e245ea084c1151c7a031c6c880bd0192039c7018123008e009c06d92c3073e1dac81592b500663acc6a880d30211033e08a8e3d018e364405e80c901ce380c0918047004e036c1d583b707623ad475b8eb325864ad43b540c7819203340848eb300323adc1d183751aa210fc3b387cd09463ad41ae80c70772063475e8eb9089e033a251c3ab018d10fe06480cd00323adc0738e03022a38f409180db005a044c96184631d6a3aec1d592be86eb032400c8eb702123acc0738e03022a38f40918047004e036c01680c1256a1dac08992c308c615da00cc021003205041db8084821303241d8810925a10b861d6808485bf466c39d420fa2f6044c1f884630725081e35986bf1f650456064813d01ce380c010801905c2035c9788eb7010a3acc1cd83b907563af475a846506ba04543e580cf089e060c75c411580561f5c21f8386819f032401583750a9e154c73a810b040d03262518115026e083c75b8dcf23de115c75980cf0096011475a8d910752032496840cf9b9e128c0778e27022a083c75b91ef08a63ae416f80cf1d7a0e9c0138f41006a1cec649818725f147be2518115026e3d040678ebd041e3adc1d382df1b9e009c06d80210032102c081804b008a00243af8eb51b221f44064808507520dc475951af8e92027a8cec77d03b1045625180ef0326373c2518f41019e3af41078eb7074e0b7c01380db0042006406983e31d66115c205804b1d6a0eac08a8084a247070475d4f4189463aec0e08d91017a06ac71e48f98756101c1c947f789064bf2251c20f1d6e0b7c6e780db005a380c2518eb308ae46a423184650aef3aec97e8eb48947380c1078eb705be373c06d8577094646a235ad02b0d631ff42524577805a118c2328ebb1d6a0ea497d44a388a61ac223cc7e100cd10fe2b4856b25d5103e043809e85cb40ac3c081d8841f083c75a83ad05c2033c0108019005a4b3c17280cd080e02141c98395027611e430c858304f6054c0e542e59b9e0b8471e820f1d6a00b41d682df019e3af401a802701b6008400c8d91008a02f41728085028e3a9c256839307e20bac75983a520561d7c185810085d70f8c8d08d5085cb10a41728e0301a6354404380bd005a0eb406d82eb07e20e4c23183eda33a4a12175c0ab0ea61da47c2846310a90b9603c83ad005a11ec172420f85be033c75e8dcf006a009c1db820f1c0604ec96880b923aa1dfc17592c91d75083e1db820f0096009c0678ebd07420b7c6e7803520561d7c06d8101057e0c2c47c8ea685d7143c1708e3d03b20b7e6e78121025a04ac7018eb705be3a9a170c3b705c10b7e64c8c9b022f1acc97740cf9b9e008408b82df025204b471e80cf1d6d0b7e08b8dcf05be0bac75b845708a63acc1f68eb885d7008417542df822e008416f8eb705d7033c96c42df85be3acc1f1811685bf373c06d81030ec6200416f875f05d6009c1d192b520ee128c05c850f1932326c75f8ebb0d5218dc8f88fa31c06119475a4117822e0b7e35a8ebe822f373c2078d51087e373c06d8021003200b408187f70172030405d8e3d1b220ee417080851d6e04dc16f8eb5080e15dc08b42df85be380a08bc021003200b42038393035e045a3fbcd51087e373c17580db02061d7c3a68c991936027c04480871c4e364407780f701ea380c33a87f70d5e3ada3fbc0db004e102c1cd8103005a0b7c75a84070aef15dc1ca443f9b9e10fc75b87d988ae114c35eceb30d630f7c75c443f87761b1c36082e11d01033e1dd80ce881f04b40958eb70d8e3a9a175c02b0096012475a93031d290b961c9841f09650b860a280d725a10b7e06d87590eca4b0a107c1110042006405c8085028e051475390871c7a0bdc05e92de83eb47941c34027804e3a9c1178ebd044e39d41108e95043600ac64c8c9b03ea103c17240c7804200640638109010907d60138ea704423a5410d802b0432009c75382271cea08bc75e802b043607d42ce8206819f051406741f5804e0adc73440b1894646bc3fc402785d6380c01680271d6a07d415f82b701620b846e782df05de46d4759820f0d8e3ada170c0b103ea0adc10d802b1932)) (q (ReplayFast.packedGroup 6 0x3baa6edcddb089e37721f6c34707d91a363468f6ca1eb0cbc2ec85e30e36199426747a5868e4572193c7431039031e87a87251726031c9908b8b145a1e9419353298c3216223d2c2950cfa07dc185918d0f4a0d5298ac3b306f943d60639321262a43d45c953278b3a4c9634f85829edb17ec53a8f6d0ac543d65168295135a26ac87a8f7516de10dc9928327864e29f2992c68126490c9e1a28326a6430cc4990532586160a941aa87c30f4e449c8c68b9103e24c8e342859d019d1e963d287c0a643031c19a8b93145a29f414a85eb02ae077c18583550f8a0d1498b8821160221763028626818f0cec063885ca63f050408740c78e42031a98cc5d7099d031e19a8b93018e0cc4516931914f9207e2f3858d243e207c8a75319971607dc14a85e70cfa46343d4879910423f0c2df86269ddf09041504eed8c32085c0f792170b05377e7778ddf08ae3bb2063d319018d4c7621b84bca637013c02681cea03b40742f184caa6330cd498ac4e905d53946028898a818f031c19d885d84a220e60ab832a8ae717ac130446b8db610dc330438f81960a82063c33b0e4226ac4d680c7071305a4277885c818f1c845c9833b1eea2dbc0638605262a2c02063c251086e1a142a3833b0dca0cc453e815703be1a04152832f0cce4c5c580838909e62d441c78b910b3a43e430c8583018e1d042b2438f8d3615041c0857310720bf43fa846a8713094419782bb057219cc333830b172628b414a89ad13561a1437281cd039602bc0598031263212a4728811904f20e3c1c48b91010a150434c85a9223207c42b25319823a04e479f8eaaa62f13dc05b81cc9edb07fc7b6531584a23f4491182332627036415053118ace4944101530f86824bca986c2512015438e7f1843921c621c2985cfe9106a20fa984c33d06822a6a193c251064d4c1e34a8f4d1efa3f642df90388ab317b433b8558a60b0f3426544c989de1374264430386ae0c04181869b1a25132698181650992132c22183d900614c0e22083d7098d3e462148f90a603179c97c873924154bfe301829504e94bee390869d0e294be60fb824924354bde376885f1efa0cfc34a90390b7e41ba96cc3af072543d626e8feea06f10ec81b479d8f3a21aa837d0f51fb110b6216906ea4170a9c90545738a8215ca55fc591157d47de2d591f69eaf141c7ab52d58bd22c1a7c7c5e925b10ea60948f8e818f0ea406340b1825a02c2965c13f259540f6269903ca14f1b9485350ab80a642aa884c695221115762f4855c9a27038c689521981824b52908c60b242117162e29218a32f16ec8cb52f38c0640523c1c04f0f054b0609592c084cb030c1324385874a0e12961c12725854bbe0948102a34302ec8d051eb844647aa8fac22723e946961da91a48dd7135c375447d827611f22bac3af0ae9057619b815ca38308f48e052cd84764b32964c52325914bb611b9302a2db08748b652eb827e479a42cc60910b14b9e11c820490ab048442a47e98d4a1fa296fc23f01a1128e39284a2890f0114243457d875215f296dc3b324e943be1d490ee87fb0eac1fe4e6b807e39aa911c61f016e0a2a884c34324463d8a583d10920290ade15b8b06a5b343d480a52bfa57e2c7c2f589ea894304b425046bd8d3a1af20edc1dd03b60212969c3cd09c2132a95fc9eb0be22c8439189eb0bde2c6c2f88b2124a713ac86e51958b6216e48ca5065847e41928f7c2390541472611c820288fb11f408e51c78cc21eb4181519b819e0df21ccc3ab08060e628c3c6a70b0d45de02381270e7d44ce10191330409448e283848a81571a7c2c0400f8706003c05550878952122a812c0df025a45da7f0c0390f9e1cfc00483709f7317642f184109f1f11647dc4f6f828a035c7fd4f418d42124a75ac2411f1d15d62ba840507292c1e15a80308fb300bc1024783826e1e0a35ec71f2049168630e857786961c520aec4eb2399056e0ae815b1fcd157614a910309cb3f8431344a38d06139221fc65d0cca1b32144c3ab07290a0614485d905010fb6128832a86eb13e42848ada85d717e4929427f90e23d9c88d42799fce3d441af8675057200c2107cd270ab5045e27f8f6e822b068c0d884ca821304848e340c7a1de0d7c7d54027818e380c01680271d6a1fdc75d40f399264b92078c553160d009e0638e0301e203cc64c8c9b004e0e7c1d08108804f009c6c880c72246380a013c0c71c06009c05e8e3d03563aea013c0c71c0603bc713808f009604540738dcf006a009c39f8753015104560638e0301ce373c64c8c9b025a04ac75b81171d4d03263a992b2818f045475b80c70d563afa063c20f018e04440648237210d032610780c908c6031c041807f022a3adc75d827901923aec1078463018e020c03f81151d6e1adc25985271d0109e636585250965083e08a855c81ef03dc8e4419b810e4bb208ac0c91d76119475a802d018e020c23192fa8193045475b8127019238f406d819b1b9e03a40bf8e271aa20224089876719263aec97692e68337045475b812701b61f6408187590eca045475b812701b6044a08ac1151d4e04940648e3d0222036c0a981130ece1dac6498755041e066c0d78eba8337389c29b8d9103a2023c9768d51030e0f8c0cd8eb8822b032471e81151d62083e0d88eba822b045406340cf8bf6158a064c0c91c4e) (q (ReplayFast.packedGroup 6 0x48722e1c5c3232d4e262358870a70f184c80c53859e1e3c1c22b8deca70717c4837538182a603e29bfc65d09251236246848b087a0e529bec44f1e0d4dee0b083288e2f142438b46ff8bfa1bfa9bcc42506f91bfe27583350dfd43d6281834902d243d29bbd31d0cc14dd6352850920194dce281937182b24b4a9b7c3cd09c24d26887902f0882110c9a485e4a6db01dc020803b00e24aea1bac50b06e94dae0e3871103913dc62698f7126c542fe85f8112a6d30d2c963c50b258d4d9e9a689f6a6cb20249b1c4d31f6d4cf699e8112902f208440b535b8a121c6a9abc041007e159a9aac34922754d363528509268f18741a5871a818f1c9c063533180d200c28e9c8650fda1172262c6e302c20944262501f827e043a7d3c16122793e2e2a08609078220ca3d5c86522051e3e37787ab10d5031e99980c68d1f3e9c1f745b58dae0cf4155869b0b6a3e2c3764303855619e480f426182d24cba063c2610e42031c5b684d70cf21bbc42f9017213a105457f4261a666098419e80c70cf217a413086ed10be3df418185c720710c0e13080c70cf217a4376885f1efa1c8481c824904960c0c99f8317141e031c33c82610bd21bb4432885f1efa4cfc36b850f086e1a3c89386790bd21bb4435873710ca1ebc3d3830b16920d541638297053203fc3c7468f8e42270a181c261018e1c8433c85e90dda217c7be90390492283c06382610cf217a4376885f202e219436b84d7086e12f418b886f0d1e449c1308317018e1c8434382490b7e19e42f486ed10d61cdc42f8f7d10ca1ebc43388210a1e474c51384a90c320c0c91486ce86070c2436183550b060a641068302a6570adc33a531d8b86194418c51d38cf21b5c50182ab207210d434d85c3109d407e21a934c95c31cac3a34261a6662b843908ab1018e19e42f484d70de6217c80b8ae104c20cec39081df203e052c98b8a8b13ae18142ae501f89ae48349954ae195c20982754ce431d51377e2a9837295c30cec57084ef203d2b86063872115c2474a59ec4d7227d2b8619d85e90cf21b5c0ab84f309ee0ca4376886510be1e9c80b930d05464c74570935714ca2cf416281f7086a377c0f88b6326462da2570c6790dae10dc7a9909d0b824d1c570531d941e42744f251d3818e19e42f487210676055c19486ed10ca1b948e98251261a19c427381df03963efc0ca91cb0bfe15728e9c33b02ae0ca40ef81cb1f7e1b9433c86d7141e4d6c2738437054a06548938a2704a2152430c91caa297135c98e44f18d0a4c42130c72109e2098406389d7229613bc558514b8cf2440c761c85f202e219c2f491d289e309842778261018e17a439086790dae4d5426b84370de6219c432885f202e3edc89f8f53029616f42e082511d8613c4868855d1406270c34d914aa1a30acc8684ec38bd23b0c4f244db8cba1332130c72104c2136c9988ab089b7098406386790e42136c9aa535786162992996c6790bd21bcc42f901710ce474e7a98ec390423b0a886c3a30d690cae1a2832a84c3031c33c85e926ae1bcc43388210e42474c130932d0c4d09868e980c70cf217a49ab86f310d61cdc3908355061619e42f486f310d61cdc1aa8359025e10dc42f901710ce20843cc850f221a189c2df85bd04c23e2425e535f9442163451351d3818e19e42f493570de61c8414a89d7086e217c80b88650f4e19e436b86e5221a0944273830b23a60a9416381d3224e03ec51385490c3210548e589e5032a052c906510da6be055c88682b313854d861a29316a6bf0cc44e1535d8cbe199c367535b8652270a9abc0c70e4219e426b9356a6b3162c8de5357a6624d5a26dc16109b54d5e5589355941e404418593539eda29929a8d03b22054d3634d886ea6830c2c163478f86060764108878f0f014c8602880530b11483621b93209d870a542de86269c87390c76151af8c3a1c6a808d10320224832695cd2b03b13e2604480c1235d39861a683531cc113b606f810088c300d401c846086cb0acc3d240c78e4e031c39093410e4a0d9453e84ed1f1228b42f5824920fe1edc3cc882125f2097c5c581f126a13e2639087251f1213b29a5c5410d2e1d0a1b2c72109da139c39280c726821a1c7c4934d16de40dc5a88435145a17ac124907f0f6e1ed47be879920921efc12f81f106ca2e2c33e934a86cb1c942fd91bb0b4e167420a858b0d521b041b28b90a69b1c8427687251f12031c9a08a2d0bd6092483f87b70f32208412f81f1269a19f45c593518bf646ec20a858b16024d3e3028624a69b10dc83f87b71efa1efc3da8687269709242f5879904be07c441086dd05560cf4893835517220c2434f9323171614fc9a28b5109521b3c2c5862a9f130a545164ddf8a82377a276c72517250d96580885916a210ec2768f8906ca1222845c02d005e422a9a4c253049e00c29a3c69b109d4d1636e82ab20fe1a6c7c353438d5a4b2a9a0c7251599390e1a78e42a67f0cf488d533d802a1daa99dc4ef03914ce621d8674a66f182441a5335805e0de4988431d897a171c18e415d8bfa0572999c4ef2663056426d532f89de4b4a386c70d24154cb6302932b882a2a2a6efc697109d3776074810e9bb737746ed8ddea6430f0425e515d8f820d527d3c42306f9031e39380c69edb0d1489d4eeb8bee3e9a063c721018d37766ef845308b2) (ReplayFast.packedGroup 6 0x42543ac4ac38bee4e1a55dc33f1fb23f348c44ab38c161c1236ac3c10da91586342860f0d3a1582555c68321d12a8676a902d1d2115862f985a525ba3f1c2b0904f0d952a5606a82a0950b19dc88149d187724b8a072cac501ca128c55946d58c16438a1e2c5f50e461a0c85942a98a163d72072c6d5202e0aa45618abb15423d349dc8ac7158a17f4341871d245a1be485b8aab09a22a5428580e485531b547a69017158a17f455d8aa1152a1a0c39186f9216a13445558fb7108e2a142de8fe3158e142c35e40e59f6e2a1200ac0e505520f141e380148dab20fc56285fd152a1b5426884d3155605649b9910f27362b1c32e8a8513a21be4305872326ee2b0a36acabb15422a5424b86d4958b2aec5508ac51f262acc7eb8ac70d26430454a8679092e43fc28950c19f262acc26c8a949faf2b148608ac30d7a3f5c2f889d0a18317a47eb8ff786961a748d74fd79f262acc55d8aa10a16140c5428aab09aa10e4a1c92389f273e4ca188f9327f22b1a7c9cabb15421a4c54a933321f62aaa55dcfd715763e4c55986a10952430496a87271f8d3f5e54a90c11f262acc56294350bda4d345638fd71fee50ca860c68321823e4c55990e90bea50f2860cf930e4a2aca385d36309a61c2a7c9ca951fae4d345638f9321822aac9b18ff910ee50fa860d0c1022e2b12860cfd7269a2b1ca1490c110be405c7a68f83155645fe21d84ff22fd43068608a94a85350b426a9428a183136433c90c113a13f5e5428fd7288a2aaaa15c2a50d0219827ebca95150a3e4ca1b942b1566134c21b869506823f6443a887110423fc425b85b7082e27447eb8ac2a88b056427d5443a02a1bac438544183e23f4aa1fc6950e0950f696a84e90d421c9434184a921ba1b24366943b8772434a96acac525aa50d454a52d5a5aa50e633c8a94a5ab4d345638ac31f260d0496a5437882a2a12a1ac4d7286740dc5555431818e2a52a17c6450de550b626884d51f6a2aaa7c9cf931586180ca15d34d158d50a60ac8aaa9f274d34563860b082e2a12109c2131f25509e34e871a8f6708743d954258d061be2a11c6bf08e219d2774c3511dd1445609680df222950860878192802b00543bb814e865709440ab832aa83f17dc986867120ae4e1a9ead12f03ee4f544324d1d88723e7a2acc5591a3a441aa0ed0452535506e0d68284a83303742055351a6a241faa0bc4390b6950567e987410b05504e7b38733207216e43764e6b8ce239aa9c3c6e5270d377e1d28ddea66b17ec99a4eeb8dc63baa9b6c69327c94b36213936ca26f1b8c89b47178d4a1c5a8a7c5ef229d215e0f392cc8b9f138c19a8161065a197c2e7885684f3014c13c50818bde453c0fb9080a82317dc31f540f8252102a2e4d1270b91503622e836b217916ce21b84d722621bcc2d985b7109e201c7a9540b866e13a434554098bf24d5aa03c7390631501605b81668b9f173c38054038c0a188aa00c6010c454ffe80b9362a7fb3df418f51678242459a9fdc1590391459e06e9166a7f313e485b50eba1d61bba52cc15d14b14fa635393e8a2933d9c7f89148a52f06c494b53f78c06188a89cc4d522712136093884ca293452425f46fd8bae0fba345c68b0df94cf6093933ca7eb1b7412485eb10654ef615586dd09a610dc9de4a6f8bde29ba90ed21d27c94fce027804d03914fae30f93eaa7e33d8495953ef874e1cfa9f6d04b10f21ee47fc84391fb216f425f5115a22a04129f5c0b705094fa61c88492a7cf09249f153e58c163f6297bc2ab08970d0c97b4449889611246f753e38c0644229f0c5cf0bae18fa9efc0e9263d16163068584a7bb0dfc1fa53db82aa02cc0e642ad8a8a0ab43a153d9814605540cc53d7826a0472903c437240d44de2a49136a79b00849e6503b863240ec379520789ae133e26785b30b76481c3794f8f8c063e3a9eac7a705894f4e4e68f6b146d4db620b936ca79f172c9e753d18bd21bca9e7c3ef076210c29e6c06b021d4f2e11f8fb0944717f451151218a7e448488353c9871a0da29e3c6030c162bba9e2c04f009a071a89bc43b226d4f0e1249108a78310dc21a8b36815f01ec05790caa263219442f884f202e44c28a2cf670e66451418c53bf82b24e6a9ded055271a21cc2dd884ea77709248b9903b06314e261288839866a20e208bc3cd09be045a67bccf72711133e36b8661109e21c443284cea773180c7f1538d8db61c14439938d10e141ce8398fc2a76f0a9c165482390460b2a944c2a7049207dc18f92890595473619b91cca76b213c40384b6a767178c14353b19efa20729d7c68b066e1bea9d6cf6724154eae30986e30bee4dba9d4d39922c14e9e05b81cea2ff1384924445f90ca1fb422f44cfa2fe1bca0afc15f07b2133a99bc541266d444e7f887332226452a9d2cfc5167939ae32d85471cd60ba29d1c0bf25654e860ac8fb4a73f02f40ec4f65867e3d929ced03f0f254e6e1e9850109953ed627f8fb4a73340ec42553978c164e0a98ec041007a376a7aacf67263a3d52263c4c702fa133a9cacf4f20014e4e01f803d05dd4e467be920aa71f05bc0e7538d909e3fc489846558db2195297bd19525ed4dde2f58fd6a2171b747b3937690a7442c42952d382c24b4a903d20710bd4e2e1518318a43b3d7c7cf51978f6a465a32ac5c30caa213c825919790e6))))) (q (q (q (ReplayFast.packedGroup 6 0x596941943b0a8e516c394816518ee5244a2f4165a8b62dfc2a38b89134e268c934949d18ea134c0b28b6ca93b4a0ca2d87290cb61bdc511545ba8b64a0aa4acd291a0a154c63c5283a92a15242a6823f043250ec2a38d291a0a31e46488553170a15ac9418d10a50f4a1c62d5495a876151c6948d0518f232b42a98b89052a2882a1dc5470a925254a1d549b99b2334422b8bf0a8e351c4651549997fe4a2c61d5497a51630a2a2fcb8928be29eaa3bc5dd0ce251daa4ac42729294a362a38549251952562a4854d04860864a4a9496a51b0ee494654978ba61774141922324b9525636185490a9a090c10c85d30bba525431d8285038a3492a4ac6c30a92198c2a390e121a54ec68a793b12415524e31d86caa9230cdc67254759952151c2a6807b01a60814a3a527ba4f62ffa61fcba31886096c61f53318a9a152c0389330a91f22ec45b815a985730a461583531849309e6138c2904b62e82a46c6391989522e338865b067206041765489992a319c12d8baaa90f198c32d86cf0c6e1b32a42c7350a31520e63f856b197552062a4854b08f60e5aa3fcc630aa6321a96bc547131a4b5aa3ec5d30bba41b2a3dc3b124e94a0e2a38991131a036411f86630ce219a42a4865b075620a48329283215551e68468706a8ef056c1965287a50e30faa3acc7704b62ee296bc4d109aa05945b146518bb6173432851ed847a4b5c1dd91ec82cb15342a5816495f718043028afaa8e70a9c162547197d6115c64f546f8b9a196c0c281870e0151b663c8cad04b62eeaa35c6630cde19c4334865b0352068c854407d8a8e152403e807b0b5d51a63009230a8cf0a544fa416582ca40ba9afc5470a924d7aa32c25b106d25de4bb8c5aa8c3198c32d94610d954aae9558c48a8c7151c2a692e6a8c31b3c29a8728a8bf07dc515540784920a9c1a9834f280e3f0aa2ec6630cb61b2aa2dc0c7166550de2a3854d286d51665118728a13f0a9c33f824903ee3f0c84f82c498eb31d42a98cfea83b313c5d88c31018204a4a0e400b80164bbaa2bc6cd0776403aa2ac0c724d1313665b8c9d06a63132924c0c70e5148ee1db84308cd70edc33552259f8a462247bc8f71da93e0e2698e789d47295c59789f51666207c59448f79e460d4473745ad85b60c4a2d5c5ab0b5a021227ec4fd11ee128c47944fd91ee23cc297853509fa241479d933311e2135c4764e198c3610c247bc50f00d601bc25984fd11ee24147c184eb09fa01440278f3b1d46386436282fb1de13e0e2688f8311e2134c4764f83887649227a0c053009e3d0247bc4fd00a6013c47b88f11f063d0621d8f409f07143c28e461b8c360f2420848f789aa13f4029804d092a3e0c47483c90822144c30d8617102223dc4844f8389aa13f424a85130782014c027881310223fc47a68f9f108e3e0c21988ef12121a9424948f7a44a039228ec06f00d612ca27ec4fd11d21474035806f0a0e12ca27ec4fd120a23dc33c88ec89fb13f428e88f300d601bc24a84b311da48ec28988131fe24d8c27f88f0a47717e4342802300da134437c87010d820cdc1018fd291ef147447b904191e6136447648f7892a147447990ed0ddd13f61f8851d00d201bc21884fd120a1c8c27e890507e201bc034851d086217dc341904089fb13f41f880690a3a01bc21888f700a215c4a2a80e489fb23dc2f686770a3a23cc27e88ef2476140c47844fd89fa23b486088f0a8ab17b428e88f3121240c4438873323f623b228ec51d09de23c228ed4550a4a1474a2b46158c2a1a8c990545791da135c48290b98d0642e2a2ad45509ee23a2a2ac4f909e613bc48488ef0daa23c2a29c59f01554b5e01f92d6a8a31a541a09070a1eb013c0298492899f0a94267471b82d243d433386730e3538762328e1ca0a30d4478042e180a60b82782c4d920a137ae7828deb08ae3c2a9f6c8711ece4e2619f920aa38f0a94340830b238d45261a29388864310e49f69149064221c42df8fd8a89f0eac1cb544d8c8e1bb2995c6870dc6176c1ec932a85df060c177544b886a1a4c32a468b866e1a2aa24d20b26173da49b65101886e4402437c3d5016a1042413c5eb2615194605183ee8c9f209c18f46438c9e190c324865110dd464e124833f0f631ec4a248647232551267ec86410f61511e1a192f2a87b17a437653af8bea4ebaa1ccff910ee203482592f6a86f08f4102464b8572095419744b9897612e42de864b1fb1445e37a91170c49096612c8832a86b0f0425d54338f4e463204ac095006140162f69004a6731b8c99c54318ca6192c322844a822b0f3426f8114a85b1a1c01f803d05d943460ab90d09e0737a422c8f02a6331d74397805702011ece02487b2951b29fc68e8a8c8e374c6438d54298bda43029decec90aa639f29ccc4d7220d4e5e1a09396a1fb098c061825e9ebf405c87e4ab3a6c63d7c5595387868220ba97bc33f22f945a624b9168a5c70d0480080e4a2a7135c7a98ff922a545f680a87090b7e45f296ec503268d444e21a9112a5ab056488751afa09621e48095113892e11727c3c6d905563e1c7b150ff8d2a4ef2874c69321f5430621b84d7247142de8fd88031e8d42d61559126a1674e948fd50958b1a5002827c43709a648e27f1c69525ed3bae3098eea9faf17a48fd4f9390061bba7aed39922e52b1e26b9112958b) (ReplayFast.packedGroup 6 0x62c1f74ccb9fc21d2a626c1d3002e313264ac5dd0ba641b433786710a9215342a58c94987315545e78a7d135617742e9906d065a19bc33885490a9a152c61c8c959f2a0b8c1428283016606fc0dc916e98730cb42aa8bcf14fa26ac2ee85d320da005c338865b05da062c0ba810b21262fd60598fe6979f155400b85470a9a0afc5e78b8b041216645164bcf97ea198c64a80170cb630e436782a5061632dc5e7870710ca1e9c93292db19712f3e2a38bce997b005ca2e4c958b162fd6633834517e9025e01e854d0a96025c074803098cf174c2ee82830aa233d261cc31517e9307e393945497eb0afc2aa833906592e66124903a8aab0cb419b832d002e155465b8b9917ea307c39185cd0cb61be40c49262983f151c5108549144e005c2a6820918ce174c2ee945f0b1a330c2a88285198a005c37b86c10e4a32f450c81ad25012fd62a38a210a92289c00b854d0412319c5fa945f0b1a1e3c6614bf5802e523400b86630e46409a5ccc547002e15341048555173232dc1968599183e30e464a828d17e932562e985cd18831c8c31f4c398a8e26444c6854d0412005c2e9866f0bba19c42a58551187252241428093031605e401881bf01f130e600b948c983f151c00b854d0412319ca2f8017196e0a542a38bf58e1a2f3e1a28ac09733155400b8b990e4633125ccc547002e29cc4e1854914ee29ec2c68295198632543c7c07d1ddd1556196854909d615541858a768aab173432d86f90a8e0c2c19a85548aa315242a6823704310cb63c78ccb0aa20cb45cc865b0b9a1bec00b85d30bba19c42a3855505d239aca31941b2555155651f89c314e641fc39187b714f6208490f432d802e32d42aa832d06162f3a2a8c017196a15542a88bf5213651da5fac017065a32d42aa8bcf91c651da196c6710bba0cb465a8555285a056a2a8cb990aa2304c00b8547036a06a40df8c2f255631245e7808f04da02f464180a90ea61e145fa8a7314fa28fc8c8867718d64d448b64bf58ce22fa62a3854d0cb64b9c17445519732005c65a86710a8e15242a6865b05f6320c10c8f95046e0ba46358ce5138629cc53e8a3f0aa24d425ccc017061632d22aac04f00a215525c2c4e70e51263e6058c1f0ad6305a416d27118811e3e2a480170ce2151c2a6865b196a332c1858a7705d23e5464182fb182606a497392aa8b330c2c0fb8c668aab304c17d8c8288b70204041831288ab2fd45fe42ef8ce2173432d833705de473200bd47b002d113683c8b22855b30e469441658a9a151c1024017802e059416c926682cb005c0b2943b0612174c2a385cd08aa264415680fb05b616b4539823f054a18fc391872717162dd496b867b0f1e0b1a156c2ad0d8a0ab42a384550a922e144c78829287641ac94980170aaa05943108b29018e2dd45cb8be91d462e645fb845b08b2113468a86f7171646242cd8865105a449c7cb82a50b313a8e22b844f093e2fe48ba81d703122f8a5f4cb9717e633f4229812d19fe45d40eb8189189d2e5e1d283a719f916662cc9283257a322c22b8be88b3331bc95e8c8688ab0ab42aa882928fe005c5cb85ad08aa111c2b583a102ca18842cc45ad827e16b22ccc549105251fca1d906b165e1b142cc9295105631bc3c481e104212e5e1878b970aaa20a4a3f8455088e15ac2a4943b0b9a05942e9823f0c7e2cbc0638b7b0cfa0e84024906b2526005c1848a770e461b141528b91252a13645f98c7527aa06440be818928392e5e2a48555105251fc22a84470ad650ec2e681650ba608fc31f8b2f018e01ec04180170bb6062c0c78417257520a62a4854d24b111560b285490a960eac20b8394888f33ec2a98c70855b50ec2e681650ba618fca3180d9047e198c8708547210a051ca4a8828802f50ec331865b002e1b242aa8ea3251e44540b28723002e155431085470a9233441d28b9718d633641148553088e11542278b851716166c3778699105a219442f8f97224e0ab415281fc9d47005c2aa8ea32936445294ac553250731cc22b8be6a22b151c594929519a13a8e2a3854d231d31de5d88bb508ae2e7200bc6c5028e15540b2943b0cc6174c2e685490a9a152c32d863f0df6438411f80d904324b4400b826700620b844cd8c39992215ac6884555a87634a4362943b1a0619c42a38d1918724a0c9af806f00ee02041898ea30b5a0b645fe8c7708ae2ca459a855513ea4d4454d8ca982b64c3261cd43b19ca50ec11a8c8f009208fc654823b18ee086c6818d19074600e42a3945917fa115c59489f503ee0a4c12d9115177205e461c5459846a323c024823f195208ec63b821b07460b6c7df81810316307c62d8bb9024e0314a32535fa8764d7c09f85ad19c94d7ea1d854d0a8e081463b8d191a0605945fe8457165225144a089f503ee295c1888085053e51d2941d43b1a521c8c0b252798cc6196c74441658a9a151c8c7865b2506059493c945528b149e60b28ea3a87633920b2d2832876059437b817d031e1ca4362850f28aa340c68c8c3925162ff20b2d28302ca50ec75187290d8a51542a3854918ee340c68c8d1f089e2ca45978b350aaa180491889f49d474a0ca1d85470a920cdc75186c524f2340c68c844f1a3d49e694183370d8a151c2a48ea302ca176c2e6935f052a49e41f7545b847e4c4a93cd2df031651c2934d27917c5)) (q (ReplayFast.packedGroup 6 0x3e40c58c98a2db4abc8b6818b17d545b6088866f0ce203ec9c0515f981a07046534c65843608b41148c648017324c3ad800b013d44b631b8430a23f03048d9915f25c944561d0902a98cb151c2a6820518c942b610d85470a9a081483550ab9a3208a463940f381e61cea7d0c8291f41426e06f840aa0f31884150500f8a8e1524807503b885601f27fdc2431ff5403ea4385ae8c73013c31c4599a8f616625d4c0c501822ea27d8c131024630627d0c04b0092322265eccbd1a153d8669592b2909b038c4264d05867e0392681c2431f6133fe2a6854b009a024c01881a18cde19c40d381a101f133f60a992a68e9b1d340cd4cfb8cc6196c3674ced82425062668c5470a9218ec8074cbd9a2a119460d4cb98bda19dc8014c9f8c0e48fa643cf6110a9025602780ef012931be1d69480989f176c2e683ee8e931d240cd4c4d8cc619bc2478c31875649fa60ac6630cde013c029848e965b46145bc8b2d09a62d9a5fac17f07dd2fce026912c97a30edc259463981ce3f9a2ccc5db0b9a18e41f7859917e6062c6684097809a025a4c5c5490a96513a31cc59917e6063c66840958a9a152c01d80948b33166465c812b01f619c432d8c151862037c31c82bf05da0404a318759193e1d3c4c593a317a1262e2cc80fb0ce2196c31c82ed28c6327c65c8353069a313c0d68cec8c73166465c8639189e262c31c8c4f0b3232e46268bf517a131361a7827119d92fd631c8c4f182a30c406f8599197204ac62681010eb21d3c5d8c0bd256518e62cc8cb9176218e44168c86976332546378c151862037c2cc8cb902563134080875f0e9a327c5fa8bb104b6319a64ac5470a9a0822633c08901860272626c5991972151c2a682c1041231ba60acc15189e176c2e68cbd182a05b46274c158b3232e41a7835319da327c1368639190d16666828c95193e33ec62780c50252166483c80350d86340c1168c67182a313481587fd0d8a33f47d08cff08a614442534fa182fa3342633c59918ce1d6c0848cd102fa33fc229909a9a0308b48ea4cfb8b32176c2e6816d197b05c41f74599997a319c6498c310b322ec406f875b1a02040265ecc67192630c42cc8bb119f632f464f4d0180b64b9267dc0c320764a6265eccbd189e0afc0a190cc997b30c42cc8bb118ce324c94d903b192a327a2cccc3101be41e4633875b17ea313c0948101057e499c63785991a0208941148c9f251a340a2ccc5490a960e6c02f85990d8e340c62683a1197a33ec3b583950eaa0fc4203917b17a11666069803b19fa2e5c2cc839f1a0604e467d82431f4141e60248829190d340661880df18ce1d6c627812902020afc6808c9f047e4a3496f863d24f134066278129186200d4062873f0ea641e401d80fb0cde19c42a6854b009a024c01880f90382340284dc6c519f941e69598bd0a077151c2a6825b231e31ba5e7c0df179d319e4148c67182a037481d8767076e0eac83c8cfc802747ac2b58013070d40ee6338c150ece037433186710cd2152432d903b19fa49fc8559079a58633ea81dcc67182a1d9c0a3885508c6340429184b2997b30542a4854b073616643638d03074233ec1cb8ca988c621522ccc39b0cc619c433485490cb633f41cf927f0b31319e6548ced197a327c6338bb11fc24a82633c751195233b465e8c9f18ce01dc06c8139009e321c3c585470a9a4b9c63781e1043a4b7c10885ab1a0615ac1d58cfa9fc31d44751c0bb2549319e06c823f0272013c04281a9037e00ec6278bd11762319c9524cbd995233b42e985dd051a06fc1424ca98676174c2ee8283192b341460fc63d28b518e631c82210092151c2a682fb05ea30546768c1f037e06d46278bd118624b9c0978c6725664a4c88f46399a0a18e417d8c1498cf02f495046398a8e15241cd8c4d0c72340a626c39b172e0e84a408cfa987303748564c1f85f60bd460a81a919d92fd60c28cd08c73090431c85ae979f04a4080498b86a6327a2ccd0ab19f5154633f867b143d0cb605e80c517910a1e9588cb4802f1544196833b0ba617742a480171f2a262a00bc0170ce2196c176942d065a0cec2e985dd179e01444168599050d2f3e00b86710cb60bb4a16832d0676174c2ee828b009a16660858bf48aa3154400b86710b323a8c2aa8a3e8b3315342a382090aa22f3c2ee8671065a0cec1978017183e1664a474c1f8a8e26342aa4bcf802e151c560859913ad262ea31828292ef330c17a8c8e8aa30cf4196c32d0aa225dc00b86630cb6524a4bbc0170cc6151c2a4865b28ae1b2a416c5490a9a08cc10c4555995201442aa478f905a31122aac5d30bba0d144c58ca88aa30cb42aa85510f1e30e22a8c727065a1554262c63d0e510cb62aa832d002e174c33785dd0ce215342a5906d179e3a8c2628c67183e154414281b9035a02cc0df926312ee00c407c8c4d018e18dc3944c4d8216295a2a8c0170a923e542a8948b12ed30e600b9460983f2f3c2ee85d320da19c400b8ea31951131600b8bcf1872174c19686630bb6151c2e6865b0b1632f464a86cf092a307c626833114e629b438388690e6a146c26884d5098a2992777d11f256532a63388ca8989b32541a28c4c992b0cb42aa8bcf0ce2005c64a8ea3a85a238a64acea30672005c338865b192a0bb2751c6630b16005c32d86cf25b6176c2e6818f1cd7) (ReplayFast.packedGroup 6 0x10403b897d09b21bcc4338d271e9213841e68dc72576115ca2284b31d1d007645b81f70be21b5c340843709ae1bcc433885f1a4e405c7a4914f0b1600744be9363123a105c5d3915112a60a9434d9120803b162c01e801d007e01dc27384271b8e2e9c20a84570c321a7c2c08e8f09520e4a4ccc8e3116e1a0401f80410cb21a142b289a30b161674a348998979725040ae8bcb13552f461e48430979719e445b9351212e241a5e4c33316552f1e1c08f2e978b19e4a0b4bc387023f225e0c8f516ba24025ccc5f117312efe04380bb23624a925dac72328492e9e4d1858d13312e86839914e973f1a142fd8566973717ec342935696bb1a24a0447bb8f76482a581cfd91f9a451a4bbc0bb190e4a923c7c051009a178c2eb828a87070d7403387e123720e0a3c5c3531c1d058e0b182bb261912868fa8267a34e4b02078c01904ce03c46028185182511562cc836b24f50bbe201828881e3099c078801902fe062c62440f184ce03c40b6817900323122078c0f104ce00642cc836b0cde19c42a3854d01f21e2c1778bc3017e310c1db92e717524a1c22a81911891115605c8267007620b400c8be30b32151c62b8459125e41943c742ef8cde19c407c80f104ce00ec02d85db028a061c0c2946f099a0bbc05f8537076e12cc23184a1175220b466e859906d6152459686511fce014c22a80530b32037422c91dd19a912862cc8c29194a2fac071845923510bbe0c38599028a1e2c5df8bd708b214dc1db84b308c646aa078c26705de25dc0c2818719b215342a392e70b3231344c58ba909422fe45f38be117fa113c07844a199aa037425049778032016c2cc8c5517c6115c06e81030eb231344c5876525863142177c01905de310c62a8be3017e03745e1809318a2128623284a085df099c2ed866f0ce2061c0b6946f099a03e43c582ef16062f5423289769607118c05f8ca31316119465042ef80be2c0c4bb80bf189a0bba4bbc97717a52c0e337805f0cc60dfc24782ef017e2efc06e84a117a91e2e01d854d0a962fca250c05f0b32115c05842ef8b320dac6518beb28e2329406e84a1161a135458142678032016c2cc836b0f16030c1338c4d13160bbc6508c43181a06e40c18beb28e203748ee42ef85de099c5d48c1f21090bbe5d48cfb04cf2d743c580c301760edc5cd82671792024c0a286630cde06bc5d042678f1602ec05c8b5d1736099c049927317b1099e1778ba7105a2ea41db8b9f0c7a099c5e04ba785de2ea4416898f176a2e9c5e0cbdb17a615ac5e34bb5905a19c42a3803f285a1e441909483061623423c8cc8f05f6330a177cba90ce2151c2a4882d05de1e445d3803f007a260ca1688d724de25ce2cc836b0aa651fc4b982fb18112e9e0268ba9076e198c32d88fb0d9605141db86630cde18f48ec84091743124c259479197821e445e342ef876e2e7c31e82ee973f174c2ed85dd08624a5ca0242ef97ba099e0a2823f0b9a0134832946306260bbc1334b9b876e2d743c580c30176006405c8bc318862e6c20484310c7a317a5cdc01918b12d7600c859906d6176c2e683ef0a6614c462f49779862262a3c5c59906d6176c2e683ef00322e8c0c48bae83eb05145e841b98b320dac627401980be166406080bd037200645cd8ba904de2ee45d3809317660d742b5878b173e25dc5d080e303ea2d741c391e525092d760498bb308c611945db8bb50a4620ee1db920083eb0064060878b173e017c05e8b9b037209bc5d38ba91772024c5d9856b107616641ae804d01722e740fa8465176a0edc83282fb175525de0dd8bb683eb07d442a483b8b32151c2a4803f1306154c5d2478b8032030405e8b9b03822eda00cc01903722ea4331865b088f33ec60f86c8803302f400c844717a616640dc8ba917b615342a392e7178a154c01d80b90a920edc3c58bc1105a2f1c2b5898520ca1e4617d8bca8f170edc2cc80bd0032111c5e9835d03722ea45ed854d0a8e4b9c5e28553007602e4027813b010a08cc5e3856b0c721f4c6ef463980be01744078596865b016c02f832c888f02f400c828908062f62049c4070511006600c804d0076024c0a98fe6864316641b584470ad651fa02ac69505560c8200cc04d0076024c7f381b904de2ea42a6854725ce015433186710a92006405b8271107625dc144878b038218e49a38c6318e231b400b856b1a091e2e06d85990bb619bc3388549180603e46048c0b182e263c0c681e106ba47ac07284cd16ba1e2a144c5490a960a2231cc977012606e4026803b1fce18e40e0811b13162fec67085990aa6013401d80931fce036c137805b00be064464287d30f7a1e443b1810308b2323468581e123d532162cc837706e611641ae8d0a92ef06e4138826f175233d4694863d28b625da5aec5990072151c2a481e10aa61cb40a68b5c97530ee4668432d865a044a3b6c35d070500660dc8093009a00ec7f3866f0ce2044407c82710eda036c0dc826f009a02e494284631316006417e82fb19de32dc961823f027e19ac678401981b6321464482f7258631fc645823f00311db60dc827103160134137876d0f22320c2a6854725ce00ec02e80b905fa0bec6368cb703c208fc946813f0422021467a83ab0ad633ba196c76b0fba0e0a0dcc0c5065a2ea48af8111009a00ec0498fe70cde19c48b68c9d0372))) (q (q (ReplayFast.packedGroup 6 0x4baa2f0c141076612cc35f86b30d8e081c96592eb087a466a293c1450a4e12cc359820708da4b2a2b7c56f0bc20fd247ac01b1d6a18ec79f48dd816e187c1a290d890df006c30f86a707221624a02886f042e0f44852811b0925236e06092e491af00d40198d3491a32ca415388cd04922ca40fb85ef0b16234446b87a90f32097c97c828d166617d43098c4091af25f459448d1965217bc59a8943239e092415381f70cfe17bc433886510be349c3cc87a71efa3d2412f90fd28e60b2c18f83a5045604ac84d48cd8cfe09245d09081069a4ec2336c01b0cda415c80c48c9918a39941a68e52918b0d4c77448c187460dc245ec0bf018634c2458c03722c522be09381129157094c78c48a58f72412c7fc886b097a227e2db86f091370944141488b8036222a44bc01b01b2222e75a90650d95221e30c93270e824c8a440c5f30b4a46ea37dc01b009e341a1cbc47b1b1600b41cb44f58cf2135c861914a805300a41e7926d07dd112634e872109e90ffe33f9140866717d434187230df501ce22c8e7880831834a29403b854a241a00ec87510424fda00dc03b00360ccc00e80410cfa19e40398bc117920acc499942d00ef0c241ff4073803600741a0868700e601dc9e193070c06182c303883f12662634489898713061c8c2cf869f0c22107425986c8808300ec00d844905460acc020815d0035159639193ae80830104199801d12020d049e1944b0c06182c303894f133a245c3088994889300ec020801b0d0e0ccc00e93930d2a0d0484b8337120209242e193c305563e1c303944b086e26544a7913712c50ffe1a0829520d24c3a1dec0b7039101064b49102807b1a5487d403b866600741a0803b116219e47c7892b115e00f465c8613113622aca1490e928a6222c1c88896807b006c00e803b11620ccc33c8fe31f4e221a01dc01d00361a5419986e716ba2f2445288870a7e19f4155803b077a22bc987887108d6254c44d403b80362f2444383ff06662d74452867d003a43fc274889e80370ccc00e86d9003614fc33e803b007a010444088b10d2a0d0415284e3113610dc23591c710e20834987900111890ffe271889a8083006c01d803d09a2441c43287af10be3d34020801d261e22ba020c01d0c4222041a0945119720834462403d80760ccc00d867d007a17b4020803b007a007444088af00eb4744038c85f1e9a4c3a020c333082e109c966888b113e0f34827889a807b00ec440803b116201c401d83bd115e0ccc00d867d0a7e007436c8073007a010403a83130d2a0d04152830b1fb64c7443986c1109e112477940718d060ffc34f803b077a01cc038807500ee0c4c74486cf0e4a12cc8a8843087ff00ec455803b077a0074303803b003640c443a8821115e179c2c68622877b22c401fc5f5176900ee01d801b03ee0ccc33e801d068246344178f4d0f4500ee199807100ea00fc46e83bd0542236c14a8953094617f446488cd09a613ac038803b008201dc1f783ff1da50ef601f88dd0d061c8c2fa86fb003a01d41de88d70c0e4f0c45e43bd8d3e167c744403f803617bc199867d003a00fc46d8695068241bc3058417118100fe199867d2206217c7a6930f0039006e199801d007e010400d88d116ba1964342856511ba236c2c588810cf2180c918401b80362e6c452401b803a24e400d8b5d25fe24ca00dc01d12b621047b393891272262434188f5003625b439290ba803724e44c4801d12b621047b3938911ea006c26e8958803724e44c4895b10823fc44cc88f5003617f41de495b92720ccc00e807300e201d403b898d131217f436f89530946256c4b6899911ea006c1de8ff910ee40c44c18fad1226268e34a8ab2877b01cc03b807500e2254c4ad8333094625b426984370dbe00ec01f804126c644fc25b891302960ef430f8417206a0fbc2f282a10dee51b24ccc01d06661a0487f498d803a00fc0208b5d0d0a1594499858b131924e601f8041173e24e400e92ff130d24e60208659127126363018fe887ff0ffc2184939803a0d042f88f6b0cf6219480187af130651441068570926701044c48659133924ae02088a50cb222ba448c04719d9006e00d80410ba2094427888f486670ccc00e803f008224ac32c8685126615942c588910c063fa47ef930e866700749c3896910e621c43d38f6711220ccc5428938866741fc19981f712fb0a9433f918a92d30074475c85f1e9a4e1a462c8af0ae222aa199c8c511d60ccc59549538bfa00ec0208952917b0cd445e4333918a0ccc4754953879a137c1f74941a4ca3d2248ecbd107dd241e29f906291c710e490744f98bd21bc200ec01d0d3a01c403b834b26d24d1c27c8421086122de33c85e92181173e2f490b6803b00745ae898d1796238c4a085cf12d222dc0fb8907116e01c401f80750e4a1c8c150897d134613ac14a8f82920f2d744c688e300e200fc03a81f70fc6268c15082951cf91f8e2fa84eb1769173e00e8bcb11c600f401d84e30b9e05640ca45cf96ba263427188b703ee2504039803d007e010403b81df12fa045c4a984b3092e371474584591d1d137612885ce803b25045e588e30d0226ac36b88b71332263429f81f7003a25a448e84dd0fc648844a984350d3644623f1c1f70296058448382a704924ff43f1491d83ee17c44a0868100e601c401e803b007e) (ReplayFast.packedGroup 6 0x277e3488bca914f185c45349cf854a1a549c649bb80a208dc042441f9ef64bca20dc41f083602124a0c67d0d0229ca468c553043922ae52b89f511a22a6a454c5d10b963942453c69f0b3a5052451c2a72762482c2c587b70f6a1b4469387a706122502374c2a5147d15462db86450dd212da10ec551139e0d1410e45518aa2228c0ae89ba9147229c5088eef144215444f6821d0676228c34089fb022e43fc50348a78946154650f89ed0cf23bbc7f18a2087f319ec7f142b5856a08121c4cbcb100d08761fc8a1d115626ec4ef8a1f0aa23bbc5108fe3139e22ac4dd8341043a281c1c48a11114e20ba10ec2a506163bbc51083410d2a2cac45488730f4e1ebc163918d28a245540f0821d143707ec8d3810891533bbc3848a20871322a41c449df87f21f8c50e48aba2763bbc51089cf0fc6287c7b08fe287f30fe450f8eef14421a541a08fdb10e21ccc8e889bb13be273c9bd8329140e052c45589ec93bf3d84a0943f989463bbc510869506823f6c43c873710e23d9c43987af0c0628441fc89cf13be26ec4518007061645547b18357049a048c8cf85c113d9277e50889cf13be057450f49df9dde288434a8603157627b21fcca111dde288434a83411fb621c439983f902ba287c7eb89ec87f33bbc510869506823f6c43987af137651441858f87041a3bbc510869506823f6c43a87e70c0618841288f9113be4764989828107f203349048ee687f308341408283014e18641fc856b14353e1e7778a210d2a0d047ed88730f5e26eca28820d1f0e3e4612892229f0f18847a14eef99de3e1c50887031ddd3e1e677871d0e3e287c50e934d13f6173c4f64f57886e471a777c0c713d9229e4388733231227b2451c6930e1221e439b88711ece21d47ab82a7218a25b450391950632287c2df85c70fc628745a4814b1042228c45381d503ae138c9cd89df0c4e20843f39403052e0fdc1fa83a11ddd3d5e19f86930e1221c43998f671fe23d5c42385c70b6e1bc450f815d13763e0e1538318993b0f5c64e48038a2e200c3784f618cf227b27abc4d313d93d3e341871d216109fe13f94469e87116c8ec843100f20c4a466c2a711993c662c6914e9ddb0d0434a82ab131a465442f86f09dd31a04153944a9d6b08f412182ec9d1707c417644cf8d2a0d042674e658c0e218a5e9c2a7120d001e19f8fd91ed24312002c2d90405000e0048007000a000c5e991b69cc300cc061902a9ca70d047a793869c871c7481148178c0a205a707c5bd0b764ed26e3c0e302a1371687b8d309ae334c438490151ff2455a6b6c035025203143984d4b82824ba23a4c0bb0e9134d6269913e8b831a546988ff90db2134c21b84b70b7a17047ec942b10e134c643b882e9a0f1a7c2ce86538d0a1b2a2cfc6830b3e423c99090270d920edc0a388968637194c18d4d058492180c14a939d0ae515e62bc8f94902f144c40b862299ff19fc0fb9407213e51cc1a893910f450f2e1e5836884af17ec37285e504ae4cd4018487f8cf621fa67ecd6d1a9615ac6b8425d806600dc14a825c88c3223c33c84d708c21fbc9e84cf584760c4a431c33f1fb221c47b387330dde191c4314cf189d200fa677c69d0b4133b639093f8910b3ecc98f487f806e00d49db4823806e00d443f88a3110a19fc15388230ab700dc01c867f0ab5118621b846099ab038c0a74cd18186087c8228c668fcb1a5c1c08609078210e43f283f48037006c67e466b803619aa2aac01b0aa9056e00d815a9973006ca354cb7803651da652c01b19fd16ae00d85aa993b006c99541db8036076a170c01b05c1322e00d8fee8ac3006c2b04c898036507a643c01b2691321600d93aa98e3006c9b7468d80361a321c4c01b071131b600d8f908993006c264442d803610b23c1c01b0f050ade00d82b698b3006c8324279803609e2620c01b1d6930c600d92a88983006c2604c2980363fb260bc01b1ead303600d90a49813006c8534c03803642a25f9c01b212523ee00d88fa97cf006c7a143d180360f425f0c01b1fd52f7600d8fe697b7006c7d44031803600c2042c01b01090e0e1ce838297b3359c12d8e8697af14fc33f82a50cc12c1e2dc85bf160d2f5600d83b720992f4e01a931897a31a84a1145b38dae16ca5e5c6db2201099611282648017030400547b3806e1eca5e4c67d28512f0633d93d4976b19e48604ba78cf2413a5aec67716b92e862f792f89163012c45845e1a5b61782437c50710dd2b1e1dc900e930f19eca3948ab8cf22b1a3b6c121130d0f561ce876c875b0f544554397875a0e5a38dc3490e3510f621e93c8973f1a1c90242e98d0e0ba25cdc68723812d7636b9120965719e490345d78bae4f3a542c6db226127461278eec935749d47d5499d8cfe4a224ccc5eb243526567308e42931b0d04983498980360eec12088fa930f0374080498386c64bd24bece5f069e3b7a4b6c7331ece0a9c8e785b90631112e349844a92d317f47d649638d063f72380c6830e01256e353932092b30cd4175495392a61354269893c92a7249c26c8966929f260426c8944891f014c027843b0d42123a49cc4d3128912860f084a085db1a1c17649338d721ab48f8492b80362742132c25b04ca00340fd48b1874222c2079c03301e5245e05e8f60801f1d543ee800e922708d409f82d30625240611d82dd248a)) (q (ReplayFast.packedGroup 6 0x11d615f81bd228223146e891671c01100635080790d961a1c85c90fa83db033491d41e59d5230340f2840080f3188403c81e7819a02dc91d407982de05d40ac856300f2141c31086b70d821aac4bb806d08ea0e34237840503da1b84036815302aa006c018867503d6079c122497780f2141c2e5c4ad08320f2417081668ac701e42838562864b1b9419241ed8e521b7c19181530036393c0f686748ac72d1423a4325864a056c33a44758792059a03cc3b70c42118c8ec923b23c201a403c80b90d82172c9648473037a25dc23a85631a5e38ec7238df71b72413472045639c02374442a87671926158a504c4d316dd158e6a9834f1a9e066c6c744758d6e11cc69781bd0a121aac360862108c6006c7278d591c762f9423a90f11b4a43cc2b18295043a351c86c858d1412134c4f74d5986a637441a88d5f1c1925de31083b723c225da6a2c6e5064a056c23a49778f16357482c478b9ab2381c6ca89771ba5172e31083b723c24764231878b0b9606d46a28d851b7e25dc6fe4d93941e134c4fa45cb8d561b0435b85ca8f17188435586c10d6e0edc8f091d90f16172e5a2828121e6432c7e08fbd0b9600bc8cd4d539aa6066c6c9478b8c421b0491d80b9076e478423181b51a5e37546cc878a9abf357c42a478b8f160d4c6f0478b9abe21543c54d5f806a1d9c3b58c93052e0a541a991431abd3666310923b00d2006c0ab815306961aac36086b7076e47848ec87291c9e1b7c2fe8d989bab06d491d80690036055c0a9834b1a5e1aac36086b7247602e403c83b723c247643948e4f0dbe17f46cc8dd51dae3b2c7558e09074239ec6544d9988de19d483290f1237615f41f785cb0b060ff23a6c74d0ed535766cc8d5ca28323247244dc7811e371a82cd059069a393289bd0d506713ee692f83532342358a772cd8923423522727c3370e51366614a8353177e36626bacdad234235d2722d3b3190d1e2e3c58e0898bb39147558ee506a2393a1e8c61f1f720f440f5828498a7035c0c29062856b08e415a4c07a0c6174404c4be5980e314c5f2904d18b944c650c93e3139944b69018626a243179c2f5821c856b0ad4105511583163a02880cbd9253143f65e2890ca1f7055c19c50f7a35a0402272c5e909ca50f2329d315236a194a696c3df033918ae696862a9b6b04a40918db4a1bf0e941d08f289bc704a40978de2a1b308742c68a1285af0b5c11e91c49ddf3bbc2f250c9828e12ca861c0bd018234ca860cec71c160bf474c50bb8d3a187438a50b79c52245c6cb50a7a14e3b6a2d9c6790b6542c632d86710cde300a696c0c51a5942a619c8196a14f3a642b58ecc8dfb02940ee81988b97172c37e50a58d963ecc965509b9b5646846b941eda0ca0af40f68284a12f01b444550938c3a4bea845c68705b61b2a840c683066e2212744d3bd1db50b3e33a86cb059e3a22292c69d0a4a1682065c0cb1115149629286210e3a14d41a58e18a0bb0b5433a45258a4a1aac9a345258c4214947c2923a879f0a548b84099879e0262005c00b23390b9e1a68e3c856b39a415a82e6a0ab19c4337905c9fd7039c9eb4ea987660d8c8cd4db1827603ba6c3cea9132a0d447714d5d86a20d4c6ae4a1d84662872697cd2f1b61351e6a38bbf1b0d3b1615b82ec9c8b39141a683531cc53916762834f1c8937e6120838e95f7180c57d4dd19fd6374269bc035007200cc69b4dbb8406471482a4db19bf236c40928dbaa0e74764989506583d60af2831c3b7123930fe9438c3f0439417607c8bdca0af152c8454feb86a60d446ec4d2f825234ba1bbc3a50aa60ddc7f54e93852a2efa73dce931cf541562a686749d27086c92a8e929cf7089c1178e7aa09f00dc2a983a524d541361d08ca8a08b0144119808486ef1d2c3e78376a06b00d49484df9825604a40908df893f701344fd502791b6356a6b0c0510109357e6b08fe91abd3866394869d258d36066cb91a11ab50f461e881668c5718ac6c080bb1a8137466e88dcc80270e840094e0585c23862700ce01069e38126e8c34f1ba11d2609187489a5f04bc0918db2916308e411f82ec820f041c458875e8c57030405e8d2e8c5318ac2d88628a0333abc724834f1d8d405626a8802a01f18649904fef801a21127f6c13902393fae12d80a091a3096c4684d2d817e030c6964fe980964452077c0ef02393f9e14a883694eb1a1453a4ca9808e00d43988765195212ca7efc6210e513f7601c90de9fb70cf45584ead853a23ea74dc68705ae19d274bc5dd05093a4e74b8e93045a087c74d4e939d2e3a4c1118eac9d2f0884117822b1d2d0cb61ae832c9b8b10dc6e24fc9805e4c427d6c4eb0e3a42e27d5c227045639f25eccbd91d7d3da67418f6920a91ce6124907f0e722662707ce0f27190da65f0836900613ea621c90c91a393e4612485f1289a0c625ebd3870d2a2f5c43845618e3e15822cfc69f0b3d3e1e29e8f7b8286035c495466d8ce219b27b0c2490f6119ae026866a9ddf07941014789806a46fa1d7c053075e340a009c7890fae004a773c3b92259394623280dd016128860a284b288970a9c33d844a8acf18649934469a0ba0d5c091813108d113c62a3856709e200ac0f39182943f125c7bd93b88cc30e0433087f11f9128760f582189423096c5df4a078b9a1be24fdc0cb010927b658a93e713d1) (q (ReplayFast.packedGroup 6 0x9163a78ea283cf0024363801f031e34bc0c886c10b161344310849508c647f427581e70a12141c0f6862b038e09141ea833b0d66076440b841f0bd22cd49198b6e8d671dec3be876519261acc0cd86e91af51ace69c88551a75100614a840083cf18840f381c88c131f5c1c343d59b82352471286b31bfd0cb602583d48013007c0c48008801f2154007876a801318241968477001239c21c1c129025e3732009c04b0e76019c3e687e1002500060258d3700021cec1488c93013e3552148c04b0705002600f83e70c120cb423b8ed9031e0f7c23d84ad001235dc6f98f351e5604a4025839d0d7e086c148866b177e36ba35fc0c51fcd0f56094829701e500261f283df14ea063c0be800880270d748eb8386801334dc23d80090252378c6db8c011a7237bc6f88bd111b60d7442b874b1b921f3c6ef4009845a11ec86f80c5095a12ac231800900964754398874b06a60a5400980a11a9a2ef46b18bd1104a2f6a004d0df1c6235bc79488db01e61d2c0248009090e1f3c750866b1bbe08c4746432d803e05f400f8609031e118c1968dff0c420f9c35f8d411c4236e442a87670ed6324c3ee92e5017218ac91d83df07e2101c71f83d51c811afe7128d49018635243598dc0865b1824310801f07ce118c35f80b901820314315923b1a7634f41f8840707be038c6ab832d1aa91afe00f818f07ce1afa374c77b0efa1d9464991ad02251afe25684ab08c61ba469d8d5b1a7e048c31080e3250a1dac3aa82971a7235dc6548bb1074234cc35f8d6e8dd312b425584630dd21c3c1c68e288e1f118c38781230c420a5c14a8e331b6e32a45df83a11afe1afc718470f81c64a143b38c93052a4a6a374cdf51b6a236c3a3874f0e9600cc3108e1f1c1608b48ea8e151d4635ec35fc40703d90e3609180e3071a044a35dcc9311b518269a686088d67215467c92e48d57038c94246a586d6474a304c01f0dee3f7a2fac40903d9177e0f691e1013100a605180288bab06b465c45cb89a637122cfc6db1f1515be15586e88007030400145638bea167a28cc5e92805001611d800488bf140c38d44058d12445a1e8c3b7112d0f3e304856e81e7030407943ad8dc6321a167c6e318e109e63728278848b23146c040ed875a415203cc5db0ba61014858401f80f2007c16d931f01da3efc3598621048a07b428384070925091603c801f05b63efc0c08175028e18840e4850723b20c4a03cc07903cb18840f3407980f2007c36284ab030a051c3108b4b01ae42e48bf83f1213635140428fd1061e1b1485c833882cf11648274079803e18841db86b30d7e01e41ee91e102f2141c4bb81c908e211ec08d824507a101e600f86c502ce065400f81e502b201e436283cf1db107963108507032a054c0aa83b708624cc48ec801f036e1b1423182cf18022ef46308c2317be03740f242cf88da1afc36386b30d8a0b3a03cc6c52171007e00f81850956007c31091e1016e1884255801f23c2141c03c81c908f60f74a02440588f610421e8c04f037e0f4420885d30ce90b5632d8a06848b17542ef841083cb1d34942401f803e01e47da82450d420794202862105aa079c22f42d59f7e11c434382e305aa19d46918c7b22e1117e03c801f048a1a840f2818112ee10140e4846d08be1aec66386af05aa221222fd08b068a0ce2202c01f0c4201e412286a10d6e06040f38404887b1bc433c845e880b1ca4370936b009e039c7df847117e64172122c6df0d4242040f2d2db189d06d6352935a82cf36ac76a8e931ae502d634285a90d95007e00f80790c420edc0f28507048a492c0ca814501ae02143508167034e02d420381b50926418c32e8673181a174436589bb047a07ba0b3c07903ca09141e4850703a211ec0b3424580f209140d68194871b33e446d4245803e01e40f2850707e20edc7da8621032a051406b81a921720f2484d8d45010a06d48318c07087a17447e8886f27d644dc7ca8ec4836b1a842b186cb0b52260c0da41e58c422d2c0ca401f97ca141c5a286c10c421adc03c80d70d56007c02681ad034e02d42038e1920aa124c36f86f503ca232200fcb45028a0edc35580d70c422f9428386c10d6e01e400f86e1258e1c3c8068fad1c0a186c0d4806d08de0e346018245180e0adc19c42458afa466c0f5c2010671007e5a283b70d56035c5f285070d82188435b80790e52393c36f86f5119249d40f5924b03a211c408d801f0ce907ae1db86210e52258c06b88c90dbe1aac1e486c122a2141c0e98fb5092a118c19d81a90b9601b40b3846f071a15f420280cf180626ac0f8824703d61e2c14a91310a36204c7b3938b13ae272c4d785c1138d07ae19d81eb048a0d643e087bf1ece3d349c580e52002275a122c5eb04be1e643e2835883d70cec14a91311b2614647b992f2803f1ca472786f512c612ac00f82bd03b607ac1224d4592a624a44bd84d712ad2f965a2862116970edc06b8430968b01e40ca4977838e11dc0e646578cae4dfa03cc079016e01e431081ec91930edc2fe891c836b15f4249407982de05e403c81b50a0e0fc476c88c59f723b922b1c6a10cba3d442494401a4be0d4c5df8d62836b188403c923b01ae10040da847591924062200c4010d7601e431090b92476035c034817508c611d41918d45039d11d619c82bf08ea2d2c70591671bad) (ReplayFast.packedGroup 6 0x21c47b387330b3f3e444f4443d8c162a6458b904710e23d9c83f917084e709cc15e8eed0879146ea18833f1ae250e443884b70e66227a21ec41714fd0af620b8ad684e7182c139871b151e0cfc43190130c8219348a2887084e7125415e8a9883af2c8c58c81d7082e2b620ebcb35153627d42f8920f0c8a4d42070d17f080e03840eb8273082e2bc41568a8284e7125420b827315ce0ab45404273887a09cc544443d89a60af619f81eba0b634c20ebc0e1080e075c0f58b5915520ab633c8fe283d712b42558437078210f46a284d7156e0cfca1c84bf055a22040f582bc855b052c55b8437095a12ac5b9867d0a362de402082ad08e611ec0ed866b0391146e809887110ea1a442e2859f0bde285a21ecfb70e3650e455b42bd885602120ebc0e10c16125438581d701c2136455793c314190ab610a857083af125438582bd0a262abc408833f1e9a404a080d363156650e434880e481c3101c3c588170f16101c25684ab092a215c20b8ae9160210dc070867923121a9432c40e1886e105c2158b011236247c4908af7010a19e48c485ed04360ab4434843d06de1cd428d81d703aa1cec3ad8b0115160ce44f282bf04922f3c08080e10c9d1e2e3c58b811572231633c8897a6a228623c5c4950f15215e26c8a088f171c2c5b786790f1620969a88a0e902f105c57947e18c2650423eec30f010916ae21585aa8faf26b44c8896b0bda2e9a3e7c4371f1a4d8a3c5cab1159a1d3691293628c7f16ac31f471b9fe63fd437746afa6721abc35b93e08e1f3d7c40846e9816e35d235fc88716ed101e20386c10e52393c36286f7066a045c267c001099e1ace5998b1f152e27c4529833f2712412c43c900120261f1c8a88ad4899f000425084cf156a2d5c50a8a69067e10dc153868127121954825869110f22ddc8a8901315dd133e00084cf155a282c530833f2712412c43c90010f8e45448098ae4899f1254269862b0a0e3b4c7788353069a133a315c4d30a0a50e419f93631ae227849f68a448a0b10dc2698a3b150e1a0430589ce894312545bf8acb16da28ac53d84d3086e1a042508aff26c63dc44038cff0fda50345c444a189421ed483f44a18d021b74282440780024354250833123fe101a267c5150e6a34c2203c62b080e2ccc58f8b1513e2294c2f8867b0d2a0d0489c44078cf2101c32b8b5714d2135c21b84ce8caf23ac8c4440796fe2db426c8fd1080d18ae5c98b7d16622dac53c85df86821702250d17f21aa000424a838307aa0f242508b33163e09cc58a44a18002128400085df155a3bb45b645df80020f542838f75086e177c248833b280a02dc23d80788bbf19e45bf8acb23122194282c9a710de42d45bb43d587aa2ccc58f8ad5152e2c541e0943109aa50e425b43d587aa128626b84d916ad0f56250850507aa0cfc55643d5867e10dc55a83d5150d1416250867909222ab45ab8ae52312182c5838f268943101c5b644918dd6107e4388d70880f10dc5bf8aff07ab48dc8c4438397262df45988ac916d6134c21b832da87212dc191c5c70b7a442215ed0ed23110a462f6821c84e713541398291102219143208f5e855b136421b845d0fd61fb480b886526c6441c57b429189aa3e4c139c4d50a2509a626c93a8803f134c5b5400989aa2c52000c62100020edc92d801f1c86002200fc001003e518c1348621076e03642cc836b0b9a1ca42759313123a1944036817903162f7408d905484d32ea42cc836b292a07b65d485470a92196c1ea807d00a60ab44c241e78336468c75140cb809a032a0e8cf3f01aa425c54a40f58876131a00fc62100020edc92d80d90792002479f9045003e17f40e886830dbe13ac19a833720a64c4c13591ef0d421b0430f828b00da12447e98253181a19d482b82bd06fa03d462981c683a31b7c095c26904e6179203ec6a1095a0f42004c62100020edc92d8009003e141c05b8079a71e0742004c621000201e479f800880f318849a687288013007c3108001076e496c1f88009035a06240c2909b288a03641368d450d42222c34388dd226d00263108001076e496c283944507e203641db86a1001207240bc832302fa426c6a2888b0d0e44da004c6a101b20edc0268008803f188400083b724b6004e1e4847708f65012004c4070cae222a000c01f02fa007c03e86210dee1ca400486630cde19c40c7800101f2079c28290f503c9000600f807d0c4200240c7818909560f9c25686c525b61b042cc803908c631bc03c81ed0cd60fc410d800118862e8c62d8be31cce314462280c30256004a000c59905220e94615800106a62fb465d832d1755000600c838300023282148c0190b3200e45fe8d0f02520a4203cc0090c42007c1f385d30cc611dc027818f0a921774334854d00f247648b54401809e046c0df8bf287ab198c32d88290d95079e1db85dd0862177c998407d803e00241f3818900fa05f42318c3b1776317c1c68c2080fb002403e801f0312166401c92db08c631bc0c78cad1a52317c5ff8d11018a319486f8129002501f600f817d00f90796331866f0cd2124c0c78191012642c203ec621003e002493083bb00fa26ec2a385d323da1b1c0c78191198a324463c8c3b17fe51b42504009803e062400f819103ce11dc00486c11ce207940f3847700121b1c36084011db1079e00f817d03cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1534328836901a903d6255801324ea06440be8189031e19bc33886690cb61a8407a90550166300a07ac54d08ee10049ed8368802f12ac0099275002e01f62708079a05e05e462740178026155401e83250956004c93a807908ee01f4362801701ea01446a28c8d18360bec65f40f580360352057c12501c642fa00bc013002e152424a84d10a26204c4088f671e9a40c497b80e480fb004c057807d1a8a3482057c013002e00f40c4817d00fa4f1419d947d0d42196c31d86cb06120a342a4851b020251e40f64079802600f425586a101ea01e420b866f21ea49d42a4854b072a02bc24940798d8a004c350866f21ea00f40c480790c7a31720e8ceed150103d635080130cde43d403ec03d0026174c2e6865b095a10ac03e863e807b00f42aa801281c3329c1a98cc0807b004c01e85db09fe03d201ec4ab002649d42e9866f0d42000401e850921ea509c00d8079015e0356627865103164152057c11b0ca22f7203cc01b032210040f2403d8e520e0c1ea85071a49004e01e8117002500f600984ff1e821a848ff81ea802701e419a803d00f2004c057828d053a0cc406a8b23257e2c84527867b06820c2c84686ec81ab01e40578013007a0cc414680d501c22974237861104ea182c57140e1807a035403c80130662125421b81d109ae19e4070871b10ca1fb43d3845d06d6196420b829e85c31a541a082a516550a7e4ee8a4301962baa0e8c437015e00f406a807900260cc414e8f75051a29ac34a8341061609d41aa85bb28561f0206ac013007a01e414e8b5b086e0a7400984951702286426b867922c221943f687a708ba0dac32c8b75066229b4065c1f7231900f69a6801300022c7c5be8b57007a2dfa03cc0d50fc601e4284847301aa010400980cb12f6260427e8d450921032e06a80af0c7a03540e880ae80f3035414f803f02fa02bc0c484ad0d4212ac3418723019601e40e4429f815e035431e80af01aa004c35e840705c2184414f897b130213f4248c975087b1a4473244079a8a0a7a170c01301aa1af4170897b1302255c38d891085c302bc14fc3390d0e01f20e8c4ad0d4212ac19c8687053d03560008013163e2ad4057828d01aa3eb419b8b7f14d2285419f824927121edc825879910f23f0c80086bf16e103565ab8ab516fa135c9a68b7f067e1242009c0d5066a004a06ac01323fe074400980d5053b183c9ba40d583a2105c0e880af0c7a07440098331015e055c21e864b239212ac256829d01aa41140c481d3219a1254315847305c24e1ca42887685c322042b88331080e0b8426c903d0bee25ac5b491f70caf3cc479e8ea48c57055c255924b1d590a760098157095612b405781d1068a25dc14e89fa887b0d140094407972228b453e8e7317150da6027847108f6046c1b442e1966a2c6421e8ad883a3004c19a934d015e1ca40098345095a1a842558157261a197c0e880cb12ed004e9a6801280f3013c14f401380261f8c03c429f853e222a03cc013015e12b4255840700f20b8428d829d053e021228dc4fd1a8a249c28d893c85c312ac25680af0026101c03c829d053e0b84042804109fa3514776810192ce040420b891880f301e459a8a9b163213544fa883d0a0b217c250cf7d20fd01e605780130c7a12ac25680af00260ce435080790d0e0a7c44589ad11760ab633c935080f31a1c27e807c80270ab400086570d82004c19b86b280270ab408b850509420ab432b86f50dbe02bc19b862b0a0e02dc1e4812b002601e2315c33f000218ac5308a0b15ca1a968d793888a0b128415686570dee1b140008aad066e134c51d85050a0e0c2c77844a1855a195c360811700020cdc2504657a1aa0ab639486a100020ab45998b31152e24d43278b1509fe07aa327c4d50a350ab6156840789fe3d0435081eb887607ac19c42ad8002101c5b68b6b055a2ab2203c001080e141c000840707e2134c79d81910dd1101e26983d517262b2457e94391f6d0c9638f87e8857b0d2438b41eb993a03d2057d34d015d03868a3917322e102be20386a101c21b94057843b09fe05a48048f4118521aba057c0e1080e0c94057833503d60af4326cfd115a50af615e8fd115a10af632684d5057919369c388710e660d046988ff9057a154637885510ddd07ae30581eb16424afc34a923f066209ce33d8a4e83d712540f58d4502ae32220f5c34103d5084e26a871a815f038419a832501c2101c057841704e6084c5768ae315e2181c348834109ae2c0a109c65715ce0d042e08331148d02be20380e104e60c94057846f02ae084a237cb59140a2d5433c90908427084c26b871a842725ec64440af84e612b425589a30cae259c3098ac304a20d140b18283015e084c5f0432581c2101c1928b23163211bc19a8b3488df10f47e88ad8887b13544fa83c1128a20f442f9017223a3222192c32501c2101c0ab841712423222192c0e1066a10f2139c5f70d420104306895b211e09cc23786b7064910f60708157080e10f44c08c88887b055c1988495087a1f5c644443d90ae220432c81f106d610f433c91890f9e2194a198a64887b215c5b78a7d0d021f3a139c60d12b632220ebc6d90d22436c81840e1880e1f8c20380e122fe075c1398a9116424afc776841715a6182c8c9917084e709cc20b843d15a2135456b443d887a1354547833f2026) (ReplayFast.packedGroup 6 0xafc92c90ad0e761ad43ad8bf70eda3062216c093012a31344c5801702f2124a049c59906d6198c2ed85cd0cb6024c21686cd0a5214c47358ce0885b16641b585db0b9a2ba429883ef15d214a4049818b19c1107616d93cc8127198c2ee86710cb6024c3668cfb158e1c942988eb5201642a207cc5991a2e4a2c5fd40938cc6174c2ee85470a92196c07c8311061e024c0ca85310d922bd45d490d320da10b207cc9fb0b32143c01c86630a8e15242a6865b24ce024c0ca851f0a621b2457a8ba90486434c20e842f05121bec7d080f1183a4964528910d1a35024e33185d30bba196c574872709e203e4049898390520a1207ccae90e4e198c32d853109e21b0c3378671130603e44148aeb037f174c2ee81bf05052bae57487271052198c32d84f10ba63a5a4c1c0171f42143c2cc836b0a9a152c3288031009e0144856898295d3198c2a385490cb61b2457a842721a523264648598930703c44c187fc912331240988cd88f6731ac3d98c82892703c42cc836b19ca2fc46358c13092608a44484ac398aa2f8c9458c249527166466c907d17e12a162cc94991a3529462cc896d1946525c5f549839f62260a3fec59900720b948158c5518ae1ff4504c44f20ed281e198815b00da01ac18949fba53a4a8a4f0c59906d649a24e7cac719f5265629d86c91f0e1b324c1cc55024e30124bec049008e302a4bbc82918f925b6112821f18c5256e1d39176923f5254a36821c9237246c62281251809246e091812f181d23ae2428fea8df3035c7d144db89b61be2464c39d0746342212ad37904a922960008524913f088c7f4488b868a094482f4877838611d2431c22f045239fa42dcdb31b960bf46ec48578b322fe461a928b1a2913c696f84f101a1205e2ce8a7490230d0434a9067287d202e4058dbd025a395a405c131025237a2402d217047a17ec77747198a16386438c47dd8d2e2f0a2b1c7230c1a158a1c4c3891f6d1f5e21c8a848b4f22045b1437b8d0a169c1bd46b788721ada3e7c69b0075094e34282528deb031c56c45a38d260cfc9b686f510e1075e2a081d6887f0cfc774424f849e10fa10ac2150b464c923c7c13923e50c6ea18833f114a216c7e2831a863b19e433b8a9286370c6c18e478b8c2e4c9238bc6670d991bf65bd81f126462dd22aac555068a2b0c3c78c888deb10d41c143cf87020f3a139c67904e51ba61558b5c8d9f1a7c34292128d6f0f0440246b385463a2a1c1c68107051abe34d82ab109d19764be8f008cab137c9824255879a4ae20f7c255057207ba31fc98d0616476a208c5d31316104231ac6670d95007e31a812a8013002426c801e8c57042412287588983130426645718476080a28dd31328b613c612086ce8013002459842539f9213c204cc25301310ed61da89ba85cf39541738e4a899f414475f40eba68603ac9264493892637aa265cd9d23423592249cf03089e114c6f344919e6e386c2328f3088df162c314408d88720f04920401d803a4bca045c08d011620ca226c4571ca1112e33c86770cf62942148c5f1052110fe10b82848857348468d851118bd109629f867d26890e0e153910a83cb1b745e94055a712087200dcf790036322c02a81e50706006a1cac67928790e0e3948159273606640cb809b084a3c4c96a86fd0cba19941c18b7f14322bcc59186050cf21b242c5923087074f1c1c18a9f139a2ad454886930bd60e521c1c6650cba3c3c19f843f0d920e0c09f8ffb26f9109655b8b8116fa341450b44078bd2180c8c9405583ca1ca402a801b0a02056483981971eb21bf4740813f0cba199449586c880ab015479d43d58be2464a1cac679247d07960f2801a870727ac95f8ad30c163d821b4cf670e663e42192c3110fb90a7e188830f03d50a7632e86650d9107ae2158425010907960ac8c8482170564265401b8656006a02ace710a223ce200dc01b00a904067fc8d3080ab3c442868f13082e1ca200dc01b00aa1ca45928e5b0a223c3202acf0f0a22397a00dc01b00aa3c2c72c813102022d0455b8b5917021a4c21c833f243a3c4477d880b038a367c05e8d2b22f504060808a9f03ca2ae2080c01b00aa3bb45a18b5b087207ac591405582022d0455b8b81067e2d6402a810d02162c849ec829f0e5216ac3468b730cfa0a7214fcf0f08a20a76155944a8203113408081e5153d04060808b3728622c3c0f5c6790b69040626b8b05067e40844388f670e663e448b8401b83d6006c54f8ab9156e28dc55486930872441200dc1011682006c5c0410182023bb45a18a6d087219ec2da41eb83d62adc0f6caa909ae2a420f5c1eb168229ac5ac8b810d2610e4153833f0caa1a0459041eb8202135c0f58b0500370cfc349801a8203040452e41eb89ae2c8a0f2caa921d22a4202ac19702960152080cb3708962d6a07ac9951b0e393206ac5fb262101f626984371c1d01e655a833f16fd006e38488711ece1ccc00d807912da3e444dc407994d6482c50b401ba7a62ada00bc599074a0e7468740138956004c93a80170036138c03c401b803601a4036801700260cd419b807d05aa00fc36086c50e3a0a84267407d89d6005a01ec6c724c5005e00b803d0956004c93a8547003625ec49489710bda105c4888bb500fa255a00dc01301ea12ac93a801a815f166401c80f11836011c057401b8036)) (q (ReplayFast.packedGroup 6 0x88c63f40f99986088464740f1814200f4076827102b5025600c80051f7e0284076882d12fa464404986c120d6246c01e818d189205dc2cc8ce5175e30bc1d280f28033001404986c101da028401e859906d6518c00c8c4f032e0254078891b105a41ac4be859917e231ac672816719b9006627580ed0142001404986c1007a0f9c624863d020e32dc0c9814b01f20064a3190990ce20bb42cc854726262fc465a8c6b19ca218c5d78233069e0e942a991e90f6629c453382691471056e1438c48820f001429a809281db001401e80e18d8a33a2050c005012600f436292aa812733a401ec03d01260014009859906d6198c32d8c4f01b22ea405086cb0c7a14d48ef82a081430edc864842725bd025e34b8c9e807b025c0028013007a20ea04bc00501260edc01e80130a3a12cc09d859906d6313c0bc865120a900f600286630cb6028429a803d0d96062c9478096807b001429a803c8143001429a80930a9616641b585db0a8e1734690868f0ca205e4287854b0a9a0284027803101b6317c2cc801907522ffa050c5d30bba41b482a4093831e024a009c4a90025024e00286630cb6024c29783b7002602845d486cb0c7a0f9c92d817d0a3a12cc09d80ec8143001429780130142477c0b240a182b6001405081910d82024c2cc836b0a8e038461f40a1832205f40ad80050a5e004c1db81070e3e17d40504107832205f41db852f020e02820adc09324c5041e297840909c2143207cc129025e2fb2050c6630cd212cc28e813b2161025e2cc836b0a8e247a049c0050a5e0edc00990c8800b024c0028cfb158e521c8ec8237175217749f540058126001494780a102ea03e40838005014215242a69259012e174c2ee8ba9050903e60028177014302842cc836b0bb617341f780a1000a062c07c8093000a4a3c36181078b32151c6248cd919ba31ac672844f0a224ab207cc0a10b9a00140c5870101a640bc09f80930cc6196c3648af50856090c49583af0df630544a48d4519790286002818f031a4a3c05086c301f10286002818d251e063c331865b0d922ea441480a081f3307c11e40a18b3200e466c8c2f11222ebc6358c9919060e8c12d804919a10016050800501f2067408386c302b60014050810701f20254626898b11921b0c24941078142001407c80a1085600140ce8095043103e62e6859906d6176c0bc83ee814303e405086630cb6041a07cc0a10d8603e4002817b0b320dac2a3815b187d08f664c85990a8e2ebc63588d119c903e605086630cb6041c07c421997e22a4c06e8c1281f30014050817d0d86056c0bd8c990032166466c8bf1175e31ac672845706ed0286002817d19d10016050819701f2028421586c313f616641b585470a9a0a0c391800528b6086462a8be3184a278462d8c43250e0e8c06f8e35125a0874149840a843316641b58547003208f428890ab17ee30cc68c8c7308b2037c5cb855304310a0e07c80a108561b0c81780930b320dac2a682d5050631545f18c2518b6315c62183a3204a25dc3af9171000a206c14a92870b350b56331865b0c7a13c40ca428381f2028421586c3205e27ec2cc836b0a9a152c002823d12a614443288bf71866345c96290550fee342211ec0190b320dac2a38d1517f230d468f83a308ae037c4bb8c75043324b4a0740a189d6028408dc3e703250286331865b01422ea422341078c7a146a050c19113f6024c2cc866f04321b0c11e910f0142315461289e118b62e8c1d192e518ca332a050c0a10b322fec68b8c3702362eda050c6c30bba19c42a4854d05d20cbc19c82bf05b2496483582ef0b3200e47d088c90e76324c08380a101e6309a083c59906d62e9463b8b9d1766041c5dc423d8032310c0618ba2843327ec04986630cde151c2a4865b0d922bd45ff8cad048650dc869910f2076105c37d80f1189a0a244648fa10cc6196c36482430ba615242a68d250a1a1c5410c834912da0ce415f8455206906fe1a4850c8237115c88f40f993f6024c20080f910ae065408d82d50e46196c2cc836b0cc6174c2ee84f120da194482a8829037e0a1208dc0d3205e00642cc836b0a922cb46a2865120aa2f7409c8829125642b411e811b131508f62cc80391f4223248bc844f170503e61f3819301f21bdc54240f9847a03e461b423d81260a0c3618401003227ec2cc8039047a0364a3188290c7a3e8c835896f11920b92200cac30b3108f6337809307ce0a0c88785d30bba15242a6823d05d31c4439484170a1a100462642838cc619bc2a385490cb61b2457a824321a6443c81d84170df6313469280930cc6174c2bb850c847b4964141415b8b320dac2e6854d047644ca049c671012610b467d8ac700fe08f40ad8ddd02ea0ba20adc42d19f62b1c036865b0cc61b342988725012619c475a815b085e025419c819c885f10b467d8ac70cb6198c3668531046e086c28780f1189a25f44c588c9085d10b6331865b085a2ea484287270a3510b621680930bba025c2e98982885b2ba4393945b085910be4fd87fc885b139c57486c30e4a27ec2cc836b0126143c2a385490a9a10b40ce8a0706720b6492c8c3f20d630c42cc803901e231344c58fa1002e0b92216cae90d8614a427389fb0126143c2cc80390cc619bc33485470a92153432d809501e231344c58fa1002e3074216823b1b76) (ReplayFast.packedGroup 6 0x1b6c41c8157087227ac590864b261a09cc32f869b2206219401d8be104122c6a067c0791eda2a4203cc0791646101418b407993d641fc3db8821080a2c7c14a80cf0b1601e433392bf269e4da456940cf93d6033c58d80790cce101458f907f209621ac204838f1641033e2028b1f0802293c34389eb0e7207c40674079880a2c7c2008a4f0d0e4afc20584110d3a1b2438e8b21050601e437644118802293c343934d08223e7421986a3160a167458d85a10e3a2c8433b85b488232c142c58405163e4afc58e86010d3a4da456988591f96210c311440b880a2c7c9a68524880b1014591871f080a33bc5914405880a27ac1ea860b082e2b4a202c401149e1594590440193d60afc2008b231f5a2c841399350880309242008b1f080a4afc19f86030f6243545904401880a435459082bf04e6188415392bf239e219442f886b0f4e3df439b833d06164d445a4911b231a0b1c2008354880b1014591840b07f22c82205c723080a2c8c18bcb1f0c060c5c88444059f5a4afc59091cf05070a0c5904401844a031414d879f23650e3e38e85a08507217c4c68b2306960a0c2108b1f00f327ac124807885070a0c18bc24913d50a0e141885f1efa40e2141d2bf0dd901e633b8b1b00f21e6441085fb13d60a544cc81f108de46ea03cc7b72071015628384f3050613fc2848079080201545778b1f07820cfc8a98b7d080a05745344055867e4f1c97988711ece0c5c58d944316e6057402a8a66862f4f1c19f92f310ea14fc20583170cfa0e3c9fa89ea862f179c29f833f25e621c47b393c7062e0574521938913b90c5e19f92f310e23fc443a86dd078220cc9fa89eb086e104418b84be88231a54235440b867e4bcc4388733278e102ca1e833f25e621c420585e70a7e3fc443a86dd15e20f044198b21086e12fc34a85c4881719dc33e8b208803142427984ff0a0e0a0c03c8b5716a60cfc97988710e6610045ac84098cee50f2200c4f309fe0a0c5ab833f25e621c47b3815d081101e603c8b57067e4bcc4388f670e661004204ca5d27122812200cb57161e0e540ae8b5880f310040ae93c700f20cfc2048ad328862bc2204c33f25e621d441083c108120ea450b4409867e454c01e89ea80f30c54577807916fa0f048a98b1e88030c542008aef00f229a4202c6a5142910069e38401148626e41e0833f049217ac8cc4401854e0cfc2e192f310e621c47b39389110e27ac4ef8a12850713cc28384ff0a120a0a176c5eb052a1e6441082ec85072d6c2008b8102ba2c8c21b8af3078229b42758b230d020aac19e86dd007e2dfc50c860504921ce42f5930105061bf2200caf316460fbe84e8bb5101a16e48259038871f0f0456940d19d7e0e3c0688da103ce359a1d7c43b193a3f921d4c60326ed0dde185867b04ea0d542d8922b0f810c8614a85eb207e401a177c60510690bb64cc82e983e2101216ac33d06050a261c08fa8850f055c9b042838a821722129c6df0bf2094a135c7cf16bd0016002880484d300143c7401f800a007a12bc0051d35093e0028eea847b001492640eb800a03aa095c0050255086600290a4842b00144424209800a095a103c0051265081600285268373001413540f7800a03da0d0c005259506460028206831f00142404189800a472a0b6c0051f65059e00285e482cb001433a415b86ba0e1a083cf4d01e103e640d86b081e33bb497140ed8cbe1c5a070c4c1203902be30c824e8143186410a40959b4a3912049c6db17ad00f62f88f6080331824398401781b20edc62c40058b320dac2ed85cd00320fbc00c85cd012a1c0401e80510126028436286c101f2014c00b80050a72013c037816d205e28846a28463186a02bc65f4019812600f40298051009e001433885470a92060c00c86c50d82062473488612132235446c83210f22263a00cc01919d1024e01e8053009e00142cc88c901260384076817f02da51bc8178d451a2a342c60d844d17f103b60dc80e1807a01b407089ce8127024c29d8004812700142cc836b0cc6196c36680ed189e06140bf809281db198c32d86cd01c300140c48183012719c401e806d0a9a151c102806b1f3500f601e80050b9a16641b585db17ea024c05086c1007a025407086711cd216642a38c9519ba4264078927d17e10386049809501c1024e04a85cd007a1c0400280d70b320dac04980ed020e33eca4383b91dce2474328817f02da41540d48e18820f03b460f8005007a16641b585d30bba313c0bf8ca5130503b600286630cb61b247bd86cc812700f400286630cb614ac4ca403d800a035c33185dd0cb614cc01e8145076e060c0c3809307a2411431e923b0baa488a049c093000a060c04a854d0ce239a42a38187041200f405086c10479028604a8ce881270254070803d800a16640b88183030e024c01e82891a2e2fec6868c37025a115c06f91dc807b198c334803c812b00142cc836b0bb617340c290888127198c2ed85dd0a9a3ebc5ee9055182e06840d58410807b06bc0d590b080330624002c671007a02840768be9007a0284076800501261b0400c93cd012903c62cc8c6b0aa6339204ac051009e19c42a3946305da426446a897319c9006601e85cd00321c0400281070126028406c863d2476198c9b484c480330064076803d02ee063404a8b9f01e22fca07cc0f9045e))) (q (q (ReplayFast.packedGroup 6 0xd2c38c427789aa1f5a121c50b1fed073e91a86671fa906262809370814718741a394268133028c04c416fa31a1e9c3d5414781ce047423e846e803f007c0278d7b1b5a01446c682fd028d007e6d0816f1b362f7c6c4801f031210746bc401fa18603140bc807b25be0f7400f93c48313013c6bd8123006a05bc6cd80531b4e01446c6804f1af601ac0368313057e1db48b3875f08ca227c6d486c71b5d05be028804f071d051e0d88da28267004c7c240838092431a03fc76f0eca20043bd8405094901ee0418d97098201fc72481331ab61aec03d41338106365c0b78463028e3b440998e0b1db2119476692b71d9201ec3e683e711f23b541ad844f118105be0b7876f1002051c768807f1c9204cc705812307c60f9c7648ed507461444252416f8266382c03f8e4910aa1aac2408dd680f7073c76381331c160bf474c807b0106365c658827704fa062203dc07b00fe090a03dc07f1c92356c060877d0266382c09180831b2e01ec0ec8ed9037607147148ec7099e022419e85ad19aa05bc3ba414780fe020c6cb807b0cd6051c121c475039f020c6cb81c51db104ce0418d9703823b62041c0831c5204cc0418e29039e115470541cf8486020c714807f1c92029c08881cf08ea051c2084243810638a403f8e4908563b640de817d099d05be03f8e491bae04a4207875d0ed246cc27686ab092e0afc18584631da23abc0a3845b0965020e0a5807f1c92029c6578cab17621d4c3a8875d0ed21dcc041820d0486382c0e381230d560cec34d816f1bae46cc2768f571b8d05be0b78eaf00fe39245d8875101063afc1718fab1cfa090c70587530ed20bcc355869b0296029c0e3833b01c6048c3b9808f017a011448b8dc7029e0c2c21c82fe85c70b8c3a042ff88c61e14207803710a21cfc18c84990f6a3b443f98d4b08ce0e747644243898a090c041807f0296029c0e6847511d6039c65889131fda11fc469816485e304e4970424380fe39245d88dd702521d4c3ae84ed057e020c03d88311d5e4b0473e82f11a0e3e52041c07f1c922ec404780a71d320a0412184f100fe39246eb81290ea61d7427687510ee6037c8d9868102a210dc6578cab05fe020c88c424384863abc0b7c16f05b63afa121ce99014e0a0417d84f082df04fc03d831281071d443b987530eba01fc7248caf1956375c09480df236613b4960814f02a210dca15833d22b901fe76c81af03620a04028807b03b601fc2268e0b076e3b4423283ab1d9901fe2268e0b1db2069471480e300fe3b44457876b0eaa1d9c3ad81af1b2e3a8c1ae8d5a80ff3b640d881af028a01ec06b83b71ac20a0203dc07f010601ec7148133837a3b6203fc07b1c5205bc75f407b80f6103c8ef80131d7d01ee03d83090266382c226807e826701ec7688309048639240998c930eb6236c6ad83e71daa409488a8dd6826701ec1218e49008e04cc10d82f71db23b1c17d81c51d32365c11b8231017a3b6c73e83a7006e1cea121c2f704850d760c3817f1daa40946eb42439d8e06c476c408380f60c2423a407f90ee3b6203dceaf04860e5c041840f00f61f848f0407b9d5e08ec121839707c63a24764842f1db601ec041807f17b63a641f885271d9a0d7487383848a4f01ec20784171f463b62240c1731c5110be76d83a5085d0e5e75784811c9201ec041807f17b63a6402482431db6356c1cb85271db206f47148533074e0e941d08ed11d923b3423984468a67086c07945279c92048c278ce0b098b070c76c44c19c5206ec76c43979d8e01ec041807f17b63a641cb82fd1c150e5e10d807b010601fc5ed8243047639f474c81e1006e12047248d5b1d8e13046cb81b31c520e5c09881291da2375c07390270e961e341088d8b214d0e5e10d807b010601fc5ed8243047639f474c81e1006e12047248ec70982365c0d98e2901823b6c1cb874b11b50e5e024878d0e7e475410883a71d9a15a41cb8ed08983030474c80491db6021c05487530f1a084417e8569214e382c1cb8ed1092704c49f7448180f6020c03f8bdb1d323b642268e0b03620bf4763444d83563b62207c40f089a3b4409881df1c9111be23881a088ab06dc76c440f881e3b44226c5231db1103e0ef8e490a1e139c2078e0b092a14f40db81c1216d0ee61dc89ba885f0f8c764440f83be139c207442d8106086c1c9835b1fb9103e7248ed90a4610b4768840f1d9110b676c8e4902463b5428785231da2113c1d1842d1b2e02f40ec877f0ff641da216ced90a463b4472481110a1e32c40dd8e29085a21346ad846308ca3b340e283990c32430413b8188881f103c1f18d5a881f3b542888131085a103c714442d9daa04c428880c103b21df42168ec90ef61d94044842f1c16038c68992c308c63b34223c40321dd10be09881d90ef61d3c0e080a91b2d10b61d1844f243110ae2158ed91ab63b440988ed50a22103e06081d90efa324c0dd840f1b2d10ae0bc8ebe882306f41db85230966004c267440b83aa467a204c919121e23a487e890a880b017c0ec44019f2a078c7e080aa871f363417d8d7a862f139c29e428381ba116408142738be2440c3ce825e819f013c77a407985062c8c0678a4f00f22a441288345107227ac59082730d2a0d049c183770c160a343264283819e293c03c8a9104a224a41a3861d08be4d340b18b0f160a) (ReplayFast.packedGroup 6 0x5846a240cf8116010c012808da0822412045c0cf003e0cfc021814b00d2014c028806f0116412c43c808d08624004215899327ce22b2046c1710119033e0ae808d803e0cfc021814b011a033c4508f5d00f1033e00f814b004a023419f805300a21354067803d0bfe181c895815912b9033e0ac889c811b0cfc02988b310964f9c825899f10f2400420840438946010c0128053009e0234067908712a1033e06784d7080a2492067c053009e421c2078946811b055c021840f003e052c20a808c8087052c00f84f702b2055c27981a300860236046833f1eca259c0678918811b23c404688e8834706f429488a91555033e35b936c81174314425888280e723a4461888d11462452021c8ef1eca2542012c025008613bc01280430296007c03984f702ae13cc48788f1128e0cfc98580ce80e70094021851f0a5213dc0de815709e6007c0df801f067e3c8a021c15702b200940a5801f00e6010c14e88f08087010c4828819270d010e19f831b1a62010c7fc89510a0e022a039c073004a01a4037850702e210c2039c025003e06f40ac870300e614320b8c03f02fa0cca039c41700e500960128171043e068c790421f8682007a0dfc8e90daa23ba012c14b003e014c027931b02b2055c19d802509fa23c4245804311dd009698d8159029606fc275833b003e014c0278259043e14bc2458043004909667768966837f4c6c19d81bf04b10a767b28966811750d404541bfa09621e400f829d200225749798f3b037e257a14ed04b10f21ee47fc84b884b34c6c19d911a843f0cec18d897b0b9624f2067c84b1139022e18d891880871a4c42940258636254200fc01f0776009445d808b003e009410f80430e4626b420b8921130217c41c7849508b6138424780ce8117007c01280430e46253c4d64043804a087c4c089a70c02010c4d6815d09d617f44738963121222ec2f5829500e6189c19d93ad1081010e01289a70c0217a414e80431322096484a40438bd21b5c3008541004a21f40298051008601341c2894507c60f7c26c8fd719fa219c434808b10421cd431386230a2622f42c78591093e0b7a14ec025134e17a42c5862304b321043998fd71289087e034805300de266c217804107e210c20dfc05300a218dc2c24025803e1c8438f806900de10c4171871100e5007e00f93f9004901ce028804d00da4c4c1404025803e01ac010802500de25140df84e928164374473810f06fa264443088bb03ee33c445d806900da269c15082951cee01cc6e141bf803e06fc2138415124213bc20e41bf935a251400f840f12d6135c2738f3a819f25144c0805312aa14741c084971e59007e034806f019e007c268821f0862138427583df0cb21fa430787130842185428e81bf0812096414e895712e22f2403c429d853a0f3c5e4870b092e252a1e7c925126224bc47684390d2e1ba214ec053124e25744a3890f092e2f1a10fc50b05c5007e154801f00d201bc218821f1232096630a899700a6014402787e912a20e047508e1505fa0d2c78d421f80d201bc01f8430803f01a403784710c2a007c4ba806900de252415484311222087c24a86bd0fca096210fc053003e252430a8975055224441c08f310d2e3ccc10f858b079e0f0412cc50312ad087e0298f2f0dc2008403c869d0da20a7422981a11be1007e30a83e508fa147449284d91e6e127c34e82a900a63cc479b839f00a23a944a6856b0ada195c2a0887b0dae013400f8069008601bc218890d24ba18847e383f300f6252c22a80bf043e478c2f6855904b2219a23ec06900de11c681187e908610f9637384630a3a0f949b9895287cb014c0278490819f260423e89ad07ca2514067848112a9033e4a283e5130211c44b5847d135a1354028806d00de13040678991220e217c80b936312423ffc20b85ae819f2604238896b08fa26b426a83e50982013c70d80511d4a033c79b86c705f63bca067c98108e225ac23e89ad09aa0f94260806900de125406785a50a0e10c2260c05300a2461c32b899a87cb131426788e708fa26b44c089a707be17a44a291fb10ce1304410913507ca162ca00899a899f2604238896b08fa26b426a867b09820f944cd84c5134e0f7c9e885e90c02219c41086230b160e12262c4c1098a0f7c1c244c58b4a13021f2c3df07ca205a260c98108e225ac23e89ad09aa26442f6910710ce217c4109017128a4d8c4908417134e4254217447d88e225ac4c0893909d6008c036868b21ba22ec10188e7132207dc748447188fa105c23889a68903125c26c851d1e6d11f6034806f086217dc1e684e1130245fc0ac895509b6251428e8f0513590f561ea899688e301a403682a111760a5403d446fa1d2257a22dc9ad128a24845da896a88ab014c8838f3112963eec4c24277a3a219ec1528276889b2ed403c444980a20134309828a87771c841dd442f80a60144490899b0857185c895441d934e26b44b588b7128910460208996881f013402781df27f51016029804f210d0f5634f900e8777031c4a243978c160f521c7d0ed0de10e162fd8a74833b06649ef819c86bb1a9c30b932122a20eec7ff823706ba4fa409d838486bb45441dd8fff046e1a9c30b932106ba0e1620c808486bb11c443642ff8c66059a179c33d0e1909f6224827c856f1a1c15b816485c70134029861a84fb)) (q (ReplayFast.packedGroup 6 0x83c12f87970f361f543d3873509463d241658b7f08ae116428a420f854e083c1ff84a10f45083e149828f0bde0d34186920b04c61edc1b7820e8483153c4a085ed09ae1bcc4338799048229ec515945f054e09245e08b9907a30d3412f424189ae0c5437383390482139c0638f128483135c18a854f128217b437988650fda1b9c19c84370e523c4c068829514322e9c4f280b71b42079c1f38d6681a3153c03d80d1205a090411f8e871e2e154c22e84950da105be0b7854f115505be52b867f22922cd44fa81f702dd0b160ab855484c7092415381f70bde10dc33f873f0e960f4413187970f261e9c0f28f7d058a0f9617c920a87a3027c04483c707a10cce341858b0d424544513858d14560ccc39180130d910f56269884687a310dc12482a7133a0c7c3db87b91a4e3fe47a484590979057e21d815f003d0f3e26a85508777135c8fc43af886a150434b8660875b4d8c94f885c871f3d14698433789c64efa19ac7f30fb90ace0ac82de80d71a1c159806b21a109ce1248272840316a410091ba82e30cd45478337162e05c458c89e9080e2c541e883bb10bd0df619b837c82e30cdc58b8335151e05c41c78b1482e30cdc58b8335151e05c4588867726a227a219bc335151e3eb458c833f075a0cdc52689e92416412c43c90011626158c58a8fad16320cd49f38a8e875b27a41d78b17075a0f3c58c871d20c10f3e19a8a8f079e4f9c58a43cf875e0ccc58b43af875e27a21ddc335131a2a3a1d7c3bb162a0f3c4388335151e0f4442f8f7d075e4bdc58c43d1866a2a3c3838b1102e22c641cb841715a10f3e19a8a8f1ece1ccc3838b1102e22c6419f859e87770cd4547838f877621047b3838e87770eec14a89e8877717a431086e710ba2b4413e83cf16310eb61d68b1907760f3e19a89ed151d0eee1d68b1909a20cd454783331dda2c5a1d6c4d11e9e2c5c1d689e9075f3d3c58b8171162219dc19a9351151d0eb619a8a8f162a13e442f8f7d071f41fc4f4433586560cd41988a4d06fb27a4152830b162e19ec88188650f4e46341ff81f1162222049918b1516260a5430084e486ef191c320921486bb18149bb432587220d72189c13b04b10b8e14a885c82db05b480f42b78262456a00fc01f056d0b7e00f83ae802f007c00b42cf803e3dea070c01f01c10a7e00f93ca853b007c14f428b803e0c9200dc01f003507ae00f81ea8503007c2d54095803e025213bc01f0835082600f820884eb007c3364259803e2f52127c01f10dd087e00f89888407007c1e841e1803e23d20edc01f1a0506fe00f8c9c8347007c0ed4171803e158208ac01f0759033e00f8c84811b007c167408b803e1a32042c01f18d901ce00f84c880df007c7b7406d803e3102035c01f181101a600f88fa80a7007c5f34051803e2f82018c01f0061013e00f8084809b1a6c13b40438936075428a40258c0644b2011c1230262385a010c70f0a25007e010802500860094010802300a201a44a88925003e0134027852b09de071c27b894706762434305944280a30084279804d00420094029804f091614dc0e4402380a201a401084ef003e109c011893508de267a011c05100d20084277801f004642bc43a88210c164ddc459889521d22272034c4a300410146012804d009e072401085370a76014c0278f391c3a3cca011c021004a008c021c1df27e5008e01084150042147c291852b0a52008c012801f009a013c485890f21d2071c48c833b2816437437f807280470084012804d009e077c99d4021804613ac0118025043e0084028806902ba007c45088830b82010c9cd889c80d3022c00f4051803e00fc49a93e7112900860288021068a23b2010c051004605740108345117d00860119149061601440128023043e01b4035815d06260084087801f11e613f42e08ddb11e20f8c08a819480a30094011821f00da01ac0ae83130042043c028804f1eee01a445f88ed09fa0c2c770885b08a63b8a034c023004a087c0348895003e057403488a1110617047748043113a13ec44c40699ed2007a021c06900de1f8c2184023819e008c00f804311be265c303808d120a01440268275051a0d14140408d8046007c9e188b28047010c00f80cf00460fe40d14023819e010c036801f004606fc46c88bf011a05c41a0900511aa080c44041bf803e010c0f081be82e301a4028806f11ba10c2067c06900a601bc02080cf02e1078600f869506820ddc9c3830b054a19ec43988710f4e1ebc399918d058e45548388f6b23121c1c11281e1143506fe02688f3119e19ec1a08f8f06ee25e4146888a8347023421e88d8819f185c218408d919e13644634043819e010c0348051009a01bc19d828b08920232021c0430c2601a4037808d8c3e10c2021c0cf003e01a4036906d0542010c04588a11166193c127889c81171a5483f904b10f21c22021c043120a023400f806900a6014403688890542022c31d88710b0a03c20b8c05300a244aa067c043003e033c48288b32786181c1ea40cf848e010c00f938710e23d9c0458f631111022e00f8f670e663a0c046883c808744f4012c0250086022c067815d02e1033e0458043004a033c46788bf02c2232c26988c6819f033c0d1801f01160094268803f11fa4bfc44441a3819e009426885fd12c505c60b8808c819f009402180cf02e3) (q (ReplayFast.packedGroup 6 0x203c0058c110a8214fc06b83b7009e086c2cb8ce3059e056e4dd8108826b002c60883a3074a335c671814501ae0ee41678109990202a617d8cb280c31ef43b1800b182201840848bee80c31f2c01c80598016304402385450a8605fc0b58bad185a0224071872a8017337c0d5800b199e00e42a28543188e01645f78cdf038206dc5e68c2d008a02f404780df0e5a1d449594059988e002c66785411fd6118c66f8477038206dc2418cd7179a30b466983a3017a056c3e480c88017002c64b83b100c2335c09a8c470f06067c10d8c2d034e2f3405f808f01521d4c3e487850f1a082c6408235046208dc6598c6919c607f402c8feb17dd00662a18541073e0062030c061188e04d60058c9719be070c09a41a9806609920b3c35f0aea0f84976857b03d20ff40b3413786a632ca09ac351199101861d8878301ae067c616821b026e002c64b85450a82069c5e680bf25661d4c3c687db0422320411a83b51966051c671400b8762036412f8cb30016311c09b904519020bd40d48cc88017097c65980611fd62fbc0058cd7062636c410d8239185a098c634400b80c23fac5f7805705260f7c66d845307c62eb4060800a80c3097c659806119ae04d4149c51104cf0f7c66d406182760c4c036821b0472338c0308c6884bf08fc12f4135876204d42318267052e0e9c1498ce2852f015c252429386122fbc02b8b9500ca0f841498c6903fa3e5c3be939f07b606e45e642938abe0ad2133c7ff101e051c0f08ce284cb0f8c5d6413588c6036402b8135053e01b40278cb319c6086c11c8c6900c2335c07cc3a701f2051a131c26703f9018601b85410a7e016403086390fbd097e1d880d90df508ce7cb8c930a7e0f8c1328bac83fb151429f82c103f9051e2a0853f045e0e9c2cb412d99661b1c671411f876e470a031c23300d1018623d8cd30096015c02c83a108f1016e0628c970466096202cc5430a82118c23d8cd307420e1a02bc057188e048c608812917de04bc659813119ae047c5ca814680af015c0cf8c11024205ac5f7405780ae32cc0928c110356337a02bcc2d00b62fbc0908c11025a335c06f805900ae15142a1806110561cac04781a7179901863638ce300c60184120c5410a7e165a02dc05b00b2015c08f85450a8605fc5d6808904be098c60880e30481098e0bf8bad034e2f348668cf5192e2844634425f80b6018410787850e96097a107c5450a7e0afc16e820e84bf05fc9728bac84831cac3a3809e841f07f463441f583be07d2105c5450a8208420f9c8b1054105be30186051601053654a8233252d04ce18681d506ad03fe30f816681a3171c17640ad888600c2055c85d01a220fa01dc0ab084e00ec20b80aa807702ac3f1816f015602b407f803b14922c0489789e4807705bc05580ad01fe4e640b780ab015a10dc36d8a7d1f3e201c40687a7209600ec1628a7d054a28b456683e507fd03fe21b885f202e03fc7cf8b0081ff03fc4f2885f202e4d8c50c40ff90ca217c7be90170f4e10dc0999363241a29b40a581f70aaa03fc55c413390ca217c7be87a7086e29240fb82c5151603fe0f2920b05f2261a056c4d109ae134c01f8b80815702ac8a480ab0dbe03fc056854f02de250456589d7029a091c2518ab9103e03944b48a8b02664d920a6c1f7133250cc3cb41338bce208417140cb852a2bfa055c16f0156135c2f6813301fe153c4a086f310ca1e9c06585ed176a2792055c13301fe2e4c5808605078205bc2a78941029a2e4430c8a2d03ee420c8c6858b0f5202ac3f393dc829b0a9421b854f128214fc36d86990b1a1d0c40e914f145904ce07f816f086e153c4a0853f0db604cc5c98a2d054a05345c88f190d320c9a0a6ca2d2486187c21b853f0db645440558b5106fe1a6ca1587f1082a3e045c041338a9e05bc4a080ff0266135c89788650f4e032a099c4370a9e250436d8a2b23a221943e7916501fb03f450140ff815a28fc8a480ff14da02b451f8a7b02de29f47eb885f202e4d8c52488dd1fa208cc195815705421ca479f90cd261a04cc07640ff815a28fc0b7854f1282128c53e8a7b082a29240ab860513864c3414a80c72462197c333807b0b16433c36540d18db60f0417740ad82de153c4a0853f0482083c0688295138628b427584a3143203fc40e883f015903fe15384370db6405c3a1922f26c61a6410540fd849e289a056c295054e17f450c833d0616134c38088b9116a0a6414b85e70f461efc8c682c706ae07cc07e80ff0aae500c1b5836f06da27946b6872b016e1064209891d02f21d3c0a680ad1af903fe3d182c701fe1fac50c88b90a9e162c2c9858d24ca20dc51391130c321a7c2c08a030afa0e2c19991e11ad503460b780d1041e270c15585e702de10dc2a789410a7e1b6c83f93450f6e1ed452d8821224e217453b824f149103460b7820f0a9e2504068830b0bce10dc36d833d06aa1f143e188210f9e459442e820b9406289c12789e481a30a9c0b7820f0bce0c5421b854f128207dc5d08cff119a427c3cb879b0b26165418687d50fda1e9c39a855b1e920b2c22c84570416034405c82630a2a25fa105c4e7018e2a82068c54f041603447bf872884170ce4275820b04be00048ef425f9d9e40b4747420b84160a8473c420f8482153c4a08a7b1456517c5c989a513420a9c2f7824919fe) (ReplayFast.packedGroup 6 0x113c78483ab0806013c02b842c807307d4787402d805a368401581af1e2900b601593f10176018a00cc02b02d63c5400b8e131c5a038c00c8463005605fc6b380891e1e005c70988af0ece324c02b809e803312ac015816b1c5a00b47838039002e384c0238ceb02fe359c78a820500fe015c76f805925ca0494743874b0e7e0064115807a805b00ac054853719d600ac05483b303063c4c0b5813d0bc2034c8308f1502fe11b4037802d06c24c7c266868704ae086410f8bd922e101be1d993150ca61a1405a806f233502a678a80a91ace3c3c231802b0162005c70980e3115e1dac3aa802b035e3a8c6d040b182d638b2054c17f005501fe1d1839d1e1e11cc7844037888e3c1a015cf15002e384c72f812300563c3c01b8e2d00fe143c0308d1303b2118c232877f1e12139c3fd8f13088e2824783407f9cbe3c5401580371c5a01fc789818d1ace3c3c00b8e1319d602a423184651e120e6420183ab0d3e0e4c016836703423b7c368835324ba3afa054c017071a384a03fc0171c263c3c091851100f2113c78380a900fe1aaa054cf0f002e384c231846500da3c2201bc02b1e1e3c5472f81771e26144400b8e13037636840b987491acd00ae78a852302823c5467583b70966034c236802b03220682015c1411cbe02a41db80d31e2a12cc23680611dbe00ac7438037044e02c40ce868704063a02058cf1502820edc25984731e12118c00b8e131cbe048c0b98e2d0d561dac2838fe923c20a0478b402b99d6095c98f821500561a149738e808153050408f8e5f002e384c0bb8e2d08c61aac0c687670d76359a04dc0611cbd020e0348dec80db43bc7a58f51234a495c3c54069a70a114c1ef8f1280c333ac06280c1017a3afc6b380611b41019e0cd8da080c705fc6b340179e2a06ac72f80690136005c78785111e26018c03381b7038638b478081c1027204c42438da106a23afc11f825f01b201b437d8f071e2e0eac01c92b30ea6020c2498e9f0452100474340179cbe019c0e18f0106a2005c75f409b8136397c0db8e2d0382368448b81291fd637b204dc067013637b423b8f0f09063c241cf8e5f08c606dc0e18e2d1e02037c1a88ebf04be4e14058409b890a11fc67580e70342019a034c0bd03823682033c1c30cb9018e1d183df1e0d01861ee83e90371016e72f8edf025e00d439d875b0276384c3b6830b1dbd01660928047044e00dc0f8816b02fe38b46b3805705f61cec74f8c9300c6440202bc0bb005f06bc6d04019847201a2005c019001600bc02d8d2d199d002e0058bcd035e337a005c5430a8a002c608801917de03740968047005e2eb404381348033016c66782650032019c64b401980ae016c667801900b2338c1d08cd306be4b3c66f40598032016c66783b100b21d5c03080a880b3016402d8ccf003204b41d8800b1822011c2a285430f0e02a406b80cd188e2f3404380610ea61cbc06d931f041e04da030c0cd1d462f3202bc059003204b40058c11008e015c0338c9701861cf4407809b00c2338a04dc0590481019e00c814100b6333c1d8800b1822005c06c90450211016602d8ccf0032050410d8259192e08ac11682251966338c634855f1201006602d8ccf19ae00bc5d6801904cd00be02d83e3199d0066268805b199e026c00c8c69005e08ec05c402f803231a402d8ccf001630445ca8cb300b2338c8da855f005e0d8c16b8b9b02ca15e4033405982b604b402b80f9028e14444158059188d02e609f92eb01d24bc40cc401980b6333c1d88019044a089c64b8cb301b20a7a00cc0190a22311c0b581a7185900660ad80570032338c1d380f919661ac4096805b199e0ec40058c11008e015c8158e6101720a7c64b401980b6333c0058c11035232cc00c8c4701ae04f41da80668033056c096805b199e002c608804700ae2e54060801919a60bec0b38c808353016c66783b100ae04fc16781db00da311c05c8c9703b208cc3be41a782b604b40058c11008e15142a180e301124cf20adc46302b5067e2888d1300be21320adc05b199e002c608846519be111c669412d80b606a4667405b8a8614fc02d812d19ae0e8c1b941358e5a3f82096c05b0a8614fc0308ce3074a0dca069c6a1096501863608ce680b71f2c3de874f0ec6016c1cd83a3074a335c671806117de02a406680d3179a3a8c5d640a9801630440a081db02b5019e17d8c8080c3002c608876d06161b1c659405b80c2311c0058c11026a335c0cf8bef0282019c062805b192e320400b80a880cf00e43de813519ae002c608804700ae019c0d3812d192d069e0058c11008e015c3de803900ce086c09a8cd7033e2fbc0a08258833f00e43de813519ae002c608804700ae067c033812d192e069c00b8cb2834f002c608822105ee32041368cc8833f018462387bd0ec6002c608805701822eb414183e719b504b6115822d025904d60308c470f7a1d8c0058c11026a2fbc06e845725dd04d601c87cb0f7a0184623819f185a018462387cd0ff2015c09a817719b6144483b419f8eca002c608804700ae15142a186ab01c6118c232872b19be334c0478bcd038a332417e8c8104de3e9464b8ce3018a08b403341358f9600e40058c11008e15142a1844f19b605dc61680e30e5602240c68bac80c31f2c01c8061026a335c22b805917dd04d60a287d3026a))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c34081d713fa186408a413789ba04dc01483c5022e2a8a09bc13700520f1408b89fe826f032c19f8029078a0cdc08b8a590d4a2b72014c0cb028605149f380cb25aa110422186650ce610cc0ae85fd026e1a4c0a2902910e61fcc0a1814109c6051c4d984970fba3e0401489bc828f0cfc349902910e23d9c43985a31f0607942e3821d2422221c4f74145828605041e280cb02ba42bc4388f67028a27c49c48a52828b032c0a084e3215e21cc3f992d50882110c332867302ba17f43498137078a1c0c25184970fba3e040148b768287050427184dd01961a4c09b83c5028a42bc43987f30bfa057496a8a970ce6199422184410285051696a844108861994339815d0bfa032c09b8693205221cc3f988751042050427184dd06ba271c0a1c4970fba3e04072802986fe00a20a0c4dd01961a4c1e283370282271409a8a86828305741e280cb066e05040a1843f27ce26c20a1c43f148905061e280cb066e27649f38ad4827b125c19a8872826f05742718117094600fc09b807901960cdc09e89dd27ce2bba09ec4a3027a26e42d189f8827b128c19f93e714d2512459f41378946045c26e80cb139a2a7c55a8693026b17ac14a802481973eb406584dd09462ae406584e309462864071815d14d9038e251803f01da2dfa065c159019e057408b84dd245a032c5018aa714b603b45a740cb82b2138c91680cb25aa110422186650ce6195408b84dd01c6250c49f8a9b13ea2ccc984812481c7057407189c311ca238451f8a7b025f0cf409240e3892e05742fe812f13ae2b2c1ae88430fe61f7407180e4825f1a0424b86dd054e0ebc097813501da289a09ac15d0bfa038a097c15d0bfa2e3c071d2fd0053037401489d10061032e271815d09ba48b419b89e5151600fc52480e301962792096ca3713724f9c534412584921b74302829526ee17ac42088491ece1e547aa873710960c642b983bf07860d6415882af15c2236a02dc4350cfa016a090c3d30c3e045208fca2b13fe3ba44f8411b8c022dea089d00125e62dda084c3411fb5041606b930e81ff036498740f981da452456040ed852a038a074c309002d038e18582f281bb16742c387411fa5036e8a48a9a81b3180c06bc87510424dda069c24f154503360aa80998166026205fc33f0f7502f638e8a64817741a438440b98d2e0a2203fd36300fd02d6154871d04f902c635082de815318747e7409f85ce3b741a88ea6813721746809402812b087401d8a0e81071a6c86b9276810312a403140358242011c01a8c3880ff17a41e086050a32217468e83f707ea144c28b822d017e0e8415b407d96da00ec5c4406f85ba4392036c3c901fd01a634984391ebe217c37885b10b6e438a033c6951fb221d4410862680cb0e44192912280c7077c279831680c30ce4002405f8b124b642c1405d8cbe18d202dc6dd0d5d016634a939680af1b8c0af4051868609fa01cc1df050d00de35084ad01020464246402f8db601f2016c6e3012900ae0288208803303b432f8667043e1b2a00bc6a100261b32007c19505b60662002c00501363c54017802b1e1e005c709803908ca3c2478a8463000a017c02e80191bda048405d80bf1ace3afc295844708061be41cc81871e0e497431085691e260a0c3b08f16800b3c5402b8da1006e00ac78780171c2600646f680dd00b2001472f851125de3c4c3ac83e70059001601b850f001e016402d8f09075600ac78780171c2600646f680dd0242011c67580d70df200e4231849921de0e4c1cc840d1e0e0d6c306842d1fba0dc402787bd02861d8c76f8105045e0afc85080051e2d016e0158f0f002e384c2328039807201660158f0f0032020a007c0571b4200ac78780171c2600646f683f100b2016c7848465001d016e2018f1480b300dc0158f0f003237b400b80591c25015e02b8f1480b3126424e91aa80af00dc02b8f0900563c3c00b8e1308ca06bc0158f0f003237b400b80591c25015e01b802b1e1e00646f680171c26015c0d780599cbe144478983df270a46aa02bc02b1e1e005c70980191bda03740908463092e4adc78381030ebe1f4447c835b118100de0158f0f003237b401b80690073005c7098019235637b201bc02b1e1e005c70980191bda0374090804708c63c542328f090072040c3af8057256a00da02bc0171c2600646f680dd024200e40818763100200ac7878065094d00e60158f0f002e384c2328f0908c600640369384805700ac2918f14805b09146b3402b803200ac01c802d03a6046a016c039002e384c00c8ded01ba048472f81871ace07d423181130ece324c0168f01035a019a01cc02b0032065c0168f0103623c52016c3b701ae051400b8e13005a2f6c17e8e9e805b005c70982f71dbd00ae0158463003237b400b8e13235600b46b3817b07c63c4c22c8f06805b005c70980191bda037409081130ece324c0cd8da103763c52015cf15034a0edc25990c900563c5c0f08e8080573b7c72f8061003237b400b8e13008e08bc015805b1e0e0e8402c402b9dbe00646f680171c26011c1d2822f00b5006601580b1002e384c071802d003200e47834019803200ac00b8e1300ae3c3c9618f1500b3111c78440578a6e352a01cc02b005a005c70980e300323c5401c802b02fe359c0c18f1301ae006409e80171c26011c09392c30746) (ReplayFast.packedGroup 6 0x2b9a0adc01316dd051e0098b6a828b004c5c6414380260ce20a0c01314f904de0098a62826b004c4e0411f8026283208dc0131401044e00989e28203004c50b40f980262752076c013144903ae0098a2881c7004c5b040e180262c9a06ec0131661036e0098b0c81a3004c52a40c9802627ca05fc013153102ee0098ad68127004c49b402980260ce40144091818641d2046c67b00b1014e029864b01c20cbc1eb83d9057600c2014d37300261ae435686e302da00a45c2872902b2065c2969304805318b4318802880db03ac0c9406580ca3ffc8a88119046e09da030c6130bee00a4286403f80260182014c159011900767428eb104b63592009cfad002600a400e803f0fc6282a01fc093002600a400e91491396004c014815d136e4c3c00984a300520cfc502806d10e621c43d78f67218a3e0c04886950c7e102c8aa401d8126004c00e815d094600fc3f18a14807f128c03c89b9086e128c03c83410d2a4c3c43883832292273200ec093017e004c036815d09d6452401f89c7136627c419f82a725e621c47b383190b72092c00e91ab0c0626cc1858810803b4bcc43987a71366224c064821d110e27bc348830b01764e54161829903aa2afc00e40c98cfe4d0205fc09302ba10dc269832d002645242ef89ae812b04049b1409389d6004c01f8a2b0052283c0368a0313ea10dc36d914913ae0cf41558093144e150434c809513ca187c05b815d13861a04a15830b22ca471c3e083550f6a40e4106828d048e0a1204ac013094628640148a0f13ea134c1c4815d1385024e2518a190d4227d40148a0f049e27949b18605078220243f383f506fe057406e80948027057400980931f5a036c52b87e301da2cca049c0ff002601b40ae80930192292c58580bf0ac62c22064c01301fe0574049802902e20cfc38184a30192412c43c90131ae2134401f8113049e2b52064d3890fc6294a049d1490fc62a5a009c06d21aa0324049815d22921c8c275868314464f9c2f5829525fe1a0c01484a3146e28d451983ad09a61a840098a2f0a0e146c76940c9a1aa024c8a4815d0e463da401484a3156a2ab42ef8a3a812745240ae87230e3a00a40498a7b15962db434084370dba00a403e8a7b094641fc3da80bda2ca1afa049c15d0e3a452427584a301262ae40718a6c8127057438e80290126057438e82950bd645241d680bd149203b454540bd8e3a05743418a23017a10dc36d82950bd6452445380c90d0203b407285410c021a648b2911910860ba2064ca3f14ee09240a040bd807603e409a409394ca0344064809280db1f8c08d806d023e3eb409b82bf017a10e48a4814300760512065c53f0195051607c821c828728ac5658b890a7e19fc9a24137857e02f421c86db08c61a249299149266a0dec0a18137028e0dac5998acb171e134c3409113054e05120a3c463057e04dc1b5814701b603b44fa4147892e134c34091130fda205428940ab849202aa0a2d34b0fd504d601d8a72823f04d40ae8689266a01b42318fad06f6050c08f8a768287229c34f839301b9047e275813521ba01b44ac815d147e270c124811f05d6050630082ed0f6e41fa09ac15d00da04d47d68a72826b057403680bd1f5a00ea08fc15d09d601b47d6803f14f502f601480bd02ba03447d68a6481a313ac014914921aa00fc38e8b6d141e2d8c5588109260102f604980bd01931a2401490530e3a283c39180ed16d902f6344802902ba02f482940938d1200a4275905312b21c74558406d823600a4349806d02ba024c06484eb12b2272c3f1813515590326344869308c60324275905312b21f8c09b836b01a22a5c09a89c681a310e434984d30d023d7c3f5911281931f8c34491491446414c51d89af1462180c9dc84d310ea0344871409382ba01b408d833f012610e40a2868920a64cd4349833f0e1221c47b3870308c61b7c06493891f06091c3f1813706f6047c0a389d90c3e26aa064c9b30fc64f9c5294093805205c40ae8029087e050c3f18a6080db4524049806d02ba26bc275803f01fe28ea036c0930d261b7c19f870910ea21cc43888790fce20843f98f670e6e050421c85fd09d6057401f846902b640e483f933f048e16fc2e38823137e019c14c809b00da26c204dc3f707ea026c064415ba24229bc4df41458d261c244388ff106460f520a0c6830282050c014815d14c1050e349833f0e1221d44108029075205744db409382361a4c36c80290286024c153833f232e1c244388f6727120874483843906f904b62c98622812704b42759149087200fc049821d01fe2af20a1c693092e10d421f812d09a60082096c4eb0052452401f89cb01fe2ab208dc4a30d0601e40ae8fad0236050c09681418e46414a096c12d229205020a1c02909462d6c01d8b7482373eb40ae84a300f21f8c096914902862ae4443811a8287128c03c8141887e0502096c4a314da4524096411b8d02118c251802927821b74153843f14322dec12485410d2e1d145bf85eb023505062518ab9139a28dc97f8ab4826f00a412986a92179046e2518a19052a1e6441089992882162c2ce811b0c49032e34d80ca81c74f9c07141179d6e0d4472b40cb8cfe48f204fc2e7013e0d3c1a98eb080530f3426f85fd022e032c09b802909ba05640ae92d5086605049f392ff146505064e489b513ce)) (q (ReplayFast.packedGroup 6 0xcc39d8f97027e08d4970806f057e004471b8fef0121004615f80c304b60a3c71b803505ba36f2006c09f0006002c71e80051a86030c62581390d861b141038e5d022e0e9c0068d830366388c044801d1c6e096c04e874b0e8e1e143b88193021e0afc4228011067a053a00ec1930272479a006c22d018600cc0228bbf1d460a5412d87531c6e1f6c39f859b1016153c480400b80060d44005809f001a04e40138ebb036e5082006c00306a2001404f8e030d863af4091800306a23544060800b001a07643c0877f0066001404f86c5022e256c83d801c801b00141a8809f001a1b1475b400d800a0d4404f85111d763ae40258e270d863af41d3800c80970d440dd81771b22373c315845707be3aca006c123008e030401983510112003483d902b003b39d411187411d2900363bb833d19a9002e00183511aa203040198005013e1b0c3628ebd022e0e9c098800d1c06011c75d801d0a223ae40058e2703260b74821822901e5007602382bf03b20b943be82290eb639d43b682dd1b9d00360018005013e0d4464d8ebb0d5a1a1c13481b708fe01b2001c005013e000c3628ef88007027c0018e551d6200346b28033000a031409886c31dfe08b41d3804b052a00748ba854f248d012e11680c50066124c3a583a70262024463380871c563bf40dd8d9c801b01240238e9d05e23842001ceb11caa027c00280031c2207e40918047000a0314006825503dd00366b2801d1d0a089400640039caa00146b28ccd018a1a1c04f825503c600740fc80031bca039c16986c51df204c4006804b1dee063c7f64003818a0afc09480030019078e04f8e55000a095434382d103c607e40f74255845a1b0c77f41f98d861b1477f83a71df1078e666804b00923bdc74e818f03c649642bf826883df031415f82dd1bca04a46b280331cc21cfc3af874b21ed003601982bf01221cf43c4800d0f0e37940fc82dd1d09052610f84c7000902960be864f10e24b8a045c17d083d01ce21380730cf227c42f48245261e21c439986f109a2022c0398677043a19e40ef81ef138e01440a58195029212bc25880a50bf60804027425389de4c120a4c1df0bd2091498788710e661bc4268808b00e619e40f789c700a2052c0ca860306821ec42e38677043a02942fd837b082a0a2c10089d90d9e013c4f78149242204644f3408b80e619ec33c89b280e709141a084271f1e094c4df80730115094e213824506823e3c7f189d303df077c0ab833109ce065a039c7af0f4e109c12283411f1e3f8c4e9869528a20a948c6820d03e207bc0398a0b165627c2122c42719da08f42138ced145609141308f6d0072015c4e189e523a2217c80b909d13e9091667689d713ea19e40408a03086a16d2120c80d10d60f3a11fd37319da2814677871f141605c42e79366847b08cc4fa423989b213540b841bf89aa3fc4399942f1f3d016e29f805a8363135c8a340619ed6219c432885f0f321e9c7be8061241505f67f88733079d05ee284837503322ed459b41799486069c5da8a5c82ab05540fa821b0db6032a0aac6d709ae032c5a941158ce60aec1e5803081ef1a743908ffc815b20842de937681570d047c7408b90ca21cc37685b1287d020e4e589c7244e271202bc15b00ae2ac40b886791049015e9a98057141d018612485f107a2261a02bc15b00c221943d3867b054a0c2c8c683ff03e22d8c02b815b16da283c33d82bf110e2da49ac946880af015c50740619ed6056a02bc15b0cf60a94185918d07fe07c42d34029854a4d0200dc0df158a13b2005c52109a21ab435c86c3029606f40dd829d002608c4370850901ee05dc89d817d02f60554045801b04420c3c014823d0546015c030808301ba02fc05d80c90016448414a80aa810744fc404880d1042412c05680828217125c38540ad815a057c1ae8208810710dc10e811b0a7e19f404140ad84920c7a030c171023e06e407181c10456109202bc2910442002c378886510be405c02b8079278219e459e884f0d362cda02bc6f110be405c433882100ae42cc25d927707822b3a02bc1710cf2015c50593511559015e02b84cb067a2a0202bc5cf06ba27da014c673088a1f647cc401b89c202b408580290d5a1b1408a871f00c24c0c02b801b05b22204982817904a9018605681150e3e13fc2808060822b02b410f86ad25b902b6014830f06220212007c159001d007e37180ad003d042e270810b0bc617642e881590229042e27081b1079a042a0d8c0290d5a06c426181be836313bc281821f035e06c4371905f0c5e0bfa014c029046f4b540ac86732619004e0098b8482df004c0b7423380264922004c013001108c60098e18845f004c8b8422b80264602113c0130da508860099032843f004c394421b80262dca10cc01312c9085600989608423004c5c5420f802626a2105c013127508260098a88840b004c56f42038026291a0fec01316f907d60098b5883d3004c55241e5802628f20edc0131205075e00988fe8383004c55741b980262cea0d6c01316cd06ae0098a788353004c59a41a7802629aa0d2c01316f106860098b80833b004c55b419980262d020c8c01315e106360098b50830f004c566418380262e420bfc013169905ce0098b8682db004c57e416b80262c020b3c013172505960098a2c82bf004c564415d8026) (ReplayFast.packedGroup 6 0x2201cc6211e7d00ae20b8008804f0364979400ba1460944051861d068e009c0ab80990f4a192c01586c300160534037400b8c3a09d405183470072226c0d792ed01ea0fac005402b82ae4d543d280f70012019445281cf1e864d72013c45f039e0d1c0368065004e08e400485e90146058c30e90930662055c32587a50cbe00ac03c822f02f605e49e08154804f058c30e806d00ca424c0438101033207d41988157004e10e40d3864b0f4a016c0aa408782c618740328009010e057408f835d10861e9c1988157026e192c3d282a50616197c1ff802b01c5021e26980278db6058c30e806d2126019419881570c961e9432f802b045e036c070802701a101be85d806d2126002403288a51e7e058c89e87a5219e04749ae8df926d501b630e81b480cb055c1f6405383da0672025c7210de9011e1a1804a80730d1c054400d89aa022a004c00d001200e420a8ad48013002401c89f08013003401c8009008e1c8459940478012003401c93f91665002601c8009072e2a5c7b6808d14a50036023934d008e003401c800900f22ccc109817d15aa21c48188086808f00e4585804700a602d401c8ad50012003401c912911c5014e023800d001213540298b4f0682022a029c047001a002426a806900722cca023c03900f1003602380530072117c599938710e21ccc0b4803900120d1489e800d14a613448924053808e00e454b937300722ccc7b489f080971eb43d78f6710e645f2023c03902e101160ac80b080730114004803909b219e4025805300ca011c5b64065801200e402980650dd6204c022864f1e8e2d3a032c4370072014c022800909b219e436b864f0dde219442f90171f3e2bfc12790b50f8d014e0048039016a012c02284d905aa4d3459c83ef15b9012e9b980450096002401c84d900a60b545a740538072143c21d84ff079a0522025c00900721364037404780da1bba022c0530096002401c84d90cf2011455680b50dde2a1c9ff885e808b012c022814b001200e426c86790f4a0d9402382a30dde16cc432885f0c92405c004803909b210dc7cf80b5269a0194522407d886a48ba032c0090072136421b8f9f17961a6c56e404b808a052c004803909b219e4377886510be405c025807d00c9021e1278b7680fb3d3401c850f001219e436b913d270e2db453d807d086e02f2032c0390012136433c8aad159610dc7cf8f5b014a034c543404b801200e426c86790dde217c7a680450296012c986867325a901160228053801200e426c867926e61bbc42f8f4d046e012e9c38aca808b002401c84d90cf2011455686ef10be3d34023938716d9011e004803909b219e437788650fe61b5c05a934d15ca2ce421a84970fba2d949aa8a61110e09aa022c0090072136433c93a50ddd00e60238ced2666002401c84d7008a012c0638acb05aa02045a7404b8012135c33c871b21d23f8c0d88a871546217c27b8065020d01160ab80090072135c1a2930d1eda0a8c02580c700fa29ec022830b09ce3bca025c3410d2a2caa01cc0090cf22db450580091fc62ab402c803915c9011e00480470096451c42f9373202e011c0258b57016a014a023c047156a012c0048b7f00df451c036c98d10bd011e02580090cf2011c5ab806d16fe087c002833105c229a2036c04b001219e40238b57228e217c80b8349009642ec11880539f6e2bba023c00902c23e9c27091ff25a6014c5348b3f0676449442f8f4d20422dfc38880090dae47fc0b091111f4e2cfc219866514d2285406585f122062dc4433885f0bf6406c8248f4d0242162c2ce845f008d012e00484d716ae134450a917310be3d340258b7f00da4e8459f406da15e0624577404b8012135c9b98b56808f00240238aff012e2be2023c859215e2e3a004c009269a059c025804702bd012e004806d03fa012c0a3806f0a12141c0b3816d0d2a2acc06e406f801201b4037934d043d01be00482bd00de059a036c08702be002403684a90e42059c298804b028e118c2798345270e1a541a088731e4233cc78e87af1eda077c0ab81ab1cc638bc15291551796067a043c06d0e42059c023c33f008e20ba037c341068a3c92036c0810011012e8bf80098012012c0b3845f028e1b6c0bf843901d64d540d580cb02e60d240ab864b0c3a058c986805b8cbe00aa025c00904a20d1402d817f00961c0c34d821f06821c2479288730a1a1ebc46e820d20e243440d5405b82fe012c0a380090d36077c0ab8039068a44f4986816d03560a8c333860b215e0f04185834110ea21cc3f387af28a20c141068111038e029c1fd837f07024ca40a2404b846e0026004816702fe1a6c0af83430e12011e4388f6720fe03aa004cced03fa05fc004849701b900269b981fd016a05b40af817f028e0f0434d80dd00120f5405c8fa9100e05141bf805b21f205ca022d30d0cce197c0ef81630652192c37280810ae209a40e380b3249e00c201ac19d067e0682019c21102ca07dc0a040278872032a00ec67703ee09ca008c119039500360b4805280170ae408a4003813e000c005800d0022007446b8d431c7a37ec06180050d861b1472e8117045a256c3a58193033606ec6c1401d8016396a008c00d0016000c04f801d1a8638f46fd8e37044a001417e86c30d8a38e472e8117024e0e9c008401d847601ba008c0470186))) (q (q (ReplayFast.packedGroup 6 0x1bc200ec0790cf2225c26b8eec8037000c00d8af3080e277200dc0030bd2135432786f10a0a2792001c00f0016090c00d8003003a00b46768a43150619ec9a6941715b500b61218ced15c50076001801b001e00b4302800b007e08fc390829514ba2aa433d8061003a48c40f8935916a500b6001801b001600fc39085e90899000e00d800b0286090c287809f0696003c01682390bd2200c75c81d307ce000a016c5e9052a08fc26a901503a60d4400183e71df5006e00d90930486002c00785e9269a00b4378885f1efa018c033823f052a030483f8a8080cf17a437888670f32030c434873510be405c41087e70016019c5d388e3124601fa033c5e90de2217c7be901700ce4cb483f8a8c80cf27144ec8bc513b5018e2f4800b212600b4378885f202e219c03c93c10cf2018c7a99239015a2772031c5e9001600b4378885f1efa2aa483f823e805b08e41178053055a01e2007d37309c205649cd933300ca018c002801b25aa4dc4339800f035e07740c08185011a02d4016400fa5aa19940ac939b00364ccc033800f21c20292033c09f08e9018e9998237007e4dcc032405d803644ea028c165052a477c7c2907900f5013e1278a1c8097025c0f086d0800b019400240398e6605f48c48170806f02ec24b82048033006c01f4017852a01ec01c90cd007e0d140b1832b02ae4c3432f8039002e017400c811d0146071a013cced03be4ccc013803f0036009419e84e71e4600dc9f380c902360aac792944b0a46114478f403782ca0a540424027807e006c0118679006e50f442f90170156275c5588295213a01ec5458039004d00de27380370212135c73788f7069e025c77940378cf23c8c26b8fe300ad009e98b84f701de4e9a012c18701fe03e2011c023138e2a6c98480268047008c203898d10be0312011d30913ea0da4420835d082a2b6200dc03d006e0d2c19d8687068a006c0328023004a1a1c0028f8f0cf2271c03b8016804b275c54d80050cf203a48084023868a0d2c00d803d0dae00dc19d802313ae2a6c5538ab90cf245cc34d843509b24044433885f00fa0c243cc80fb004a16fc2dd89990d661d0a012c6790ab9008e2f486031f1e19e44e3829500cd006e1a5801b0026008c0ac825280470d2c01b8345007a006c02585e906761054013808280374ccc01b8345069600f42f48415015e0a5403d8271069600dc01e8025068a108c21485e9082a02bc14a807b012e078400284e703be0afc00d8317004605d402e80b4804717a4057868703923fac09d8195009e0fa41f180a124a22bec18e855c8037077c28781c3037a148c0118e251b1237fc736808f03ce049c00d80051a92062c6e040238046018c5ef8d7f1f120144699406383ce245c61e8d3f00a30fa41ee8295025601ea012c415206e0d1425480630bd202bc2f48051052a190433c8025153502be04189d680a31574301804b81662a6a01ec03706960cec01e8603068a03e406b92f2807b0d140c3403786960cec01e803700ca014403d826d04e2121c025409983ce3412025c04b02ca083c09285eb20fe05ac3db88210c4e18a4300858b0f16060a028c34b006e00f419d805103120a540b280c9045e047c3018d31086e3fe425b85c722110146146833b00a245fc9b892d502b2071433284410132007c05782950137059408080c90226046c076813d25e5014614a81650202032408989a3023d00de01b8295006e00f41a5833b00a20216999841500ae01560b7816b049217ac36e83c11eaa21043134051a7ce00de19d803d0696059401b804b8d2a0aac97988751042180c8ca8626806f03240b28051029600dc997811e806f180c19d91090b8e091c028814b0b864bcc4388ff110e61fcc3d782ab0d2a10dc235867d03be087401b820d04f60c1c08881c909ee13cc25b811302361144233921106fe43e40764037851a143c9f58567022603b4908811b00aa00dc042403d86960cec02580b90c0600f497988710e66026c062c70700e6087408680858bf60804042409b86760d2c02580b90c0600f497988790e6e21c439988730fe621d441087e70d2a17a41ca888f0f623bb402882992862171c268822f02964e849cd89e713b211a404d40b9867602e414a89f5048a136450c40b9852a17a4378885f1efa219c410868713ea02e41229039060600142df8a030d42000491486c880970d2c19d8687018a012c4fa80b9048a0e540028a1910d6136439b835506060c2400b8a0280970d2c062833b0096031c15593ba818f0da442087c10bd20d549a883090cee2ca46838b2f0c02189a025c33b06d22104032835d082a012a062c33b0c0617a403340c384ba1182060c5e910ba210439981bf1fae05c203ec6791fae1fbc8b44049878e006a014cf7d2072092c12685bf0b72504c42087c10f5a0aac19e86d706162d240998029231a21fc1aa80c501be08940a887750ef21ddc3ae87850f42040c0fd829b00fa04b48cf902b00920c0205ec30b026d002e310800a80130b1400440b98c4208f2009c621002502d631081f28167188411940558c420152058c6210a3502a60f58008814b18848f040a38c4237e204fc62120e502764408008812f1884a2d404180820022048c4270011023631085d68113033c00440878c220022037c659001101b6210800880cb188410f405b8be6) (ReplayFast.packedGroup 6 0x5e0078005001600448bf8057002e0904825804d005a0062026c74d002100b6005907f07de007200bc00b002e015433c93510059009e013907f00b9012e0058011007e034405d80e12026182c18582a5102219fc43991ab0f4e0b240fb80c8807f002c00983c10bbe080a01ec00b0412070404a80be806f000400480328063000400d400b800200fc002804f20fe1ed43d3800b013a07c40188037231a1a0402940318002002c04e81ff00b6080403783e30762068c1bc80cd007a054c018403d800202a41ef810d0329002e02f803f0a7e002c02880530cfa10d49a2800100cd002e350800b00be00fc029867d007a01ac027403d80a61a8436e907f05561ed43dc8ff900960acc01e404b800202440089363086e012c893804c8017000402f80370cfe002c01f918d0f463df483f80678012013a026c0870099019625a822b086e036a019c341067a013a005c00b0065015e005805680c7002c084403b801600ea030c00b0add017e005821080bb002c55340598016296a02ac00b1515014e00581a880a3002c0c6404f8016061a026c00b0305012e005816a807f002c0b2403d8016056a01bc00b028100d60058a3e805b002c4f240278016280a012c00b1581007e0058b46803b002c4fa401980162a6a00bc00b15b1004600580010012004408081a1033a00d434a8e83209621e49f2802b0321004600580170002002403c867900322ae44e683410be201648018010803301e433c8fe30016231403c401780160004004801900f2007433c8016803b002c0008009034200d40cc801f26da007200fc001001206744388f6720fe040200ec00f0321006655c801b0031005e7f18001002e006e0ac808880332a7c554819d00a601a200bc00b00f2068400d8b5b09ae45845a1885f202e34740158af280232a0c04380e4801f0004015400b80020d2c036400580020022001c2c30c8e0b32000c00b0002003c0598603020a000400580650a52003c05980032666047c21b81df0d2a005c1e086030e0a21d443988710fce1ebc7f883f7097e029c0a581c9039a044419d803d22aa04d2000c00500224c3c0008003003203640804019862a02040134017882a044a008c0030002002c007802500ba0d147ea80110546005c340810126664c3c34a834119ee047a002c00300160594002818700ba005a002c00b0002000c0d0933300ae059414a8415067a0152000c00b0006143c0328019000a00740008050803b000c005850f00ca00640b28295009601ea00cc01d001e000c00f8019067e4bcc4388ff110ea20841d4802382264d8c08f4019803e007419f83150016143c0328019016e368c04c822f177e3c8c1f38d68803f062400e8003003e4f9c089401f803a0cfc30183150016143c032800f0006404c43a882126ee008c26893a125aa00fc04d86650882033400f8619042e017a011ca1f22fe046a00ec00b00060094005850f00ca003c001805d1faa0044339801702ca0d042e092d5023d004e21b84d3071d002e00780030016090c9b9801304120704676819d02164d340f440138006003c676801302020924121800b26e633b40c881f5078210dc3028221269a008c413853f0a82086c0d2859d0039008e0cc82490b160074212821a803b17ac0c88385237a43bc0f890f91332069499b87928027000c0078ced0486004c00e934d006e14941a5833d013e3b0200ed373269a007410a8219025e047a00ec3ad021617ac08d401380064dcc121800f052a044c08f934d0216046a008c0170269003e001801d001e02fc19e8093041602ec09280c8801f000c007801300160042009c0d119da004a00ec003001e0344121801383524bfc064401180ca003c00180170191003e001805d017e003c05d82430352180c19080c8801f000c064805d017e082c049812e8007004ca1e885f1e9a4c3c00980110c0a000c00785e900ae00745d3855d003500760018013287a219c41080110bd2519c42e401b848a2862009c011000617a432286790cf6004c907801b003a28c452b84071365007601180788037017433d86790006295c07f89b2802719e400781708023003c0088013001e000c00880ab00ad004e33c81708023006c20a80030022004c00d8ad91d860912009c5e907762b62008c0110036004c0a584150bd200741dd84d709ea219c18d80ad1389007653f840713b1004e008801b0006004c01186790155004e008801b03be000c01f81430026065c00e84f71f7e0ef200ec6030bd24c3c34a834120de19ec06c89b08023006c0ef81571eda4d84008801700ea26c2008cfd50ce6199c32f8157068a192c00d81df02c63db437286030a6a14a405893db03960074008848904f20354087844b0aba01ca00ec26918b9006e2f4801d09aa1bc442f8f4d00060014032801b06623f5400b930f138627940268fd111ba013c501401b8006019401f85e9003a135437888690e6a217c80b801b00060afc0168a9b00c22a9c89f8f530086012403e4061800601944eb829500f60014000804a805b17a426a80710de1007600d8003000a0194007801d1eda1a1c55c805300f2273430180690cf248c454f858b0002453200ec00300ca005c4dc80751431006e00d80030bd2007426a864f0de2219401689f50cf210dc36b94170556449c07e402d8bd2000c00e84d50a0a)) (q (ReplayFast.packedGroup 4 0x2fc34880130d0234d400a802e803700148bf801b0016004419f864f003e00845209013007221c2010c001001600443278005010e297c3488607157605c200fc00b07f2006e0058011003200340078a810c16006c438943e803700e40084019a2fe001200bc00b001a0042002c017000a00cc00080310022005c0028019005600f200cc0010022002c69887f5002e0064020837f0d2a1c244388f6700363e0400e40198016005c113870910e23d9c00c801da0fe032200cc0170032019400580110e1221c400d84d3092e008200dcf6720fe046a00cc0010062002c0088017000a05c40dc81c10d260cfc38488730fe63e041bf8041035a003c1c0815c802f0014018800b002208e40068171228e217c7a6801722b23bb454e40178062018a006c3410019002e0008019002e006c0048001001600448c488650f4e1fb442f867909b21b5c030801d05aa10d488980350f9e0dac0378024803b0004005801100b201748c6833d0c864d4487581f10052027401d801e8037002c00880192312217c7be801700360014013401b8016004426c82d50002004400584d9231221943f6867922d20afc434873510be405c00d801100ae211c93b804300910066000800b0022006400d82388033002c00c883d0039006600e800110be3df483f80090031) (q (ReplayFast.packedGroup 3 0x1c00580110472003c0b8918910be3d3480981d0801f005c003400d800a000c0228007001600440068062800f003c00180050d420acc0058011006600f4003901310e23d9c00e80110066002c01e8007202621c47b38ff120fe008a003c00b0022057405d8d31002643fc7fc85bd06ee008a001c00b002a0cfc00780150032006c0028463001600440018137017a05747298695008e455430581d5000e467c126910880070004005801b002a00142318011009600fc04e80d103e21a544c6830b008e45543d191ab000500560008011003600640e0800b002a006c01b401583ca076c0eb80051a623fe401e808701ca) (ReplayFast.packedGroup 1 0x8091000200240028003001a011400880070472002c0458001002200140038239001e021c0058eed139620f47e680f0801f00340028003008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31995 : (runProg 6 (evenMask 217) (s31995,get4 s31995 0) p31995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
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
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h47 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u91 := (R u27 Z1341 27)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31995 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z905,(R Z5163 u86 86),Z905,Z905⟩,⟨(R u104 Z2007 104),(R Z6168 u64 64),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2807 53),Z7227,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4126 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1176 87),Z5534,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2230,(R Z6409 u30 30),Z2230,Z2230⟩,⟨(R u57 Z2956 57),Z7515,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4414,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u27 Z1362 27),Z5752,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u79 Z2442 79),(R Z6618 u47 47),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3209,(R (R Z7740 u30 30) u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z690 78),Z4672,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1782,Z5852,Z1782,Z1782⟩,⟨Z2660,Z6934,Z2660,Z2660⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z5182 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 Z2066 104),(R Z6230 u64 64),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2859,Z7295,Z2859,Z2859⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4164 u86 86),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5554,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2264,Z6466,Z2264,Z2264⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7617 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4552,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,(R Z5772 u106 106),Z1473,Z1473⟩,⟨Z2483,(R Z6698 u64 64),Z2483,Z2483⟩,⟨(R u124 Z3296 124),(R Z7791 u47 47),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 Z733 79),Z4717,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1828 4),Z5966,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2699,(R (R Z7000 u30 30) u64 64),Z2699,Z2699⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z5365,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2126 121),Z6298,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),Z7427,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4270,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,Z5576,Z1302,Z1302⟩,⟨Z2322,(R Z6522 u47 47),Z2322,Z2322⟩,⟨(R u124 Z3095 124),Z7655,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4586 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5800,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6781,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3355⟩,⟨⟨(R u79 Z749 79),(R Z5086 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u53 Z1885 53),Z6034,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),(R Z7081 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3615⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3874,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1100 u30 30),Z5393,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2161,(R Z6348 u64 64),Z2161,Z2161⟩,⟨(R u121 Z2935 121),Z7457,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4309,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1330,Z5724,Z1330,Z1330⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z6558 u30 30) u47 47),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7700,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4641,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1692 65),Z5826,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z6837,Z2607,Z2607⟩,Z3418⟩,⟨⟨(R u1 Z814 1),(R Z5144 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6102,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u117 Z2750 117),(R Z7125 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z915 u86 86),(R Z5167 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 Z2012 104),Z6178,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u53 Z2818 53),(R Z7235 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4136 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1180 87),Z5540,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,⟨(R u121 Z2977 121),(R Z7538 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4420,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1394,(R Z5756 u106 106),Z1394,Z1394⟩,⟨(R u79 Z2446 79),Z6634,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7753 u30 30) u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z694 78),Z4686,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1793,Z5859,Z1793,Z1793⟩,⟨Z2665,(R Z6945 u64 64),Z2665,Z2665⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z5188 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6246,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7342 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4168 u86 86),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1244 57),Z5559,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u124 Z2274 124),Z6486,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3083 124),Z7639,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4564 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1496,(R Z5778 u106 106),Z1496,Z1496⟩,⟨(R u104 Z2488 104),(R Z6710 u64 64),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨(R Z3314 u96 96),(R Z7802 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u79 Z737 79),Z4729,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u68 Z1848 68),Z5982,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2707 124),(R Z7030 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3832,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z5372,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2141,(R Z6310 u30 30),Z2141,Z2141⟩,⟨(R u57 Z2920 57),(R Z7433 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4282,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1312,Z5582,Z1312,Z1312⟩,⟨Z2344,(R Z6533 u30 30),Z2344,Z2344⟩,⟨(R u124 Z3099 124),(R Z7666 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z595,Z4596,Z595,Z595⟩,⟨(R u79 Z1595 79),Z5807,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6792 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3373⟩,⟨⟨(R u79 Z753 79),(R Z5106 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6054,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2736 53),(R Z7094 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1157 87),Z5399,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2212 u47 47),(R Z6361 u30 30),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2939 121),Z7466,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4380,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,Z5731,Z1336,Z1336⟩,⟨(R u78 Z2390 78),(R (R Z6566 u30 30) u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3175,(R Z7704 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z641 79),Z4646,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1706,Z5831,Z1706,Z1706⟩,⟨Z2613,(R Z6855 u64 64),Z2613,Z2613⟩,Z3425⟩,⟨⟨(R u65 Z849 65),(R (R Z5149 u86 86) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6118,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u53 Z2755 53),(R Z7132 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u23 23),(R Z5172 u86 86),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2029,(R Z6193 u30 30),Z2029,Z2029⟩,⟨(R u117 Z2835 117),(R Z7248 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4150 u86 86) u106 106),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1195,(R Z5544 u106 106),Z1195,Z1195⟩,⟨Z2240,(R Z6446 u64 64),Z2240,Z2240⟩,⟨(R u57 Z3010 57),(R Z7563 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,Z4528,Z493,Z493⟩,⟨(R u124 Z1436 124),(R Z5762 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2467,(R Z6650 u64 64),Z2467,Z2467⟩,⟨Z3247,(R (R Z7763 u30 30) u47 47),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z698 78),Z4692,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1808,Z5868,Z1808,Z1808⟩,⟨Z2673,(R Z6972 u30 30),Z2673,Z2673⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z5330 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 Z2081 104),Z6262,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 Z2899 104),(R Z7382 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u87 Z317 87),(R Z4182 u86 86),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u57 Z1254 57),Z5565,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u124 Z2287 124),(R Z6492 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3087 124),(R Z7643 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4572 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1532 78),(R Z5784 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u104 Z2494 104),Z6727,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3323,(R Z7829 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z741 79),(R Z5077 u86 86),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5998,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2721 53),Z7038,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3839,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5376 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2148,Z6322,Z2148,Z2148⟩,⟨(R u57 Z2927 57),Z7442,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4290,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,(R Z5709 u106 106),Z1316,Z1316⟩,⟨Z2348,(R Z6538 u30 30),Z2348,Z2348⟩,⟨(R u124 Z3103 124),(R Z7681 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4616,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1614 32),Z5816,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2575,(R Z6819 u30 30),Z2575,Z2575⟩,Z3384⟩,⟨⟨(R u79 Z757 79),(R Z5110 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u117 Z1909 117),Z6070,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),Z7109,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1163 87),Z5406,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2219,Z6374,Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R (R Z7487 u47 47) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4392,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,Z5736,Z1340,Z1340⟩,⟨Z2432,Z6582,Z2432,Z2432⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7727 u47 47),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4652,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1734 u38 38),Z5839,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2635,Z6879,Z2635,Z2635⟩,Z3441⟩,⟨⟨Z864,(R (R Z5153 u86 86) u106 106),Z864,Z864⟩,⟨Z1977,(R Z6130 u30 30),Z1977,Z1977⟩,⟨(R u53 Z2762 53),(R Z7157 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R Z5177 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6214,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7287 u47 47),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z225,(R Z4156 u86 86),Z225,Z225⟩,⟨(R u32 Z1202 32),(R Z5549 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2247,(R Z6454 u30 30),Z2247,Z2247⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7577 u64 64),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4548,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1469 u30 30),(R Z5767 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),Z6682,(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3261,(R Z7775 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z702 78),Z4706,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1816,Z5935,Z1816,Z1816⟩,⟨(R Z2691 u60 60),Z6988,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3805,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z5334,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2095 57),Z6286,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2903,(R Z7413 u30 30),Z2903,Z2903⟩⟩,⟨⟨Z334,(R Z4187 u86 86),Z334,Z334⟩,⟨(R u121 Z1279 121),Z5571,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u47 47),Z6502,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u124 Z3091 124),(R Z7648 u30 30),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4582 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5792,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2499,(R Z6747 u64 64),Z2499,Z2499⟩,⟨Z3341,(R (R Z7847 u47 47) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z745 79),(R Z5081 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6022,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2725 53),Z7070,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3861,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1077,Z5386,Z1077,Z1077⟩,⟨Z2154,(R Z6338 u47 47),Z2154,Z2154⟩,⟨(R u121 Z2931 121),(R Z7449 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4296,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1325,(R Z5716 u106 106),Z1325,Z1325⟩,⟨Z2360,(R Z6550 u30 30),Z2360,Z2360⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7686 u47 47) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4626,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5821,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2582,Z6825,Z2582,Z2582⟩,Z3412⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5138 u86 86) u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u117 Z1917 117),(R Z6090 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z7119,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3886,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1169 87),Z5413,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2223,(R Z6398 u64 64),Z2223,Z2223⟩,⟨(R u57 Z2952 57),Z7508,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z436,Z4402,Z436,Z436⟩,⟨(R u27 Z1348 27),Z5743,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨(R u79 Z2437 79),(R Z6600 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3205,(R Z7736 u30 30),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z686 78),Z4660,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u102 Z1744 102),Z5845,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2648,(R Z6900 u64 64),Z2648,Z2648⟩,Z3447⟩,⟨⟨Z885,(R Z5158 u86 86),Z885,Z885⟩,⟨(R (R Z2002 u40 40) u47 47),Z6154,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u117 Z2784 117),Z7191,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z911 u86 86),(R Z5164 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u104 Z2008 104),Z6170,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2808 53),(R Z7228 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4128 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1177 87),Z5535,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2233,(R Z6410 u30 30),Z2233,Z2233⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7521 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4415,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u27 Z1363 27),(R Z5753 u106 106),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u79 Z2443 79),Z6622,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3211,(R Z7743 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z691 78),Z4674,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1787,Z5855,Z1787,Z1787⟩,⟨Z2661,(R Z6936 u30 30),Z2661,Z2661⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z5183 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z6232 u64 64),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7297 u30 30),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z4165 u86 86),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1235,Z5555,Z1235,Z1235⟩,⟨(R Z2266 u60 60),Z6474,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z3036 121),(R Z7627 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4555 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1476,(R Z5773 u106 106),Z1476,Z1476⟩,⟨(R u104 Z2485 104),(R Z6700 u64 64),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨(R u124 Z3301 124),(R Z7793 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u79 Z734 79),Z4718,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u4 Z1833 4),Z5970,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2701 124),(R Z7008 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3563⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨(R u68 Z1016 68),Z5366,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2128 121),Z6302,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2916 57),Z7430,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4272,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1309 u30 30),Z5577,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2332,Z6526,Z2332,Z2332⟩,⟨(R u124 Z3096 124),Z7656,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4587 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u27 Z1566 27),Z5801,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6783 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3357⟩,⟨⟨(R u79 Z750 79),(R Z5087 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u53 Z1887 53),Z6042,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2732 53),Z7083,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3616⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1101 u30 30),Z5395,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨(R u121 Z2936 121),(R Z7458 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4310,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,Z5725,Z1331,Z1331⟩,⟨(R u78 Z2384 78),(R Z6561 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7701,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4642,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1694 65),Z5827,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R Z6838 u64 64),Z2608,Z2608⟩,Z3420⟩,⟨⟨(R u65 Z840 65),(R Z5146 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6110,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u117 Z2751 117),(R Z7127 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u86 86),(R Z5168 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u104 Z2013 104),Z6182,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2820 53),(R Z7237 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4146 u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1181 87),Z5541,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2237,Z6430,Z2237,Z2237⟩,⟨(R u121 Z2979 121),Z7541,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4516 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5757 u106 106),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u79 Z2447 79),Z6638,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7759 u30 30),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4688,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1799,Z5862,Z1799,Z1799⟩,⟨Z2666,(R Z6958 u64 64),Z2666,Z2666⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z5189 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6250,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7353 u30 30),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4170 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5561,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u124 Z2276 124),(R Z6489 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3084 124),(R Z7640 u47 47),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4566 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1497,(R Z5779 u106 106),Z1497,Z1497⟩,⟨(R u104 Z2489 104),(R Z6712 u64 64),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3317,(R Z7817 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z738 79),Z4730,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5986,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u124 Z2709 124),(R Z7033 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5373 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2143,(R Z6312 u30 30),Z2143,Z2143⟩,⟨(R u57 Z2921 57),(R Z7434 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4284,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1313 u30 30),Z5583,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2345,(R Z6534 u30 30),Z2345,Z2345⟩,⟨(R u124 Z3100 124),(R Z7670 u47 47),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z599,Z4600,Z599,Z599⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5809,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6814,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3375⟩,⟨⟨(R u79 Z754 79),(R Z5107 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6058,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2737 117),Z7096,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1158 87),Z5401,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2215 u47 47),(R Z6362 u30 30),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2940 121),Z7472,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4382 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z5732,Z1337,Z1337⟩,⟨(R u102 (R u78 Z2394 78) 102),(R (R Z6568 u30 30) u64 64),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R Z3179 u64 64),Z7707,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4648,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1712,Z5833,Z1712,Z1712⟩,⟨Z2623,Z6859,Z2623,Z2623⟩,Z3427⟩,⟨⟨(R u65 Z851 65),(R (R Z5150 u86 86) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1967 102),Z6122,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u53 Z2757 53),(R Z7133 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z944 87),(R Z5173 u86 86),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6194 u30 30),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7256 u30 30) u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4151 u86 86) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1196 32),(R Z5545 u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2241,(R Z6448 u64 64),Z2241,Z2241⟩,⟨(R u57 Z3011 57),Z7567,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4530,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5763 u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R Z6652 u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨Z3258,(R (R Z7765 u30 30) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z699 78),Z4696,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1813,Z5871,Z1813,Z1813⟩,⟨Z2678,Z6973,Z2678,Z2678⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z5331,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2083,Z6274,Z2083,Z2083⟩,⟨Z2900,(R Z7397 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z4184 u86 86),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1268 121),Z5567,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2290 u106 106),(R Z6493 u30 30),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3088 124),(R Z7644 u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4574 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1533,(R Z5785 u106 106),Z1533,Z1533⟩,⟨(R u104 Z2495 104),(R Z6730 u64 64),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3331,(R (R Z7831 u47 47) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5078 u86 86) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1859 68),Z6002,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),Z7042,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3840,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5378 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2149,Z6324,Z2149,Z2149⟩,⟨(R u57 Z2928 57),(R Z7443 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4291,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1317,(R Z5710 u106 106),Z1317,Z1317⟩,⟨Z2349,(R Z6541 u30 30),Z2349,Z2349⟩,⟨(R u124 Z3104 124),(R Z7682 u47 47),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4618,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1623 32),Z5817,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2576,Z6820,Z2576,Z2576⟩,Z3385⟩,⟨⟨Z758,(R Z5111 u86 86),Z758,Z758⟩,⟨(R u117 Z1911 117),Z6074,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2742 117),Z7114,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1164 87),Z5407,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2220,Z6382,Z2220,Z2220⟩,⟨(R u121 Z2944 121),Z7490,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4396,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1344 27),Z5737,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u79 Z2434 79),(R Z6589 u47 47),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3183 u30 30),(R Z7729 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z683 78),Z4655,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1735 u38 38),Z5841,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2639,(R Z6880 u64 64),Z2639,Z2639⟩,Z3443⟩,⟨⟨Z873,(R (R Z5155 u86 86) u106 106),Z873,Z873⟩,⟨Z1990,Z6138,Z1990,Z1990⟩,⟨(R u117 Z2780 117),(R Z7172 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z5178 u86 86),Z970,Z970⟩,⟨(R u104 Z2061 104),Z6218,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2846 117),(R Z7289 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z228,(R Z4158 u86 86),Z228,Z228⟩,⟨(R Z1205 u23 23),(R Z5550 u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2249,(R Z6456 u30 30),Z2249,Z2249⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7586,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4549,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1470 u30 30),(R Z5768 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6686 u64 64),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3263,(R Z7781 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z703 78),Z4708,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨(R Z2692 u60 60),(R Z6991 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3533⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z5336,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2121 121),(R Z6290 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2904 104),Z7423,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4188 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5572,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2319 u47 47),Z6506,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u124 Z3092 124),(R (R Z7649 u30 30) u47 47),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4583 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,Z5794,Z1553,Z1553⟩,⟨(R u104 Z2500 104),(R Z6763 u64 64),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3351,(R (R Z7850 u47 47) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),(R Z5082 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1864 68),(R Z6026 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),Z7071,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,Z5389,Z1088,Z1088⟩,⟨Z2156,Z6342,Z2156,Z2156⟩,⟨(R u121 Z2932 121),(R (R Z7450 u30 30) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,Z4298,Z387,Z387⟩,⟨Z1326,Z5718,Z1326,Z1326⟩,⟨(R u102 Z2376 102),(R Z6553 u30 30),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7687 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4628,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1659,Z5822,Z1659,Z1659⟩,⟨Z2585,(R Z6828 u64 64),Z2585,Z2585⟩,Z3413⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5139 u86 86),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6094,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u117 Z2747 117),Z7120,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3938,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1172 87),Z5414,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2224,(R Z6400 u64 64),Z2224,Z2224⟩,⟨(R u57 Z2953 57),Z7510,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,Z4404,Z440,Z440⟩,⟨(R u27 Z1349 27),Z5746,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2438,Z6602,Z2438,Z2438⟩,⟨Z3206,(R Z7737 u30 30),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z687 78),Z4668,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u102 Z1750 102),Z5846,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2649,(R Z6916 u64 64),Z2649,Z2649⟩,Z3469⟩,⟨⟨Z887,(R Z5159 u86 86),Z887,Z887⟩,⟨(R Z2003 u47 47),(R Z6158 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7192 u30 30),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z913 u86 86),(R Z5165 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u104 Z2009 104),Z6174,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2809 53),Z7229,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4133 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1178 87),Z5537,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2234,Z6414,Z2234,Z2234⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7522 u30 30),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z464,Z4416,Z464,Z464⟩,⟨(R u27 Z1364 27),(R Z5754 u106 106),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2444,(R Z6626 u64 64),Z2444,Z2444⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7744 u30 30),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4676,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1788,Z5856,Z1788,Z1788⟩,⟨Z2662,(R Z6943 u47 47),Z2662,Z2662⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z5185 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6234,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2881 u64 64),(R Z7306 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z4166 u86 86),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5557,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2267 u60 60),Z6478,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3037 121),(R Z7629 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4556 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,(R Z5774 u106 106),Z1479,Z1479⟩,⟨Z2486,(R (R Z6706 u47 47) u64 64),Z2486,Z2486⟩,⟨(R u124 Z3302 124),(R (R Z7795 u47 47) u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u79 Z735 79),Z4719,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1834 4),Z5974,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2703 124),(R Z7015 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,Z5369,Z1018,Z1018⟩,⟨(R Z2131 u106 106),Z6306,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2917 57),(R Z7431 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4274 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1310 u30 30),Z5579,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2334,(R Z6530 u64 64),Z2334,Z2334⟩,⟨(R u124 Z3097 124),(R Z7657 u47 47),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4588 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5805,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6790 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3359⟩,⟨⟨(R u79 Z751 79),(R Z5104 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u53 Z1888 53),Z6046,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2734 53),Z7090,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1102 u30 30),Z5396,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2198,Z6354,Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R Z7460 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4311,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1334,Z5728,Z1334,Z1334⟩,⟨(R u102 Z2388 102),(R Z6562 u30 30),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7702 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4643,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1698 65),Z5828,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,(R Z6839 u30 30),Z2610,Z2610⟩,Z3422⟩,⟨⟨(R u65 Z843 65),(R Z5147 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6112,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u117 Z2752 117),(R Z7128 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5170 u86 86),Z917,Z917⟩,⟨Z2014,Z6186,Z2014,Z2014⟩,⟨(R u117 Z2833 117),Z7239,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4148 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1182,(R Z5542 u106 106),Z1182,Z1182⟩,⟨Z2238,Z6434,Z2238,Z2238⟩,⟨(R u121 Z2981 121),(R Z7551 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4520,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1406 32),(R Z5759 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2448,(R Z6642 u47 47),Z2448,Z2448⟩,⟨(R Z3237 u47 47),(R (R Z7760 u30 30) u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 Z696 78),Z4690,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1802,Z5864,Z1802,Z1802⟩,⟨Z2667,(R Z6970 u64 64),Z2667,Z2667⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z5192 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 Z2073 104),(R Z6253 u30 30),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2893 104),(R (R Z7361 u30 30) u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4172 u86 86),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5562,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u124 Z2278 124),(R Z6490 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3085 124),Z7641,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4567 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,(R Z5781 u106 106),Z1498,Z1498⟩,⟨Z2490,Z6716,Z2490,Z2490⟩,⟨Z3319,Z7823,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z739 79),Z4732,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u68 Z1853 68),(R Z5989 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2710 124),(R (R Z7035 u47 47) u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5374 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2145,Z6314,Z2145,Z2145⟩,⟨(R u57 Z2922 57),Z7440,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4286,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R Z1314 u30 30),Z5586,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2346,(R Z6536 u30 30),Z2346,Z2346⟩,⟨(R u124 Z3101 124),(R Z7672 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z619,Z4604,Z619,Z619⟩,⟨(R u32 Z1611 32),Z5812,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6817 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3376⟩,⟨⟨(R u79 Z755 79),(R Z5108 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6061 u30 30),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2738 117),Z7107,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1160 87),Z5402,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2216,Z6366,Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R Z7482 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4384 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,Z5733,Z1338,Z1338⟩,⟨Z2428,Z6570,Z2428,Z2428⟩,⟨(R (R Z3180 u30 30) u64 64),Z7708,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4650,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1720,Z5834,Z1720,Z1720⟩,⟨Z2632,Z6865,Z2632,Z2632⟩,Z3428⟩,⟨⟨(R u65 Z854 65),(R (R Z5151 u86 86) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1968 102),Z6126,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2758 53),(R (R Z7136 u30 30) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z950 87),(R Z5174 u86 86),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6202,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u117 Z2843 117),(R Z7277 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4152 u86 86) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1197 32),(R Z5546 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2242,Z6450,Z2242,Z2242⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7568 u30 30),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u79 Z520 79),Z4532,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1447,(R Z5764 u106 106),Z1447,Z1447⟩,⟨(R (R Z2477 u47 47) u64 64),Z6674,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3259,(R (R (R Z7767 u30 30) u47 47) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z700 78),Z4702,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1814,(R Z5914 u30 30),Z1814,Z1814⟩,⟨Z2679,Z6978,Z2679,Z2679⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z5332,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2086 57),Z6278,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u104 Z2901 104),Z7399,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4185 u86 86),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1270 121),Z5568,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R Z6494 u30 30),Z2295,Z2295⟩,⟨(R u124 Z3089 124),(R Z7645 u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4576 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1536 78),(R Z5788 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u104 Z2497 104),Z6733,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3337,(R Z7832 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z743 79),(R Z5079 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u68 Z1860 68),Z6010,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2723 53),(R Z7052 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3841,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z5380 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2150,Z6330,Z2150,Z2150⟩,⟨(R u57 Z2929 57),(R Z7444 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4292,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1320,(R Z5713 u106 106),Z1320,Z1320⟩,⟨Z2351,(R Z6542 u30 30),Z2351,Z2351⟩,⟨Z3105,(R Z7684 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4620,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5818,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2580,Z6821,Z2580,Z2580⟩,Z3386⟩,⟨⟨(R u32 Z777 32),(R Z5113 u86 86),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u117 Z1913 117),Z6082,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),(R Z7115 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1165 87),Z5408,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2221,Z6386,Z2221,Z2221⟩,⟨(R u121 Z2945 121),(R Z7502 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4398,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1346 27),Z5741,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2435,Z6594,Z2435,Z2435⟩,⟨Z3199,(R (R Z7731 u47 47) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z684 78),Z4656,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1736,Z5842,Z1736,Z1736⟩,⟨Z2645,(R (R Z6882 u47 47) u64 64),Z2645,Z2645⟩,Z3445⟩,⟨⟨Z879,(R (R Z5156 u86 86) u106 106),Z879,Z879⟩,⟨(R (R Z1998 u40 40) u47 47),Z6142,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u117 Z2781 117),(R Z7187 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z5179 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u104 Z2064 104),(R Z6222 u47 47),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7291 u47 47) u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4160 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1215 87),Z5551,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2253,Z6458,Z2253,Z2253⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7588 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z543 u91 91),Z4550,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1471 u30 30),(R Z5769 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2481,(R Z6688 u64 64),Z2481,Z2481⟩,⟨(R u124 Z3291 124),(R Z7788 u47 47),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z704 78),Z4714,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u4 Z1822 4),Z5958,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2694 124),(R Z6992 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z5338,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2123 121),(R Z6292 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2905 104),(R Z7424 u30 30),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u4 Z339 4),Z4258,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1282 u91 91),Z5573,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2320,Z6514,Z2320,Z2320⟩,⟨(R u124 Z3093 124),(R Z7650 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4584 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z5795,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2503,Z6767,Z2503,Z2503⟩,⟨Z3352,(R Z7851 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),(R Z5083 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R Z6028 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2728 53),(R Z7072 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1097 u30 30),Z5390,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2157,Z6344,Z2157,Z2157⟩,⟨(R u121 Z2933 121),(R Z7451 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4306,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,Z5721,Z1328,Z1328⟩,⟨(R u78 Z2378 78),(R Z6554 u30 30),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7688 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4632,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u1 Z1663 1),Z5823,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,Z6830,Z2601,Z2601⟩,Z3415⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5141 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6098 u64 64),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u117 Z2748 117),Z7123,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3970,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1174 87),Z5417,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2225,Z6402,Z2225,Z2225⟩,⟨(R u57 Z2954 57),(R Z7511 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z450,Z4408,Z450,Z450⟩,⟨(R u27 Z1358 27),Z5748,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2439,Z6610,Z2439,Z2439⟩,⟨Z3207,(R (R Z7738 u30 30) u47 47),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z688 78),Z4670,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1762 u106 106),Z5848,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z6928,Z2658,Z2658⟩,Z3470⟩,⟨⟨Z888,(R Z5160 u86 86),Z888,Z888⟩,⟨(R u104 Z2004 104),Z6162,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7199 u47 47),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3737,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z914,(R Z5166 u86 86),Z914,Z914⟩,⟨(R u104 Z2010 104),Z6176,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2817 53),Z7234,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4134 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1179 87),Z5538,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2235,Z6418,Z2235,Z2235⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7530 u30 30) u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z466 u14 14),Z4418,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u27 Z1367 27),(R Z5755 u106 106),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u79 Z2445 79),(R Z6628 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R Z3233 u64 64),(R (R Z7747 u30 30) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4678,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1789,Z5858,Z1789,Z1789⟩,⟨Z2663,Z6944,Z2663,Z2663⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z5186 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6238,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7333 u30 30),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z281,(R Z4167 u86 86),Z281,Z281⟩,⟨(R u57 Z1242 57),Z5558,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2268 u60 60),(R Z6482 u47 47),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z3039 121),(R Z7633 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4560 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1495,(R Z5777 u106 106),Z1495,Z1495⟩,⟨Z2487,(R (R Z6708 u47 47) u64 64),Z2487,Z2487⟩,⟨(R u124 Z3307 124),(R Z7796 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u79 Z736 79),Z4720,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1838 4),Z5978,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2706 124),(R Z7021 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z5371,Z1023,Z1023⟩,⟨Z2138,(R Z6309 u30 30),Z2138,Z2138⟩,⟨(R u57 Z2918 57),Z7432,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4276 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1311 u30 30),Z5580,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2342,(R Z6532 u64 64),Z2342,Z2342⟩,⟨(R u124 Z3098 124),(R Z7659 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4592,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u87 Z1594 87),Z5806,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6791,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3372⟩,⟨⟨(R u79 Z752 79),(R (R Z5105 u86 86) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u53 Z1891 53),Z6050,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2735 53),Z7091,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1156 87),Z5397,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2210 u47 47),Z6358,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2938 121),Z7461,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4312,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,Z5730,Z1335,Z1335⟩,⟨(R u102 (R u78 Z2389 78) 102),(R (R Z6565 u30 30) u64 64),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨Z3158,Z7703,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z640 79),Z4644,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1700 65),Z5830,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R (R Z6847 u30 30) u64 64),Z2611,Z2611⟩,Z3424⟩,⟨⟨(R u65 Z845 65),(R (R Z5148 u86 86) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6114,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u53 Z2754 53),(R Z7129 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u27 Z926 27),(R Z5171 u86 86),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z2021,Z6190,Z2021,Z2021⟩,⟨(R u117 Z2834 117),(R Z7245 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4149 u86 86) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1193 32),(R Z5543 u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2239,Z6442,Z2239,Z2239⟩,⟨Z2999,Z7557,Z2999,Z2999⟩⟩,⟨⟨(R Z490 u106 106),Z4524,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u124 Z1435 124),(R Z5761 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2454,Z6646,Z2454,Z2454⟩,⟨Z3246,(R (R Z7762 u30 30) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z697 78),Z4691,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1805,Z5865,Z1805,Z1805⟩,⟨Z2672,Z6971,Z2672,Z2672⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z5329,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z2076 104),(R Z6254 u30 30),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2894,(R Z7367 u47 47),Z2894,Z2894⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4174 u86 86),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u57 Z1253 57),Z5564,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u124 Z2285 124),(R Z6491 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3086 124),(R Z7642 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4568 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,(R Z5782 u106 106),Z1499,Z1499⟩,⟨(R u104 Z2491 104),Z6719,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3321,(R Z7826 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z740 79),(R Z5074 u86 86),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u68 Z1854 68),(R Z5990 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,(R Z7036 u64 64),Z2715,Z2715⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5375 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2147,Z6318,Z2147,Z2147⟩,⟨(R u57 Z2926 57),(R Z7441 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4288,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1315,(R Z5708 u106 106),Z1315,Z1315⟩,⟨Z2347,(R Z6537 u30 30),Z2347,Z2347⟩,⟨(R u124 Z3102 124),Z7678,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4614,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1612 32),Z5813,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2560,Z6818,Z2560,Z2560⟩,Z3382⟩,⟨⟨(R u79 Z756 79),(R Z5109 u86 86),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6062 u30 30),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2740 117),(R Z7108 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1161 87),Z5404,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2217,Z6370,Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R Z7485 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4388,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,Z5734,Z1339,Z1339⟩,⟨(R u79 Z2431 79),Z6574,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7723,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4651,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1726,Z5837,Z1726,Z1726⟩,⟨Z2634,(R Z6868 u64 64),Z2634,Z2634⟩,Z3430⟩,⟨⟨Z859,(R (R Z5152 u86 86) u106 106),Z859,Z859⟩,⟨(R u102 Z1975 102),(R Z6129 u30 30),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u53 Z2760 53),(R Z7151 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z956 87),(R Z5176 u86 86),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6206,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u117 Z2844 117),(R Z7286 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4154 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1200 32),(R Z5547 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2243,(R Z6453 u30 30),Z2243,Z2243⟩,⟨(R u57 Z3013 57),Z7576,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,Z4546,Z523,Z523⟩,⟨Z1464,(R Z5766 u106 106),Z1464,Z1464⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),(R Z6678 u47 47),(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨Z3260,(R (R Z7768 u30 30) u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z701 78),Z4704,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1815,(R Z5915 u30 30),Z1815,Z1815⟩,⟨(R Z2690 u60 60),(R Z6981 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z5333,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2089 57),(R Z6282 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2902 104),(R Z7401 u30 30),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4186 u86 86),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u121 Z1271 121),Z5570,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2316 u47 47),Z6498,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u124 Z3090 124),(R Z7647 u30 30),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4581 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1545 78),Z5789,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u104 Z2498 104),Z6740,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3339,(R Z7845 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z744 79),(R Z5080 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z6018 u47 47),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2724 53),(R Z7067 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3854,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z5381 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2151,Z6334,Z2151,Z2151⟩,⟨(R u121 Z2930 121),(R Z7448 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4294,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1322,(R Z5715 u106 106),Z1322,Z1322⟩,⟨Z2354,(R Z6549 u30 30),Z2354,Z2354⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7685 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4624,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5819,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2581,Z6822,Z2581,Z2581⟩,Z3388⟩,⟨⟨(R u32 Z778 32),(R Z5114 u86 86),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u117 Z1914 117),Z6086,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),(R Z7117 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3885,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1167 87),Z5411,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2222,Z6394,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z7504,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4400,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1347 27),Z5742,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u79 Z2436 79),(R Z6597 u64 64),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3200,(R Z7734 u30 30),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z685 78),Z4659,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1738 u38 38),Z5843,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2647,(R Z6883 u64 64),Z2647,Z2647⟩,Z3446⟩,⟨⟨Z882,(R Z5157 u86 86),Z882,Z882⟩,⟨(R (R Z2001 u40 40) u47 47),Z6150,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7190,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5181 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 Z2065 104),Z6226,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7292 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4162 u86 86),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u87 Z1218 87),Z5552,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2255,Z6462,Z2255,Z2255⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7596 u30 30) u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z546,Z4551,Z546,Z546⟩,⟨(R Z1472 u30 30),(R Z5770 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u104 Z2482 104),Z6694,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨(R u124 Z3295 124),(R Z7790 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u79 Z732 79),Z4716,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1827 4),Z5962,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2697 124),(R Z6997 u30 30),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z5339,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2125 121),Z6294,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2907,Z7426,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z340 4),Z4260,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,Z5575,Z1288,Z1288⟩,⟨(R Z2321 u47 47),Z6518,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3094 124),(R (R Z7651 u30 30) u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4585 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1557 32),Z5798,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6778 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3353⟩,⟨⟨(R u79 Z748 79),(R Z5084 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u53 Z1883 53),Z6030,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2729 53),(R Z7079 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1098 u30 30),Z5392,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2159,(R Z6346 u64 64),Z2159,Z2159⟩,⟨(R u121 Z2934 121),(R (R Z7452 u30 30) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4308,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,Z5723,Z1329,Z1329⟩,⟨(R u102 Z2382 102),(R (R Z6557 u30 30) u47 47),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7696 u30 30) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4636,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1689 65),Z5824,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6832,Z2602,Z2602⟩,Z3417⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5142 u86 86),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6100 u64 64),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u117 Z2749 117),Z7124,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4125 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1175 87),(R Z5532 u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2228,Z6406,Z2228,Z2228⟩,⟨(R u57 Z2955 57),(R Z7512 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z456,Z4413,Z456,Z456⟩,⟨(R u27 Z1361 27),Z5749,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u79 Z2440 79),Z6614,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3208,(R Z7739 u30 30),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z689 78),Z4671,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1765,Z5849,Z1765,Z1765⟩,⟨Z2659,(R Z6931 u64 64),Z2659,Z2659⟩,Z3471⟩,⟨⟨Z899,(R Z5161 u86 86),Z899,Z899⟩,⟨(R u104 Z2005 104),(R Z6166 u64 64),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨Z2806,(R Z7201 u64 64),Z2806,Z2806⟩,Z3730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31995 ok31995)
