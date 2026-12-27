import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s25689 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080958477495304236) (lf 90117) (lf 90117)) (node (lf 12550758563) (lf 9372081016405773746266) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 792716001010778134) (lf 15638012103) (lf 15638012103)) (lf 111225344864161882050265136)) (node (node (lf 11476770955) (lf 14630821978) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 15234482208) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 91264834125856) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2072701)) (node (node (lf 10256777027746147745798) (lf 113261777895476) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825639449) (lf 1044959921408114758) (lf 3825639449) (lf 3825639449)) (node (lf 843875) (lf 891803991053746214) (lf 843875) (lf 843875)) (lf 3277089)) (node (node (lf 12013838499) (lf 117661435084876) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044470) (lf 882783596853854222) (lf 139650796044470) (lf 139650796044470)) (node (lf 892971) (lf 104459913625662) (lf 892971) (lf 892971)) (lf 3359067))) (node (node (node (lf 1597587) (lf 1144013270459334708) (lf 1597587) (lf 1597587)) (node (lf 103915460059277) (lf 1022418279878557708) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504331) (lf 6789149499130388987926) (lf 14698504331) (lf 14698504331)) (lf 811059)) (node (node (lf 13758505101) (lf 17046683653) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025198314593337364) (lf 124805710479398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 103359462211616) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114783935)) (node (node (lf 12416393367) (lf 9372080995515052818484) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 7231790286609372577804) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705812644005) (lf 7231979457584931782704) (lf 134705812644005) (lf 134705812644005)) (lf 3408175)) (node (node (lf 125906229502117) (lf 1135020364117213262) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 855761999895183374) (lf 4765294659) (lf 4765294659)) (lf 1859787) (lf 3506533))) (node (node (node (lf 1237127) (lf 1080966174076698682) (lf 1237127) (lf 1237127)) (node (lf 3288686607) (lf 846758100450377748) (lf 3288686607) (lf 3288686607)) (node (lf 112713566560397) (lf 846759198686937110) (lf 112713566560397) (lf 112713566560397)) (lf 2007157)) (node (node (lf 5435957261) (lf 102266124582956) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1022420481854636088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761481) (lf 127550328799264) (lf 1761481) (lf 1761481)) (lf 3547567)) (node (node (lf 14698111123) (lf 125356540198966) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 738667310071709708) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407277777095) (lf 7231970454783723536440) (lf 131407277777095) (lf 131407277777095)) (lf 3522875)) (node (node (lf 1035927981061849222) (lf 1135024762163740756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840311491) (lf 855765297221861396) (lf 125907840311491) (lf 125907840311491)) (lf 16175177957) (lf 3457393))) (node (node (node (lf 1384581) (lf 13825515598) (lf 1384581) (lf 1384581)) (node (lf 7583703085) (lf 1022413882771505178) (lf 7583703085) (lf 7583703085)) (node (lf 52232104501263) (lf 6789194537325686030362) (lf 52232104501263) (lf 52232104501263)) (lf 7986798647)) (node (node (lf 10403111059) (lf 9371972904725949218860) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 138001326506044) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020317460381850) (lf 855774094523088932) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326223)) (node (node (lf 12617678988) (lf 125356808634426) (lf 12617678988) (lf 12617678988)) (node (lf 1135011022429913260) (lf 882782498147827724) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 132506789404901) (lf 101161378742328) (lf 132506789404901) (lf 132506789404901)) (lf 3227975)) (node (node (lf 11879653541) (lf 1144052852273938516) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 7010591491709087449108) (lf 127008023044291) (lf 127008023044291)) (lf 7449927759) (lf 3473789)))) (node (node (node (node (lf 286731) (lf 11543830572) (lf 286731) (lf 286731)) (node (lf 33538393350181) (lf 138553766936676) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 891795194289324054) (lf 1663051) (lf 1663051)) (lf 16175177961)) (node (node (lf 13624270987) (lf 15301640199) (lf 13624270987) (lf 13624270987)) (node (lf 12282388643) (lf 846766896543399972) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 891809487940616224) (lf 5839167571) (lf 5839167571)) (lf 14020088513050138345532)) (node (node (lf 14429642899) (lf 12080283700) (lf 14429642899) (lf 14429642899)) (node (lf 833265998702641304) (lf 127558583386192) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892579) (lf 7010591507102250238000) (lf 1892579) (lf 1892579)) (lf 3178789)) (node (node (lf 8338730055520019054755) (lf 8486529206778466173004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228325409) (lf 8560027918612425900046) (lf 4228325409) (lf 4228325409)) (node (lf 811051) (lf 8560181070686570725444) (lf 811051) (lf 811051)) (lf 3490139))) (node (node (node (lf 172037) (lf 963870384741597238) (lf 172037) (lf 172037)) (node (lf 103915460010125) (lf 124803965747212) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 6936768487716607623190) (lf 44535388921869) (lf 44535388921869)) (lf 2056437)) (node (node (lf 5301739535) (lf 1144052852743716988) (lf 5301739535) (lf 5301739535)) (node (lf 103915996995733) (lf 846773493613166640) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 104459779162144) (lf 1761367) (lf 1761367)) (lf 2089213)) (node (node (lf 1515673) (lf 9297996782744185028662) (lf 1515673) (lf 1515673)) (node (lf 103916399583387) (lf 6051207673089068548108) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003074085041039229092) (lf 855780692532379696) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375413)) (node (node (lf 8412526040113556504708) (lf 9298122896727891165262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 891790797719519246) (lf 14161584323) (lf 14161584323)) (lf 9224444023323630321834) (lf 3424615))) (node (node (node (lf 335889) (lf 12483354682) (lf 335889) (lf 335889)) (node (lf 4228210703) (lf 1044959918052671508) (lf 4228210703) (lf 4228210703)) (node (lf 1062962225558880396) (lf 7305766419586253045782) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7852564565)) (node (node (lf 9731956877) (lf 9371864818334892130348) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930775) (lf 1022425979412856888) (lf 34638441930775) (lf 34638441930775)) (node (lf 52233044189267) (lf 747687703466000420) (lf 52233044189267) (lf 52233044189267)) (lf 3227913)) (node (node (lf 12550627475) (lf 138550679928886) (lf 12550627475) (lf 12550627475)) (node (lf 8389107757) (lf 7010555458514021908492) (lf 8389107757) (lf 8389107757)) (node (lf 131407143297191) (lf 855785089639366712) (lf 131407143297191) (lf 131407143297191)) (lf 3473729)) (node (node (lf 3825541159) (lf 1135026961187029076) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 1044916484389994516) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16980484325) (lf 3391859))) (node (node (node (lf 1646737) (lf 688133) (lf 1646737) (lf 1646737)) (node (lf 97318323159184) (lf 124804905173018) (lf 97318323159184) (lf 97318323159184)) (node (lf 113813078204559) (lf 792718203121172506) (lf 113813078204559) (lf 113813078204559)) (lf 17114783927)) (node (node (lf 14161240211) (lf 9372026947921477763116) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 104460249071678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605901) (lf 891802892347424804) (lf 68725718605901) (lf 68725718605901)) (lf 3293461)) (node (node (lf 12819030159) (lf 138550948364346) (lf 12819030159) (lf 12819030159)) (node (lf 8523341883) (lf 6936642382528994508814) (lf 8523341883) (lf 8523341883)) (node (lf 132506789388489) (lf 8560145037491505184828) (lf 132506789388489) (lf 132506789388489)) (lf 3490125)) (node (node (lf 15637815465) (lf 125358687682646) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 846758099175309332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909391) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837768495663366196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90671650296583557193433100) (lf 138553901154406) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893214411) (lf 1044917583901622294) (lf 13893214411) (lf 13893214411)) (lf 974965)) (node (node (lf 1155085) (lf 15435874309) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 124805576261668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586579) (lf 1044931877552914464) (lf 6107586579) (lf 6107586579)) (lf 1139548161054703804)) (node (node (lf 1253401) (lf 119858847760436) (lf 1253401) (lf 1253401)) (node (lf 101717040758936) (lf 639588115048153100) (lf 101717040758936) (lf 101717040758936)) (node (lf 59930430971941) (lf 828759094633889840) (lf 59930430971941) (lf 59930430971941)) (lf 3309861)) (node (node (lf 55528894341157) (lf 8855473095452583051340) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094042145) (lf 792711605111881742) (lf 4094042145) (lf 4094042145)) (node (lf 1941731) (lf 108857825820742) (lf 1941731) (lf 1941731)) (lf 3244383))) (node (node (node (lf 1220741) (lf 12214255621) (lf 1220741) (lf 1220741)) (node (lf 6936768500368374268044) (lf 1022424877082640398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 6936804516513626652694) (lf 44535388872717) (lf 44535388872717)) (lf 2023651)) (node (node (lf 927820697673220230) (lf 98967589650476) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973625493) (lf 124806381568048) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 107758314094624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162371)) (node (node (lf 1270064574753816586) (lf 9298086854736732602422) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150619963546) (lf 747674506507845644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 8560172052492199690288) (lf 1892455) (lf 1892455)) (lf 3473719)) (node (node (lf 88859811120682653817520134) (lf 9298140911126400680014) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8338874188302428700867) (lf 6789077440436839301140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584194637) (lf 3391851))) (node (node (node (lf 598057) (lf 981896877879017548) (lf 598057) (lf 598057)) (node (lf 11142328842870677880846) (lf 846759199962005526) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 1695823) (lf 82469681070102) (lf 1695823) (lf 1695823)) (lf 16980549813)) (node (node (lf 1543675923) (lf 1080958476085788716) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 1044959920468590648) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 7231916400593078714404) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195149)) (node (node (lf 12684845205) (lf 9371864826031473524794) (lf 12684845205) (lf 12684845205)) (node (lf 139100906021045) (lf 8560081960708442816524) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870067985174806694) (lf 882806687403638840) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178821)) (node (node (lf 7046766629) (lf 1144039658134208596) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 8560027921910960783380) (lf 56630687948871) (lf 56630687948871)) (lf 16980484269) (lf 3252619))) (node (node (node (lf 7379454317793767374980) (lf 139646433132549) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131953274978448) (lf 124806381305888) (lf 131953274978448) (lf 131953274978448)) (node (lf 130855776895118) (lf 846766893925957664) (lf 130855776895118) (lf 130855776895118)) (lf 1024123)) (node (node (lf 10182981044251920580612) (lf 100067638165556) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 124807723745348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 6789194543922755797030) (lf 69825364451415) (lf 69825364451415)) (lf 3227927)) (node (node (lf 12751945870) (lf 8043708269816829296716) (lf 12751945870) (lf 12751945870)) (node (lf 4228341815) (lf 8559955861018387841038) (lf 4228341815) (lf 4228341815)) (node (lf 8855486620552901755048) (lf 103360401997884) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260753)) (node (node (lf 3959791659) (lf 139652339056726) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 855765298430066708) (lf 4899528773) (lf 4899528773)) (lf 17114718439) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 12080685108) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 139654889193596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198019) (lf 7305649325995941199894) (lf 13893198019) (lf 13893198019)) (lf 1007735)) (node (node (lf 9887797121270329483268) (lf 16912449541) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339638464533) (lf 846767996055027750) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 891813885987192864) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902398014)) (node (node (lf 2214797333) (lf 131953475846196) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 639588119208902668) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598382910851810972958756) (lf 846773492338098224) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3440941)) (node (node (lf 99517145063587) (lf 139651667968076) (lf 99517145063587) (lf 99517145063587)) (node (lf 1441185969645944864) (lf 7305739393590442262542) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1958115) (lf 6308986960) (lf 1958115) (lf 1958115)) (lf 3375461))) (node (node (node (lf 188423) (lf 927843786745823290) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 124804099964942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 828744800982728726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1859795)) (node (node (lf 3288473615) (lf 7600896322462261133356) (lf 3288473615) (lf 3288473615)) (node (lf 134702322458773) (lf 96763667791920) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650887) (lf 108857959956512) (lf 16577650887) (lf 16577650887)) (lf 3416479)) (node (node (lf 1269899) (lf 117659958689846) (lf 1269899) (lf 1269899)) (node (lf 4094124085) (lf 882782497342226444) (lf 4094124085) (lf 4094124085)) (node (lf 57731273252903) (lf 1044931877553176624) (lf 57731273252903) (lf 57731273252903)) (lf 3391803)) (node (node (lf 819747502366670982) (lf 138552290541646) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 55531042086981) (lf 738671705165398036) (lf 55531042086981) (lf 55531042086981)) (lf 7315693613) (lf 3285391))) (node (node (node (lf 1384583) (lf 13690830855) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 124804636737558) (lf 1450033) (lf 1450033)) (node (lf 52232238784527) (lf 891797393312579610) (lf 52232238784527) (lf 52232238784527)) (lf 8523800679)) (node (node (lf 10134659219) (lf 117659287601196) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 891816086956720188) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825607806998102042) (lf 7010591500505180471332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162383)) (node (node (lf 10335977612) (lf 1135009369000935482) (lf 10335977612) (lf 10335977612)) (node (lf 12685058221) (lf 828739303424589836) (lf 12685058221) (lf 12685058221)) (node (lf 62129454243881) (lf 891813887597920312) (lf 62129454243881) (lf 62129454243881)) (lf 3293509)) (node (node (lf 11342766245) (lf 16107044948) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 792714903646765076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523751535) (lf 3375485))) (node (node (node (lf 1812062219) (lf 14362001413) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 124807723647008) (lf 3959857203) (lf 3959857203)) (node (lf 44535523155985) (lf 90166127788064) (lf 44535523155985) (lf 44535523155985)) (lf 2072827)) (node (node (lf 12147957909) (lf 918833285667848244) (lf 12147957909) (lf 12147957909)) (node (lf 31339772813353) (lf 124807857963078) (lf 31339772813353) (lf 31339772813353)) (node (lf 1576329145188302926) (lf 8560118003799113007142) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3277083)) (node (node (lf 2617548835) (lf 1026932871938080844) (lf 2617548835) (lf 2617548835)) (node (lf 12819325111) (lf 6789077437138304417806) (lf 12819325111) (lf 12819325111)) (node (lf 909421) (lf 891817186132803646) (lf 909421) (lf 909421)) (lf 3473749)) (node (node (lf 3959775243) (lf 126458467762266) (lf 3959775243) (lf 3959775243)) (node (lf 7047028805) (lf 1044916484390387732) (lf 7047028805) (lf 7047028805)) (lf 62129856913489) (lf 837764097616855084))))) (node (node (node (node (node (lf 155653) (lf 11543085061) (lf 155653) (lf 155653)) (node (lf 12550758539) (lf 126459138850916) (lf 12550758539) (lf 12550758539)) (node (lf 1646789) (lf 828744798566613014) (lf 1646789) (lf 1646789)) (lf 13577312605488510795824)) (node (node (lf 13624254603) (lf 14630838362) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 127558583386144) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226540187664) (lf 828759092217905184) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 14020088513050675347548)) (node (node (lf 84023517546404981246148614) (lf 9298086853637220974644) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 6644531280) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 811075) (lf 891803991993270310) (lf 811075) (lf 811075)) (lf 3326241)) (node (node (lf 11476983971) (lf 8412697194487219961932) (lf 11476983971) (lf 11476983971)) (node (lf 4228358193) (lf 78070694543374) (lf 4228358193) (lf 4228358193)) (node (lf 909411) (lf 1044939574134685758) (lf 909411) (lf 909411)) (lf 3391835))) (node (node (node (lf 1597603) (lf 837769595174993974) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 846753702403866636) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 6936723451720333836310) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 679987)) (node (node (lf 13758734477) (lf 17046741118) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025196665124454420) (lf 124805710577702) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262509879316) (lf 103360267517984) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114718399)) (node (node (lf 1253527) (lf 7600896327959819272246) (lf 1253527) (lf 1253527)) (node (lf 105016045559987) (lf 666609716033650700) (lf 105016045559987) (lf 105016045559987)) (node (lf 128108474179749) (lf 7305766433879904206896) (lf 128108474179749) (lf 128108474179749)) (lf 3440943)) (node (node (lf 6641602578041397330052) (lf 1144027563506171982) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97322144410151951708749891) (lf 7305793436785970806798) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1859755) (lf 3539301))) (node (node (node (lf 1368199) (lf 12482723845) (lf 1368199) (lf 1368199)) (node (lf 3288653839) (lf 1022424877485293588) (lf 3288653839) (lf 3288653839)) (node (lf 130305886822541) (lf 846759199492243478) (lf 130305886822541) (lf 130305886822541)) (lf 8389566565)) (node (node (lf 3288604689) (lf 9297996777246626889772) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 1130506872911527992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761433) (lf 6308986912) (lf 1761433) (lf 1761433)) (lf 3383707)) (node (node (lf 12550627467) (lf 126456051843126) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 8560027917512914272268) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777063) (lf 846777890384609336) (lf 131407277777063) (lf 131407277777063)) (lf 3350935)) (node (node (lf 1384489) (lf 1144031961552699476) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 891794094777696276) (lf 125907840344261) (lf 125907840344261)) (lf 16980517101) (lf 3482023))) (node (node (node (lf 1646725) (lf 13825531982) (lf 1646725) (lf 1646725)) (node (lf 7583703057) (lf 1022418280818081818) (lf 7583703057) (lf 7583703057)) (node (lf 100949364581849158054887438) (lf 6936768489915630878746) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 7986667575)) (node (node (lf 12013723795) (lf 126455380754476) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 103360737558588) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126020317460381850) (lf 7305793448880598712356) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178773)) (node (node (lf 10403111055) (lf 9298185936127558189114) (lf 10403111055) (lf 10403111055)) (node (lf 1564735) (lf 8560172032700990390284) (lf 1564735) (lf 1564735)) (node (lf 128108608659657) (lf 7231979464182001549372) (lf 128108608659657) (lf 128108608659657)) (lf 3342663)) (node (node (lf 12416524453) (lf 8412697199984778100822) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 828743700665794580) (lf 127008023109831) (lf 127008023109831)) (lf 909415) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 1135001673023848492) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 139653278580836) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 82468741054486) (lf 5302231115) (lf 5302231115)) (lf 16175177905)) (node (node (lf 11476885643) (lf 15301927012) (lf 11476885643) (lf 11476885643)) (node (lf 12282388627) (lf 1022424878559035428) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 96762392346656) (lf 6107603027) (lf 6107603027)) (lf 114852565098911132447113276)) (node (node (lf 118209782145171) (lf 1144013269855010868) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717040857256) (lf 15234482268) (lf 101717040857256) (lf 101717040857256)) (node (lf 1859779) (lf 7231952435987167510576) (lf 1859779) (lf 1859779)) (lf 3195173)) (node (node (lf 1351717) (lf 8855464088253328293964) (lf 1351717) (lf 1351717)) (node (lf 4228259873) (lf 7305658328797149446158) (lf 4228259873) (lf 4228259873)) (node (lf 614443) (lf 107758448410692) (lf 614443) (lf 614443)) (lf 3539291))) (node (node (node (lf 303109) (lf 981884783251111990) (lf 303109) (lf 303109)) (node (lf 130304812884133) (lf 1044959917515800588) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 7010555464011580047382) (lf 42336231399437) (lf 42336231399437)) (lf 2007267)) (node (node (lf 9961593089371192508422) (lf 1144052852273938439) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916265447589) (lf 1022420481317765168) (lf 103916265447589) (lf 103916265447589)) (node (lf 65427317907527) (lf 1044939574134423584) (lf 65427317907527) (lf 65427317907527)) (lf 2089201)) (node (node (lf 1269787) (lf 9371783759039157452854) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 6789077436038792790028) (lf 105015911276699) (lf 105015911276699)) (node (lf 8707908163813707907236) (lf 8560145030894435418160) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424565)) (node (node (lf 8412526040113757855876) (lf 8412697195586731589710) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624729795) (lf 78071500242958) (lf 13624729795) (lf 13624729795)) (lf 1941613) (lf 3457383))) (node (node (node (lf 598033) (lf 1135009369605242938) (lf 598033) (lf 598033)) (node (lf 4228177935) (lf 124804636344342) (lf 4228177935) (lf 4228177935)) (node (lf 129756131049612) (lf 855766397941694486) (lf 129756131049612) (lf 129756131049612)) (lf 7852564533)) (node (node (lf 11879456911) (lf 927836086876094508) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 101161714188344) (lf 31339772698647) (lf 31339772698647)) (node (lf 52233044189211) (lf 6789194542823244169252) (lf 52233044189211) (lf 52233044189211)) (lf 3260681)) (node (node (lf 14698373275) (lf 139650191573046) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 7231916387398939181068) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394310) (lf 855785090444673080) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522881)) (node (node (lf 7046766631) (lf 1144034160575987796) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878448541828) (lf 7010501419716539875348) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15906676941) (lf 3424627))) (node (node (node (lf 1384601) (lf 1089620) (lf 1384601) (lf 1384601)) (node (lf 131953275011240) (lf 1044959918455324698) (lf 131953275011240) (lf 131953275011240)) (node (lf 131405532684431) (lf 891797393983979546) (lf 131405532684431) (lf 131405532684431)) (lf 16577781975)) (node (node (lf 7748434236364146507923) (lf 138550008840236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 124807321092158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556749) (lf 90166128148516) (lf 68725718556749) (lf 68725718556749)) (lf 3326229)) (node (node (lf 104463940632718) (lf 139650460008506) (lf 104463940632718) (lf 104463940632718)) (node (lf 516151) (lf 7010429358823966933006) (lf 516151) (lf 516151)) (node (lf 132506789388457) (lf 882808887232200764) (lf 132506789388457) (lf 132506789388457)) (lf 3457359)) (node (node (lf 15637881001) (lf 126458199326806) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 846758099980615700) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175194343) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 918833288956182580) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 138554572243056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 6789140491931134230550) (lf 13758980291) (lf 13758980291)) (lf 958563)) (node (node (lf 42334217707533) (lf 15436128358) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 90168208523300) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 846777889042399264) (lf 14698602707) (lf 14698602707)) (lf 2089087)) (node (node (lf 1677910037) (lf 9371927873127721943092) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 6493893502061884063756) (lf 101716906541208) (lf 101716906541208)) (node (lf 57731139018789) (lf 828759094768107568) (lf 57731139018789) (lf 57731139018789)) (lf 3162407)) (node (node (lf 88253503491431971867082756) (lf 126457528238156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 3825606689) (lf 792711606051405838) (lf 3825606689) (lf 3825606689)) (node (lf 2056429) (lf 1044943972181082182) (lf 2056429) (lf 2056429)) (lf 3277151))) (node (node (node (lf 1351813) (lf 12214902838) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 78071970005006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59929625501773) (lf 7010591492808599076886) (lf 59929625501773) (lf 59929625501773)) (lf 2023635)) (node (node (lf 1187857) (lf 9297969755648862617644) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 96765278289968) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 107758448312352) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3187075)) (node (node (lf 1270064576834265106) (lf 1080963973643927606) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224218816401005428890) (lf 792710503452639244) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 65428391796839) (lf 891809489551409200) (lf 65428391796839) (lf 65428391796839)) (lf 3227961)) (node (node (lf 100616656707747) (lf 125358150811726) (lf 100616656707747) (lf 100616656707747)) (node (lf 1613893) (lf 6936651393026784149524) (lf 1613893) (lf 1613893)) (lf 7584194605) (lf 3441003))) (node (node (node (lf 79791760605869320014184452) (lf 1080976069681348684) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11142328850567661961230) (lf 1022420479572934678) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 44535523139599) (lf 1044917583902113814) (lf 44535523139599) (lf 44535523139599)) (lf 16443547829)) (node (node (lf 1812111379) (lf 11543412780) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 855787289937690684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 792723699739787300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244301)) (node (node (lf 12684845197) (lf 113262180548666) (lf 12684845197) (lf 12684845197)) (node (lf 12685107373) (lf 7010591487311040937996) (lf 12685107373) (lf 12685107373)) (node (lf 1908841) (lf 882806688208945208) (lf 1908841) (lf 1908841)) (lf 3195205)) (node (node (lf 3825606697) (lf 15435874388) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 6789194534027151147028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906480301) (lf 3449251))) (node (node (node (lf 1138699) (lf 139646903238740) (lf 1138699) (lf 1138699)) (node (lf 1080961228892078224) (lf 124806918242336) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 130855776862350) (lf 882795691481792544) (lf 130855776862350) (lf 130855776862350)) (lf 1040507)) (node (node (lf 10182981059645284720644) (lf 9297978767246163886132) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653868811560468630) (lf 124807723843652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 7010555472807673069606) (lf 69825364451407) (lf 69825364451407)) (lf 3162395)) (node (node (lf 12751913102) (lf 113263388508236) (lf 12751913102) (lf 12751913102)) (node (lf 69823216705591) (lf 675618011578810382) (lf 69823216705591) (lf 69823216705591)) (node (lf 1049465172316979368) (lf 882809986743828542) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342673)) (node (node (lf 352291) (lf 9372081014206750490710) (lf 352291) (lf 352291)) (node (lf 5436416071) (lf 8560145015501272629268) (lf 5436416071) (lf 5436416071)) (lf 16040911055) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 12080021511) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 138001326563388) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 738672807629848598) (lf 14698537163) (lf 14698537163)) (lf 974947)) (node (node (lf 112709673787531) (lf 16912523388) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661720085) (lf 1022424878693253158) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 101160438923296) (lf 14698569875) (lf 14698569875)) (lf 14093884496544365527102)) (node (node (lf 3825410069) (lf 9372026952319524274228) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 666609712812425228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076771388835266596) (lf 846773493143404592) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457325)) (node (node (lf 99517413499043) (lf 9372081008709192351820) (lf 99517413499043) (lf 99517413499043)) (node (lf 1441185969377509408) (lf 828740402130911246) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 2056431) (lf 127550328897616) (lf 2056431) (lf 2056431)) (lf 3391845))) (node (node (node (lf 319495) (lf 102263507550266) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 1044959917650018318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827885064449117683724) (lf 8560117995003019984918) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1859763)) (node (node (lf 5435957263) (lf 837764094328520748) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 124806381682736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430036119) (lf 1044943972181000224) (lf 14430036119) (lf 14430036119)) (lf 3449251)) (node (node (lf 1532059) (lf 119858981978166) (lf 1532059) (lf 1532059)) (node (lf 4094124077) (lf 76971182915596) (lf 4094124077) (lf 4094124077)) (node (lf 108203214782563847118798918) (lf 96763332231216) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440955)) (node (node (lf 1035920284480454790) (lf 139651802185806) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926090784102505085681668) (lf 792714901499150356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8389501005) (lf 3375473))) (node (node (node (lf 1646727) (lf 1144026464464650316) (lf 1646727) (lf 1646727)) (node (lf 401453) (lf 124804636835862) (lf 401453) (lf 401453)) (node (lf 52232104534087) (lf 84667764310042) (lf 52232104534087) (lf 52232104534087)) (lf 8523800663)) (node (node (lf 10403094675) (lf 119858310889516) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 103360737443900) (lf 105015777091735) (lf 105015777091735)) (node (lf 137453652033738) (lf 7231952429390097743908) (lf 137453652033738) (lf 137453652033738)) (lf 3211535)) (node (node (lf 12617728148) (lf 1144016568389894202) (lf 12617728148) (lf 12617728148)) (node (lf 139100905971885) (lf 8560117989505461846028) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129454227529) (lf 101161244426296) (lf 62129454227529) (lf 62129454227529)) (lf 3342661)) (node (node (lf 11879653543) (lf 1144046255204073556) (lf 11879653543) (lf 11879653543)) (node (lf 127007486189767) (lf 792714904452071444) (lf 127007486189767) (lf 127007486189767)) (lf 7584211023) (lf 3391869))) (node (node (node (lf 5033385995) (lf 14362386518) (lf 5033385995) (lf 5033385995)) (node (lf 3959873587) (lf 124807857881120) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 792724797103849504) (lf 62127843434569) (lf 62127843434569)) (lf 2089211)) (node (node (lf 810731505810817156) (lf 8043699249423435006004) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655849) (lf 108858295681094) (lf 3825655849) (lf 3825655849)) (node (lf 1576329145188270158) (lf 7010609516003201613862) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3178785)) (node (node (lf 87650737709102135901454371) (lf 13690896460) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 140200551866551) (lf 7305586271203111387150) (lf 140200551866551) (lf 140200551866551)) (node (lf 893027) (lf 104459779309630) (lf 893027) (lf 893027)) (lf 3490133)) (node (node (lf 11611234467) (lf 131956025983066) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 1044916484390486036) (lf 7047094345) (lf 7047094345)) (lf 62129454063665) (lf 918828890909671468))))) (node (node (node (node (node (lf 155655) (lf 11543814188) (lf 155655) (lf 155655)) (node (lf 837764100167843978) (lf 131956697071716) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15638012101) (lf 846759197344530454) (lf 15638012101) (lf 15638012101)) (lf 16175194345)) (node (node (lf 10403045515) (lf 15301640197) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 1022408385884373028) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226405969936) (lf 846773490995822624) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 14020088513050675347516)) (node (node (lf 10256777044238889312262) (lf 1026919677798547508) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107974313) (lf 15234465872) (lf 101717107974313) (lf 101717107974313)) (node (lf 811043) (lf 8560181054193896308774) (lf 811043) (lf 811043)) (lf 3359011)) (node (node (lf 12013854883) (lf 119860458373196) (lf 12013854883) (lf 12013854883)) (node (lf 4228358177) (lf 1044913185855111182) (lf 4228358177) (lf 4228358177)) (node (lf 909387) (lf 891820483728162884) (lf 909387) (lf 909387)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 927841587722567734) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1022424876948422668) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 7305658333195195957270) (lf 1679437) (lf 1679437)) (lf 111830139851395718072385586)) (node (node (lf 7527046280383705464964) (lf 17046683655) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740197) (lf 1044959919260631078) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308434414017740820) (lf 1044938474622779424) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1148555360443678910)) (node (node (lf 12416393365) (lf 8043618185729653817398) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559979) (lf 8559955859918876213260) (lf 105016045559979) (lf 105016045559979)) (node (lf 134705543946405) (lf 855780691592855600) (lf 134705543946405) (lf 134705543946405)) (lf 3457327)) (node (node (lf 8412490009117514285188) (lf 8412679181188222074958) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 882783597659455502) (lf 13356277955) (lf 13356277955)) (lf 2056395) (lf 3359079))) (node (node (node (lf 1630343) (lf 12483338298) (lf 1630343) (lf 1630343)) (node (lf 7449485351) (lf 81370504888340) (lf 7449485351) (lf 7449485351)) (node (lf 129756131049668) (lf 8560136009401529499670) (lf 129756131049668) (lf 129756131049668)) (lf 8389566549)) (node (node (lf 5436088337) (lf 8043699245025388494892) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 1130507972423172152) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14362935448) (lf 127550328897568) (lf 14362935448) (lf 14362935448)) (lf 3178761)) (node (node (lf 14698111115) (lf 131953610063926) (lf 14698111115) (lf 14698111115)) (node (lf 4094074925) (lf 747674509326467084) (lf 4094074925) (lf 4094074925)) (node (lf 135805324288199) (lf 846777891189915704) (lf 135805324288199) (lf 135805324288199)) (lf 3375425)) (node (node (lf 2751782949) (lf 1026940568519524436) (lf 2751782949) (lf 2751782949)) (node (lf 918844288368394372) (lf 81369229426708) (lf 918844288368394372) (lf 918844288368394372)) (lf 16175177933) (lf 3539313))) (node (node (node (lf 1253521) (lf 1144027563976278094) (lf 1253521) (lf 1253521)) (node (lf 132503030833321) (lf 846761398985261082) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929465358) (lf 7010555466210603302938) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114783975)) (node (node (lf 14161207443) (lf 131952938975276) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 1044938474623098940) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398294605) (lf 882795692287361060) (lf 51133398294605) (lf 51133398294605)) (lf 3195157)) (node (node (lf 12819062935) (lf 126456320278586) (lf 12819062935) (lf 12819062935)) (node (lf 4228341815) (lf 666610812324053006) (lf 4228341815) (lf 4228341815)) (node (lf 128108608659625) (lf 855787288662622268) (lf 128108608659625) (lf 128108608659625)) (lf 3375437)) (node (node (lf 15637749925) (lf 119861129461846) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 8560117993903508357140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523735119) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 1144008872278605868) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 9372081021903331885156) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 82469546360854) (lf 6107537483) (lf 6107537483)) (lf 16175145137)) (node (node (lf 13624369291) (lf 1144039658604183652) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 1022425978070679588) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 96763197653024) (lf 6107619411) (lf 6107619411)) (lf 16980549821)) (node (node (lf 14429905047) (lf 8412679166894570913844) (lf 14429905047) (lf 14429905047)) (node (lf 101717040857240) (lf 127558583386204) (lf 101717040857240) (lf 101717040857240)) (node (lf 1859747) (lf 7305739412282139934768) (lf 1859747) (lf 1859747)) (lf 3227941)) (node (node (lf 55528894275619) (lf 125358016593996) (lf 55528894275619) (lf 55528894275619)) (node (lf 4094107697) (lf 747675608838094862) (lf 4094107697) (lf 4094107697)) (node (lf 109412288176133264657432618) (lf 1044942872669454404) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3195229))) (node (node (node (lf 565253) (lf 1035927978779656246) (lf 565253) (lf 565253)) (node (lf 130303739076749) (lf 124804099473422) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458688525) (lf 7231916392896497319958) (lf 51132458688525) (lf 51132458688525)) (lf 2007251)) (node (node (lf 13892722831) (lf 6862999537914772619308) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447573) (lf 1022424879364341808) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 891820483057057824) (lf 52232641372183) (lf 52232641372183)) (lf 2072817)) (node (node (lf 50031738707987) (lf 112162400469046) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029098) (lf 8559964867118130970636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003056068993060733092) (lf 882802289357127728) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522869)) (node (node (lf 1368103) (lf 8486484171881704013902) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 78071634558990) (lf 14161600707) (lf 14161600707)) (lf 7584194661) (lf 3309929))) (node (node (node (lf 335897) (lf 1144016568860000314) (lf 335897) (lf 335897)) (node (lf 7449600039) (lf 1022408384944848918) (lf 7449600039) (lf 7449600039)) (node (lf 1062962225558880396) (lf 8560181045397803286550) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7852433461)) (node (node (lf 11879456909) (lf 8043708252224643252268) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 124806918438968) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 6936768495413189017636) (lf 51133398212635) (lf 51133398212635)) (lf 3326217)) (node (node (lf 120409073868947) (lf 9372080996614564446262) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399665325) (lf 792710505600253964) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870068535266394278) (lf 855785090578890808) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3547567)) (node (node (lf 3288670245) (lf 15301640276) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878649892996) (lf 7231862348601457147924) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15906676909) (lf 3473779))) (node (node (node (lf 1646745) (lf 688135) (lf 1646745) (lf 1646745)) (node (lf 1080961228892078224) (lf 124805575901216) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 130855776895174) (lf 1044919782925271066) (lf 130855776895174) (lf 130855776895174)) (lf 16577781943)) (node (node (lf 1220629) (lf 139649520484396) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 138001460723774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846287667276) (lf 90166262366244) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3162391)) (node (node (lf 10335993998) (lf 9372080998813587701818) (lf 10335993998) (lf 10335993998)) (node (lf 8523341879) (lf 7231790287708884205582) (lf 8523341879) (lf 8523341879)) (node (lf 1080992019110461640) (lf 891816086486958140) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211601)) (node (node (lf 1400875) (lf 131955757547606) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 7231979442191768993812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114734831) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 981883683739484212) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 139654083887216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698520779) (lf 6936714444521079078934) (lf 14698520779) (lf 14698520779)) (lf 958547)) (node (node (lf 9887652990688889487364) (lf 1135039056419192944) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538930286629) (lf 124805576376356) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 855785088431357984) (lf 14430134467) (lf 14430134467)) (lf 14093884496544902529118)) (node (node (lf 2214797335) (lf 125356405981236) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 7305550241306580729868) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280644) (lf 8560118009296671146032) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375405)) (node (node (lf 88255274378863047984037892) (lf 131955086458956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806195463340117327904) (lf 8560081961807954444302) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1941707) (lf 108857960136774) (lf 1941707) (lf 1941707)) (lf 3318163))) (node (node (node (lf 1613957) (lf 1135007170581987382) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 124804099866638) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140365) (lf 7231952421693516349462) (lf 51132727140365) (lf 51132727140365)) (lf 2023603)) (node (node (lf 1140973581) (lf 9371756731943835041836) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025301) (lf 96763667775536) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134471) (lf 1044942872669356064) (lf 14430134471) (lf 14430134471)) (lf 3195139)) (node (node (lf 1270064576834265098) (lf 12214501430) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224227823600260169882) (lf 828739301008474124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61029942616135) (lf 96763197915184) (lf 61029942616135) (lf 61029942616135)) (lf 3277113)) (node (node (lf 127005875314855) (lf 126457662455886) (lf 127005875314855) (lf 127005875314855)) (node (lf 55530505150531) (lf 8559964871516177481748) (lf 55530505150531) (lf 55530505150531)) (lf 8389501029) (lf 3457387))) (node (node (node (lf 1187975) (lf 13690830853) (lf 1187975) (lf 1187975)) (node (lf 11142328850567661928462) (lf 1130506870629826582) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 52232238784583) (lf 792718200034033690) (lf 52232238784583) (lf 52232238784583)) (lf 138554908639412)) (node (node (lf 5570207763) (lf 1135001672419541036) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 882808887701962812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 792723700545093668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260685)) (node (node (lf 12684796045) (lf 9298086856935755857978) (lf 12684796045) (lf 12684796045)) (node (lf 139100906021037) (lf 7231952416195958210572) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454243941) (lf 8560172056890246201400) (lf 62129454243941) (lf 62129454243941)) (lf 3227973)) (node (node (lf 7046832169) (lf 1135033558256894036) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 6936768486617095995412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999) (lf 3187075))) (node (node (node (lf 1006739467) (lf 139646433132551) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 103360737280032) (lf 1466419) (lf 1466419)) (node (lf 1071970524325265550) (lf 891802890870751264) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1007707)) (node (node (lf 10268876947) (lf 102266661453876) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 124807723860036) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 792724799251415078) (lf 69825364418639) (lf 69825364418639)) (lf 3195163)) (node (node (lf 158331889188880) (lf 9298086866831360507980) (lf 158331889188880) (lf 158331889188880)) (node (lf 8523341883) (lf 6051207674188580175886) (lf 8523341883) (lf 8523341883)) (node (lf 1080992019110232232) (lf 8560172060188781084734) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3375445)) (node (node (lf 483371) (lf 8486529214475047567450) (lf 483371) (lf 483371)) (node (lf 7047028807) (lf 882786896194338836) (lf 7047028807) (lf 7047028807)) (lf 17114718415) (lf 1105925)))) (node (node (node (node (lf 1597579) (lf 12080701492) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 124807724097604) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 738672808435154966) (lf 13893197963) (lf 13893197963)) (lf 974931)) (node (node (lf 11610988683) (lf 16912449543) (lf 11610988683) (lf 11610988683)) (node (lf 64324987297813) (lf 1022425978204897318) (lf 64324987297813) (lf 64324987297813)) (node (lf 981902380672499858) (lf 101161244229664) (lf 981902380672499858) (lf 981902380672499858)) (lf 115457101795695841518534718)) (node (node (lf 3825475609) (lf 138550545711156) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 6493920523659648335884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 130307766132901) (lf 846773493277622320) (lf 130307766132901) (lf 130307766132901)) (lf 3522861)) (node (node (lf 125905692565667) (lf 963883575726997582) (lf 125905692565667) (lf 125905692565667)) (node (lf 1441184869865881632) (lf 828740403070435342) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1958091) (lf 127550328914000) (lf 1958091) (lf 1958091)) (lf 3424613))) (node (node (node (lf 581639) (lf 963872583764852794) (lf 581639) (lf 581639)) (node (lf 3288686631) (lf 1022413882368851988) (lf 3288686631) (lf 3288686631)) (node (lf 100344827939109294114947084) (lf 7231970436092025864214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1728691)) (node (node (lf 2214731789) (lf 7896044227642150830124) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 1044931878828441648) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650839) (lf 6174670880) (lf 16577650839) (lf 16577650839)) (lf 3482023)) (node (node (lf 1794203) (lf 9298140897932261146678) (lf 1794203) (lf 1794203)) (node (lf 8389107771) (lf 76971988221964) (lf 8389107771) (lf 8389107771)) (node (lf 108203214782563847118798886) (lf 1044931877553274928) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473723)) (node (node (lf 8486322021408760414342) (lf 9372081009808703979598) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 828743699054985236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389500973) (lf 3408241))) (node (node (node (lf 1187973) (lf 113258623828046) (lf 1187973) (lf 1187973)) (node (lf 7583703085) (lf 1044959918186889238) (lf 7583703085) (lf 7583703085)) (node (lf 43435743043599) (lf 1044919782924877850) (lf 43435743043599) (lf 43435743043599)) (lf 8523800631)) (node (node (lf 12013707411) (lf 9371927868729675431980) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 124807186874428) (lf 101717107859607) (lf 101717107859607)) (node (lf 137453652033690) (lf 8560118002699601379364) (lf 137453652033690) (lf 137453652033690)) (lf 3244303)) (node (node (lf 12617728140) (lf 117660227125306) (lf 12617728140) (lf 12617728140)) (node (lf 16980091061) (lf 855760900383555596) (lf 16980091061) (lf 16980091061)) (node (lf 62129454227497) (lf 101161378644024) (lf 62129454227497) (lf 62129454227497)) (lf 3162439)) (node (node (lf 12416524455) (lf 16912449620) (lf 12416524455) (lf 12416524455)) (node (lf 118211393151171) (lf 792714904586289172) (lf 118211393151171) (lf 118211393151171)) (lf 925807) (lf 3416479))) (node (node (node (lf 9597722763) (lf 1080983766262743130) (lf 9597722763) (lf 9597722763)) (node (lf 3959840803) (lf 15234367520) (lf 3959840803) (lf 3959840803)) (node (lf 62127843418185) (lf 828753594659684384) (lf 62127843418185) (lf 62127843418185)) (lf 2056411)) (node (node (lf 1237015) (lf 112162266251316) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 124807858061382) (lf 3825655833) (lf 3825655833)) (node (lf 1859683) (lf 855775194840023078) (lf 1859683) (lf 1859683)) (lf 3211553)) (node (node (lf 11208532131) (lf 1135019264605585484) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 792711602964267022) (lf 17114325179) (lf 17114325179)) (node (lf 1007725) (lf 104459913527358) (lf 1007725) (lf 1007725)) (lf 3424599)) (node (node (lf 12550774955) (lf 138553095848026) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 1044916484390502420) (lf 13490512069) (lf 13490512069)) (lf 13577312605488510992464) (lf 918828891043889196))))) (node (node (node (node (node (lf 155659) (lf 11543085063) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 9372026978707803340900) (lf 1417261) (lf 1417261)) (node (lf 1908937) (lf 882787994900365334) (lf 1908937) (lf 1908937)) (lf 16175194289)) (node (node (lf 11476787339) (lf 15301910628) (lf 11476787339) (lf 11476787339)) (node (lf 12550856883) (lf 1022418281489170468) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 882802288551657504) (lf 1728595) (lf 1728595)) (lf 14020088513050675216444)) (node (node (lf 12282159251) (lf 1080962874132299828) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 15234482256) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876195) (lf 6936804530807277813808) (lf 1876195) (lf 1876195)) (lf 3457315)) (node (node (lf 12013887651) (lf 9371927886321861476428) (lf 12013887651) (lf 12013887651)) (node (lf 4228325425) (lf 738668409583337486) (lf 4228325425) (lf 4228325425)) (node (lf 909355) (lf 891820484667686980) (lf 909355) (lf 909355)) (lf 3473755))) (node (node (node (lf 106501) (lf 100064484294710) (lf 106501) (lf 106501)) (node (lf 103915728511117) (lf 124803965648908) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140427) (lf 6789194535126662774806) (lf 51132727140427) (lf 51132727140427)) (lf 2023669)) (node (node (lf 1171471) (lf 17046757502) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 1022418282294476848) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726246480931749908) (lf 104458973855776) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114833137)) (node (node (lf 1253525) (lf 102266795671606) (lf 1253525) (lf 1253525)) (node (lf 103916399648939) (lf 675616912067182604) (lf 103916399648939) (lf 103916399648939)) (node (lf 9003074085041039229124) (lf 855780692398161968) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522863)) (node (node (lf 8412526037914533249156) (lf 117661569302606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 882783598598979598) (lf 13624713411) (lf 13624713411)) (lf 1663147) (lf 3408231))) (node (node (node (lf 204817) (lf 12482723847) (lf 204817) (lf 204817)) (node (lf 4228259855) (lf 124804502519828) (lf 4228259855) (lf 4228259855)) (node (lf 112713499443340) (lf 7231979443291280621590) (lf 112713499443340) (lf 112713499443340)) (lf 8389566517)) (node (node (lf 5436219409) (lf 112161729380396) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1022424879901212728) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 127550328913952) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 14698373275) (lf 9298239977124063477814) (lf 14698373275) (lf 14698373275)) (node (lf 8389107765) (lf 6789194529629104635916) (lf 8389107765) (lf 8389107765)) (node (lf 128108608413863) (lf 8560136028093227171896) (lf 128108608413863) (lf 128108608413863)) (lf 3408193)) (node (node (lf 3288670247) (lf 14630469716) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 81370034733076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175177901) (lf 3359091))) (node (node (node (lf 1384593) (lf 119855693643860) (lf 1384593) (lf 1384593)) (node (lf 132503030833297) (lf 1022424877887946778) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644899552838074382) (lf 792718202181648410) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114783959)) (node (node (lf 12013756563) (lf 9298239971626505338924) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 1022424880303865918) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605909) (lf 891802891542118436) (lf 68725718605909) (lf 68725718605909)) (lf 3277077)) (node (node (lf 12819062927) (lf 131953878499386) (lf 12819062927) (lf 12819062927)) (node (lf 516155) (lf 6493920524759159963662) (lf 516155) (lf 516155)) (node (lf 132506789404841) (lf 855787289467928636) (lf 132506789404841) (lf 132506789404841)) (lf 3457357)) (node (node (lf 12416589993) (lf 9298140915524447191126) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 7010609506107596963860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1040495) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 1144008872412823596) (lf 548883) (lf 548883)) (node (lf 33538124849165) (lf 131956831289446) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 82469680578582) (lf 6107553867) (lf 6107553867)) (lf 1085498367919587504)) (node (node (lf 7453250302387237781643) (lf 1144039658738401380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 90166597910564) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 96763331870752) (lf 6107586627) (lf 6107586627)) (lf 16980484285)) (node (node (lf 7896026202252887867526) (lf 117659824472116) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 833265998702641304) (lf 127558583386206) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1876069) (lf 828759093828583472) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 55528894308389) (lf 9298185946023162839116) (lf 55528894308389) (lf 55528894308389)) (node (lf 4094107681) (lf 7010555459613533536270) (lf 4094107681) (lf 4094107681)) (node (lf 1958125) (lf 107758448508996) (lf 1958125) (lf 1958125)) (lf 3162463))) (node (node (node (lf 1155205) (lf 1080963975053443126) (lf 1155205) (lf 1155205)) (node (lf 130304812884109) (lf 846754801915494414) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132727140421) (lf 792716003158392854) (lf 51132727140421) (lf 51132727140421)) (lf 2007219)) (node (node (lf 13892706443) (lf 810742496564248620) (lf 13892706443) (lf 13892706443)) (node (lf 134702859493557) (lf 96763667677232) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104422856248672326) (lf 107757508788256) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17047716080)) (node (node (lf 50031738707979) (lf 113261912113206) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 738667307118886924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074083391570215076) (lf 882802290162434096) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424567)) (node (node (lf 6912663591) (lf 119860592590926) (lf 6912663591) (lf 6912663591)) (node (lf 14161633475) (lf 675621310113693716) (lf 14161633475) (lf 14161633475)) (lf 8389533805) (lf 3359083))) (node (node (node (lf 598041) (lf 112159112200268) (lf 598041) (lf 598041)) (node (lf 11142328850567661961254) (lf 1022418280549646358) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 129756131000460) (lf 1044917583902015510) (lf 129756131000460) (lf 129756131000460)) (lf 16980549861)) (node (node (lf 1204243) (lf 113261241024556) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 124806918537272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232909905947) (lf 7010555471708161441828) (lf 52232909905947) (lf 52232909905947)) (lf 3178765)) (node (node (lf 10403094669) (lf 112162668904506) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 792710506405560332) (lf 12685107381) (lf 12685107381)) (node (lf 9076843046387410583718) (lf 8560145035292481929272) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359043)) (node (node (lf 3825541157) (lf 1135032458745249876) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 7305649324896429572116) (lf 1630279) (lf 1630279)) (lf 16980484301) (lf 3539315))) (node (node (node (lf 1646761) (lf 1106004) (lf 1646761) (lf 1646761)) (node (lf 131953275011216) (lf 124805710135328) (lf 131953275011216) (lf 131953275011216)) (node (lf 113813011087502) (lf 828752495148040224) (lf 113813011087502) (lf 113813011087502)) (lf 16577650871)) (node (node (lf 10182836929063844724740) (lf 9372080991117006307372) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076626847213796245654) (lf 1022425980218163268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938767) (lf 90166262464548) (lf 52232909938767) (lf 52232909938767)) (lf 3211543)) (node (node (lf 12751945878) (lf 927853679062138956) (lf 12751945878) (lf 12751945878)) (node (lf 1040447) (lf 666610815545278478) (lf 1040447) (lf 1040447)) (node (lf 1080992019110461608) (lf 103360267681852) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244369)) (node (node (lf 368683) (lf 138552827412566) (lf 368683) (lf 368683)) (node (lf 1646665) (lf 7305766418486741418004) (lf 1646665) (lf 1646665)) (lf 16175194319) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 12080021509) (lf 1597573) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 9372081028500401651824) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 7231862349700968775702) (lf 13758980235) (lf 13758980235)) (lf 958515)) (node (node (lf 9887797105876965343236) (lf 1144046255673950320) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286613) (lf 1044959919126413348) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 882806686598234144) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902529086)) (node (node (lf 3825410071) (lf 126455917625396) (lf 3825410071) (lf 3825410071)) (node (lf 33539064422427) (lf 639588118269378572) (lf 33539064422427) (lf 33539064422427)) (node (lf 107598678076773038304280612) (lf 7010609521500759752752) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391789)) (node (node (lf 88255274414891845003001860) (lf 138552156323916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441185969646010416) (lf 7010591488410552565774) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1941675) (lf 1044943972181180486) (lf 1941675) (lf 1941675)) (lf 3514795))) (node (node (node (lf 122887) (lf 918836587491065914) (lf 122887) (lf 122887)) (node (lf 8707709976289488486540) (lf 78071970103310) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458639373) (lf 828744800177422358) (lf 51132458639373) (lf 51132458639373)) (lf 2056371)) (node (node (lf 2214731791) (lf 100067101294636) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 124806381666352) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134423) (lf 108857020432416) (lf 14430134423) (lf 14430134423)) (lf 3227907)) (node (node (lf 1269907) (lf 1144014369366638646) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 855760899175350284) (lf 1548349) (lf 1548349)) (node (lf 65427989127239) (lf 96763332132912) (lf 65427989127239) (lf 65427989127239)) (lf 3359035)) (node (node (lf 127005875298467) (lf 131955220676686) (lf 127005875298467) (lf 127005875298467)) (node (lf 55530505183301) (lf 6493947549655459119124) (lf 55530505183301) (lf 55530505183301)) (lf 7315693645) (lf 3539307))) (node (node (node (lf 1253511) (lf 13691297868) (lf 1253511) (lf 1253511)) (node (lf 11142328850567259275278) (lf 1022424877619511318) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 44535523106831) (lf 882790193923620890) (lf 44535523106831) (lf 44535523106831)) (lf 2023543)) (node (node (lf 1812127763) (lf 1144008871808499756) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 1022424880169648188) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584816600607743361050) (lf 8560081973902582349860) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326221)) (node (node (lf 103364428988556) (lf 12482936890) (lf 103364428988556) (lf 103364428988556)) (node (lf 16980091067) (lf 828739302619283468) (lf 16980091067) (lf 16980091067)) (node (lf 62129454243913) (lf 891813886658396216) (lf 62129454243913) (lf 62129454243913)) (lf 3260741)) (node (node (lf 7046897705) (lf 1144040757645852756) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 7010555462912068419604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211047) (lf 3219847))) (node (node (node (lf 1812045835) (lf 139647037456468) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 124807186710560) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 90165322481696) (lf 62127843434573) (lf 62127843434573)) (lf 1007675)) (node (node (lf 12147925139) (lf 9297996781644673400884) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 1044959921273897028) (lf 3825655861) (lf 3825655861)) (node (lf 1576312102422495310) (lf 8560081975002093977638) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3244315)) (node (node (lf 1335331) (lf 981896874993287244) (lf 1335331) (lf 1335331)) (node (lf 8523341879) (lf 6124994650483552600078) (lf 8523341879) (lf 8523341879)) (node (lf 1080992018976014504) (lf 891817185998585918) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424597)) (node (node (lf 352267) (lf 125358956118106) (lf 352267) (lf 352267)) (node (lf 5436416069) (lf 882786897133862932) (lf 5436416069) (lf 5436416069)) (lf 1974385) (lf 810742499852582956)))) (node (node (node (node (lf 1335443) (lf 1144013270325116980) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 124803965255692) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 8560027923010472411158) (lf 14698504387) (lf 14698504387)) (lf 974899)) (node (node (lf 13758472331) (lf 16912539772) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337380) (lf 91266109538342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 1044936275599491104) (lf 51132995510293) (lf 51132995510293)) (lf 17114783983)) (node (node (lf 10268893333) (lf 139650057355316) (lf 10268893333) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 6936642381429482881036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 134705812644037) (lf 8560136023695180660784) (lf 134705812644037) (lf 134705812644037)) (lf 3359023)) (node (node (lf 125906229436579) (lf 13825114190) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 8560117990604973473806) (lf 1597507) (lf 1597507)) (node (lf 1958059) (lf 127550328914012) (lf 1958059) (lf 1958059)) (lf 3457381))) (node (node (node (lf 1171591) (lf 981886982274367546) (lf 1171591) (lf 1171591)) (node (lf 4228259883) (lf 1022418280415428628) (lf 4228259883) (lf 4228259883)) (node (lf 100344827939107644646129676) (lf 7305757412386998288406) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 9224480056518695862450)) (node (node (lf 3288473613) (lf 8486340038001930223660) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 846777891659677752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 6308888608) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3514795)) (node (node (lf 12550627475) (lf 8855464076158700388406) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 1044912086343483404) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563297027211302) (lf 7010609525898806263864) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506491)) (node (node (lf 1035927981128999046) (lf 14362001492) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 97926681115941660810297348) (lf 846758097832902676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315497005) (lf 3441009))) (node (node (node (lf 1253509) (lf 13825064965) (lf 1253509) (lf 1253509)) (node (lf 925745) (lf 124804904779802) (lf 925745) (lf 925745)) (node (lf 52232104534031) (lf 7010510430214329516058) (lf 52232104534031) (lf 52232104534031)) (lf 7986798679)) (node (node (lf 14161191059) (lf 125355869110316) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 103360737542204) (lf 105015642841255) (lf 105015642841255)) (node (lf 137453651968154) (lf 7010609514903689986084) (lf 137453651968154) (lf 137453651968154)) (lf 3260687)) (node (node (lf 103364428988556) (lf 119859250413626) (lf 103364428988556) (lf 103364428988556)) (node (lf 16980091053) (lf 855760901188861964) (lf 16980091053) (lf 16980091053)) (node (lf 13282128667113555558440) (lf 1044936275599687736) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211591)) (node (node (lf 15637749927) (lf 17046683732) (lf 15637749927) (lf 15637749927)) (node (lf 127007486173379) (lf 6936804515414115024916) (lf 127007486173379) (lf 127007486173379)) (lf 8523735143) (lf 3441021))) (node (node (node (lf 10403029131) (lf 14630469637) (lf 10403029131) (lf 10403029131)) (node (lf 12282405043) (lf 15234465824) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 882796790993436704) (lf 62127843418129) (lf 62127843418129)) (lf 2056379)) (node (node (lf 10256632912558071889926) (lf 9371864822732938641460) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3825639465) (lf 124807858077766) (lf 3825639465) (lf 3825639465)) (node (lf 827491) (lf 855775194974240806) (lf 827491) (lf 827491)) (lf 3244321)) (node (node (lf 11476967587) (lf 1144026463994544204) (lf 11476967587) (lf 11476967587)) (node (lf 17114325175) (lf 846754799298019342) (lf 17114325175) (lf 17114325175)) (node (lf 893003) (lf 1044939574134571070) (lf 893003) (lf 893003)) (lf 3473751)) (node (node (lf 11611234443) (lf 139652607492186) (lf 11611234443) (lf 11611234443)) (node (lf 1646791) (lf 6493947550754970746902) (lf 1646791) (lf 1646791)) (lf 13577312605488510992432) (lf 981879285692973100))))))
set_option maxRecDepth 524288 in
private def p25689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x824488840f0a923954725867502fa17542cf858f035a17ac0db891911e20ddc34e87ef0d7a1c9472b8e5b849e07bc45882330472396606682709caf167c2c7825904ba394a72ac6590cba245c0db88f09c970cdc10489110cea15240be85d50b3e163c0d68e5511ea07d41ba869d0fd61fbc35c86bd0e721ec43928319049e188412c858d1c9622c41af8235123a028c2dd88fc9cab08244888353116206b433a85d51c8f07bc1b78e469ca31a74727ce25049d39362c687870f861ed2725c1ef0cea392a722c1ef0baa391447a8e4b86ea391e34e87ef0d7a1c9412d824e9c8b167c2cd854386f20cb222dc0a3047108262a4818502fa082448b85430be617c40db890108b6247a721c27b0631116e2ce859b1c8a116a720c3c50a55116e478865d0ce6392c2ea859d0b3616642c7869d0fd61ae439c87c908b6121c31685291212245432484ff0c4a09ec47a814b09bd116e478859d0b36138c0958321029623d2190c1f504f60c82104c5490046207429882090cb2247c2fa845b0cbe243c3308e4d11e108262988549004620747278209123217b42f781bf123e240427a890f1c9a116e1ff83e68413390c48e85310a9205f42fb845b041219043218e471229116e721891d1c9e16bc33885010a9206142ea81ad0fb21f6c36186b90e3e1e943d787e70f7a14fc22d891f1c961a5a22dc5010baa06b42fa890108c2115422d86030b1a08fc71a42098a62390c48e85af0bee14042a4817d0baa06b47208e47122a155429e87a50d861e643dd82089c8f16642c78e469c9f14c42a4817d0b32163c7278e55122a39442ba84051c8214ba72ace43123a393c48c85af0a0215240be85d5035a1554321853d0f4a1b0c3cc87bb0fb2082628b85af0ce217542cf858f0d0a17fc19b820904b2394e11988b09ca315240be85990b1e14a4720c62d1c81393e721891d0ce214c42808549030a17540d6881d0bda17bc0df891f1202392c34e87ed0d761ea429f83cf1c9d390e2808549030a05f42ea81ad1c8614f42a98e3b122a155472889189c7716642c78e3a9ca314040d685d50a9205f40c28e430a7e0f3c298881d0bde06fc4808e4f87a2243c726c4930cde043425f4e4b8b3e166c7254e438baa167c2cd87a50f521b0c35d87ed1212390c48c85ed123e19cc724869d1c970d8c1ba88f502960cd2724c5ef120217b448f859d0b36391627a890f0926136a34ac6730d29390e2fb85310b32163c7228e43122a391e2948dc10a5d390e3cc85010b3a163c3248e429c8b1e64280859d0b1e190432789151c8715542d6851507660ee422288fc9c8316742cd84da9c7f36bc4844d798ce635e271ec48b121138ee32785289c6313944844e2382520c4a6bcc7a90d761fb434a4549903a06e40dd85490cda17cc2f88901123e38c46bc84f309ea24444878493097d35e62f8891f0be624042f589190a9206b47118d789c6b175412f82549af3167c2cd8d7906ea23d41438e2e9af31754339825f0d361f9c3f786c30d7a1eec3928255049e160430184571af1388e33985d5035a0d8c711836306f238e2719c69d0fde1af43928e349c6317c448f86730be624042f589190baa06b417182e1021a243c32d84f51c621a743f587ef0d721af43c187251c6638e647a8e3783ea38d612f824e9c6717cc48085f1123e13d4339859f0b360cd40a5812b1222123420784d89c63167c2cd837511ea38be09d83349c5b1e04715c7e90fb138a6339869d1c4a0952713c7c30e49389639287c30fdd388e39286bd0fde1a6a710c5530766144c29589149c3f036407d4e1d808606e239ac0530e6a386e3dc86ca9c330e941f342c5806607640be81a685770aec31782c49c2f1b9470ac7d70df904d624984dc826704d4003813281bf037c06e863e9c270a041964e119c22320c0eb8c909c23074c0ea8c9e9c1f00c409280709c1b14242a485a89c1705f40d24e09808a0eac20883e49c0f010c0fd81ba9c0b076c0ec82329c07380c65a83f7198132b665683f307e232ba656ccb707ee32b22b8c5cb0b8a15c2701c3fb07f232ba700c67f03fa16a26ffc5f31bfb10442d440018016000424f83ba9bf3010c6fc4dfb808607740384df9837a008c1f44df7808a10040384df58a1219ec332863e9be71834188806d0ae91c2e3eb870a9be30764021817d03791d763ea875c9bdf1f6436187370f8e0c642c486249bdb15ec2c08625063237ae3e587d30e75375633e8dd49bd31fa439b4de78d721faa6f2c63d09c5371e27f864b0b72371a6f1c0a702e1149e28385269bc3096410a4ddf8ce6179420786950c3a13426eec6790b9e10543488ddb8c5a13823a5c6c10e9537662e886909baf1a242c083189bab106c26d4dd38836138a6e8c6470b7a0d2c3424dcf8ce61a6434d86110af21a126e1c31b0c2e370a6e6c7eb1b971f7439c4dc984f20c626e3c1910a3537161dc8d6a9b870c742c086849b8310142ba4dbf8ce61e043c186c30d721f643f586830af21a526dec1fd066136ee24984e29b7319cc2f381ef0d2e36de2c68db58fd60c363ee87b086170c34035830a9b6709ec18f4db1850e0a340de4daf8cea122c27384d09b5b096c2f3836f072e1a5c6d5c7451b531fa43f34da78b7a0d243444da5828e368e270863d066536862708499093600922b7c6690d4915b62b6806f0add) (q (ReplayFast.packedGroup 6 0x369448e87a709d21a5430886829b4b0d542e8823289fb1f9c40d42d583e619fc16a84f51c32243a16ace2111fa16c43d288b10bb219fc0da81ad09fa0b543608e01122a174448e86431b4a19cc19b86850fb6379c40d42d5835a13f471088fd0b6207cc23b87a511621764339859510361f9c36187bb0fb217f4301855304b208cc19b835505aa2472710c7a51162174c1a9845a8f4b07cc2ec86730cfe06d40d6881d1032388447e8e331c9613f42d4841708261e9434a869b1caa0d8c012828f02920cd23d2c1ad03e6388447e8e3309fa38ec4888e4b0bb239443f586b90f061f9c36187bb081e16cc27f87a49ca307cc71d8911081e39423d2c9150f4a14a42a9877e9ca317643f586b90f6216cc33981ef0b191dfe13085fe89fb176427e85070a12245448b86590aaa1dfa727ce390fd9392e47e8e330b661764339867f0276392c34a869b0cba0d8c47882870669392e2e7891d0fce1b0c3ec83491c69391e30e86949c77051c71d4e418a1614340124e3b9c4223f420a8e330b661764339867f036a206c3f386c30fb2368c27083370c7216a471ac9090b9e247432286849c6719fc2798911082a0822710c5b30bb219fc23b82610c061eec36187e70ece243c40d84f312223866249814b09b9206e339836f0d351d9e32d84f50d291c9e3e1876685ab152434241f385aa240439389170a121764339867f036a06b412f836f03e6184432b865b0cba243c47883e3050e152c2a98ddb116207f4196833706aa24742d786850bfe1ace3ed87dd0f7907ce1b7825f05aa17642fb86930ce606b440d88170d2e1f9c3f786c30d7a1eec3928d79049e095445881ed0b0207dc0f985ff0c0602ec70c81d103261c2435986d90155386666781db04e21abc06685d106aa08e216ac9010e4e245c2ec8673036a06b440c881b102e0d8c1bc88f104be197434b87e70fda1fbc36186bb0d7a1d143dd872f0e4a35e41278255116216040fb85ff0c06154c1fd80bb01561b6435986c505aa014c2ae891507b61b0216ac2fd05aa04541cd4e059b521eea6edc5b31af217fc38f87e90f7536c62e98e009a47103433987a69a43122c27284d08f4f1fac35c87830fce1b0c3ec84e90d06185426847a58c9e1e9a1edc5950a121e9429483db0c4e152a5c7c5d9157b19cc34b47a79c7e24723d2c5950822106472047399c9e1a5a393c81d0a621c9c39c8db10cfe06ec0c18e2e8e730de40df47278cb214c428085d90ce606b440e81db03ba077c1b7872706f207040c186970fda1fbc35d86bd0f521c9429e8d790aaa22c448a85cd06a608ca393c81d0a621c9c32c85d90ce619fc0d6873903da165c2d185a703fa080445881c104ba09446958e51121e15542788915122214a40a58dda8e73207429887270cfe38ba393c185050e0702360c5070b9a380222ec25d0c050946337810d05d906d622e891f06de06d2104c4f309ea2444487814b1b7506d62c7820903b2094448e81db0b3e06d42de85bb116223f405182348bdb38ac3f341b58b1e166410481df03b2094448e854908ba247c0da867103b617542cf86970fce1b0c3ec8685066e08cc1a488b08a931904321852912291176128891d041207640ef81dd03b601bc03385d50b3e163c0d6881d0bea17b42f889011232245c2d7854911e2070400d802301620f9c1b5845d11ea0df42f689190bea240412f8b8f1a461184694445d8cc219c40fa827b08ba0c6419b83431ca5117628087390e7a1ae435e87210f4e1ed412b845d0a7d15262f889170bda24642fa89010b3e166c40e86690a920d8c12f836711ea0a1c19a82ed02960434488890f07d613bc1e88d3288bb11742c645498bda24642d785f1122e17d448086710baa167c2cd85990b1e207412f854911ea0dec143832d1a56333c19b85551c4224546908d290a5238643208d230d0a11843f28e350c031b0439345498ce20cf40fa824f0e3e1c8436186b90fb21ce43428617063109462c7859f04120944458835f1c09094610482510d52247c0dac6590cba245c0da88f084a308240ec81df1c7624542dc84ff03b617540d68e33123e17d42f685f11202246448b81ef04ba152455e853d0f4a1e9c3d486c30d721aec3dd87b10e4618042c6845304a138ce7238e49123219cc2ea836f0d2e1fbc35e87251c65391e2ea81ad0ce6391a724c5ef120217b448f84f31c922442722c7231c731f4c3d44e33841217542cf858f035a35e44588e0506aa38e26bec1f5049d35e60f7825d049d1dfe6bc853c8a93154c2aa8e3b12290c36186858c8413152400d8185041224446be891f0bea20742f881bf1c8a245c2ea81ad0cd21404480881d06fe38cc07e810d121e197c1e8848d0a7e12cc3d587c30efd39163348901103a13bc487810d06fe38ce176831300ca02c40b94d7d8412244433a8549035a39546be84f3120217cc2f789171232097c1b78e298a0217542ce86970fda1fbc35d86bd0f521c9429f8255079e029c2374d7d8a92395410489110cea05f42ea81ad1afa24042f789191c52392c2c5836f1c6538a648c85d50b3e163c72b836f0d2a1fbc35e87251cb535f62a48e550412244433a818502fa17542cf858f035a20742078e4b1cba245c0df85011c8a22c4119825906de1a7471487ed0fde1aec35e87a90e4a14fc127845703ea35f41bc88f49cbb) (ReplayFast.packedGroup 6 0x1e946904549829a0d246b8432989a60ca42e785c50d5d0ca645884d3123e19d42f38549065224742de83491cba38f2194c14d0d5a246412f83288a93134c48f85e7036a04ac33a867f099a31a4356835712321a4471e85b30c5e193c3f58333122a1ae40f684ff0f621632269c1b5025619d40a6881d10321aac3548919123a17742d7825f09a613a426688fd0d7a22c4135834903de2aec55c858d0f5e1b0c38a87bb0fb2084c2ff8e350d0a062c2a985488d7b19fc0fe83530ba60cc419986a30c760a341478e190b51134e35581b50256134c0fe86bc89a7246412f814d065309ac69d41b5836a134c48f86ab123205341a9825f065233ca269cd610d26134a6b0cd6112321ab46344d618d2606d42fb8e530f071a0435741b982761c920dac909036a139c272891d11fa1aa435685cf123e24642ec81b904be38f43f387eb0d861ae43dd87831bc906d60da814d09a635c41c2838f1b0239846b041b5836a36ec3548c699c962472194c32904d631a230ac5d30c2936ee0da891f1b762474356891904be19d42ec8e3d0fd61ae43c187e70d861eec0dc814d06ae37942c785910b5617242e785ff0c06245447e8553084e155426c8917091a1534335890e9bcb19d40a6867f0d222424313862b0c9e122c48a84d90b5a103c2ff89010aa6155448b85f30a9936ee72581b499ff07f41a98615814608da0dac14d1b76247430a86b90e8e33fc33a84d306fa1aac48c825f029a19fc6c0836b11e20a1c2b786690b1e16642ce859f036a3794175833705ea0e7262fc7e90f01134e0a68dbb123a33fc33a891f09a61e0436187d91c7a15e462f4e3d829a206a269c67509aa134c2c28e468c2b19d43c187db0c2936ee33a814d0d521ab448f89190bb206e46dd87eb0d721e0c71e84d29b77053434d869506c60db432d88f11b76243a730c37b061538be339869a9c53179434d4de5829a19fc19685a906c61754351869b123d374e32e869899ff19c43f387eb0d861ae43ec87830c2933f62b788f08c2b1354269857f0c2a1a0a679c13b0d7b053433f837d066a18d4143826f11e206d42f886bd122d150e33f82870a851c9633f828706f20cba35ec1af06d633fa137c67f06fa1a920a6c14d040608042d3867f103a20641378911028e3682137c14d03fa22c412d826f123e0dbc2d1859f09e613c4480890f0d7a33f448c826b037233cc39288f11b770a1c23a4cfd84de247c2798901029a07f4458825b06de179c33985a70b3e07b43568471123a029c1a482531cca1ce6715871e8d7b09bc48f84f1121e13cc480814d03fa22c412d836f0bce19cc2d1859f03da0de4478865d0e4a1ce2137c14d03fa08042cf867f06fa22c440e86a50ade19944788917038206bc355825b06d633cc135c26f00ce09aa0a6c6bd029a247c33f837d0d4a18d471746bd8d7a243c0a6891f0cfe16742fa890109de24440a5837d1bca0cd262fce630d051af60a6891f0cce19fc1be86a50b3a06d42f889170d7a0a1c47881af06d618f40a6891f06fa19fc09d84e318be24442658cfc8d7b053448f867f06fa38ba23ac66f021a0bca0a6c67f08ea053471746bb8f76180a29fc5e7041319cc32e83770d2d053640e8819051a0a3c104814d1cce24442798900841319fc29f8209120114fe31e853f121e0a1c478865d051e0a34339881d10321aec01283dd06ee38a423646bb8c7a14fc487828711e218ec057836d0d7514fe33f84f11cc2138c48844758cfe04ec35e86350c7a0a34143828f11e211d448784f509e224046e9891088eb179c32e83630ce6207440c8dbb122213cc4808e6708ea0f3c1f189170a0206bc29f8e4f0d2d11d632e83630ce612fc0b484751c5317cc2f78e289ccf107420c80249b7719fc0a68dba9cc313c40a589109c9319cc34185ed0f5319cc32c85df0d2d1aee32e85e70ce61a5c3f686bb0f52398472485f31c53246448b825f035e38a2730c72508e60f3c1f189170a0214fa72fc25f0c051c960d681af1cce245a35ec67f06660d8c1bc88f1066e179c32e8e5f120219cc33f86970fce1fbc36186bd0fb21c94730891109e2243c732891d06aa22c40f7825b049e06b40d789171cd314242f98e6787c619ac2a84e659c961a1c34486430b7a16bc2dd89151162246447e85070bde36c62088db09cc719144844e618836137a72fc67f09e613d44888135121d39762f68688829b107c210867f103a20640a680250936137272dc1df03b214a272bc6c30f5e163272ac58d0fb21fa43d747898a1214340dd46bf8d7e1e22729c357123939462dd84e91c75392e27389089c7713cc3398e330d061f6436187810fce377a719c4f3081e179433986110c2a1a543d284d083e71f743c141b9903207cc0be81d903460d4c0dc81f29c43108427e414d811a053427ec41f004906e60da82c502fa20640ec81a30d8207f4283867f103a06ec0dc84fd0cda0a1c29083330a9602341d5813f0049386620b84130049379e34a87a59bce1e0a27ec67f037606e43368287066618fc16ac08d075e03a401241f3835a07cc16a81ed0b4e07f445885d90ce613f447e8e3306de1a6c7128d7889fb09742d985d90ce619fc23b840b0c061eec36187af0fce163430d82090d290b560f985d90ce61e944588e2111fa11dc2d8840b05aa244427984fd0d861eec3ec860304b2))) (q (q (ReplayFast.packedGroup 6 0x396e2838e5a9c3f00c470f4da583fa36923b3c5e50ecd04d633e81349c2719fc7094e0b83b2382a0ddc043037506f602181bc8383010c0e043e9808a0fa21f6c04507d90f9e02283e687cb01141f243eb808a0faa352c67b0d4915be33d856e837f010c0df41a58066069226fc67d09bd137633e84dc866b19fc19a44db8cfa136a270c67d09c1062628681888763142c1d840b1807e02c22a8c5090aa1043e020810e814b00bc05240fb806203ea294c5070a5114b6283852c8a9f14242a7454d8a1215322a5c5090a95068e01981a2835700cc0d541a78066069a0d4c03303510f1e01a83c6878b00d41e243cb806a0f2a1e4c03507910f3601a83cc865b19fc196432f8cfe0cba198c67f06610cce33f83329ba319c46e8452b8a0e14aa297c5070a5d1a4633c8690940319c45004d3b8cfa34ea3c4c0430f111ac63588010811302242d44e9b80a603bc37286c691cf097c12d88e69d33097c5094e9787d2142c1d6863e9d2b168c10182010c7e125624a84970049023e2d185a1011e3902749c0210032108a748c5b90322084a23ac28706f211d2500c6750ce62802677cd9f19de144c6c74e8187fe100c1d84bf1882211c25b5cb6b17e2115c5f747418e821d347404e8f9b521e6229ec5010bc6198429e4e8d83ea0dd4746453d835e14f2746c5e71ad319c46b44737906e13ac41d44fd89fa1cda722ce45049d1ca632185b509fe19c43cc87290fb2146c151849f0d153a2e32185b50d0b19c4342471b8f861c6a744c02f006a113a715c40f1b5d374e0fa8d708d0f19c43434dc983ea37226b4c6851c56374a6b1cd631ad11dae3e1876a9ac7144c6b14e8789e21a52742c7e50e960e5a741c4b50c7d336e0c88cda9d031fcc3d44e7f806200cc140834f058539f60f8833b1ae1336e32584ff0b72096c0f783450a2e084c3ce87d30e313346668839319b539b612d8e6c9cf709dc17b82d09cf3389c39e4deb9bd6189238fc7e90e3d2a960e28aa49cbb39740294e7780a6397404c4e7580ba01841344e738b3e08d2738c5eb0a9939be6f487449cdb07bc1274e6b86a608e23cfc7c30f3d1b263e886c900a539963b981750e861c0a730c79d0fa61f7a376c7d50dd91f263ee87c90c491b2e3658052936305d44d886f08dcb1f5c3724e5d9c8e1b1a70ac0d102011b4670a86d09ca70b4c3f6872f8fa61cba725c64b0f971f4c3e5862493cf1bec36cc7d50db126c63e886fe935326c44d489e6936313c427a89b092530da41b689289c8f1f5c3684e43821a0bba4d2c4f109e62692365c6cb01e21ee43734e3f84ce01c2447c1e704d11c363e8870c911b223444780709c7b36ac1cb4e35825201c24d4c4f3135138860f883430639386e6d786450afe1a0a6b0c31d1ac213626d9c67d09be13742ce8db29bcb34ec27085a9093612640ff8dd983f600926dec13b06a636f26dac28f051a38626b0c7410e9a1e2a3bec7d30ef933f62c68db510351f9e3a687408f571f0c3d547b58cee0dcc721469b84b6094a0a6c5ab19fa247c339814d11ea3684488869b123217142e385c30b8223f4458891d122a10340f884e909fe35843f087c30f6a179c2c6469b99fa247c0a688f50ce616ac34d87e70fd21f646ec869b0fce1fa43ec8e1b122a13fc3f787c30f6a33f448f85d91b4224440a688f50ce616ac206858d03e222c42e88de49c373684488814d11ea172c2e488fd1bcb24742748d608d3733f448f869b1b422444278890f09e624041b785950b1e1ea448b8d2387c611b234dccfd123e17640a688f50ce6348c1b4869a9a4733f448f814d11ea19cc2d587e70fd21f646918dd991fa174c2e78e3511620d0c48e4d238fde1f0c3da8cfd123e17646d08911029a23d433985ab081a348c48e85c90ba2245445884ff03e216326e9c7e70e6e1a5e33986970c3e0c6267eccfd1b4224426ddcde90fb136ce31986a49b4316542c9813d09bd36062c9858f1b0133f60a688f50b26163c67e86a9123a35843ec87e90e6e0cf40fa8d7111e236061bf856e9ae319dc1b28e429ac319dc2d586830d12190c1a189150b9a22c267ec14d11ea19dc2d585930b1e1aac3548919123a0cf427488fd0ba638d445883610fc21f6413081f10f861fa438d8737042a02440ae812b063a36cc1b18cfc9a77168431c84e08a770f4429d4cf38aaa17fa634c1e706252aee1a487db84b60e623d8c41108891ebe20280708f4f19fc36183331b460a341478e208de71f5437947818d5a2472399ce1b00a51b0e33f85a70402080c6d046bd82ea0c0c37f87d10e651ae62a3857289fb1b0c38a44e38f6a16320dac67f0c7a0a3414784fd09c505360da8911029a152633f814709be13742d3863d06690ca635c87da829b0d8c0da8911029a19fc1be814b06f2247c47886730bce374c3f386c30f761f64194891d0d5a137c48c841b082a097c48088fd0b62134e23b8602865306d4488814b0cfe137c26e85a7082a18f447e8333121216ec27583370d1109461438250836b134c48f81b5025619d40a6867f065207f41a98333066218bc1468287051e0d8c4788dd31bb2207440c891d0a9223f40518e190d5e171c22545498cea10342dd87a68653134c48f8675029a22c419488fd081a16fc35e891d09d2152419b86890fb21b0c3c08e3e8d7b103433a814d0d5a24642ec89091c7a) (ReplayFast.packedGroup 6 0x167422546f389961bca7c9c1170fb93e463a186ea9f1f0fd43644f8d80de09c27c5c5af0c8e0d1c3424f898b2a169c1194f878ba20bc6328869085d30bc431a82e8861f0a2c142830e9f0b0a0c144830e9eb703247ad4f8381ce18fa7c0c0d101e13dfe0c081a69efb14840d34f7b81de001c04a4009809e012c004800d012a3c8c0784f798a460f227bbc6df0f253dd604380b09ee71bbc37280f09ee3001c04b471183621c4c38446e98e221ba237bc0750ded3dbe72386da9edb17342d4821f0a513cae0778f2b02011bde0558f6d0db51bc606b813102021bc437b451f8a3e0f227b6ce47012d1bce03b809502621bcc36746979b5237a434b4f6b8e8e1d146e58da90d2d3da631d863105dd3d9e33b8f6509c61cf43f786969ecb186c3108f63957a3d866e683189ebf07840d34f5d9cce3ca247bc1e303491ebe01a87ae916723dc19d88b291870d1419c88c29eb701f40524f5988223b027a0c6490c96242279fcf3f1e812726246848913913d5e2bc8abc9eab398428a4f538c3e0c627a8c0b9016e322a7a7c125055a0c4a7a6c07901553d2e06280bb16f92f36014802d00562f327a4c5e703ea35a27a3c12505853d160f380a304d13d0e16d812106213d0619e88c09e7f0d2419d89689e7b03ac0124f3b83ea094a3f4c3fd0fd13ce60bc81929e6f08940d24f35819609a2456c349067a0d1c4564f33806a00bc2244f318c5e0cca797c5f3036e1542796c0ef1e571b943774f298be616a2793c72b05413c9614c8b349c4319147104f098b6e3c22791c6d50dcd3c8613c833906353c7e03282709e3b103421f4255835a0952169c2f704ee0b4a3f1c7f10fc638bc34c85790c221a0a78dc59f06693c662f9866b07c6152a78bc4070aed3c560c8864b0a2d3c4e1a087b69e23179c7174f0f8c8a1a1a786c28903753c2e05e80989e130ee428d4f0783420b0a709c34f1c253bce1a78ef29e0b399c2d44f038cd618fa780c4111a4717cc6914eff8ca6149a77ac6470b7a3bd277ec5530a793bee03e80249df316ec73b4ef7834214a277ac34b0d15198628086610f953bce140832e9a4317a46904ef18aa61532777c64513b13bb636486dc9dd709ec18d472d8e5a1892774c5530a5133ee0d78cfa9dcf096c1cb4ea786a63a9a772c22b0b513b8e0d08ee18b9a14ba76fc3510d213b760a387a69db710547604ed98ba23b5e1af86909dab0cec0f8831c9da712242504ed183fa0cb2767c7eb06521a0a766c5b50c861a0a765c1fd1c253b260cd82329d8f122c75d4ec5882a136a761c3a907893b062e980a3089536fe2de83490d0913466df84d10afe161434185ed0d293aee32284e70fa236fc26887eb1d753afe3a6876e9d7b36a42688ebb8b0a1a5275cc14706653ade2f686849d6b1dec3f14eb3874a0f92758c3b9094210e439387789d5f17c433283ff1d5b101c2a54eab83be3872754c1f309a10f0e2e583c30a4d38562e48e148f0b0ee43c24ea783fa0cca752c1eb0ae93a8e1a7833289ab39dc26a4d798b6e35e23c2c4e50f0a1e5a73bce2d0d1538862de868a8fa307cc19487d09c371ad436d4e158c9e149a6f9c41108d937b628a8de589421dec3d04ddf8b761a0a6edc5bb09d237246ebce2d0d05372624684e91b8710342684dad8916369e20784d08f0b12843bb87849b47124c26d4d79877214526b0c5b50d1512be3be84ae9a4307bc271446f8b3a11ba3f4c3a507d11e5e20687968fbb009c73b47d78cfa37923eac6771ac11f4e3388dd68fa319c470d47cf84ba376a2bec57d1bd91f363388dc28f8f19cc6d6453b8cbe14ea1edc5f307b51f0e0f38df28f8319fc6d147b989e6377a3dbc6771b911ece01c8e148f5b19dc710479d8ce2369a3cdc5dd1af1116e2e9845a86430dc419047978cea348218ec6770639145627f851481df00a40774195805606520cbc02b032d064e0158192877b00b41de43bb805a0eea1dfc02d077d02560138094812f009c04b4099804e0262081c0390205040601c8100820b00e408240ff807203fa055c037015506c601d81b081e700a407940f1805203c21eac03d07a90f5e01e83d687a700f41e943d9807a0f6234cc6730d311c5e3ee87168ee31f743cd47058fd21c121d1c7e907451b1e3f486c68eaf1ee43ab470f8f721c3a36ac7b90da91b7e3dc86de8ec31ee43b840118fa200423aac7d10ea91bc63e886f08e9b1f443b0472d8e9a1cb238ec74d0e391dee3cb877a8ed31e5c3b444e38f86138a0bdc7c302f51e563e187c08e571f4c39547778fa61dda3adc7d30f391d0e3a1875a8ee71d0c3b947638e861d8a3c7c7950f591c463ca87108d6b1f5c35a478d8fae1e323a9c7d70ea51bd63eb86f48d631f54358474f8faa1e3a389c7d50e2518963e786248e0f1f3431247058f8e18922c6c7b70b191b363d9858c87471d3c1d1417b8e0e05ea363c70502f5014e36680528d8b1b1c02946b78d8a014a008c6b700211ad635a80109d430ee42db8649087e024411c8e9f8316146a714c6731c510c6633b8318863719dc18d431f8cee0c7a341c6710d051a2e338868a8d1319c4344469d8ce61a7226ac67509a9136633a84d889a319d426844d78cea135a28bc4ff0a2d146627f85188a3713fc28d4e818a163a02738c5091ce133fe2e98cfe9d1317147444dbd8cfe36f274ec1d91c39)) (q (ReplayFast.packedGroup 6 0x13c61f83f31881061e2c7859f0465026e0c382048117023404585a8809f41d42238443074a0fbc62083fb188a147c2a290b3008a00d452a8a531fea013c5d9812701be03ec050809f0f5e009481e8fae809f30141f78ff518820e94223844308820fec622851f0a8a42cc60a8045006a29545298565096a18fc0278299186240f40948f85061e37dc04d8024809f143c62083fb188a013c02885410a8e40fc0cb8c2302ee396c0dd4547809e012c38590848a83011452a8a530a8e150461180810b5240fc0c3870f004a1b9c06780ee8acb0fbc7fa83fb188a41e43f4903b186215842b2839304e230a2223c3a507de31041fd8c450a3e1514022803514aa294c7ca8f99088e37f420b84b50c7e058409380df01f642d61418024a1670e9462083fb1ef23112858c5ef082217142d44e0185060a1473341439d4e38040a1813f1c813b4e2758ed2a15f09846df86b30c0542b612f85fe8c331774129458d8c3618642c650ab941640062e49000a153165c34850a78fe638ba775c7eb1b963baa223c4470896172c7fa4fad8b5a3eb2852c62f05d9428e2f5854aa14306446664f7381a23dca84fc3f70742115482f4f8182263e0282ed05b08aa4172704c46f0fd241d470485f308e142761e29075074e11b26feceb3074a37f2837ce4720dd3e0e2e0852881070f9404183e881d303a47c1509b886a426603a80b5012d425e2e58528a12b087c2d4509388aa0f4a848c02d07ee1cca847c3ff00e142360629088a117132c68e501ba036025a3b1c76300a5422639990878e0205d211dc6dd1e9908c611885970475421637e8174a10712a42625081893e41b283fc5230ae53fb67f68174a0fb10141e4507b83463fe40d35079825241de20384c4a0eb0e941fe83c49eef02ec22c84cb01563ddc27c5073818210c404b507183be0baa837c077012d41b608c9062a0d7199c827505d8ede1db43a68e4720ba0f4e1f983d2a06b04544d881009ee7044c7b99034a0d3116437b506782520c42832c3ff07c9418e0688aaaa0c310bc1dd505f895a0f4a82ec00b012d3e3e01e8f8e8567060414842a585660a9431f505b87e611542404f7b9c8e3dea82cc437012d415e0f58572854f03ec15382b50c7d41561d287e907ca020e2f9854c8103020404185a8a0a711640554f79880a3de27f4c1d91fd1414622b80aa8d9700a4365475f87e20e841e983bb0ea61d7a827c5f50d49413619c83670f6d412e1bf8e1ca0930da40f886969c7b19741b682f71c7a2af27c3c35b1f0d0ea61d483ca88d711a423585a89f3b034c24f8f9c8433034c14c80ee842308442c08218a08f148416250458046007c1e4806d01f5410e03480670792008c0d35041822a035c4d880fea07f07140bc8196a07b07ac0f18528a077019403484c4958317142264aab82ea385c0784aa7954e2aac1c98ac0954f0e3c1c88aa6a07302147204a35816e28d276bc5d10c563b5a81bc113206b034407f502b8a12407c1dc8995154b15544c94a97a0562bdc1fb8b08950b2a145528a969e730a6c79c50338c1a15b2818c033005e08e2817c0bd205b01dc04a4f5f8a0e14347af4f4786163d1c1884a8583a2072c542502b87f60fe45785027a04e1b12814c0bd018a289a7bdc6e51ef5409e37280f2a04b1b2436e80aaa04701f4058502180da01bc189501f8a0e14244ec901d939a15544e9501b8da205d2805c5070a1a402a80cc51314f1405e08a8100a02b101c2b95013815a11c2808c5070a1a07940d34ded8b6e0ee46f6500f8a0e142c1e4500d85ea0e5a802c03120090c6e3f58dcb06351d061ba87410f6d402e0f181a6a013192c289829ea00f076c0dd500581b601fc720500386be400632786909fff05140a080249ffb17d42b74ef78ca63bda35cc4010d7106160c282909ff70b147f48ff98b9a149a7fbc1230976043a35cc1df0d713fd61d283c89fe7048c25d8ff187fe13127f7c41b08e13fb637e86e501dd3fae0ee81bc9c3f047c70f4fe982fa068a755c5511d56152a7f3c52f03ca149a7f2c59f0b2e15ac3074fe38b960f042974fdf8ba608e20a5c14b036b06d47ef4fe1882a137a7efc14b0d860cd20dac63d03693f761bd856e9d77122c2798eba9df3197455e46f983c606aa36fc6df0df137266e484e91df114ee280853a9fb736fc359877e9fb334a41c28d1c994f322c6538387193506d6270842103693a1e32d8e869faf0ca43424dff8a1237fa7eac3b30a293f4e3f387f315793f462aa85d70efd3f3e0f082689f9b2af42c383189f9709841094fc9850e0cb23bfc5b30efd3f1e21682149f8b395c38a470789c61c1a7e1c79f0f0d3f063b487a09f7f07940d54fbd8bb23eee1b48f669cdf39bc1cb4fb98cf619a47dbc27f0c7d3ed60f883188ee31dc43de4fb39b522af27d8c28501ee0afa7d7c28305793eb62aa85149f57191c1a086849f53381434a4e9f87663a7a7d3c13b1d4d3bde2e68ef69f4b0dfc0874fa38532064a794c3e907ca382479440e5821e038e07280e30c7d1b863b186e0889f113c2ca84469f43031473284809f3f0a3410083329f3b0fc41d080f11f220eea6fec3c9078a172c6fe4f9b8dda03fa35bc02701821ada2a2c54509720fa27ccc5970b4e112a239c6530a5d11be23784729f2f17c4352492b86de0d9c1b5892a9e3f01ac78f4f958b1e) (ReplayFast.packedGroup 6 0x28c7ca511f8be219942a6511d8d5225a288dc1ed09c5446606d80faa22f387c0ac511588060f12821c4e52085281e71a8a06a22702740ae4e4d89ca1034726510d8b2a169c11c4a078a0e17347718a0722194446019802f0461443e238840909c5442e21486028a5311cc8858528a21b3b8c77b910b880a0f12783c4110895356e3298f0696b3356c2188b58a21316543074c6389ca318a883c0cd04d144162f7860e80cb01ac03282688bb7176c35591038d5a286287fc0cd0149393672690428f4f16fc2714311869e0a0487f813b0666165c2cf888f02b603e418881eb0c1d1c660cd82388bb71c642ed87a6a203053c15882308bb70df42ed4c65814605822edcdbd0bb5239e1a68eca8bb71aa44738c6489a7176c2694c658276319287fc06700ca0c42632c37d18c943f648e82f71291319613586a90a9227f46328d268887137426f863d0b4e0cca220c441088616a2632c37d1a52132c63247a78f4e344c3574c638c920ee463190438916410a845c79f0e4e3a82821c40d09ad3f2669f8d09072232527e1c45b03c230c41389043089d344e0fe83550ba21a44317813b066534463b885fe98c73f0c28d47a78f4e1aba503c3a70b51246e2c787a38b3a111238ec7a30e3a42fa1e5c3a707951e9e7e4826b0f4d23a60f383108f4f04ec3d3481f93fe13944cc47a786ae43f41ab88e911da0d1448d881f104209843d389130e4a0c2c50b8c611a22132c68948e986ae3e7c0d488ed18c6246c503819111d23332631c26118c6346c66690ff103e20843d3908b122543fe0c88a0aa1fb0a0432890a9a1520cca87dc5dd0bfd3f267e490010d5d43e60cf8024a1e30e9c1e250ed80a61dcc24050eb8bfe084c2a9818b0a5123a612d825f11d13f261ab86ae942f247c17b894a8e331c6450b86a91f91285e38c8a16a143049c07d43e1808a0f840124ead868a428250bc36321ea0a1c8784a0d80de13124a6c4c51fe23ab238cc35721d60d4c1ab8a1721da0d3c4778a0d12420dac38c894ca1ef16b42aa8fd10ee23c5238cc1910b5a192485f87190eb604ec28d90e107660ee42cb85a7088a266a876d0e921d90ebe1d7849ca1eb0dac4a550f393fe26ec27789f0a1d30d5c8004fe79fce15d42934fc986c61abc7e490e8a1e304ec1974fc99f92167c2b750ef8b660852838c44f089600d470c4ea58cea122c3e44dc18a5214bc2028dc11d4a41c2876c6af21d74394874c36b1291439e18882c0a1cb3f742cf90e38276438614383790669437e32d89be9d530db477c47319d0e12342788ea90fd50b46168824f1c4e1cc2764c1fb1d9143762a985fe9c8b178c12f8e44a1b702b423750d98146057286bc65d1269145e2da86430a2d41fe07e816c9fff177483f449b8b8e028c22d844b0336386224cc41f1ffe137426f849b08431084012441f8932107c26d50d5882a028c2e9844ca1a700cc030803100be0c4415d4f479e8e0af27d7c025008a3eba24bc66d021a0f8c69184bf1e5e125c73350d18702433e09d90cd85023a9a74fc0a31f32113c74f845aa19703dc0ad50c98bde11c2863c5c703fa08ca862c64313b939160d78e450a79430e7cf8ea7034942e619c85ad217213f47da50c18bb20d141308e3ca17f0d1412d81ef1d2142f617b83651a7d42ee19e81f51d1636ec6b850b9832207c47e550b7867a1a143ec8de906d219746b885871d6d42d675b8e5b8fb2161c72d50b388020f92679c25f19e542be2f1855520fd42b62498ec489ab103427484d49f8b09740f78fc50429417638e87e49d6f3adc55e4f139f5636ec789453d8aaa14f27dac279067e3ed27aec5091eb936de3398db69d9f16bc76741458b5e0512153c0c120b9049609282a6955704645554f6d8a0e3db274ac67f1d293a5e0228e969fa719747e94e3586b238d2834c0bd20d13b4e3228ed2a10b16bc857507f8b5e42b2824c33b209140d606b90349eef01e47bb5055822a05d27b2c5831ec93cfe3408f3e8f0b19243c247cf8bba1f3a7d7c5f11f5d3be62ec8ef8861f046c187421982360862828c0bb20a1414e05d9052a0470ff482a4f39838a3ce2801c11901e11bde05a86f69f47073c7d147d189ce1f421d1c503074505ee282817a8d8f14143634c31819a30c225ec1230979294e0f28a52896b079425a42f186ba0bc27bec1e51ef917862e490028a77178429d4f2f8cda3cba79bc1e11e6d3d4605d8f509e97031c7a547b382261eca190c67706413fd61fe8ff4a01f03248114ffd86fe3ff27f1c403201d3e5e3328f969dc7194c7714eb387fa3aca74ec17d1d39382e0198e0a9fa70dcc7e987b49f5f19947554db78a0236dc3d44e6f8672097c7374f85868e097c7428f8a9eeb0dec7e44ecf9d9e3be26ecc28521691f5e70c8db5027e0cca0a2ceb71df105060518507082a1f5c22685a9028205141e08dd89cdf0d9c737904c9dff1f9c3f286869cb737a418c43c38ad20f0a71ac6530342116c7f181ff03f6009414280f7058537f63d2869c988b15e42c08f62987f19b42a84c3d83ce38d2618c1e1044a09ca0d1c1e1034512f625e810e98530f1484b83c894ab173c3484a53880a41fa2b2c1a31dfe06922a3c1cb0a2605e40ca4545819602c47ba80888a8317bc307851f8b2a11c225ac523034d111e2e3860e809f013c61e83f718810c3e14c80f2809f)))) (q (q (ReplayFast.packedGroup 6 0x19147ee88e51b7e1f7c1a4837d038215244fd41c18c8a19c42458f97128a283c33082771232384c1a7820103820dac67d42cf86a6110a12ac40d087907de03d86451c7209547cb89650bae07dc4608f3f04c236fc84287e10e36389c16789270cd215bc827858f0b3a254c0f7847721de253c048844a859f23047cb879b12c907de71c81f71f2e25942eb85af0c8a1eac34187e10f2a0b3c1cd89270cd2413c4a9825f0c0611dc29e42cf9f2e25942eb848709123b144ae894f20d6254c23b8e5e84ab01ec71c82fb0d461a841b1807b1c72191412a88c11b7e0b3c3f042558d461a8403d81f71c7216bc32287ab0d061f843ca8e27058e0d8c2d7825f0bba3ffc30185531f0a0bdc47a82fd1dee25944b082550a9a152c0538e9d1fea3fbc4a9845919dd3e163f087951ffe154c12f87e50e963e141cb88f5066e0bf44b2813d0a96056c09a8fc5824e3fc23d5c4eb0a7b3b6c4a741f79c7216bc322895f09ce122c34187e10fb2389c62f81f71f2e259429e8927073623043cdc36b21d514f6334904f12a6103c6d384d709de04ac5aa895c873716bc34187e10fbe19c44b2866104ee23d417ec7950f563ffc29e85531dee25820fbce3903ee0bee1bf892683ef1a8c35083630c8a16bc4af84e70d061f840fb88c1059f389c3cd82cf035e25920fbc6a30d42257c1b186450b5e139c34187d918be1f843ca87ab1c4e210c423825f0bba3ffc301855307f60e6c17b82fb05fa23d477b89610a7a259412a854d017606b4364824f0dba162c0fb80ab08b236ba1cdc6450b5e139c34187e10f2a3ffc2a9825f0bba180c16387e50e961f6462f87df0eee1eac713848b072e0e6c7c28337018a23d477b89610a7a25942a681ad1d3a093c0f6858b08b6135c4a788bf0772129a71cce3906fa152271ccfdd06fa440c7f685af217a1f643f087950e3643947cb85dd0b5e19c47e28e38a20709ac1b585af217a1f847138f972206236c87589f8a2070dac12f84e71a4d43ae0d7879aa17b19143418dbf09ce236a855c3531db9406e19b84429fdb439449d4fdd86fa36f27e2c5af04be17747cb8671116e250c1a48fd103de14044a08e5721de172c204840f012224bc22485f520d61fa42364e39916e24b44a181ef081a38e27e1c17d03753f061a78edc9e5b17342954f1d828e04d2221c14708853c6e05589e793ce05d270bc1151f41346e03b80bd2035281e79680fe917f034c08c8fec917b385c0ba48b9805200b425348a58ede1d541de42558be219947cb854d06c6095240fc8bd117e3c6445c47c58b9614aa1d4c28706f63c6c7ee407b80f6440c1d446bd839e047405e86bc8bb704741fd8fa08753176c03d896b103e247c50a83a91432173c3e28a0711da07c42d9833906ce177482690b90e7a282c38d87950c9e43aa3e2c25904c21f14476481f80f628541d4875b14310ea62ed807b12d60ea44cc825f123e0ce42d888a511420d9c40f4d118836137a40fc5dd1cde413417f83010e7a37a471387950e8a3cec3018399017611f484446bb8c9216c46888d7882af129c69480ed0122055a1d4c25f0bb601ec4b58f1d06ba42ac7c38999200213fc1dc88ed03e20cec4cc867704d6346c40f85dd0b6204f426e84df075210246978fc51cae10d435d45f98772192427f840d09ca16c43cf872709c635e42fc84389e3b01ec3574efd81da128a778c36703ea0c721e1c65307853a661d98091089d391637b82148f7f0d643df4e398a02395a6e0cfc11a5136ce09e84dc9b07124c31f4d2989ca3c725aac10d02dd0a2e1458024940f0d7c2f080a30f8a3e647e1454f8cda153a3e2c35f0f7f18542d38ec08eb7173c1784749876603b42534723871a0e4c652472196ae10bc5aa471f80d615da378c71b0429197e09e8fe088bf05bc0b88e1f06433d6c0ac407b8bb61aa4355807b08be0d844b48a13123a23ac19c826106420dfc13583671a2d180619c90bc88bf25a450988eb067607c4130845f0cd20dfc7fe827f0ade26e413585d506ce44946948ed5025605bc6d9810d13fa13bc4f7445f91d625a44a483651cfa1cf4713879b035e28442f88665059f177471387950f360b3c3bf407b8d561aa42ed807b12d219dc509891d0c9a09e4190837f0ade3e5c74c85d514220d9c0fa8e6f209a140417a873d0e76389c12781ad05d204344f784890cbe1f2a190c91d21fa39ba03dc6ab0d52447433b8a1300f619a41bf8ffd1b0215bc7cb89b91d3217545088dc106ce07d42808a090ada16b42aa8cf31b061ef43dd830d0e3e117c129407b92920d94509889b113e19ec74c81f51c7228442f8866500f63b8c5038e3503f641d4755407b8bba07d41b28a090b5a01ec6b8873d05a3389c3ca824f0bfe0b3e0d68ef080f728242d684ff0bba07d41b28677066e0b3c2a9854d0a9606b47fa824f00f61c84300838f1b960c343e283210c0604ac86c89970772109c658407b8a9a06b40fa836504f601ec4f7866305a10b3e2d686490bba17fc3df87bd0eb6372c28a8321077204ac86c899680f712a40fa836504f619dc2a68f19035a26e412787230e42389c3978dcb061a1d24167832100f6103c1cd81150de138e62ee81af1c8a093c50487231dee38e477e51279fe611ba6e0c27f0ca606846e051258e7a37a47138745049e0e5c0d682f505d5448e09e8db2a243) (q (ReplayFast.packedGroup 6 0x3d966e5862106193bfe0a383330b4e138277ec03300620b0a779c5e508163d9a765c5bd216d1e6e349879a9d570f8c33585f31d553b1e1b78db49d47177c6db4ea18bce379a72fc12b2085390e393879f09fe16dc88d8ea09bcf379c3cb4e398ac23c62312c6730c49384e62290b69bdf0d5c0dc445d8b6611724a5c6771b96252a6eec4f11d8d36d62f38abc9b4f3ecc3ec4d71868a1f1a6adc7a51b4d1cee39d8d5a8c4b34ec31287cb0fce356e3f68fcc9a7716247b24b0382e605bc57dc08501611ede77f87b6957716f41a48eb6946f403c0b64a0783b609a24ddc357028e37724c3c0691f191b0e0a386c2929718843e446678ac2183a137c66704dd23862e28f0688931044224414386b20a040fe814308b6066c3eb48b586fe15ba453c0d10226281a1f0c3e11d5520860688a068f5707f47ba47858be2152a3a4c25f21f50f3620183cc8de3097c2ee86028d7b00d4019852e8a5343e4294454586fa198a0e0c48b0f09024e1bf810d02e501ee03d864503821aac04985450b8a10542258091014623b4340c3490d01151604981c10d5601ec4cc854512d60cf432285bb09d61a0c3ec8de90fc219c41b381f51de218840958d110d7a26ea2a2c07b03821aac04986f111da0d2432289990b7613ac34187e11146229c33e8671028e3b7469d8d11069e247c4cc89bb08161c6c12d81ef1a4242fc1098ab51416062c30586070c1a15142958b03146e41d422b8afa8de3228c45390aa8d7b17a429e46818b7a36fc12d81ef0de21f82049c1c10d5627fc0e0874900f6024c19e83150d56191434084e70d0e1f7c3ec872b1bd23bc409586bd123e1eac13c836111da328c0ad8fb5071203b415046bd85260704355807b0126191419e84e70d0e1f646f487490b8a20846b888ed0b7a39f435e47ab8c8a0cf427386870fbe1ddc24580a30f56113a3a4c1c10d561d244ff480f8cda0baa3a4c07b0c8a024c19e81c10d5615f434387d91bd222d440782c700f61914049833d03821aac2be86870fb2317c3ef87770fc21c9c149827f133216ec821812b0e9223b435ec1f10fca1d2c3f0871b067a0d9c12d8abb0d7a0e5a3a4c48b0b8e0d643a48157141522fe3378e428e93068423987491ab522d6826891e901f070403d864501260cf4355857d0d0e1f646f48dd31295024e0e086ab012627fa188c37902762d52049c09303821aac4b540938622024a392c66f1d290c46245807b09ce07042e286ab0c8a0c4439288b50d0e1f7c410877721c2169c40748b5866e22d40fe854290431f6462f87df0eee122c27386450256135c204880f888a1eae1d984a08e4b0c44251c34f03710c460e0807b09ce1aac188830b142e128c6a28353117e191427386870fca1d2c50b87ab072d128e7448337068e22d4410845f83fa1854760845b04ca36d43eb819d0276430a188c07b0c8a139c0e086ab09461a1c3f0871b069e1e6c74485c5027623fc22f81ed1f3216f41888091194635141c9821489471e6c74485c5069204ec22fc80f069e122c273864511fe3e7c2d38203088a056c1d980ed01ee129c012877707821f7c76688e081270704355899903821aac4ff81c10d5625ac03d81c10d5615f4392809300f619142dd86830fb2317c821812b050e07043558ea709460d8c22f44a3850e19142dd86830fb2317c821812b1d4e22d424587e50e961f7c3bb87e10e3623b448f81ef04b6084c1cb829909451c960e086ab1332070435589ff00f60704355857d012625ac32285bb0d061f6462f834f208604ac3924093812622fe0e086ab21e9198e09d8ef281270704355809300f615f41cd81c10d5625ac0e086ab142e0c2c03d86450d0e1f943a5839703821aac33187ab84b623b2331c3531a890e6e1a3891e81270704355896b03821aac4cc807b03821aac2be839b069e0a0409d90cd11fe0c440f685bb0c8a1a1c3f2874b0fb2317c3ef87770fc21c6c14989ff11da122c821825b1576084c10a818b01260af445f8653094e0ee4505439b80f6070435587ab00f60d240e086ab0afa19142dd86830fb2317c1cd90cd11d90e6e0959043073515f627584e7130d0d9619e867106ca09ec331857d1bde1a120a5c3790295378e0b8816f1c3e403c0ac4d7186b2436267dc5f30a9533be08e8d1a8c43162431083188d9f1ac436746bd842a1af410949138a260ef247fc2811d4523761fd86c8916b0d1c1a488b48f5b0fec24047ab868e0d2447f88c90f37434447341578772055a39acefd02b5070603d81c10f0519861cb839907f6075c062811d21110e6e19b83470692244c46e90d11d95070603d81c107360d9c19e86450cc21a1c3f087d91bd21cd44fd833d0ce207d47788319025618847f089950b76137c204841b09c617a44db47359bd2317c19e81f51de235c4095894506fe3ff45aa89b713da13bc6d646618c8a13ac273899513f63f8476d812b11ca1eb42ebcdbb1b7d14f620584e2887b17a4271439b80f607041b3839a86071cd4181439b8736191419e85af0d0a1f646f487e11c4e0dfc2b785d504be3bc479d812b1bc50e6e322833d0b5e1a143f08e270f2a1f646f487e50e9616bc19e81f504be3c4c2ee8f3b1ffe093c6b88399072e180c01b80b7039620c408e830307f61cd217ec043008a154217dc5a7046907de1319034838301ec0fb896721ca) (ReplayFast.packedGroup 6 0x18b476289fd009e179c2c58a0b08be19041ac88eb0b72171434b8f670f321c542078fd51371013e02786510bce162c4ee8a0b08be03f430586970f321dd4157818b05720784784899718ca441c0b042af8ca227743168db313fa122c44d889f08be190431782bb01da03dc12b8997055e0ecc25242af888a113c2d38e19019a028c503818884af122c1dc84e5094d03f632885e70b16282c31680fd0b5617147b38997081a44da07ec58b0ca2179c34b879913ba282c22f80fd132e16dc7798d791372154c88240fd8b1619442f386970e2a1e64505845f0c8218b476289fd0f7e23ac2dc8fd51ece103c4dc404f81fa0b6c16c8305058e106c0278651056a0abc2f3858b0ce6277422f84ff052618b46d9825713fa23ac2dc825b0962044c08a8bbe896320845f48bbf17aa03140ba82691e6a410437e80cd16d239347239099163d013e32886270c5a18ac31482a5055e227444c8c23182a013c0e284b11882423460244b1855e0ad45d981191809106e328833b11d6095e15a82af0ca2179c2c5867313ba117c27f86410c5a36cc4fe8c65132e16dc72684e5081a1b3472b812b0eee1d940ab40fd858e18bc316862b0c52189c07e82ed05e60abc15a82a5035a19444ee845f0ca60a4c12b841b1fea1ae43ea833b11d6319425889970772311a258c4b1022604545e047d59ac6337a258c6510b162774505845f052618b46d989fd091612c44cb85c518ca23ac22287b102b60cec20489b9025613cc3ea44b1877207045f684f11e55106e62488a717dd095e32885e70b16282c14983cf0962095c71387ef16d627bc32d91030d3a26e427885ef08da106c4fe4b6b8c5a189c25f44b1879e029c23789b908ae2dac4538c4a81fb19442f389dd0c5a03f408689ef0cb612246fe869d0fda1df42584dfd89e213d44fe8dd5137137ae2798e288b1719442c581ef11d5370626c865d1bf9239e1dc8dc11e11162e3288deb13fa277444d889f03ea25a42c584e50286265a2c5c65122b6252432e81f512d2433409588e706c60d3450585c713ba37ac4fe848b0b16161c0f6867308be18ac31484d71ab63ae43c3515b8ca207d44b4837911cd3ae672189b92162265a6f5c65103ea25a41a7865103ea25a431781ed1d711ed6339827b1bd61ed28aac62d1b6544de6d989fca15f2204441833d0692257c0a188da9417282c34990ae9bbb196c6ee50bb8bb238ba39cc1f5067a097c745873904a51ace3598dde9ddb097c2ee86710b5a13fc19e836703ea3a2c3f087d90fca389c3ca84e31bd21d2c6be8f3b0de21d2477883970732072c05d84530ab63d3408e8eec9417282c857c6510d5d282e22f865100f627744ec8a0b0a8a255a505c33d21763a2c49a87e106fe1e547cb90af13a5055e245815688bf194c22f807b1399117e3298a0b12c2117c25189409417194c1b49155067a2734320862d0bce07d434b87d922b5117e3299155226e117c1a490cf11bd117e32989cd08be222e349807a88bf44dc3298887111627348aa864114160db40a28a0522be1f647c6834f1b7e263422f88dea2bf36a429f515d8cba384a89bc65322aa258419e91370ca627348aa86410c5a456e7c68687131a139c76289f68287174c0a15159880207942bb5121a08638b67168f8c828744840a1515787ba12fa34ac5e509e61a528a5c40f2295455632986511411454e3f087951ffd45462aa8a08a29f17d4236514d87fe0fa2791cf231f011ace35986f0a29717943984ddb89e2376a2f6c5ed1f191b0e36187c0a293145c7308ecc9fab16e420888e10bde3f546f0c0911bc140be72e902ea28f1e5439e514581a21b2a2ebc5d71cf944e620684e286cb12341b24eff86ae3bfa489c3f91225199e2e08666a207196c88144938cfa124a784c6491e113e363228f8c889317142244d798c9235e2862c64921893c562dc8f148f830d5c0a383330c5e44e43e051439bee01c401f846ea2830464365513f9606032c0b947858cca1e1289ec5f10cca3a742a6513b8b921af289cc5950d2144de6dd8dd2a26b04f40b64f2b81a23caa899cdcb226307d418c44d38b62134a897c12b0e694476335911ca25b07ec70e43c7874a0f1a333c5eb0ccd3f5630784450aa63f52782c5ef1e0914f62dd853ca25713fc2db911b8cee179c0fa84e29ab7446c2798d5a883b3d6c87f841d08e144a66a48d4b086a2d4a892c477134144761f184bea2371794279869ca207179427a869ca1f7049c0ac4e1384f60dcc70950f98562058287ac0db2141105e70f816c821304dc084816e813f027c20b844aa1cb172c70c90e5004943ae08f810ea1cb0f0422250e183fa09a2294c5c10ca614a2868cc451d6d15ee245857a9eaf07d46d344938a12124a793c67f066618ec8584da7863236ec345457b89ce3d5c2bd85831b4e1a0a0a2c5d902893c0e79387de8927124c78150c3882a295431684daa17b07c47e950b7827a344285ac5d91d9d42160fa8fec9fdf0a3c19747a788161e9a7abc6710f921f2c3f587df1ead33ee3368cfa9ec70dd42f381f51ec53fb62f4840b1cad10f6207843c895f12bc3f642378b3e08da7e6c5c10a4d3d5e7ab86828843107c21084da9c5709e462290b51f55375e6eb8e2a8f6f0d043db4fb3828e3a9a7c6c4eb1bbd0a2e144828a9f0b04f409a4f75a0921c52294c6bd0a51))) (q (q (ReplayFast.packedGroup 6 0x142c04280db004935a60b480ea9ac7142428681df0379348e57c8b090a722a82690c5090a1a3faa546caef0a262a32536ca6d15053476283850d1759312e512843515e131260668227111d298e19e896a94c3141c284903294bf2984531839314bd311e03d88d6813b18e42d1863b0b221434285823502aa02740a98f3c988b141c286803303c238fc0d24c3f8a12142c25d83e898471424286900694db40645364c0584f20d0414f44018a12142c20049cb9386268c27789ca954f2a9c53b8a73071a29c25f7c5070a1a088c5d6c1e103492da653c8a2514ce02f408c902e96bb001c801451f81c240e223ac58f0a3d094602f847506f209440ee84a306252d16781868a942b189c31689b6941f36645d684571b2928162f8866505f927ee02b805b098927b61ff846c855f16f4157479d87fe3fdc25d802107c9186e5a28b5d16ae0b640ee8e1c89c707bc2de836f0bce19cc274840d0f3a1f843ec84e31b52186c6da469b83de1a6a4ecc25b1c7926de0208045097d02ae70d80aa932b051c688496780ea3c6a4a2c4351233116437b48e5808a423a3c1c5a70b2e3cca39fc0cd1f31178e2e886908ac70da47da44fda09a13f485f4185830a2fba127c5e3049d0d0e1a181f106ea06be2f38b68830b1a4c357873f025606bc4b383690ac61fac6e589d9030a1d6c48c8fb511ca13761af90d8830b158c3f581f30fde1e7c0d7896709ba27ec33a8995081a1e0c4db879709ca13c44f68185141e177c4a288e506be17442f08e43140925162ef81f10b7e36da3c1c4f30f2e27620c2c995035e3c644ec81850aa635e45024563835e13744fd87a91e22283c27884f313da26dc3358f010be60f8c78c855103be06142608576830b17cc33583e30aa23c6433c864f0b9217842b182f1030a3fa4761852e8e7f06bc4b3836909ba27ec3c1873f0fce1afc3f987a91e22283c27884f313da26dc7808995208627623c1c3691e423b5450a41af835e30146f786ae835f2fbc3c18a13128a0ddc2f3865d09ba27ec29f87ef0fda389c3978c4713da311427989b7184626547808a0f035e39b473d8a14984714fc3f581f30fde179c33a840d1846239412d81ef0b7e30fc271900109fe2812611cc231cbe2762623c4dd13f613c4622cd130bce2394135825b187e34741a2891918831efc2cb82f0987f0cdc1a88e3d1231308e2e8835503fa3cc434847838d261e0a5e0c4e91bbd28564728f87123113766028a15027a137c09a84dd1fc234442ca85a713da27643168995136e1d9c3f583291f1a284c348835f11ca0d743e0891912ce0da45e04c1585d605941774c058d262fbe03d89d88e770a8c395873a97db09e43238da697d3122432d86248d6711dc35941b7836e30fa5e0cfb51b9a440a0c2c5090cd60f8c2f9911d0c7e154408680e303092ece27f85b51caa3a2a3a4d04d228e1d222b9c5090a0e15ca12ac5bb09d209525b5d15f0fb12da66b48b690c2e3d825b4cabd0c2235a21b9c3731df12c7e2d786848f1716dc32184e90d15125e35f87f10f161f9c24b43718aa215341d590b2849f0dc46e981af1cf2093a505c28d04020cd2503c7eb0c9a3a924bec68f1dd217fa268c48d09e2196c268489d80fe0092424c67d1b0520860f8833b0631206e1b487e3988a434472d86848fab013c019803105811efe09d88fe8f6b013c03080330062017c87347399c1615448ac854c8e3f36ec89846238c461362200c40107cd159e27f85668e0f19dc842417f82fe0812366c5dd1dda00dc39c46b987723e3475a8ed28d330ddc85a46538bde11b2328c56d080e17cc38f894c8c53317c75e4587a24a25f22b3c5b91a41126e1ee846c892f0da415c445f8bce206a20dc4110bde171424d42af83de0c32027c45f009e16d43208587055e1fbc3f5879f06523a2c7668dbf066e139c07e8e9f11a50abe2c3804f055e106c22f85b50ace255c6ee84e712ba38ec4a98849108a0dbc29f87a9124e125c4b2410ba23a0f8c6918f2f0216399a305c4e71b5e1afc3f145678b0e0abc1b78ec70bce14fc3d48e2f0cb613cc2b384a3125d159e50584a31066250c49c83e31e32130c26090db0ace450a2c3d155055e106c4af804f08be271c2c387d91b52128c2c5c53f1275161e7458f8d215e2612157c2af0a85106e157841b0a8701ec4ef441b809e0cf422f85b50c823a3215cce2f0d32161c7a942af8d56282a07ec4e709d225ea027c6511416013c3558a18809f1944027837706ea25242518968809f194415789fd009e25a42f3858b13ba282c22f86530c560ae44dc85ef083603f42e284b18822126e2368ff5088903f632889dd0916179c2c5867308be13fc32089970772139420684e301f9106e2db85b9132e36c447542b9891619cc27f84f3081e0ae427185b911d607f4866834d0a8604ac6e08948857313cc3f7869d0cba128c4a442af8ca2013c4b4889b113e3f02027c6510bce162c33989dd08be13fc320862d009e252432e827b055e265c2db8db313fa122c2068706855f19742c5865113ba226c44f8a0b08be13fc320862d1d8a27f424587b5066e0cec15a88ea809f194444d889f1416013c19b833b11d60abc15ac0a321b23e6409b849a855f194431682ae809f1944316804f055f44dc32889dd08be265c1dc864109161394206912b01fb1de4250404f8ca2) (ReplayFast.packedGroup 6 0x64c79b8a7d088a02ec2178a2d00fa03dc16d898f02f229b216dca77068e23ec27388f88327011c0c942cd808e0b3451680bb14f90b36024802f0c7218ec01f807d041e03aa0c9ca71018e29f203ec02f0a1a142c0c94049809203040238a7c8093287c023d0290fba0314059800507660c5c6e0803f00fa308c56e8aa1008e0b6c024816905990b6e28685071e6e2a4400283b30b4216448028a471e72081c22280a4809303143ee80050a1a141c79b8a910092144c5848317007e00bc03e8e41016618e431d817901d50b361c28aea82f307a401782db024e37da023c0c5000a14343ee85071e6e2a44024851316120c5c6118aa1007e00bc03e8e41019e0ecc6e080470a121c2438786e702f229647cd82c705961f0c566417995ba00bc1664049818a14343ee85071e6e2a4418b8c23154200fc017807d1c82033c00283b31b822b7402385a30c76157c575832d00921c2438786e702f22964166c1031d1a291a0bcc047059a3e6a024c179009202cc283862b207e0654103834b067e029452a89628abf1f742af81e7062e00fc017807d1c8202cc31c863b02d2059c16d80eb07fe383a2afc0c50fba0c5c00283b31b821b7a025c04b00921e3c2af400b80160eea3eec0c3018a2ac204bce470dca2d7404b47b381a62aaa3c4c3f30e651b7e566838f15b900167f180048db741bc36246d781a61b2a081c0410205147e01e803b153910ce1b490b888532c2421a8a2a884f070c3c48a84862f031451a42db8b321684236900e84d32ac41c98acc848b183c0c2420f826e369a098c5070a1226d46c189b2811f044c8a2408583a21b2a006c04101c20b6a002ca7915ea023c53380851462001452180b702a2053c56b8a25001a01d46d78f6f0129023e579808514622bd4265808f0c72168409584e100f2001452185990b221424578844508e2414c22c8f770db625c44d685df0dea05c40aa8433084e04cc1b18ad7062e36da047caf3144a0214095808f146201e457a84cb1b5e1b7c098408595ea2bc470d820f14ae393401f800514860214533903514f1083e578803f000a290c579803101b2390457a807300fa289462580c1012e1b5c3b9905b15de08361ff8c3e832700fc77d410381b23902077c03f01090036103820f041a2a2c68e8aac800b00141348ac701da074c0e78aad1ba62a2a002c269158e046c0028a5701a2040c512819301de38fc006419384d22b1c283850d05260a6414b8a8b15ae08a40d44103800a295c068803915e209a4563811b01da28742cc85070b221434060800d01de0a4c14c82971516374c162901103522ab454d8f6915ee2a5c30782071dae0b2c2fd87dd127e251c2148245047a2eca006c0d100722bc41348ac7023600a4284850b0dc61b9c376873307de2a5c1f98aef07d212a408182c70596358c54d400595e209a4563811b005201043d98ae70dce386c0028a31006e1b14723800d15160a6410c80ef14ce033c0c982db8a1a142c017889c801b2bc470d80290f6609a4563811b000a28c401b86c51c8e2b9c37380410a1a142c019800d052603bc06780d3004a299c03f8193944a39ec84c400d84d203b46e98aad0a0e0b141218a9a800b2bc470d8ae70dce1ecc0208269158e046c01485070a1a2da45568005151600cc28f8a6701a603bc1498297058a40440d48ad715362bdc10382291c76289472382da800b2b9c3738b69155a2bc470d87b3008209a4563811b00520a6410c80ef14ce0014006851f0d8a00bc3858a250416064a5b4c269158e03b46e98a8b0432058c5334ae79c7e2bc43d98269158e046c014873300762a6c573806f0f112b9e0148af10f6609a4563811b0e6600f46fe47b387de0fcc6fe42db80ee02fc04a426981da18e431d850d0a16348454d8269155a29e41c58ae7048628c401f8db105b600bc03e8d6900490b6e6d88d21153609a455681c700761ecc0148a2505b62da26d8c269155a348454d8a7907162b9c1218167146123de21a809885b7141c2868207041623dc545426994f2390c5188269144a01d416d8d21153638fc01d87b31c8e00a408c8db115160714844426983ce033472d822704d1396e28685071e6e2a2c6908a9b05b61c2c3728ad705363ce41038e5f00fe299c0698e5b01dd397e2d08591088a43fa721c2db1c7e1b9401f8e43151629e408c8e5f005e01f472080cf1b822b5c746c29b01dd37062d08591044e370272fc2db14f2391c5128e5f040e3c2c73dcc4b15e5397e065888e9c8700fc0f382db1c8e141c28680332016069479b8293040e28947bd902d0226299c28f8a569c7f2bc470dc0c514f134860ee87888f670fbc70d42db8dde0b6c7218d2085b70b6c52b86ef0f66393457a4e1b8a0e142471f42db9c360b6c5564e1b9c36030c53c4e1b9536071c54d803b0052141c2848e5b0d8a0fbc70d4e5b823229e271fd057152d0b6e0f390671c7e0b6c57386310b321a941b785429cab03140ba4e1b9c36415c57b4e3f858e1bbc71f4e4d8952142428584ad229a2bba721c2dd058e38fe81b8a569c7700ec0e586c49c370fbc1fa8dfd987e2bba6e9c63b0c562fbc15f8f5e9b9b034474d4dc1888a3d6a6d8cd1d040e02526d7c07520a62bc2047c0cf14ce034c06b8a4314ae00c4020808e9b4f04e47204d838aaa061251eca3f072628f2042c0310a1a)) (q (ReplayFast.packedGroup 6 0x118c7f687d91f562f04420854910f9118e1a6805d00c209c455743cf869a0b6c44a85bb02be20647898fdd10810d6e1a682db112a16ec40c86470ce217a402e823102be004c058802f006600d45478ce5170e2d0421b8ddf0fc21f6429e8707049221041be8ce084a301741a6823102be004c05880150066018423b8251151e2a4c5c3835b19c2412c66482710486334a1adc5b1048e09242698fed0f7509461a6825100ba00c4030827104be2f62128c819069a0174030829904a209c412f8d0e84a3017c0308312847b11dc2d88819006200cc01a86710c8e08f4342868304a210dc672829b17e90946018802f00662c8c14d8b40848300bc01a8ba5086e2c5a11ec4770b6217a4205805d0462057c00980b11032005403087e10fb21dac3ca86030bfa154c120846314660f3c7f68785047a06ec5c6424188ee16c4018801500660184123824104863fb454f8ae9148a2a3c70e82d905322b2a0afc14505b622a4017803510e6057c275844f10b5057e0a2834d112e08c4432881905b622a42d7864702be1acc42d423184620514451415f828a206416d88a9069a225c7c587d91bd2413442687e10f2a3ffc2a9871b00be0174030806304a2057c44690bf101908c6118825f06b508c61ad8259069a00bc019855f04b62004118869910320d3416d8895005e00cc78985ab0b7608d43c188528abf0d341b5855e8d330d4c420435b90320d3416d805f00ba0184138835b112a3ff4184883505ee0dac684837d1cde212a2afcffd105d0d6e1a6818510323e2c3f2874b0fb237a43f087950b5e018402f8313068e01741a6827108a200c401780351ffe1bc482683fb06b62f4c6858b47073a10c408c8fa086b7157c422866906f6413a1a6c1450d56228a18bc2db1135093e0fa824e80fb01f45d28ba708aa2e8a16dc1450d5201ec439414580c20d340318145062e15dc0c2888706de15ec44982db1d8e42ec32d887b1e3221842798f8511010b6e0a28317110e0174030834d04e200cc3f7871b05b621146d28805217e20641a886de85b70d340c2825f028a0c5c443805d00c209c42d687ef0fd6372c38d84ff03ea413488d881905b61b7c40283370d1e0d6c10a457b8b5a0dbc2f38cf31c0a1ea20a2c1451135113601980350d7a14b42d590dc885b10d4696442b84f23d8a1fec6970e290d6e204802f006a11341ad842d085622721adc35d10250d361a68145113620641ae86de869b0d341038e7504b60dbc0f785e7028a19cc019834506b6196444d8679062e170c44388930b7213f40c885090bd60ff44228ccd199e102419285a886b70d340a28ec70fde1c6c85f889b062e221a1a6c145069a226c2e1835b100a40c40fe884486b720141a691110dbe206412c83750bce09e419c904d1ec61cf432b86591c4e224c6be81ad0c1a39c21a6c14511360d7c40242db80ba01841ad82712221094601980350f89051619f814482bf0174017803300c2174c0fe8271046905161b7886b10ae051416d834d1f1a1f646d48b8f0cb609420a2c57b10661cdc16d834d0bb200c401781451d9e0cdc27584e702be21422bdc73705b60d34018802f109e209c34c81450af60cdc0afc14702bd1cde322886a8d330d342d785d9002a13a472887c31c9242d441288291d5620b22bdc34d0bb220ac43384eb1d9d0b6e1a682db0af620ec39b88230c8a1a622bdc34d0b5e112216dc34d0b5e0b6c224c33d035d0b6e16d873706de0d3441d8f8d0fb236a43f087950c8a16bc7248b8f12ca196c41e825f1ffe134c2a98f19107106be1ba81ae85b70d342d7883706ea06bc789833705b6204a1a6c34d10d510561ac86de835f07d40d7434d830a15ec419834d0c8a0dbc42285e703ea0cf47a486970b761f6442b8f0f082a26b21a6c28708920b6c3ea834d066e0bd43da87e50e9620141b78ee68f6b19146df87b488930a1c017803506de1fdc3f087d90f3e36a46da87a911261fe432d886110f6112478c8e3910ae154c6bc88868ff31d9c128c25110f51fde322802f00663e346df87b5066e0d1c40987f703fa3f7a3dacf8d1e1e139c74488511f661fea2bdc57b0c8a24fc408853f0fd60ca47c685e706ee19741638abb102a1fdc3da87f8902b191449f8815102620dc1a686de902b00d486a48118a7e1fac1948f8d006a374442b90d510091ffe1a38eb68af7289450e865d0c8a0db4408857b102a179c1a38abb1c7a1ffc12c8353222115ee1b6865d0c8a15ec13a82770bce2aec7d387f6902319743228811107e09dc2bd4a258cba19140278a1d06da287c41f85e70af62aec13a87f906b23bf250fc04f1cfd2876322893e935b139c440498f84ee1c224b1ce2d0f2d251e27386450b7639dc3cb452f806600d42e5852e927f197419e8e1291f717642ff489d806a34ba3eec5d90efd023e01c808e882b00bc01a841515811f0e20684e90e611ed614087b48f1f06448a4470989fe392a26ac5bb09a91ba621890988dbf0b6c86945a398de0a6c649455f90320bdc41944e198ee33042898cae87fb13fc72b87151d210f1e3248dec867f00bc01a844e865b0ee46e343178c9e44ea16dc04f04fe3bf2166c3fd078d08667d181798dd2086203ec07d1b16115c6c3407d88c211646c240498092011c05980050766168431c85070b22143431582cd029e055453f869109c2) (ReplayFast.packedGroup 6 0x175e2e182bd05063872152c3331f3e18ec1478782836b0d041524147828e06d22e4c2f5035a305228cc65b0cb214622e1c27f057914ee0f885d904c23dd48774519862227aa168c1f5067a177412f85af05a21cf43f091310c2e2c7a0ecc1d91f85129e07c824085fb0204052410b8cda17cc17e810a887719d489c441581464434760440b86c60cba1aac33d06d22af43f58dcb06521a1c30b87d2842f16d43da85d6805f085c0168029005e200c1a4840b10fe36cc32f848710aa21a4275864506aa129a205c34910d2191427387bd06ab3ad4710402f9122085c017807b10d100be32c835510fe1fd4017833d068e210c40b90cd028604ac42a912110d100be205885f1eb221542dd84e9005e1f0a205cebb10d10d562ef86590fea1c5c421833d06d21edc55e88850fd6372c19482a50f9a205c0958ef71a2204d42a9885f0a7621e210bc86911222264016821710fe0d54401807b0cb2102c35681850bc23d64442885f08763a3c34a440b9122226410b887f06aa200c013802b10aa10542f0888486ab01ec1aa83fd8d5a06121aac5df042e21fc28c88850c9e0d5442a8a55066e102c1ab884286ab16cc013802d09ca103469487310eca21e46d490491d52210c1888830842f085c2e885c30b92200c0c285191109085e35488a10bbe0d54401872d10aa085c80088850d5a14640c242178b7e009c015833706ae210c0f8836907fa085a396c6a91142177c8618337081626ec421440b805607c4356818520921c5418643558d52228432c86730a0200ac0148f87102e19342058855215a21e424490c3066e0d5442182790e5a0a8a205c6a9114200ac39d90010d222214356862d1e1206146ea87a110be1da4205473b9f0e205c326802b00520cdc1aa884306d209e439d477186da356a28cc5190ee23f4228cc5ad0a3110ee3248fac8817009c016840b0b6211dc21d453b8a76393c3b347c581be42823e1c027005a1034274843e8a3300ac01685550a311ef624588b88f6f16d474587b59cc21ed2017c727005d1ed6015802d0c86146a165c007000602ec812420f8596229a009c013041d040e0098102813b004c04e47a7802623920dac0130369042e009810a856b004c15a41438026050a361c0130d851e2600991428f07004c78243e180260f8239bc01321c90a2e009828a8843004c210472580261c9238bc0132155052e009814a8e0f004c7d744998026126236fc0130fad1b6e0098e008d9b004c71a46bd80263762359c0131879050600981408d33004c76e468380263d7224ac013092919c60098e9485ab004c16a46558026399a30dc0131c310f6e00983da8bfb004c72045f9802637ea012c013004901c60098070885b17e42168d35086234ba216c437085917e65a78b4d085e2d2a211c08d0845175e3218d608b57004c31b828f051a07f4782455f875e12741d6846c8a9313fc32582770f9114f62f881ba8a5f0d9c36642af807a0aba04bc0bd012d005613c801489a702f482a447386822fb2231c671176511363238c0486e316741b8443d8822404a12bc64904ad10562db88e6879f16dc631403387fe00ca1bdc04f1f610d6e0278fb8857b013c15e42c3809e0b0a15fc04f057d0d360278654867f191c3db43178cea10f2186c5b31f950c261ac910085d319d42fc42dba0560012160c04f208d0abe0628788854b0ca46e582791f56160418c429d96d6377a136c65b103509462e78dfe84972cf465e8431196109262e482f08483013c160423f804e1b6a11ec3a107e20efa0f1c1e30c7e0a947be85210aee415c2f581b684630e8424f906082bf0ba478682ec828b3e647ca844f046a148c223407d8cb227e2031c645138d01863238e6280bf0fdc1fd8d8880bb00a40138b1a806b13f44e8403389763fdc01083e8806335ec5af84311ae5004e0098415100a00c40198367108900ce0188845006607bc12d8317069200d47458886806b004c3ec87e51bd21d2c18c839704ea0bd43ea403380660d9c02e4033806600d4009804f0a5a154c23985c10a5e07bc12d8317069216f40188671108220dc2ee844d1fb61ef430983290e2e0abc7e3868880bb00cc01a801308e6170412d8317069216f402e805f0bae1a1441787e504fe1d2c80687d480bf00cc01a801308e61704777831680bb00cc01a8013009e14b42a9825b062e0d242ee844d1fb61ef430b91328063287c009402f8fc21a22009c013067e215a00bd1531f15005632383411ead004e1188013028a01ec42e401380be0d3400984770309004e02e834d00c2005c1368231002602c440c802f006209741ad820b002a2c5a018c5bf03de01741a68061002e09b42f4840b10320b6c018803315662f646698aaf053a0a6c18687a70f7a1f8430186851129017e00b834d05b6200411e880a802b00c4017801500662c8c5a08b4d0532091c121861a802f017c11f836304820174031823102be004c058802f002e00d47cb83e700fa10c458c8455162909061b1815f0462005400b806100c6116422b824b1f2e06ec1f38d02847f09441e7405f869a0b6c12888950b76206432386710bd20174118815f002602c402f803100c20d6c1248b6f1466090414c8ddf17361f843ec853d0e0e09c4184884117220dec11f8ba0849309441a682db112a16ec40c86470ce20f3c1b182470492))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c6a7470f9afe0e2c69c42a7895a0a9a373c6e711c91bce0ea889a8dcf045408e8c270bf630ea36ac89d16950c3e62b8b391966301c3798cb0841732fc62d8cbd16761bcc60540bf811e20c441e81750dfa1b9405f888517b102fe7c0830f1835026636a8761085a026424083f7169502d6418888102ea1bec37e87010db21b9484887571f0203cc61a8299182d025e418809710ae17ec1054097811e025c419408f8186219a005c867018e02fc59d400990f602d4402800b1f02023c43e86e707ee00243878c9b1f4631da473c42d19162ccc647891916f922161c98261107920be23783ff11090e1e1b088e711ee0e2c1c3882e91ef0d844498389070a341a473c3611f92097c87e88ad1a2d218670888151916218459948539816214c5b9405f87e6017a2abc55b0aae280a472c115023a30da0afc66902bd071e0e981c718f9237607585fc917b0dfc0b948b99ffa403a454c0c5007204548489086912f31b46ce88971b35229e27c84fb099612b463548a1980217ec608475f991a17ec662447f818e11fc6438c01191e1d7c6444899996632c462b8897899613e2449cc85190622b487e482d905a2052440c039110102161c9808511322f8a391c5fb0e462252443c8931a860e44687482d9c0638444168886871b322c1c68c9a910b17d4238846f08320fa22a3cbcd10a222140ba88390dfa1bfc7c7870b1b0a34042a38ce6910b03140ba86ff0e021b24157805e90a300e4442484f88c2355a426c0c3018a34e2414c0c31099205644b8bc4817302e442642638656098c426432b90522052148c32b06fe0a42420c39307162f82418c11910a11ece42787b310810c8e33d86a1064618fa414c829196e302c5e28831198120a62fd88288173031c05c41d583aa07340e988a119b922765b185fb16c121ae44e886a9137228444d48a5807a00e4626482990520fcc65d486181822182451c50d0c7d22860e18ffb102d22761fb83fb1a61226e0e781d719ad22666a88c371abe0fe40ea808e912f2eec2fd8bc8905b20a42fd8860810b22640898895018a225c0a980850bf620b2042cc271996345401c808491332f4c2fd8be4912f22540628113112e17ec8368c3a912f03146138ccb1a2a318401c81d107f61b5a44acc830bf6327a449c38f07263462448c723071e347a446c3ab07c9221e701808f1815221601e803b1849220601d803716ed21fe385819690f700e443d40438086076c038487d9e4a2cba2d1ce0307f60fcc8118cba85f3168c14b829918e1025e04b83fb08f60be414c8b5b12ce2e7a17ccb4312ce2e2204bc09705f2418c61d81d118250be60e781d705f23dcc60f40978052023c04b829918722de4595909b006e397204bc08f00522ca45ba8c1d086a00dc04b86c490f700dc5b948798052409a40acbbb18f632440e588608eaf2c845b68bf7041f01d4829400b822603cc373887900163204605820f1935002e3ab86d507ee4244005881490f3301c64b820f18fd0ec61f583b08227046c08c811318050efe1fb83be90d321a45ec45598aba15645014805980e2ce44028b8090e72f4c1c78bd48f9b00fc3e6400b8862002c839486b9a720fe469648699a1e30bc1078cf490cf219c05e80c51699219e59980c1191502d643380b5018202ec58840b5967602d45c14867817a031405b8b1690b7216c5e948659a1e0e2469248619916324460083fb011d217e68a83891a55217661383891855216e1c48bd690af2f6c5ec8b1d17762d9c5ee8855886a41a2042c0d107f60212429cb27181a25146074851823a04545d8475f895a1d7a064c03f019201c2427cbb717b62f645b38f7717b921367a88f4b1721212e0b680e302e121160ba80bd016e2c4a420cc55176e319c5ff8f4b20d9164e2c985a5089520fe74586431ea920f65f18b571736201461b40b981722e0a41dc575140a01c200cc019021d038e33d8fa50d42038a269cb2d11ee314a105c0c317f62ed45928bd1086a082c36884d290732fe48368c4e906f2f241c58bf28417082c04c4835806e2dea419c119117a03ca418c3f5011d201603a88048acb14342c8863b0aca0902417c38319250e361c68ca081c30384087482d8722351a379c0d70de520ae334827f05d520a65e4808f1821209e2e287b0904b0dd41bb8924904710bc7ce42e585ca12f240cc1cf03a6335240bc817103207540e38cf89033205c67881cb1a29205e0e481d703a633da40acb3103922cd2409c2970536336211ecf910479204609187a6901b075c46e4725850e1c92405c1c703a63082402cf230129200608d86ca8ff70e441c98d428a9319742a487ea8ff3141c2e685a8868716f41a14001885e0fdc06084810ede1db43aa8e47000241623fbc3f320bd1fd61fb88a509011f5e062843509a61bec37e86ed1c8e3dc480b426d84f20ce4323826c8fab013c76f45d79d3a077c2eb47d3995e10dc59d4243970632041218c8a8f13436c3c447cd819601c23e4c2cd08d900d648588d7006a256a3e1c02100460a422efc5df0e610d46027828106a242a23dec647068245723dbccdf1a7e0a645f3431d83ea0dd418e47b584f20ce418c432f9dd60dca0a4c28f02920cba3b2c3b91bca3c2239dc5d903e209841b4833b209214ec7b387bb22151cb6326827917d11c5e2b08fcc8be73d0448a864d1399) (q (ReplayFast.packedGroup 6 0x2d43ab8f81101630b2004c00b10a6239c0e3824300120fdc23e847b17021bdc59c4009910221ec3628e4700122f1c58d909b16c9002603d800881873b8c33d852110f20ebc0c040999f2e17c43329075078a1544011904a810b17dc3798084811b00e441a4085810a0d640bb806d026e04e404681231f4a038444283130dba05f4145408d80da02340428177207619ec04b8879116a030c075800b2076025c45a88a3011e05dc10381a708a227b4238914f02ce37e404c880510c9026640b800b022605d437e8e470df61bb4380809909a620dc06888a901fe35541648d74834f40ec04b88b5114605dc103887d0226023c34981bf102e01ec2a3408d80da0d64005808510f6023417d408f902a12b4416849f196a321c2fd8cae811b16740bb89fb116a1384451913d02261a4c354813d0b3a22d40de81750dfe04dc1d785a70b2a19ec6f8808d069a219c0d386a1004605cc211846b0aae1b52046c59d116a37c40ba86ff011a1aa4349808f07561b5402f807b070a20e20dec07b1059065620190f0810b100c0428123098905de03788f6818722d434980c30b9a2394075cf9702ce11c41f240c38d2608d4295912d223e239204bc6a30bea2c0a044c28304810216005903b08060f3483a8ec3078a43c4262806b025202148a7801d0f0a3bdc103869302be0d4c3e18089043a02c403d8097017d02262e6867b046a1fe4292869f0c7d021601187850d2638440af81bd00f60caa036c20b014617dc0368407098a01ac78b850f0aea3e5c10582210cf608bc2f885a90246049c0888a050a6241e41148227207643c4770862d0c5e03ac0428bcd040e1a4c0b6808908d2114432a8177018605d40ca86fb00a21d740e883d5074233440e681cf1a1507460e881cd039e34320e8cc1919c62f3c8408ce88187031406181d4832b05d437d86fd0e021d3c385819504320abc0e88039183108666768c1b114e33aa0e8c2af2122338a042c407098a048c09385f700d63c5c33d85750be216a48788ee10c5a18bc075903b0a1e044483c8f97140a081c349816d011211a4228865502ee0744118821905be02141b883a10fea10bc40c8c9c86e3321c0e68c728433316c63b8c9b04322f1216fc451111611fa118cbc318b2326410c8c7483a300f401c8c08810b32b45e687330d8a1e4c38587531132065463c8bb918ee08c463a406d8416028c105822f044208a411386a90cf61a4c1ac8155074e0f341a680850d3e1a8433286690b52239445181d106e201b4091883d05bd0dc65e684c51fe201bc1f783eb021e007c0de875f109a1ecc844811906e11ece01e803b1a091d7e40a84ad194e327c65a8c5d1976046c41143eb979a216a042c3a7079a2f34354834d207619ec349875f0d46038c2d4889500da044409481d105be0fac3c2884108d220a4349888b010a1eca1f5c69311ca21340ba86fb0e021d3c04484510832225c1f4805f055e3e846c4842f1b2d0b7e34982df0f0a2104234816c85bf239416f81ff08d20faa44acbcd098a3fc44a683ef204223940e8885b82260b7c42681750dfe229436442df8226205416f84ad10b632d23afd04f201e05c21d3d03b0cf614ac2019075078a13141d381230ff2453c3518b028417082c203890c84171aa43af834d0b9a013c1038159024e387c07d84c51fe2007c03783ef080640842958223001605bc10586e702ea1bfc187904b0dab205c42886c8861f00b401386d48417002c70884ad0456082c18788a10bf6225421780391f262cca486d0fb098915d6203857511ef01ac262475f8ebe1a841ac81591c3e05ba472c07b20391d7e33d875e914704a450690668ebf0d643e281588de7261c78f84c489c3048c07043e59d5e1e1488f83e5004638720bec17d0a7907565ec8d0f19a6086463341d18de6075466581d11a2912b63af8cbc85bf138465b82df197e302c256890c913b21cc1c9839117bd221e0f487cc871b221c1c648919122351c1c88d148ff71fec1c6489b916a043a42acb2517fa2fec5b8885517f1223664285fb194108ae6638b3f198233141158cba846f163c11b4885916a0382418ceaf1081044e418811290fb0ffc1f54879843a3b92071c12301c507fe62e8cc1198a2e147bb8cc681131a8c33d816d016207fc044485f85ee24ba42eca3b161e29ac5868f771611216e2178cbb1f3a3172420c67b223e1e144468e0c9003174c22546dd916a360473946d7996a331459f8cc7170a3304217891887f32174836837087633334683829917a908b6116909485f7165417d415f86fe057a165c2cb194d0e161fc83f51b090b2e42f8d49070a350a145cf970246010407086690ade3ff4175828b0b3a18f474083b0800f3d2c1538817102a22542d180290236200436288790d92001c72382970dba02541658b1102a62dfa165c00720a20b2c22c8cb885f30be45dc8bbd052a2efa341c159044e056a16fc2df17890dc6420885a8647454450842df99360a6463b42b382321b5a153c03d007600dc5c5422b982210d415341818cf61a84283863f03021a8c1918361043a08ac15987f91fce0b7c502868306e121ee014802d004e2c82433d07b1efe228a047c13b026e0d840ce80248017023c00545578aae017c6c983f11b19217e1c4838f1ac920d601e88348227044c5d78117177920f642f88058716) (ReplayFast.packedGroup 6 0x1a841be8361009e03dc15485fd0abe18fa00cc67b048244f474b400782da00fc05780070c7e026c2d4400980ba00240a7900f02da036406f40098bee40ec02e812702ee27ec0388403080e3abc00082730d26006406d815101f6013c03690eb1f4a058c6c0852711ca0024387825f1fb234f45ca894516a100260048cab0706239a036c05d024e00642fb903b027205440bb89fb00e2100c2038eaf07de3fc40008273012e22d445180b1061e002c04681bf102e01b447387230ff501b637390888033000481d85f702ee09cc4fd805d024e01c42018407061e1aa475783ef1fe21a4c00c815d1e9e0d8402780f7056e0aa406f852d11ca01b4875889b1f4a19a417580b1003614f2036c00b02be08ac0df86e710a2205c844405d80da403c02e806d02c60562036c17713f640ec02e812300e2100c203800100da0214070888500fe36043d1408582461aa400c817102b63d0c1b0804f0aca212a036c17713f640ec02e812300e2100c2038eaf000217dc1398693001602144518e231b020a4c027852711ca01b436b408582ee27ec81d805d024601c420186a90002056409d813902c203844428165017e0d84170808a80bb40ec0428afb0bee01742ba8f9706c619942f89079022605dc20385770aa60214000903b04e627ec3548693026e04ec09c88bd011201fc0a98737004641942a881ad1d3a175c03d825f0f9e224c45780c310e5022609c813b026e17dc2bb86a902c20d84149808f089e1cdc2918088811f026404786e504be1bf442288e680bf239402f406d90aa01ec419405d810a000481d85f702ee09cc4fd867b0d26025c009813b027205cc45e86a111460f940df887d00ba01fc0a9806d00f606841c6405d822605cc35086a9001605841b0829300ba05d437e86e5011f1a4c03d80f304be215a042ca3702b101b605c808f00da05fc220405d8226205c02e824280ff01fc052405d8016017404240df82da069c0b8408b82fa090200cc37d075205c40b780b102460062040c5910b421112004c88d1949000600480a30001001e31d863911b9000600480010cf617dc4fd86a9000e049c7f8814f010217d423685950b42022c1a680e30d421bcc3e280df1d921952045c009000e049c7f8808108de22e40a78d11098a100c20386a90d263fe431786411d4e01ec4df895713ba271c1b289348103001c09384c51d5e101c004814f0bee0004349808111ca038c351900f03fe022c09384c5080e05dc72c889081c705c40b788b9016b03648754081829e3bdc017ce1f146d001e2fb817713f6002400080070bea00bc20385751e2e15cc3328f9702b603a472c8f8902ce11c2017c0090bee001c0c385f50d2601ec35489fb000200bc1a680810d421bcc075815a810317d4349807b209e15bc31a8ed1057e06ea017c5f502ee27ec81d867b0bee141c2e680b5030202041c6802f08e211bc4178f4b032a0f6c20c8811105a0674012889d019e2aaa017c16702b5001e349807b0d5217dc0bb89fb001200040038553080e41e42ba8f170ae619942f88f9702b603a415d85f71cb20e347c485870d8216bc4ab87491211001e01786a3000e022e45a88a2800f00bc35086a30d52001c1a68009000219ec07185090f0a4194010802307560eb4045863f0522056a071c009005e403c3548007069a0f342fb817700021a4c4728e59154e0e3444880e31e96023a017c007005e03fa0ddc9571212180449a402f8d263e5c354807b0002228c3d589dd005e255c29789cc81ff1a4c7cb88e50bee05dc00480011cb2017e165883d0e463242003c177001219ec2fb8ef71c46017c07f86a30302403c00340ff8012403c07f405f8b9a1e144189075043e14aa003c87d00be00042e6815b071a1a84349807b02ee081c11981651c0e001c0d0c1a107f6224202fc87d0012141c33d86a300020e34349807b02ee27ec0ce822d037612640ca8e9300be06840d3c1231f4906861538817071a3d2c0898263211200a444e40ff82ee3bdc71185f70012000407f815a830f04a44518ff1117211ba074c67b0a4208b40ce81a101d20b54148863e830330c410d8f2d032a1fe2036c8170226205405c82430b460be4014806c816b19ec3528627016a3fe207fc07f02ee04dc0b98123113613142018e59017e05f40c340eb8cf62a9c074816708e220bc2ca8f890caa447c76482c481870ec414d8297199502fe1458172816b0f340ca8f6c81170afc15d863b045900262fb8001207605dc00486930116049c7f884c5080e3abc0ae80db110a03ec77b88e5045602d43798890816b049c06d80fb0de60c22045c00102c102162d1806d902a228401c8dcc801309c411b40018d2617dc004850b0a12141c2d0914d0aea00048a788e502a6403c42e40018012141c2848693000205440bb88e51e9e2a0c5158b0d085229ac6778ad080030024284850b229a0014283869311ca29245878a2b161a2c24580845500010026036815102a627ec036903b0bee00242278403098a048c379844f1002104c1e485d31e0e3e6433d82350a4a067430d80e90d422c0a004c5f70de601b42fb80850aea05dc78b8407207620ec091811120f2002c3548f970132173433d85f10116143c10386930bee04dc09e88b502ce030c11a81fb225a1c1c1cf800902ea1bec37e86d90dca1d4c03d80bf077e))) (q (q (ReplayFast.packedGroup 6 0x4344748a8704962b22009c5070a1a01ac5f78f3700260572035c5430b4218e426d80050766141c0358aff151a26944c1406b8b4218e426d80050742244c04d8a94807716842cc846d0c72136c00283b301022c245808b0f085e115403f400f800600141d98081005a16642d086390a0e1424530856d080e064c2fb86ab20ae15cc2a181c303be136c0078a7d150229bc1fb842f07f200ec3b7874d0d92045c106846d14f60e8422a909309e225c2007c5090a0e2984203857303be07940e190570326000c00283b3010200b4285800f229a083420084a9022e0f7422880b9154e02747ad822b12f6127c51e80ef14be40d40bf8a58801f101c2b981df038601ac28485070ada298482b85f70006147c1f786390326001431884c5097e2a9c007849f147a0554081822b00e609a4002802d090a1dbc3b686c91c8e04748398a20801f2a9c00283b30102003c0aa822b12f5003e0c98005005a0fac51e80530d960acc3a1800f14be0eec006822a800714242858a7f160a011c20c8b0d026245341ff820d07ce12a452d8451022a05d408a800507ee011c28385090e02000c3b08559090504c658585a1161a001458285990b222bf423683a108aa04c42fb860f078a14e46118aa282632c1422a813116191066283850914c2101c55b905707262b3a1fcc42f09090fb62d086390a12142c6d18dd507d90b2e28385090596407c16d84eb09ce260a1f7c00507e20fdc57c43eb8232047451f43e59846147a1f0c8ad118622ca1efc1e505790f7601d803914990f6e1128fce822f0f6c539811714950f6e08a811d149d0f2e1b7836712a10f161f983d5077f3afc24142ef8cde0bba1d8c36b126d094e2f38252875719741d543af84be06121d6c025092a455a1c2c38512110eae32c8942874f12e4741400380721bec37f86ed00061b2202ec3a700b90ea642f8900874f115422c8ba880cf019c058439f86da19747298208871b01ec4854387821a28da14ac81317960a545f0438585ee24d21c1c2f712710dc61b3896a864336ac19042f386de0c846d58db4843f0dd410f913085db0bcc17690210bf10d961b78db51c4a39b2189c65b06250cae323890e864f096c0f7821286471714225432186de1f6a18dc4d90f4a38a2189c65d12710c3e08e90ec8613244417b893a85f30db449142e58b6609740f78214846b196c1b4823522050aee27982ba846b08d43f542df9f7a0244204844a85ab04ac12f83671de21cf46f48e270e8a38dc2e483968577103c15d42d183ea3eea120c27f04810b2e1918a12801307d41b3800885930f2c3e442c58cb6257215fc64512ad0aee24b862305150abe2f6876685530da43ca8e2703ea097c378911b08a61862153c36705a10a6e32384d4852f0bdc6b84235891208d2148ce8b0d0a16f446f42358c9a08d2145c369063638ba142c59b0b4a11c2138c56b0ad201c2132c5950b3a183a0dec5c50379098e2cb859f0c1d093e0278fb684970e8448942438c8a190c3238904847f18b42f1423783320af20c1c5bd030508d613c8339129508c646a833b12b108be7328482845b02dc4f38f4c8457001421b842f144d089e201844e8443182c3e885850fd638ba10fc7e7214d087614783270f05086e086838084330a0c14282050f05082e132826700e107fe32e877083ab139c0c341d18bde442423641c78b7606ba0dfc971077226aa0decf950c1d06ee2e29104834f0d9c89841a187ba05120c3ce330d0e1f6462f8da90f71060e2da88de83031a0c190417f87ee43b20bec25f049d057e31d85aa82af16d441f41518b621cea0a2c5ef1be505062db8156826f193c4be41138b9a050207fc5cd028903ce05e823e81d7191c5a240e98cd60f82071c5a70dbd02fe23780bf08e2011436d40df86be3d6a06dcec320ea12fa061c403213902fe2378e83017316842cc8470814b0ffc1f340038006405a041cf290306020a04dd0f3013613cc27889a6813726bc27a89e481332e3c70288fa8017002c12540978e4210d421b8d508017002c3e9408f82e20b940b6408d85060af2045cfa90c0502262d685b311bd0216552898c80ff25bc4b884e712e9017602e8d9080db255419c890280bf11543fb405d88c22eaa00cce791e75002e21a842f1671002612f8618800f169c23640018016049c00380db01f6013c09e815100123ff42fa80010d2617dc00c81671f2e09ac2ba88a31fe2131423684030b2a149c02f400ba076001c00485f50002002c02e816717e201fa02ec0010016001c0b3813d027604dc354800902c20d8400cc04f0bea11bc238882f008a0ebc36d8df48017001c09d86a900123ff42fa80010bee1a940bb903b114618d4139800b02a60afc1c3400b8002002481d85f702ee09cc7fe800709c2228c7cb85750d26002c03d825f07f22182003c001001201742fa806d1eb610442368fc50012000402e85f500da3d6c208846d1fe60004004805d02b617d40368f5b082227b423680af007e1aa47fe85f702de1a841be8361009e05dc451800700320904328851d0a461112003c113009e0a4c0b7837d0d4217d4208846d0bee09ac2128ffd08a219ec349863d05060a1435e80071c3a1cdc1d283df0ae2239412f8c9110d221ac7d0406da24e05b202ec0091ffa056405a86a9000234440ae85f50cf605b40b7803f015e) (ReplayFast.packedGroup 6 0x23f20a6c401123a1ab40c286a9123e051c488814d02a222c420c83371212400448a837305d30ba43c34373829a100448e8419066e1a4431686a9123e1ab40c285d9028e24442068731121e0da420587f106e61ee43d488f11202042c48b441988022474354891f0d5a06140a888b1084a0d7c8008909122a0f346e2440b8ef6100448e81471222053419b89090916410c348812b0c821cd2200c33d028e24441f7891f047e23f420685bb00e50fbe349824e828f051c127c07b1211051e1f7891d080223f42dd881d049e23d434c8f1d132a051c19b890f12020d8c32d85e50815093e1f7891d0802093c47e440b80c23ada200c909047e01ea1f7c6ad103a1b0c47a81850d52247c11f88fd02a222c4186d1551db108fe349830d0d5e0fbc12888b112223b141af823e861b0c3432f8910861b1ab448e8401116216f41a483f90b7a1f843ec871b1c4e36a41b7825b03de094c6f5830c87f3018434243ef8d26053440e81850d5e0b7c12888f50d862442128c4011162053435686a9030a247c16f88f506ae19e452a9001121218b4317891509160fbc1fc8901057a15ec128891687df24540a688b105be23d433a8f0707de240216fc5b303e20cec16f80428803102c1af84010bc5102e48e881d01c623d47ac8901067a2424273818700f510067ac8901081e207407188f50d1a1aa4484891f09160da42798e290fd607cc26c812b21b10fe648a86730122028c458804311ea3bfc488848b07df103c27985670f0e1fbc26c90bb0256102a1f6c1d303ae17fa1f5c7870fde1ee21f4c1ef026d0f9e38f868481e717641b480f30efd084e2da8448824b096c0f7821281b3036408784bd024908f611e80f087cb11448074125896e04921eec46106de13ea0cec19d173a357422b8d58833b06745cc84551735067622c884e81c7038c0fe835308b606740518c65208a113a071c35301c63b02121c5bb04861a2a1edc0cd07b50eee2aa8960874f034424f80f0842716f416d905d04250ba6272840d05d207b484543838fbe1ddc24584eb0c8a0d961dc84a080330d9c00c81a686b70d9c692430d84b6138c1a48e4481e7054407941378b66098438d8795026d086e0b8821b02d902de05b80c508c90bf618682fd1bde24b2186c9810cb60ff41b78b8f0fda0bf418681fd0f823e1c32d867306b6122447e898f21d226321adc65b0ce625dc47c848d131e43a44bc430d93020ff417e90e9061a121c244848d06b623f486087fd0d8623121adc2811dfe25da186c9810cb60ff41b78b8f0fda0bf41868c4111f90c3613b86730e12430446f42fd87fa253c18682fd06de26047c388c70cb62e3c3f9874b0fd6372c3f787950e362164079430d9302196c1b78b8f0fde1e544a782fd0fba3e1c46340f38bb216cc19d81f10086098476a830d072e180c1cc81cf07f6047407942fd91fa260419c865b08550be617b83470c8e38f41cb85791fae1d1a175c2eb16920e4c59b42eb968e2d4c1c58b3485b716f434242d18cb63a1c278848d095d04de186818b026d0b2e7cb906b07d10af62cf859709610ad689089de856718bc17542a5809e3d1a14ec065175a23a415e42698caa126c012424f867a071a125c36905f108ae14e86131b7100ee01d8fa6843f01ec4bd421d8232422210cc7970d7e1fc485d420d8c8a190c4e6400380060e9a0f2c003049d078e001821c8327000c10c40838006020a072c00301c905fe00182fc82bf000c0f14155800621220a0c0030f0504c600190b0824b000c092411780060d6a089c0030c7d040e2798dad0f4a37aa077c36f1575037e28c83aa8173031487640a587420f5a003c59f000d027650883d113dd021603d89dc8103254c23b894e80ff0e0c48740738bce0b42035c5e7043d01262f38364808f19f40894043867614ea01dc5c702bd004e3248140801f19fc152400d86b20ad2002c6490ec9000e00186310c7226dc4fd4003800618ac35685910d220034007901f000a0ecc0408013085e08ac24f8155148d003e28485070ada00141d980810b3216845418b09001e1144236820d0085003e284850b014a001421785090a0e15b4587803b1601003600283b301021424283862b0d5a15b42c88691160a2c2c5868013086228a406f8a390172116416d85071365000e002802d076616642c885090a160204001800f152e00348a683ff041a0fb41f384c30092114405c8047150629f452582cb085e120401c860f188a1dbc06584270d921acc08b4047800a0ecc04080b908a2012454b802d0b32164402182cb0c1e311461180cb084e0f7435981172111010e00283b3152e2c2452e842f1c2d00360018005076602042cc85a1001a29f453d842f08da2a0401dc45512e5004e2848507010a262c6c18990801b16842cc846d0c72136c0078003000a0ecc04086310a0e1644284850d00760b2c355860f0a86004c115842f019a3cdc5838a910a26011c26184c1097e010c0068d2314d2132c4fa40479352269427589c4802716442cc800f0b4218e426d8003000a0ecc040803b0596183c355846d0a0e14244bd849f00262c1c5238127013613046228a911846144c6918988802700141d980810006003c01d85910b32168431c84db0596183c1f286ab0bee11b40238a97005a18c41fc876f0eaa004c26184c1097e311421386c9023a)) (q (ReplayFast.packedGroup 6 0xa8c08d80f10dc61ac412686c6800b0e3413c864b09fe19d40bd80050e0905ee01a838d0a1e131c3cc87d902f63c24119c217043b13a41a0824282f725fc0bd8073133505ee13c83410e5100161c68279006a37a4002807313360d0410e8318800b195c00b850f09fe19d4263840d0b6e395c299817b042e13940024217846627820bdc5b70cea13fc2068e570baa0e3462f8279002e154c325850f09d20d0412184d7042e1f843ef812d025e1e7c3958f090a360a8c14f887513ae0ed408d80f10a9a1b8c0d6817b0d61087618a83ca806b0e3410e8035119213f44a840358a1e087401a848b071a139447681910009087610e899880270644272832d079e1e8409587690ef6004a10ec38d098e087446b81fb13c213a477a87e10e3642fa10ec21d11d908e627285b70c960d1c34587df0eee0a2a10ec38d0e3a0cb200bc239071a087412a8073002e266a12accdb119108e614b821d071a131c2878233002e278210ec38d0c960a844bd85b705aa2784274878f068e1a2c3f0879f0a2e14540c5818f076e25ec27483470d161f943a587d91bd21f8439389db11ae087411c904d12b508e61a990c6843b0d1c2e384e910e221d412c904d12b607f41a9813b0372003c11c8ea7126e0ec44d1809104ea0bdc12a80eb072a11e410e42d58542143c2638233846601cc01a42a193320a5e272848b078d0a2e24584e506c9095e32e82968467310411941fb846607ec356854513b508ce0fd82330d5a276c48380731bde23442f38933068a2762119c1fb0d4e06120fdc07303f643a44e641fb83f61aa44ef41fb938e16b427f88d3075a10340fd84f1137e0c441b790d71b7107ee20685d90b5a13fc33a81ef19f907de31390a483e707ec38c40739f0e01ca085c2d90b8501ce68980730d52150a039c30d06be01cc4af89570bc2258408584f309e2254c4ae84c31eb2253c1e684e5077232c46b58391071e34bc6348d52821701cc2e8830d12be17844b0895707fa0d7c085894f05d21e5a085c073061a257c4ab848b1eb2254c207845f0fd607cc1f184d880e700ec13c830d07fa17641af85e30bc2189c316862f06720da403989c70e5a2794085823312760c2c1848e3d065e0e7c0fb8c92846700ec19c816105aa0e1a085c9f7138e00ec13c8f59130a0f341dc8233021601f47b1423386160c246a0407380760ce42f083fd046627341d685ad081a01ca119c03b046613cc1af82570146058212bc27906be178c320833906d2122c31286590cba18b41fe825712e60bf44c9810b1259095e19c840d0b6201ca119c36900760ce41af85e30c82178413c83fd0bb2174485d828b08161fb43f587f302561e543bb872b1b961d2c3da81ed0b02137411980ed02b508ce15082a305fe0c040c5802b046609642ff860307320fec06290891112216412b886c85db189c31782ec83cb19bc0f2400f827607f400743ad92f60eb41f485cf0076255c7c382df11a50fa64bd836f12ae0ce4215904d0cb2437c3f389d31e0242b43f9899f1bd6271a1f1c12b09b90eb62e787d5007600fc46990c11bde24d21bbc33707d1022e027828101161efa020c5d90081050e0a1803e86e7191c2dd87fe86d70de46de4105822a26c408241df87c6077a071c6f70d3500fe01f80e284d300fc13442c1807e0eb2138c03f04e1078e01f81e2832700fc0c9420b807e082a139c03f20e1003e01f800e801b00fc0064143807e050a0a0c03f028109be01f873684bb00fc2944251807e1082127c03f0e49052e01f814a847f00fc24c41a7807e1b32023c03f008d051e01f87ae811700fc3384071807e1952012c03f0049017601f807080b7176404540598b9e0b7a02bd0fd070a139c18440558b6e051a022d0c10075010682487bb0fb900fe02a8041113e015c022803f00ba139c4374041910600fc020913480af00fc022846f10c5015601f804508de015c02a805900b61ab435484c5142a3b64139823f10c6093c0d3818504c220220d3c045007e069c699424f89e63e14441423f80f621da115c9471385017602e8a0e82c3057487a816083bf3c642038e6903be130c3c441a79726115c69b414d86ba00ea019c75b007500660c285f50066053412f833d0b5e19dc2ee81f506ce08ac34286130c2e00640d380a7221e1cf2115c1f50bba19dc3f087d91c4e37a430c8621014e443a0a6c693010900ce019869300f6255a019c5f504de0df47fe8fdd027605bc0b880b502b23d6c1be8f970bea3ff46f98033027605ba089c2c10225051e245840d1d6100ee1278693045622c40a688f5028e244440e80e311fa08fc48e86af1ca200ec480423f845622c40a68d1311e908ae128818504561aac48f422b84a206143c0823f11fa051c48884e904ba16fc206814d11ea06e4478865d06ee08aa12ec23f11fa051c488825d09c6247212ec14d06ae23d211fc25d047e247a12ec2510d560612128c37304a216cc2fb8207029a23d40dc88f103de177412e836b123e14fc3f7891f028e244411f826b11fa2ad421d436b86e6053447a825d037223c42fb82070d520df448e826b06920dac68b43738bee053447a835707de1aba128c5f707de051c48886af06e6051c7188910829b051c488814d04a238c447e4251880224740a382511221102e39e87ef05710536200891d028e24440a6837384a2) (ReplayFast.packedGroup 6 0x8452880350a062b8c00b8a4101a205d437d86fd0e021d74376870b0ec2017c80b8ad9095200b200bcadb14ea005c511802b15aa100c0108a51024e2b7c84187d6802f2b6c53a803700562b5400b814f1482008452880d1018a00d472a86fb0dfa1c04376870b0ec2405c254804b15b200b61d28eb320ea11442128fa10f5a01445728f7920f200b200bc037145e005c520802114a2034453a8a2f15b600ac56a8403006a395437d875d0dda405c254803915b23824759403987e6015200bca7515b600d40a78a2315be005c84d403795b600845288a6501ae00e45178079006d00e653a802114a2299456d80c500562b5401a85830b1200e403b8a23007a1bd456f90351caa410425486fb0e9e012c56c8eb315c6114426584f91fa604ca025cadb14ea00d472a86fb0eba140c28083f307ca0f5201cc02114a2035c01c85050a061ad401ec6fd009a29d201bc0bb00562b540108a51007200d428285030d6a00dc377845108ae040456c84a91d6500de2828503015500b655f80c1151100ae56d84ff0a0600b401583bd085e2b7a016c02b14ea03540258a41005a1d0c0108a51007200d402981c3006e2aa40e981cd157e2a241588e22806f00845288039006a1d0c01680530386012c52081270ea21d7456d8037145e032c3d3803c806f012c52081270eaa1b4c3a8875d005a015456c8037019a1ba451140558a06140422b83d480971d0c375802114a200d41d38ade807b2b6484f8ae2806f1d0c3ac802114a200e401a850109fe0ffc3d381c300a602ec0638a2f1552221c0258ae480570fdc56d40218246015401b80e114ca29d405a8a41021e033c010802b15aa00d401e8ad90f3a0ffc228822d145e05a45698149059624aa01ec03509fe03c411e403780562b5428084a909762b8c56c83f1014a1d343c8803714ca00f427b84cb15bd00f656c845515b500de0158ad507e21404052874d0f22058c0b28a2f07ba2b4a015c02b1552015450d812314ea00dc532803d1482036404a403780562aa40b28163006d00f653a802b155200f403c8074807b034c53a802915b600d428285031caa1bec358803d01d502561c98abe80eb28bc0b4838b15a500de5698247145d00ae53a8111157e2b6c091840300562b940f48887028e28bc0668a23098a140c25484bb15c62b6410786e1212500ae09180c500aa00d4282850303ae0fec0158a8903c201743e680cd145e288c01b80270d6e01d404a86b1019e043a015c1d700aa00ac04a84e1016a299452081790181044602a812111d103ae7f98ad88183141427f8299032d0156091805501d62a6416e8abf0182075c25b907715c903ae02a8a1b039207140e580eb157e2a24572866f096e12ec16b840702bd03ae0e481cb157e41e4572405594ea0b1c282850101d62a640d8871300a9013601a804c81d703ac53a40f1893e2b7a04ac4bb15b200f401a809507ea1d8a075c2e315a60b741c48abe81ab031456d40c1943607240eb81cf15322b9454482e105ce044a04ac5030a0212a425d8ad907ea0f5a02ac0350df6013672a8ada806b1414280804d14ea046408e811514822afc5288055058e0b7470f8a990e2200d202aca75022a294408c8a41023a2afc0888a1b01b100d628284ff05260ac40cb8a88800b00144e840178da23952002c50f098e085c002895b1216192c2da834104f200461b383e6800b242c00284c703f6278446b834b0322192c0924005807e00d4002801112b60dac008897b000a256c01a8017071a24dc13b84c703f6278427485b7081a21d4325834705ee03ac3c587e10fbe1f643f287270e56317c3a5829f201203540c5818f087e10e41fd80c100aa276c2fd91410739015604881fd0b8e39aa008c03500e628641c682391331001601a8017071a192c26380050a2200443ec805512fe01cc4cd857d06821a2a02ac0110fb21dd400b80050a260e34325850f043a03c424584e50941004600b80050a260e340c68511005600d4103850f18be2664206805510ea025407884e90682087414d8dc30fc204b4097848f0021025602a8875071a005c01a8005133237a4289818d0a2200ac13c82070c96143c27f8675023605ec382848f0922133c26480f1081a09e41a0821d063e1f840fc80118e4e004421c843f0da6030404a417b90ea103462f84c70c3a085c274821d09ae1f84096812f0e4e10e421f83fb018205ec816411b80aa21d41c68017006a00144cc840d18be144c0c68511005609e4103864b0a1e13fc33a84c7091a085c38284e9043a12ac26b87e1074604b40978727002210e421f86d3018240b202ac38d002e00d40028999081a317c289818d0a2200ac13c82070c96143c27f8675091613943cb90430e0a04b4097811b046612ac1d1805509421de43bb87270fbe34a410e80c1205a22ac367423382360e3400b8035000a266462f9043025e04b413c864b09fe19d424587050f2e13942068513031a144401582070a1e015425083fb0ef21ddc39387df1a520874060902d115605ee369874d00220e8c22a853707b1046e0398034800b07d400240d581aa034c26b40f1898e085a002c38d0a1e131c002848b12f603c43ec823281e30014245897b0b6e103443888750922123c1c682790c96143c27f8675098e37a472b821709d20d04239868b063e1f7c097872b089a)))) (q (q (ReplayFast.packedGroup 6 0x33600489bc817b002447740b980120d8205ac00911e502660048920812f00244ee40938012273a044c00913a9020600489c080e700244ac406f80122682033c0090699016e1058204806300240184029801200a202cc00900cd01160048a108087191c13c881a80830f444d740379c4a094a019c12301c900c62fb80c6804f07dc09482ec803b025c5ac8d5280130024009c07b0002277a004c03300621ab40c280270012004c346833706ba00ec860892706de211c4218037171e37ac162801d12bd00de13085d90fde1fcc3ca874b08ba19843ee403386ae004a018c6ad030a009c0048013066e01cc135835712a642dc4af803109e2257401981df12c900ce1b785d90f5215ec3f7837712c100c62d982610bb20dbc0f7845f15721fbc38d8e270876038c17240278012004c03983571181002635683af0d5a06140098009004e0da419b807303ea00c446d80330c3e196432d831911c623643f381df0fe637ac467403386d22e3c3f58dcb04921ed401d40318d5a06140098009004e01cc19b803106d242b446988d90e5a0532018c1f50d5a06140098009004e01cc46385b106d20cdc2ec86971f7a1eec20685ff11b6154c20f91151c29009e1b4868f066e17640f8904902a20b7c09b8f6b0e2a1eec42c873d01e500261b480130d1e0cdc35681850bb200cc00481f1008601048248151217a0b7c7b580270e2a21644c68399072e3a442ad855d023a02f4181400980e61ab40c28013066e176400488b703ea3f4a004c0730062236c403880300661ab40c2808906d2004c19b8d3b0d1a176401b8b8f01321fbc3f587f31c4e1e546e5874b0c060e641cb80c5023a203418e82a90476002200ec1350126007201bc6590cb6238c46c8493012604d2018c03100671ab41d740318d5a0614009833700e602241b4868f0bb200c406b88df100e200c0448315066e02d41b485d91ed61a5c7de8399072e1eec20783ed023a17fc301855b017100c61b485d903e2010c020904902a20b7c7b58fbd004e1eec42c898d07320e5c207845d0ab6157405e830e802701cc35681850bb2400404480cd04c200cc009836903e20104824815106763dac7de87bb07320e5c20785db08b9004e01886ad00e60614066804504c2400433c896100b200ec87b89650cda004c4a785cf14aa18bc1358ead0df23efc70581a90356153c45f806f006d004e3568073019a0114800896100b200ec019801312ad01663568073030a0334022900112c200c401982610bb20bc43ad858f12ae253c35d84e50aa60eec4b2826b019e0dbc69340318d5a01cc0c280cd008a00cc80085d90002016401d82f10eb6163c02d8ea906da1fbc3f587951b96117473e808112ae253c23a82c909ca0e047ad803080b7249c0a8892c80b343044a08433124d01160c28261200206e409d826b06a23e7c01d81a921823ab44a04033819a1ab40c28033088606e409d893b06a20112019c0cd0d5a061480080591f0a257c4fb836902a242e4019898480b31ab40c280cd04c201cc800808900b2257c32f90b70102254c4ae865b09ea016a02cc15100b20bf2066c07301aa22dc6f788c1019a034c46d90b71f0a233c46c823511a5034e03986ad030a035445b8def1182033419c900106d2034c46380890bb2035e20681f51ecd033603986ad030a035445b8def11820da406988c72002237c01d88d305e20ee42c780cd11b6139410c84f3119e0b2413583af1a5d035603986ad2002237c27f81850ce63aa432e87ed0fd6035401d88d305e219242cb87bf118209ec3e58ea5090e36cc46d40d58d5a061475487ed0cba01cc80088df0ce6263c2438db311b6122c46940d380e61ab480088df030a19cc3ad865f0076236c469848b01a622dc2a48ea881a701cc469865f11b6122c800875b0be600ec6f788c106d20ce413c872d0c4a236432c88e303be233c017812b00d103460c88dc71d320842067c66d0a9a1ce408540cd9b420bc2063c0010d5d03062fb826a817f44bc89040938c7a0a240738250810b09940c2402f82b600bc0ae40698bca0aea00ec66f02a90006349807b000202fc35586a900d2061449a8957003a05f44e940698d561aa4349807b017e17c4332818512ae0a9c042406784620cf41a488ba803b255c19e8084803304e4889400b86b2174c05181f304e500063558185003a1aa43558019017e1a4c03d800b000222d41bf8093021a019c89f89590b0e097c1ad400b82720dfc89188b50cd20004049810d117202c4033913f138e01a406d897b001610b4274838b0061019e45c8f94803b0dfc89188b50d521aac00c817102de2d5445c810702ba056470f8117055a1274415801d0046019c29e40bf82761aa41be86ab003205c40b7900f0a8a445a05dc4b703c902d60f781f5118102ae1418236814b3b0405182fa812b069415240258cfe05041018024810707ac1ef407985de01de182830700b901d609d815c80bf13ac27489c680ab0d1c01d405389d6271a028c65b091a18a43ec86890af215fc398400f86a6003a026c11f01b1012e31b81e2807b0db417c4039809e02fa01bc023010500d62e28444805b0a543db402b8c4e0aca014c92914310086001846c802f00ac56a802114a22b6c2018a75018a005c01480271482288c093814f14ca420c81a401795b629d4062802b15aa) (q (ReplayFast.packedGroup 6 0x336759844e818300ec19c80e0817b10d401940b584f20ce40354037806e03ca04cc101019a034c27789fe806f13cc06c40338002266401980370fd60ca4007897b01ce19146df8018806f00cc2f382091d8e196c4c08311125900ce4bd801b129e039c4c284e70259001e08b813b000e00cc1b181708067045c0dc8001000e00cc04c803b0a7e1fb4397865d027641fc16940078002045c05381b90276056c00382590182019403a8f5b201e069c0f680fb06c600cc04c80370a7d001e08b8007201e01d2003c13b02b6001c03a8f5b016a00c40c782bc800f02b409d80bd01ea037402e833307fe001a05ec0ad02763e7c03880751eb602d42cf812708d902d601881a68133002c04c8345017900ce00588b7068a02d2011c287101d006e7c2823f0036008c85b813d006605b2011d0b7047e006c011813f006740ec05840239b6618cc33e862d0066052c11f8023216e419409e84df0b3a06dc2d385950c7a197c0b482e30312033c08d815d207605fa08dc0b90332067c01882b7202a046a067c19b005e08a406741218e7e438208fc0610d0d00fe02f803e81ab25ec02f8096807f139406d400fa19e3f740fe90e301aa0b3c007803f02260d4c090400f807e044c01880db012e122c1b580d703fe003c07240d581aa0d4c0fe811f059e27fc27490e302430024185800b1a89047e01f821e8227047c06d80c781ce139404b408d82420234137407f826a3b1a004c00100fe002406383850612285c089806100161a1c0ea87d9075236a40ef818587563b1a0a6c14d0309015e02b81848237046c0c24035806a061202dc05b030900960128184801f003c0c241d78ca606120e9d0c9030907461918184839b428c0c241cb84e206120dec1bd030907261318184834306840c2404b809606120a0c1410309071e1058184838b07440c241bb837606120e1c827030905160a28184836b1c5c0c240ff81fe06120d8cf83030906be7e681848357106c0c2400d801a06120d4c6670309069e7938184834b23840c2419787860612098c1310309064e2a081848323111c0c2418f9fca06120c6c5610309062e306818482fb18240c2417b8c0e06120bcc605030905962f7818482bf17140c241558b8206120a8c267030901fe85b8f8500fe044c03083a90bd200046d9813d142e18f40178de3062613d419b836307021a747d987eb06520b6c00c40fba2323fbc07d414d83763784783407984fe01e2029c34f00a5003e2e3800e828f000406a404b851a012a036c00b00d9050631b819280730a1401c41218b96067c090413f827a05c209ac65b01c504ce6e4822a824f049c3d340cf882e0562063ca1702260c241c28ddd00fd015e2f780af04d101561b3836f019d011e336854a807b0c442c540198002311c005803d116e011c00c853e807b00f4023c8db0cbe3e1485b88c711a6236415788ce807b234c2738ddd008e0c4409688c080331fac194813511a5002e1a4801900aa236c005834900aa0004623400b801604ec02b834900aa22dc32e803d119e3aec469403d80aa002c33f8347069200ec027828111fe169c018818511a637743298003007901561a3803b0016015c3cd805480af002c19b81b880ab0064005800113fe050c1cd90cd02560ad44cc4053827e432a00cd01b00170cdc19e805500023cfc0a08019018e002c02b894f00a603f64af896b09e6254a02bc0a300ae1052029c2bf0b76257c4ab8dd712a5002e029800b01ee3192063c33d000225ac19e8141028e3cfc7ac8053129e16ec15f89571c9225944af8ddd03be038a05fc645091602fa00cc3371e7e006402a837b028e050419e814d12be255c1108ddd09e604cc4a980c71eb217bc134894f0046097407e414d8002298a07ec2bf0292257c4ab838312c1014e4a780fd00a505267c68bc1138d051e000833d06de01ec4ad414180020cf44b581411e7e0cf476d8f85129e3e343ec8da901c61d9c85b895282830cf44ab413982d2449a09bc32108bd01462788050825b0cf42f3812d06aa1f643088686826b139c787412f836a1fac1a082b91b76373a071c0e3008e00044f8803d06862572023c8d9000227c4099803d12ba038c0978047030a16bc0d74047807a257400089f101c600ec1958133008e27a42da81ae808f00f44ae800113e2038c0998047038e2602023c00113e200f44ae8369007a257400089f101c609e409987e30cb227ac2f58047137e2794273833e825f236400089f1026600f44ae80e3035e16d42dd812e826700f44ae833d01c504be4f481a7130100f600089f10bce038c1b7803d219e128c46c8313137e191455d403d800227c4071803b065600f41b590e30296236406385a713ca138c340898101220c8a01ec00113e2038c1b785e712720c4c01e825706e6096446c8cff130104b60fa83750bce1a5a092cdbf0692096c7424121813e09ba08fc0fd00a6261208dc23f0036137c7f0815921fe099202bc2ab21f100260048056813b002404e41198012247208bc00907c101b6004806c8227002487e411180124312087c0091391042e0048a00820300244d440c78012031a079c009127903c60048a0881d7002447540e78012265a072c0091371038e00489ee81c300244b440db801227f206cc0091261035e004894881ab002450c40d3801227ca067c00912d9) (ReplayFast.packedGroup 6 0x13c427980e301ca077c3a08044801b02d40a34003828e000400180db0232003406b827700430384060806a801b051c27880e301ae09dc0a3865d09e6039401481df008a025c2808a070f51000e0018033001e0004004814706de001c06d81470bce1034075825b03de1f1c2df83970e961632001c00f000200240a3836f00063c443f9874b000e0e5c12d80ea800f0cdc0034003828e04ec00780010012003401b865d005e0cdc001400d8062057c000800f0cfe00240b287b11be604c41d28201004a02240a381df0212037c192800700071f1c0754001801a036c0068001007e000c0108039008e039407580e1028e37ac3f58dcb1cfa035a023c0390042000c000803f001a051c0268047091601bc039805900d101360268039001a00040018021018e036426584cd0256109401f81470526179c0728e2f0fde1fac070871b0ed6372c0fa804f01d60cec4108f6504fa16e409b8147026a02dc3e38393023a346c0ba82110dfa073c43f404f83ca0e1c2c9404d806200e4006800100060084063815f013e109401f8147009e03642438633008e04ac26684cb0bce039471787ef0fda1fac3b587771b9603840fa804d01e60e1c05380b102b20574227846508ce02cc076833707660fcc24283190eda185c3c684a509d901360fa81470bce38bc3f78e2701d61a6c0a385e71c5e1fac163833b1eca16e4018833b028e04d471787ed0efa02a417980e301e2410404c809d0965011e0a380e509e6103c18d4039801a000406384a300620d3c140815f013e00fc3df8053040209bc14e809501060722010c03102ca000401f800d018e057c04f87b1006a00840a081ab006202840af8147009e0f0401c9097031a072c07c84a705860bd4183833701d60eac3e3403980620f6c7bc8244804300c401a80a102be027c027867f069e04c415e8197011a40f403b9066800700341b781468003003401c866300020134001805501c9000e01881090952013c228816515da35ec6548047018a015c1418021000610440ca8d771ae60e8406a4055828e040c04b403986c60134254800d028e00e42f3805d01360154163810d09e6103c1f58cc318a21dac05b810480bb0d3c09d805300ea403c047808a80ab00340724039806205940ef81390982130c02a813b02ce026c337803880ab05b402a80ad015e0d3c02e809b0cde01e403b81d90366090407b82c080ab00c40ad815d01ee032402b8199015607740f3828303d607240c4404d801a051c04081351ab60394020c041012d00d601881a4801b003401a84a301f6003401a84a301a600fc096895e806b0034031803500aa00fc026405580160034031803501a6209407e809b1acd013605f80d2806b003406980fd001e1efc09d8f9f01de167c101805301be03a409a400d802600c407e81010032003401980550062002c01f8187001a00c41498ae11ade328c062883317d6043c24187730e0605d408e81151a8a310c01a80bb0099043e1fb83f31ad641d46b64101840e0a4c00581008217254c0ea895681fb03f41ac83370526004c080c5e70032138c1b785bd02021f843f786850c223b1a080c031006607bc2de825b0e36389c19382151cda1a6c048909903a21b4c204870d08c640fa077c5e701de006207ec34f06b203ee069895f0686236a06ac03107a60fcc1df40bf92be236c765893a8103131c087848b010102361bd808c80ab3e343ef877709d602fa01fc01b00aa00cc01f801b01aa0156018800c8003000402a40f5800203f2014c00100510016000800481e7000410d40e780020dc206ec00112550366000810a81a700044ff40cf8002256a04dc0010701004600589f70b6a004204cc18d036a3acc0e64093919a139c4654047a24e05ca020c047008202260188f59080605dc0a28e0903561fa479a81a880cb100c262803102ca42740188f59028a06ac3f480650351011e01881c30083051c0198135216e038c06d84f11d4100d60948031098a006c2018041011200d40e1803f006500d60448129098a100c018907902ee388c02781af20ce006c7f88001006a051c04c80e301e2036c07281c10bca00cc168891b008e027201ac04102521314201803120f2006c81d80348113010409484c5080600c483c801b2076025c01ac05f0066089c01a80a3111e0212020c129098a100c018907902ee388c02781af20ce006c7f880010082075c67d84090136271c04981470112177c04040938126034c4e3409b838600cc23781c5009e06bc00d809b1f1a1f7c3bb80cf224202fc0958f4f0301033e07186b913ed026e00d814701b604d40e1803308a2026c27880e2813736546cc8d9f1b1e330c6f383a1018a14d41e2404182521314201803120f205dc711804f035e006c0008041010a00d401980cf013602646c783b901e1026e00d80cf006600047c6809b0fb2363c4b18da9077206fc4ff876713c5033e0198001138e024c067800b01b21344728899c81b3271c4e58132808304a42628403006241e40bb8e23009e06bc00d80010082271c04980cf01a7038c2688542819f051c037914b0101024e088820d012501060948ff120f205dc018906702f6011c00d809b1b2a033c071804113f1026e000809a819f04a42628403006241e40bb8e23009e06bc067803312c6070407840cf8252131481d8f45044d))) (q (q (ReplayFast.packedGroup 5 0x24185813b02e613843ce8123098206740e380130172092c008c009061635346a48b971a7e1164036400d80620a4c004830b0006114400680110b4e074c0b1813b01ba353c6a48c33192a0fec08a80c5045d004614980090616000c008801d006a00cc06e9128803b00c4001829306160024006801102a600747ac8131022e2b0a00ec031001a053c0a9816505260c2c001801d083a089406e802c803b00c40b2819303223d6a008c03102ca19fc00781310066004400e841d1eb6064a008c0310cfe04c40b280c2801b00c40b2829300120c2c006867f001e282c0088331066a04c4147804b006601c40aa847508da0b347ad801c802300c40b285a708da3fcc0b7400d80620594001800d0b4e072423681d3010e05bc09189ed1fee007c02d400d8062006c1498009061603746a58ac50262044a001c013006200347c280030aa60a4c014861f0cb2004406d80e5008a13cc0c680f10042003c66d80ea802300c40148659001a000c2a98011001e0dbc00c8dd10fc21f643cf8da91e2a00bc6f589b5031a26ca017cf850079004601880290c3e18440068f85005e257c03e818d002100be01880290cb2000c0178369025e13cc4da818d042626ca017c00b021500a60068f85000600a4017803712a6257c75d8956806f002c021402f8c8e003c0774029801a3e14011400d81c60034019801b0046191c0098ddb0072376c01b400d8036008c323800d028600a4009400d802600c4017801b0046062c0bc84a90006154c149800d014a028c30a844f019a03fc19b83b3096a294c0ab81b712821ef44b0400d801a008a017c01b0046169c7608013001b000c13680191ba21f646d4876712a5000e018800d0066000c254802e801b000c0068647007e13a42688012807f000c0068647216e00dc85b80d3007309b44af4037801e034c014c65b01dd003600184a90081000e0068029216e000a014c031005200cc0af80350f62028401b81a120fa130c0e54037806200cc017c18b0062057c3d8840502ca37cc3f483a503520f22014c5bb001a0a4c07181df00160fe43ec8da9030a004a006c00d0622038a006c03102fa059400687b1035610f40e584c300c9003685b803301c6077c006829300c205243ec8da900be004c1b787a9025a2592011c029006600340078003028e000406d803b01d610342df90e306220de41b781ed026a35c40248ea305ea06b40118044805300340078003028e00041b7803b01d600a41888134805307bc12d8345028e3b1c3f7879f0e36389c068825301e2029c012c03102be027c871813b06f208040b5810704dd0036070800100760ce40a380db001a) (ReplayFast.packedGroup 4 0xc400384e90066002400181ed1f320724127809104b204d410a86950125005601882930172002433f8003026206ec01a8325040204840d18c4903b600ac0d882bc8023002406980191ba21f646d4831100fd003600481b90046003400c80070046139c6e887d91bd2004406780e71f69004600b8dd10fb237a43f0856300621c6c2de800709d200cc0af800303de0c5c0a68952801b008c00c8dd10fb237a400e801e8017002c1498009066e06e40604007800e0dbc00940078026006c01182930022001c08f87d91b5200246da81350622006c01182930022001c08f87d91b52008478887a91bd2000c00f8051030e207c2de80150019008600d833f0045007e00d802300323ed400f40118036003c008801d0036008c19f801f8036257a00ec36f01a50046007801101ce0dbc008c00f0036008c32380111eb200cc2dd80131c92134400ac01b0046038c0ef801512c90046007801b0046004c0058187025a254a006c01b01e9001603d8004801300341b182930012026c00d80230c8e003c0928018801b0a4c004830b001a007400f8171027603746a58d4d1a922e5c008894502a60baa00fc00d0526378c00e800d027600c414980090616000c80780dd037a352c6a480bd16a500760068293003a032c57d8293001a378a00ec1710062)) (q (ReplayFast.packedGroup 2 0x4c1138161038e088c2618123185204d401383631c560014003801b0046003c00640118036044c003400d92be139c4ab4005803600340038023052602e400884e900660054004800521c600948078f98800b00340038023052602e400884e900660054004864700ce060c14880050fc21f6438d8da921c6) (ReplayFast.packedGroup 1 0x36000c000803a8007002c018800900060a4c002801b00223b0405180850826113c01181510c8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25689 : (runProg 6 (evenMask 217) (s25689,get4 s25689 0) p25689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h23 h32 h60 h64 h78 h79 h87 h96 h104 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u108 := (R u112 (R (R (R (R Z2502 u80 80) u104 104) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2504 u80 80) u104 104) u110 110) u111 111) 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s25689 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4174,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1067 117),Z5837,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R Z7190 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2882⟩,⟨⟨(R u65 Z207 65),(R (R Z4638 u60 60) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),(R (R Z6338 u80 80) u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2052 u48 48),(R (R Z7417 u80 80) u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3158⟩,⟨⟨(R Z515 u15 15),(R (R Z5370 u60 60) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1406 32),Z6646,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7612 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3472⟩,⟨⟨(R u65 Z845 65),(R (R Z5677 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z6938 u80 80),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u53 Z2725 53),(R (R Z7791 u110 110) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4312,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,Z5986,Z1110,Z1110⟩,⟨(R u117 Z1917 117),Z7216,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z269 78),(R (R Z4725 u60 60) u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1311,(R Z6426 u104 104),Z1311,Z1311⟩,⟨(R Z2157 u44 44),(R (R Z7447 u80 80) u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u68 Z580 68),Z5417,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,Z6740,Z1473,Z1473⟩,⟨Z2601,Z7652,Z2601,Z2601⟩,Z3538⟩,⟨⟨Z908,(R Z5715 u106 106),Z908,Z908⟩,⟨(R u1 Z1663 1),(R Z7003 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2747 117),Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4406,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u23 Z1132 23),Z6129,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z1957,(R Z7251 u104 104),Z1957,Z1957⟩,Z2946⟩,⟨⟨(R u4 Z347 4),(R (R Z5112 u60 60) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,Z6494,Z1338,Z1338⟩,⟨(R u112 (R u108 Z2273 108) 112),(R (R Z7477 u80 80) u104 104),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3339⟩,⟨⟨(R u78 Z632 78),(R (R Z5496 u60 60) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1507,(R Z6800 u104 104),Z1507,Z1507⟩,⟨Z2645,Z7689,Z2645,Z2645⟩,Z3596⟩,⟨⟨(R Z969 u87 87),(R Z5759 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1744,(R Z7073 u80 80),Z1744,Z1744⟩,(R u117 Z2780 117),Z3829⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4542 u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1197 32),Z6246,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1995,Z7332,Z1995,Z1995⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z424 65),Z5182,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z6556 u110 110),Z1381,Z1381⟩,⟨(R Z2346 u110 110),(R Z7533 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3390⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z5574 u60 60) u124 124),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R Z1548 u96 96),(R Z6857 u104 104),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2693,(R (R Z7727 u110 110) u111 111),Z2693,Z2693⟩,Z3645⟩,⟨⟨(R u68 Z1008 68),(R Z5788 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,Z7119,Z1805,Z1805⟩,(R u53 Z2818 53),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4180 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1087,(R (R Z5860 u60 60) u124 124),Z1087,Z1087⟩,⟨Z1871,(R Z7195 u80 80),Z1871,Z1871⟩,(R u128 Z2896 128)⟩,⟨⟨(R u65 Z214 65),(R (R Z4683 u60 60) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1276 121),Z6361,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),(R Z7427 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u79 Z532 79),(R (R (R Z5379 u60 60) u106 106) u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1441 u96 96),(R Z6666 u104 104),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7634,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3488⟩,⟨⟨Z859,Z5693,Z859,Z859⟩,⟨(R u32 Z1612 32),Z6957,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2732 53),Z7801,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4334,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1119,(R Z6014 u110 110),Z1119,Z1119⟩,⟨Z1928,Z7228,Z1928,Z1928⟩,(R u121 Z2931 121)⟩,⟨⟨(R u23 Z291 23),Z4730,(R u23 Z291 23),(R u23 Z291 23)⟩,⟨Z1320,Z6453,Z1320,Z1320⟩,⟨Z2189,(R (R Z7457 u80 80) u110 110),Z2189,Z2189⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u108 (R u68 Z592 68) 108),Z5429,(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1481,Z6750,Z1481,Z1481⟩,⟨Z2608,(R Z7657 u111 111),Z2608,Z2608⟩,Z3563⟩,⟨⟨Z915,Z5723,Z915,Z915⟩,⟨(R u65 Z1694 65),(R Z7018 u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2752 117),Z3787⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4412 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u23 Z1143 23),Z6162,(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R Z1973 u104 104),Z7258,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z361 68),Z5137,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1347,Z6506,Z1347,Z1347⟩,⟨Z2296,(R Z7495 u104 104),Z2296,Z2296⟩,Z3353⟩,⟨⟨(R u79 Z637 79),(R (R Z5506 u60 60) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1515 32),Z6820,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2658,(R Z7699 u104 104),Z2658,Z2658⟩,Z3617⟩,⟨⟨(R u4 Z978 4),(R Z5766 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),(R Z7080 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2784 117),Z3835⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4577 u60 60) u106 106) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z6270 u104 104),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2016,(R Z7340 u111 111),Z2016,Z2016⟩,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z431 65),Z5189,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R Z6577 u104 104),Z1388,Z1388⟩,⟨Z2356,(R Z7548 u110 110),Z2356,Z2356⟩,Z3418⟩,⟨⟨(R u79 Z748 79),(R (R Z5584 u60 60) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1557 32),Z6891,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2704,Z7739,Z2704,Z2704⟩,Z3677⟩,⟨⟨(R u68 Z1015 68),(R (R Z5804 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,(R Z7131 u104 104),Z1815,Z1815⟩,(R u53 (R u23 Z2822 23) 53),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4258,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1097,(R (R Z5866 u60 60) u124 124),Z1097,Z1097⟩,⟨(R u117 Z1900 117),(R Z7200 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2914 57)⟩,⟨⟨Z228,(R (R Z4697 u60 60) u124 124),Z228,Z228⟩,⟨Z1282,(R Z6378 u104 104),Z1282,Z1282⟩,⟨(R u57 Z2102 57),(R Z7432 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3209 u110 110)⟩,⟨⟨Z546,(R (R Z5394 u60 60) u124 124),Z546,Z546⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6716 u80 80),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2573,(R Z7639 u110 110),Z2573,Z2573⟩,Z3495⟩,⟨⟨Z882,Z5698,Z882,Z882⟩,⟨(R u32 Z1620 32),(R Z6976 u104 104),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u117 Z2738 117),(R (R Z7819 u104 104) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4357 u60 60) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1123,Z6070,Z1123,Z1123⟩,⟨Z1937,Z7238,Z1937,Z1937⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z330 u87 87),(R (R Z5085 u60 60) u124 124),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1328,(R Z6470 u104 104),Z1328,Z1328⟩,⟨(R Z2212 u44 44),(R (R Z7464 u80 80) u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3317⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5462,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1497,(R Z6780 u80 80),Z1497,Z1497⟩,⟨Z2613,Z7665,Z2613,Z2613⟩,Z3577⟩,⟨⟨Z941,Z5730,Z941,Z941⟩,⟨Z1706,Z7042,Z1706,Z1706⟩,(R u53 Z2756 53),Z3803⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4482,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u23 Z1152 23),Z6193,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1977,(R (R Z7287 u110 110) u111 111),Z1977,Z1977⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z389 1),(R Z5153 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,Z6526,Z1363,Z1363⟩,⟨Z2316,Z7504,Z2316,Z2316⟩,Z3373⟩,⟨⟨(R u78 Z684 78),Z5531,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1533,Z6827,Z1533,Z1533⟩,⟨Z2665,(R Z7706 u104 104),Z2665,Z2665⟩,Z3632⟩,⟨⟨(R u4 Z986 4),(R Z5778 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,Z7093,Z1782,Z1782⟩,(R u117 Z2788 117),Z3854⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4585 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z6302 u80 80),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7401 u80 80),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z462 u14 14),(R (R Z5324 u60 60) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1392,(R Z6606 u104 104),Z1392,Z1392⟩,⟨Z2413,Z7567,Z2413,Z2413⟩,Z3425⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u111 111),Z5655,(R (R (R u79 Z755 79) u80 80) u111 111),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨(R u23 Z1564 23),Z6899,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2715,(R (R Z7763 u110 110) u111 111),Z2715,Z2715⟩,Z3692⟩,⟨⟨(R u53 Z1032 53),(R (R Z5815 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R Z7139 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2843 117),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4302 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,(R (R Z5872 u60 60) u124 124),Z1102,Z1102⟩,⟨(R u117 Z1909 117),Z7208,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2919 57)⟩,⟨⟨(R Z254 u14 14),(R (R Z4721 u60 60) u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1302,Z6409,Z1302,Z1302⟩,⟨(R u121 Z2126 121),(R Z7437 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R Z5412 u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1469,(R Z6728 u111 111),Z1469,Z1469⟩,⟨Z2583,(R Z7646 u104 104),Z2583,Z2583⟩,Z3530⟩,⟨⟨Z892,(R (R Z5706 u60 60) u124 124),Z892,Z892⟩,⟨(R (R u32 Z1630 32) u64 64),Z6985,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2742 117),(R (R (R Z7837 u104 104) u110 110) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4378,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,(R Z6086 u110 110),Z1127,Z1127⟩,⟨Z1945,(R Z7244 u110 110),Z1945,Z1945⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z340 4),Z5104,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1334,(R Z6481 u111 111),Z1334,Z1334⟩,⟨(R u108 Z2223 108),(R (R Z7471 u80 80) u111 111),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3331⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z5478 u60 60) u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1501 32),(R Z6785 u80 80),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2623,(R Z7676 u104 104),Z2623,Z2623⟩,Z3591⟩,⟨⟨(R Z964 u87 87),(R (R Z5750 u60 60) u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1729,(R Z7068 u80 80),Z1729,Z1729⟩,(R u53 Z2760 53),Z3823⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4503 u60 60) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,(R Z6210 u104 104),Z1182,Z1182⟩,⟨Z1986,(R Z7300 u80 80),Z1986,Z1986⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5162 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z6541,Z1372,Z1372⟩,⟨Z2321,Z7513,Z2321,Z2321⟩,Z3382⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5549 u106 106),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u78 Z1543 78),(R Z6835 u110 110),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2673,(R Z7715 u111 111),Z2673,Z2673⟩,Z3639⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5783 u60 60) u106 106) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,(R Z7112 u104 104),Z1790,Z1790⟩,(R u53 Z2808 53),Z3873⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4609 u60 60) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),(R Z6318 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2034,(R (R Z7407 u80 80) u110 110),Z2034,Z2034⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z478 78),(R Z5353 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1396,(R Z6630 u104 104),Z1396,Z1396⟩,⟨(R (R Z2425 u15 15) u48 48),Z7586,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3446⟩,⟨⟨(R u1 Z814 1),(R Z5666 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1591 79),Z6906,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u53 Z2721 53),(R Z7779 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3712⟩,⟨⟨(R u53 Z1043 53),(R (R Z5829 u60 60) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1834 4),(R Z7161 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2865,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4177 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1069 117),(R (R Z5854 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z7191 u80 80),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z208 65),(R (R Z4640 u60 60) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),(R Z6342 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2055 u48 48),(R Z7423 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R Z3179 u64 64)⟩,⟨⟨Z517,Z5371,Z517,Z517⟩,⟨(R Z1418 u60 60),(R (R Z6657 u104 104) u110 110),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7615 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3475⟩,⟨⟨(R u65 Z849 65),Z5681,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1608 32),(R (R Z6940 u80 80) u104 104),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2726 53),(R Z7794 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4314,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,Z5989,Z1113,Z1113⟩,⟨Z1919,Z7217,Z1919,Z1919⟩,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z274 78),(R (R Z4726 u60 60) u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1313,(R Z6434 u110 110),Z1313,Z1313⟩,⟨(R Z2159 u44 44),(R (R Z7449 u80 80) u110 110),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u108 (R u68 Z581 68) 108),Z5420,(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨Z1474,(R Z6742 u104 104),Z1474,Z1474⟩,⟨Z2602,Z7653,Z2602,Z2602⟩,Z3539⟩,⟨⟨Z911,(R Z5716 u106 106),Z911,Z911⟩,⟨Z1680,Z7009,Z1680,Z1680⟩,(R u117 Z2748 117),Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4409 u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u23 Z1135 23),Z6138,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1969,(R Z7253 u110 110),Z1969,Z1969⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z351 4),Z5113,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1339,Z6496,Z1339,Z1339⟩,⟨(R u112 (R u108 Z2275 108) 112),(R (R (R Z7483 u80 80) u110 110) u111 111),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,Z3341⟩,⟨⟨(R u78 Z633 78),(R (R Z5500 u60 60) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1509,Z6804,Z1509,Z1509⟩,⟨Z2646,(R Z7691 u104 104),Z2646,Z2646⟩,Z3613⟩,⟨⟨Z970,(R Z5760 u106 106),Z970,Z970⟩,⟨Z1750,(R Z7075 u80 80),Z1750,Z1750⟩,(R u117 Z2781 117),Z3830⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4544 u60 60) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1202 32),Z6250,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2000,Z7333,Z2000,Z2000⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5184 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z6557 u111 111),Z1384,Z1384⟩,⟨(R Z2347 u111 111),Z7539,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3412⟩,⟨⟨(R u79 Z742 79),Z5575,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1553,Z6861,Z1553,Z1553⟩,⟨Z2695,Z7733,Z2695,Z2695⟩,Z3651⟩,⟨⟨(R u68 Z1010 68),Z5790,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,(R Z7122 u104 104),Z1808,Z1808⟩,(R u53 (R u23 Z2819 23) 53),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4182,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,(R (R Z5861 u60 60) u124 124),Z1088,Z1088⟩,⟨(R u53 Z1874 53),(R (R Z7196 u80 80) u104 104),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u128 Z2900 128)⟩,⟨⟨(R u65 Z218 65),(R (R Z4684 u60 60) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1277 121),Z6370,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R (R Z7428 u80 80) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3183⟩,⟨⟨Z535,(R Z5381 u106 106),Z535,Z535⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z6690 u110 110) u111 111),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7635,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3489⟩,⟨⟨Z864,Z5694,Z864,Z864⟩,⟨(R u32 Z1614 32),Z6964,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2735 53),(R (R Z7805 u104 104) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4338,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1120,Z6022,Z1120,Z1120⟩,⟨Z1931,Z7229,Z1931,Z1931⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z303 u15 15),Z4731,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1325,Z6454,Z1325,Z1325⟩,⟨Z2206,(R Z7459 u80 80),Z2206,Z2206⟩,(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨Z599,Z5430,Z599,Z599⟩,⟨Z1485,Z6753,Z1485,Z1485⟩,⟨Z2609,Z7658,Z2609,Z2609⟩,Z3566⟩,⟨⟨Z916,Z5726,Z916,Z916⟩,⟨(R u65 Z1698 65),(R (R Z7023 u104 104) u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2753,Z3789⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4414,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u23 Z1146 23),(R Z6174 u80 80),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7259 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z366 68),(R Z5138 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,(R Z6509 u104 104),Z1349,Z1349⟩,⟨Z2299,Z7501,Z2299,Z2299⟩,Z3355⟩,⟨⟨(R u79 Z641 79),(R (R Z5507 u60 60) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1518,Z6821,Z1518,Z1518⟩,⟨Z2660,(R Z7701 u110 110),Z2660,Z2660⟩,Z3619⟩,⟨⟨(R u4 Z980 4),(R Z5767 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),Z7086,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2785 117),Z3837⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1230 u87 87) u96 96),Z6286,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2022,(R Z7377 u104 104),Z2022,Z2022⟩,(R u121 Z3039 121)⟩,⟨⟨Z436,(R (R Z5190 u60 60) u124 124),Z436,Z436⟩,⟨Z1389,(R Z6578 u104 104),Z1389,Z1389⟩,⟨Z2365,(R (R Z7553 u104 104) u110 110),Z2365,Z2365⟩,Z3420⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R Z5585 u60 60) u124 124),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z6892,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨Z2705,(R Z7744 u110 110),Z2705,Z2705⟩,Z3684⟩,⟨⟨(R u68 Z1016 68),(R (R Z5808 u60 60) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,(R Z7133 u110 110),Z1816,Z1816⟩,(R u117 Z2833 117),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4266,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1098,(R (R Z5869 u60 60) u124 124),Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z7204,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2916 57)⟩,⟨⟨Z244,(R (R Z4698 u60 60) u124 124),Z244,Z244⟩,⟨Z1288,(R Z6379 u104 104),Z1288,Z1288⟩,⟨(R u121 Z2121 121),(R Z7434 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3211⟩,⟨⟨(R u4 Z548 4),Z5396,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6719,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2576,(R Z7640 u111 111),Z2576,Z2576⟩,Z3498⟩,⟨⟨Z885,(R (R Z5699 u60 60) u124 124),Z885,Z885⟩,⟨(R u32 Z1623 32),(R Z6979 u111 111),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2739 117),(R Z7821 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4358 u60 60) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1124,(R Z6077 u104 104),Z1124,Z1124⟩,⟨Z1938,Z7239,Z1938,Z1938⟩,(R u121 Z2937 121)⟩,⟨⟨Z334,Z5086,Z334,Z334⟩,⟨Z1329,(R Z6471 u104 104),Z1329,Z1329⟩,⟨Z2215,(R (R Z7465 u80 80) u111 111),Z2215,Z2215⟩,Z3318⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5469 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1498,(R Z6781 u80 80),Z1498,Z1498⟩,⟨Z2618,(R Z7670 u111 111),Z2618,Z2618⟩,Z3583⟩,⟨⟨Z945,(R (R Z5740 u60 60) u124 124),Z945,Z945⟩,⟨Z1712,Z7043,Z1712,Z1712⟩,(R u53 Z2757 53),Z3805⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4498,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u23 Z1153 23),Z6194,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1981,(R Z7288 u110 110),Z1981,Z1981⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5154 u60 60) u106 106) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,Z6533,Z1364,Z1364⟩,⟨Z2318,(R Z7506 u104 104),Z2318,Z2318⟩,Z3375⟩,⟨⟨(R u78 Z686 78),(R (R Z5539 u60 60) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1534 78),Z6830,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2666,(R Z7708 u110 110),Z2666,Z2666⟩,Z3633⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5780 u60 60) u106 106) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,Z7107,Z1787,Z1787⟩,(R u117 Z2789 117),Z3861⟩⟩,⟨⟨⟨Z175,(R Z4586 u106 106),Z175,Z175⟩,⟨(R Z1234 u96 96),(R Z6306 u80 80),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7403 u80 80),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z466 u14 14),Z5325,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1393,(R Z6614 u110 110),Z1393,Z1393⟩,⟨Z2415,Z7569,Z2415,Z2415⟩,Z3441⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u111 111),(R (R Z5660 u60 60) u124 124),(R (R (R u79 Z756 79) u80 80) u111 111),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨Z1566,(R Z6902 u80 80),Z1566,Z1566⟩,⟨(R Z2716 u124 124),(R Z7772 u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3696⟩,⟨⟨(R u53 (R u23 Z1036 23) 53),Z5816,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R u4 Z1825 4),Z7143,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2844 117),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4303 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5914,Z1105,Z1105⟩,⟨(R u117 Z1911 117),(R Z7209 u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2920 57)⟩,⟨⟨Z258,(R (R Z4722 u60 60) u124 124),Z258,Z258⟩,⟨Z1305,Z6418,Z1305,Z1305⟩,⟨(R u121 Z2128 121),(R (R Z7438 u80 80) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z560 4),Z5414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1470,(R Z6733 u80 80),Z1470,Z1470⟩,⟨Z2585,(R Z7648 u110 110),Z2585,Z2585⟩,Z3531⟩,⟨⟨Z895,Z5707,Z895,Z895⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6986 u104 104),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2743 117),(R (R Z7838 u104 104) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4382 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,Z6094,Z1128,Z1128⟩,⟨Z1947,Z7246,Z1947,Z1947⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z341 4),(R Z5105 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1335,(R Z6482 u111 111),Z1335,Z1335⟩,⟨(R u108 Z2224 108),(R Z7472 u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3333⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z5485 u60 60) u124 124),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1502 32),(R (R Z6787 u80 80) u104 104),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2634,(R (R Z7682 u110 110) u111 111),Z2634,Z2634⟩,Z3593⟩,⟨⟨(R Z966 u87 87),(R (R Z5751 u60 60) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1734,(R Z7070 u80 80),Z1734,Z1734⟩,(R u53 Z2761 53),Z3826⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4510,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z6218 u110 110),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z1988,(R (R Z7301 u80 80) u104 104),Z1988,Z1988⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5169 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,(R Z6545 u104 104),Z1373,Z1373⟩,⟨(R (R Z2342 u110 110) u111 111),Z7514,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3384⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z5550 u106 106),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1544,Z6837,Z1544,Z1544⟩,⟨Z2678,(R (R Z7719 u104 104) u110 110),Z2678,Z2678⟩,Z3641⟩,⟨⟨(R u68 Z1002 68),(R Z5785 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1797,(R Z7114 u110 110),Z1797,Z1797⟩,(R u53 Z2809 53),Z3874⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z4610 u60 60) u124 124),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1248 57),(R Z6322 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2036,(R Z7411 u80 80),Z2036,Z2036⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z490 u106 106),Z5355,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1399 32),(R Z6637 u110 110),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2426 u15 15) u48 48),Z7588,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3469⟩,⟨⟨Z833,(R (R (R Z5669 u60 60) u106 106) u124 124),Z833,Z833⟩,⟨Z1592,Z6910,Z1592,Z1592⟩,⟨(R u53 Z2722 53),(R (R Z7783 u104 104) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3713⟩,⟨⟨(R u117 Z1056 117),(R (R Z5832 u60 60) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),(R Z7168 u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2878,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4178 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1070 u87 87),(R (R Z5857 u60 60) u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1860 68),(R Z7192 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u128 Z2890 128)⟩,⟨⟨(R u65 Z212 65),(R (R Z4681 u60 60) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),Z6350,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2056 u48 48),(R Z7424 u80 80),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z518 u15 15),(R Z5376 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1422,(R (R Z6658 u104 104) u110 110),Z1422,Z1422⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7616,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3477⟩,⟨⟨(R u65 Z851 65),(R (R Z5684 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1609 32),(R Z6944 u80 80),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u53 Z2728 53),(R Z7797 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4326,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5998,Z1114,Z1114⟩,⟨Z1924,Z7220,Z1924,Z1924⟩,(R u57 Z2929 57)⟩,⟨⟨Z277,(R (R Z4727 u60 60) u124 124),Z277,Z277⟩,⟨Z1316,Z6442,Z1316,Z1316⟩,⟨(R Z2160 u44 44),(R Z7451 u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z586 68),Z5423,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1475,Z6746,Z1475,Z1475⟩,⟨Z2606,(R Z7654 u104 104),Z2606,Z2606⟩,Z3540⟩,⟨⟨Z913,Z5719,Z913,Z913⟩,⟨(R u65 Z1689 65),(R Z7010 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2749 117),Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4410 u60 60) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u23 Z1136 23),(R Z6145 u104 104),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨(R (R Z1971 u104 104) u110 110),Z7255,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z352 4),Z5130,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1340,Z6500,Z1340,Z1340⟩,⟨(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R Z7484 u80 80) u110 110),(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R u108 (R Z2292 u106 106) 108) u124 124)⟩,Z3351⟩,⟨⟨(R u78 Z634 78),(R (R Z5503 u60 60) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1511 32),(R Z6812 u104 104),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2647,(R Z7693 u110 110),Z2647,Z2647⟩,Z3614⟩,⟨⟨(R u4 Z973 4),(R Z5762 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),(R (R Z7076 u80 80) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2782 117),Z3832⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4550,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1221,Z6253,Z1221,Z1221⟩,⟨Z2001,Z7334,Z2001,Z2001⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5187 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,Z6561,Z1386,Z1386⟩,⟨Z2353,(R Z7540 u104 104),Z2353,Z2353⟩,Z3413⟩,⟨⟨(R u79 Z743 79),(R (R Z5578 u60 60) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1554 32),(R Z6886 u80 80),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2696,(R Z7735 u104 104),Z2696,Z2696⟩,Z3671⟩,⟨⟨(R u68 Z1012 68),(R (R Z5793 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,Z7126,Z1813,Z1813⟩,(R u53 Z2820 53),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4186,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1090,Z5862,Z1090,Z1090⟩,⟨(R u53 Z1879 53),(R (R Z7198 u80 80) u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u128 Z2903 128)⟩,⟨⟨(R u65 Z219 65),Z4690,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),Z6374,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R (R Z7430 u80 80) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u79 Z538 79),Z5384,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6694 u110 110),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7636,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3491⟩,⟨⟨Z873,(R (R Z5695 u60 60) u124 124),Z873,Z873⟩,⟨(R u32 Z1617 32),(R Z6965 u104 104),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2736 53),(R Z7806 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4350,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1121,(R Z6042 u80 80),Z1121,Z1121⟩,⟨Z1933,Z7230,Z1933,Z1933⟩,(R u121 Z2933 121)⟩,⟨⟨(R u79 Z316 79),Z5074,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1326,Z6462,Z1326,Z1326⟩,⟨Z2207,(R Z7461 u80 80),Z2207,Z2207⟩,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨Z618,(R (R Z5451 u60 60) u124 124),Z618,Z618⟩,⟨Z1495,Z6762,Z1495,Z1495⟩,⟨Z2610,(R Z7661 u104 104),Z2610,Z2610⟩,Z3570⟩,⟨⟨Z917,Z5727,Z917,Z917⟩,⟨(R u65 Z1700 65),(R (R Z7031 u110 110) u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2754 53),Z3799⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4418,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u23 Z1147 23),Z6182,(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨(R Z1975 u110 110),Z7276,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z372 68),Z5140,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,(R Z6510 u104 104),Z1358,Z1358⟩,⟨Z2304,Z7502,Z2304,Z2304⟩,Z3359⟩,⟨⟨Z644,Z5508,Z644,Z644⟩,⟨Z1531,(R Z6823 u104 104),Z1531,Z1531⟩,⟨Z2661,(R Z7702 u111 111),Z2661,Z2661⟩,Z3620⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),Z7087,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2786 117),Z3839⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4579 u60 60) u106 106) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1231 u87 87),(R Z6294 u80 80),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7386 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u121 Z3040 121)⟩,⟨⟨Z440,(R (R Z5191 u60 60) u124 124),Z440,Z440⟩,⟨Z1390,(R Z6588 u110 110),Z1390,Z1390⟩,⟨(R (R Z2374 u14 14) u48 48),(R (R Z7554 u104 104) u111 111),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3422⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),Z5586,(R (R (R u79 Z753 79) u80 80) u111 111),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨(R u32 Z1560 32),Z6893,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2713 u124 124),(R Z7750 u110 110),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3690⟩,⟨⟨Z1023,(R (R Z5811 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1817,Z7137,Z1817,Z1817⟩,(R u117 Z2834 117),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4282,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,(R (R Z5870 u60 60) u124 124),Z1100,Z1100⟩,⟨(R u117 Z1905 117),Z7205,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z249 u14 14),Z4714,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1299,(R Z6390 u111 111),Z1299,Z1299⟩,⟨(R u121 Z2123 121),(R Z7435 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R Z5405 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z6724,Z1447,Z1447⟩,⟨Z2581,Z7641,Z2581,Z2581⟩,Z3527⟩,⟨⟨Z887,(R (R Z5702 u60 60) u124 124),Z887,Z887⟩,⟨(R u32 Z1627 32),Z6980,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u117 Z2740 117),(R (R Z7827 u110 110) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4362,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,(R Z6078 u104 104),Z1125,Z1125⟩,⟨Z1939,Z7240,Z1939,Z1939⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z335 4),Z5087,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1330,(R Z6477 u110 110),Z1330,Z1330⟩,⟨(R u108 Z2217 108),(R Z7466 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3319⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z5470 u60 60) u106 106) u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1499,(R Z6782 u80 80),Z1499,Z1499⟩,⟨Z2619,(R (R Z7674 u104 104) u110 110),Z2619,Z2619⟩,Z3585⟩,⟨⟨Z952,(R (R Z5744 u60 60) u124 124),Z952,Z952⟩,⟨Z1718,Z7051,Z1718,Z1718⟩,(R u53 Z2758 53),Z3806⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4501 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1154 23),Z6196,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1982,(R Z7295 u80 80),Z1982,Z1982⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u1 Z396 1),(R Z5155 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1366,Z6537,Z1366,Z1366⟩,⟨Z2319,(R Z7508 u110 110),Z2319,Z2319⟩,Z3376⟩,⟨⟨(R u78 Z695 78),Z5540,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1535,Z6831,Z1535,Z1535⟩,⟨Z2667,Z7710,Z2667,Z2667⟩,Z3635⟩,⟨⟨(R u4 Z989 4),(R Z5781 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,Z7108,Z1788,Z1788⟩,Z2806,Z3866⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4587 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R Z6309 u80 80),Z1235,Z1235⟩,⟨(R Z2029 u111 111),(R Z7404 u80 80),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z467 78),(R (R Z5337 u60 60) u124 124),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1394,(R Z6618 u111 111),Z1394,Z1394⟩,⟨Z2418,(R Z7572 u104 104),Z2418,Z2418⟩,Z3443⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5661,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u23 Z1568 23),Z6903,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R Z2717 u124 124),Z7774,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3707⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),Z5823,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u4 Z1828 4),(R Z7146 u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2846 117),(R (R Z3962 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4304 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z5923,Z1107,Z1107⟩,⟨(R u117 Z1913 117),(R Z7211 u110 110),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u78 Z262 78),(R (R Z4723 u60 60) u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1308,Z6422,Z1308,Z1308⟩,⟨(R Z2131 u106 106),(R (R Z7440 u80 80) u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3237⟩,⟨⟨(R u4 Z563 4),(R (R Z5415 u60 60) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,Z6736,Z1471,Z1471⟩,⟨Z2599,(R Z7649 u111 111),Z2599,Z2599⟩,Z3534⟩,⟨⟨Z897,(R Z5708 u106 106),Z897,Z897⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z6989 u111 111),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u117 Z2744 117),(R (R Z7840 u104 104) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4386,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u23 Z1130 23),Z6122,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z1948,Z7249,Z1948,Z1948⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z345 4),Z5106,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1336,Z6487,Z1336,Z1336⟩,⟨(R u108 Z2225 108),(R (R (R Z7475 u80 80) u104 104) u110 110),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3335⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5486,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1504 32),(R (R Z6789 u80 80) u110 110),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2635,(R Z7683 u110 110),Z2635,Z2635⟩,Z3594⟩,⟨⟨Z967,Z5752,Z967,Z967⟩,⟨Z1735,(R Z7071 u80 80),Z1735,Z1735⟩,(R u53 Z2762 53),Z3827⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4514 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1186 23),Z6226,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z1990,(R Z7305 u80 80),Z1990,Z1990⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z421 65),Z5171,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,(R Z6546 u104 104),Z1375,Z1375⟩,⟨(R (R Z2344 u110 110) u111 111),Z7520,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3385⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z5556 u60 60) u124 124),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u78 Z1545 78),(R Z6850 u104 104),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2679,(R (R Z7720 u104 104) u111 111),Z2679,Z2679⟩,Z3642⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5786 u60 60) u106 106) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1802,(R Z7115 u111 111),Z1802,Z1802⟩,(R u53 (R u23 Z2810 23) 53),Z3875⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4634,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1253 57),(R (R Z6326 u80 80) u104 104),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2042,(R Z7412 u80 80),Z2042,Z2042⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z493,(R (R Z5360 u60 60) u124 124),Z493,Z493⟩,⟨(R u32 Z1400 32),(R Z6638 u110 110),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2507,(R Z7601 u110 110),Z2507,Z2507⟩,Z3470⟩,⟨⟨(R u65 Z840 65),(R Z5670 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u79 Z1595 79),(R Z6934 u80 80),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u53 Z2723 53),(R (R Z7784 u104 104) u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3719⟩,⟨⟨(R u117 Z1058 117),(R (R Z5835 u60 60) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),(R Z7170 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2880 u64 64),Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4179 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,Z5859,Z1076,Z1076⟩,⟨(R u108 (R u68 Z1864 68) 108),(R Z7194 u80 80),(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,(R u128 Z2894 128)⟩,⟨⟨(R u65 Z213 65),(R (R Z4682 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1274 121),Z6358,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R Z7426 u80 80),Z2083,Z2083⟩,(R Z3181 u64 64)⟩,⟨⟨(R u79 Z531 79),(R Z5378 u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1423,(R (R Z6662 u104 104) u111 111),Z1423,Z1423⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7633,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3483⟩,⟨⟨(R u65 Z854 65),Z5686,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1611 32),(R Z6953 u104 104),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2729 53),(R Z7800 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4330 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1116,(R Z6006 u104 104),Z1116,Z1116⟩,⟨Z1926,Z7227,Z1926,Z1926⟩,(R u121 Z2930 121)⟩,⟨⟨Z281,(R (R Z4728 u60 60) u124 124),Z281,Z281⟩,⟨Z1317,Z6450,Z1317,Z1317⟩,⟨Z2161,(R (R Z7455 u80 80) u104 104),Z2161,Z2161⟩,(R u128 Z3292 128)⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R Z5428 u60 60) u124 124),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1478,(R Z6749 u80 80),Z1478,Z1478⟩,⟨Z2607,(R Z7656 u110 110),Z2607,Z2607⟩,Z3543⟩,⟨⟨Z914,(R (R Z5722 u60 60) u124 124),Z914,Z914⟩,⟨(R u65 Z1692 65),(R Z7013 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2751 117),Z3786⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4411 u60 60) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u23 Z1137 23),(R Z6146 u104 104),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7257,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z5135 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1341,Z6502,Z1341,Z1341⟩,⟨Z2295,(R (R Z7486 u80 80) u111 111),Z2295,Z2295⟩,Z3352⟩,⟨⟨(R u78 Z635 78),Z5504,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1513 32),Z6818,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2649,Z7695,Z2649,Z2649⟩,Z3615⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5765 u60 60) u106 106) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R (R Z7078 u80 80) u110 110),Z1761,Z1761⟩,(R u117 Z2783 117),Z3833⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4558 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1224,Z6262,Z1224,Z1224⟩,⟨Z2003,(R Z7337 u104 104),Z2003,Z2003⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z430 65),Z5188,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,Z6570,Z1387,Z1387⟩,⟨Z2354,(R Z7546 u104 104),Z2354,Z2354⟩,Z3417⟩,⟨⟨(R u79 Z745 79),(R (R Z5581 u60 60) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z6889,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2699,(R Z7737 u110 110),Z2699,Z2699⟩,Z3675⟩,⟨⟨(R u68 Z1013 68),Z5794,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,Z7128,Z1814,Z1814⟩,(R u53 (R u23 Z2821 23) 53),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4188,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1093,(R (R Z5863 u60 60) u124 124),Z1093,Z1093⟩,⟨(R u53 Z1885 53),(R (R Z7199 u80 80) u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2908 u104 104)⟩,⟨⟨Z225,Z4692,Z225,Z225⟩,⟨(R u121 Z1280 121),(R Z6377 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),(R (R Z7431 u80 80) u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u128 Z3199 128)⟩,⟨⟨Z543,(R (R Z5387 u60 60) u124 124),Z543,Z543⟩,⟨(R Z1444 u124 124),(R Z6702 u111 111),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2560,(R Z7637 u104 104),Z2560,Z2560⟩,Z3493⟩,⟨⟨Z879,Z5696,Z879,Z879⟩,⟨(R u32 Z1618 32),Z6973,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u117 Z2737 117),(R (R Z7812 u110 110) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4354,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1122,Z6061,Z1122,Z1122⟩,⟨Z1935,(R Z7232 u104 104),Z1935,Z1935⟩,(R u121 Z2934 121)⟩,⟨⟨(R u79 Z322 79),(R Z5078 u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1327,(R Z6469 u104 104),Z1327,Z1327⟩,⟨(R Z2210 u44 44),(R (R Z7462 u80 80) u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩,⟨⟨Z619,(R (R Z5461 u60 60) u124 124),Z619,Z619⟩,⟨Z1496,(R Z6779 u80 80),Z1496,Z1496⟩,⟨Z2611,(R Z7663 u110 110),Z2611,Z2611⟩,Z3575⟩,⟨⟨(R u23 Z935 23),(R (R Z5729 u60 60) u124 124),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u65 Z1703 65),(R Z7038 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2755 53),Z3801⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4474 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u23 Z1151 23),Z6190,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7281 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u121 Z2977 121)⟩,⟨⟨Z387,(R (R Z5145 u60 60) u124 124),Z387,Z387⟩,⟨Z1362,(R Z6518 u110 110),Z1362,Z1362⟩,⟨Z2308,Z7503,Z2308,Z2308⟩,Z3372⟩,⟨⟨(R u78 Z683 78),(R (R Z5529 u60 60) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),(R Z6825 u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2663,Z7703,Z2663,Z2663⟩,Z3621⟩,⟨⟨(R u4 Z984 4),(R Z5777 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,Z7088,Z1765,Z1765⟩,(R u117 Z2787 117),Z3841⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4580 u60 60) u106 106) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z6298 u80 80),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7400 u80 80),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z461 u14 14),Z5192,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1391,Z6602,Z1391,Z1391⟩,⟨Z2412,(R (R Z7561 u110 110) u111 111),Z2412,Z2412⟩,Z3424⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u111 111),(R Z5653 u106 106),(R (R (R u79 Z754 79) u80 80) u111 111),(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z6895 u104 104),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R Z2714 u124 124),(R (R Z7755 u104 104) u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3691⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5814 u60 60) u124 124),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1818,Z7138,Z1818,Z1818⟩,(R u117 Z2835 117),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4301 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,Z5871,Z1101,Z1101⟩,⟨(R u117 Z1907 117),Z7207,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z250 u14 14),Z4718,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1300,Z6394,Z1300,Z1300⟩,⟨(R u121 Z2125 121),(R Z7436 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z5409 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1455,(R Z6725 u104 104),Z1455,Z1455⟩,⟨Z2582,Z7643,Z2582,Z2582⟩,Z3528⟩,⟨⟨Z888,(R (R Z5705 u60 60) u124 124),Z888,Z888⟩,⟨(R (R u32 Z1628 32) u64 64),Z6983,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2741 117),(R Z7828 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4374,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,(R Z6085 u110 110),Z1126,Z1126⟩,⟨Z1942,(R Z7242 u104 104),Z1942,Z1942⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z339 4),(R (R Z5099 u60 60) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,(R Z6478 u110 110),Z1331,Z1331⟩,⟨(R u108 Z2219 108),(R (R Z7468 u80 80) u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3321⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5472 u106 106),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1500,(R Z6784 u80 80),Z1500,Z1500⟩,⟨Z2621,(R (R Z7675 u104 104) u111 111),Z2621,Z2621⟩,Z3589⟩,⟨⟨Z958,(R (R Z5747 u60 60) u124 124),Z958,Z958⟩,⟨Z1724,Z7056,Z1724,Z1724⟩,(R u53 Z2759 53),Z3809⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4502 u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1155 23),Z6202,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1984,(R Z7299 u80 80),Z1984,Z1984⟩,Z2999⟩,⟨⟨(R u1 Z398 1),(R Z5156 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z6538,Z1370,Z1370⟩,⟨Z2320,Z7510,Z2320,Z2320⟩,Z3380⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R (R Z5548 u60 60) u106 106) u124 124),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u78 Z1536 78),(R Z6833 u104 104),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2672,(R Z7712 u104 104),Z2672,Z2672⟩,Z3637⟩,⟨⟨(R u4 Z990 4),(R Z5782 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z7109,Z1789,Z1789⟩,(R u53 Z2807 53),Z3868⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4588 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),(R Z6310 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,(R (R Z7405 u80 80) u104 104),Z2033,Z2033⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z472 78),Z5338,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1395 32),Z6622,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2423 u15 15) u48 48),Z7576,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3445⟩,⟨⟨Z811,(R Z5664 u106 106),Z811,Z811⟩,⟨(R u23 Z1571 23),Z6904,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R Z2718 u124 124),(R Z7778 u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3710⟩,⟨⟨(R u53 (R u23 Z1039 23) 53),(R (R Z5825 u60 60) u124 124),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u4 Z1831 4),(R Z7149 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2859,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4310,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z5970 u80 80),Z1108,Z1108⟩,⟨(R u117 Z1914 117),Z7213,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u78 Z263 78),(R (R Z4724 u60 60) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1310,(R Z6425 u104 104),Z1310,Z1310⟩,⟨Z2154,(R Z7442 u80 80),Z2154,Z2154⟩,(R u128 Z3242 128)⟩,⟨⟨(R u68 Z574 68),(R (R Z5416 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1472,Z6738,Z1472,Z1472⟩,⟨Z2600,Z7650,Z2600,Z2600⟩,Z3536⟩,⟨⟨Z899,(R (R (R Z5714 u60 60) u106 106) u124 124),Z899,Z899⟩,⟨Z1659,Z6990,Z1659,Z1659⟩,⟨(R u117 Z2745 117),(R (R Z7849 u110 110) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4390,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u23 Z1131 23),Z6126,(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z1949,Z7250,Z1949,Z1949⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z346 4),Z5110,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,Z6493,Z1337,Z1337⟩,⟨(R Z2241 u111 111),(R (R (R Z7476 u80 80) u104 104) u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3337⟩,⟨⟨(R u78 Z631 78),Z5495,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1505,(R Z6791 u80 80),Z1505,Z1505⟩,⟨Z2639,Z7688,Z2639,Z2639⟩,Z3595⟩,⟨⟨(R Z968 u87 87),(R (R (R Z5758 u60 60) u106 106) u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1736,(R Z7072 u80 80),Z1736,Z1736⟩,(R u53 Z2763 53),Z3828⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4541 u60 60) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z6234 u80 80),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z1992,Z7323,Z1992,Z1992⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5180 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z6553 u110 110),Z1378,Z1378⟩,⟨(R (R Z2345 u110 110) u111 111),Z7522,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3386⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5563 u60 60) u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1546 78),(R Z6852 u110 110),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2690 u60 60),(R Z7721 u104 104),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3644⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1803,Z7118,Z1803,Z1803⟩,(R u53 Z2817 53),Z3876⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4637 u60 60) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1265 121),(R (R Z6334 u80 80) u110 110),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2046,(R Z7415 u80 80),Z2046,Z2046⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z514 u15 15),Z5362,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1405 32),(R Z6642 u111 111),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7602 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3471⟩,⟨⟨(R u65 Z843 65),(R Z5671 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u79 Z1598 79),(R Z6936 u80 80),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u53 Z2724 53),(R Z7785 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3721⟩,⟨⟨(R u117 Z1059 117),(R (R Z5836 u60 60) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z7176,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,(R Z2881 u64 64),Z4158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25689 ok25689)
