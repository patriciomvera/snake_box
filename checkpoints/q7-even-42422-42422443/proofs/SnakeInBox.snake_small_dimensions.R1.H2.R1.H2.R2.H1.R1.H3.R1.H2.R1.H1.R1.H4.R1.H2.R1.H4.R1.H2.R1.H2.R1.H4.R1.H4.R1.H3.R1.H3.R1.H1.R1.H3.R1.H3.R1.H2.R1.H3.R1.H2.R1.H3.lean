import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s15089 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17180680252) (lf 155653) (lf 155653)) (lf 3557187619) (lf 7449927759) (lf 95666437472300)) (node (node (lf 81000833945388945089052676) (lf 140747823611930) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 8523341883) (lf 136905775325369) (lf 1144050653720461432)) (node (node (lf 10268893333) (lf 140750776664134) (lf 10268893333) (lf 10268893333)) (lf 5302231115) (lf 3211553) (lf 113258019799068)) (node (lf 10625756948515482959888) (lf 14564384969) (lf 3359091) (lf 117654187327540))) (node (node (node (lf 1597603) (lf 8560117989505461846028) (lf 1597603) (lf 1597603)) (lf 12416508055) (lf 958563) (lf 95666437881902)) (node (node (lf 5435957263) (lf 122057602334768) (lf 5435957263) (lf 5435957263)) (lf 17114325151) (lf 14020088513050675216444) (lf 95660598984732)) (node (lf 102815008776331) (lf 114912858267791) (lf 3473717) (lf 126450683117596)) (node (lf 8486285992611741450374) (lf 68725987057741) (lf 3506557) (lf 8322236492))) (node (node (node (lf 1237127) (lf 792711605917188110) (lf 1237127) (lf 1237127)) (lf 1531963) (lf 2007157) (lf 927843786745823290)) (node (node (lf 1812127763) (lf 122058139205688) (lf 1812127763) (lf 1812127763)) (lf 11953940559313576148996) (lf 3227907) (lf 95664222879772)) (node (lf 4093878285) (lf 14564352197) (lf 3342663) (lf 927828391100006430)) (node (lf 11879653541) (lf 827491) (lf 95666437472284) (lf 6711672922))) (node (node (node (lf 1384593) (lf 81370034962452) (lf 1384593) (lf 1384593)) (lf 68723570860085) (lf 16712130775) (lf 1144031962022789206)) (node (node (lf 83572884127876) (lf 122059078811708) (lf 83572884127876) (lf 83572884127876)) (lf 5973286983) (lf 3162383) (lf 102259682131996)) (node (lf 122606218076303) (lf 122610110882003) (lf 3490139) (lf 126450683084844)) (node (lf 34637770711055) (lf 1908841) (lf 136348502523932) (lf 78071969841166)))) (node (node (node (node (lf 77978150488493595035746308) (lf 666609716838957068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1466515) (lf 7449731119) (lf 113258623778860)) (node (node (lf 1171471) (lf 8560118002699601379364) (lf 1171471) (lf 1171471)) (lf 34638576082975) (lf 9445854497302812360920) (lf 86864908501020)) (node (node (lf 14563877013) (lf 140751984623704) (lf 14563877013) (lf 14563877013)) (lf 6107521035) (lf 3195173) (lf 1035945568885194780)) (node (lf 55528894341157) (lf 1117012018962432152) (lf 3375481) (lf 139646433230900))) (node (node (node (lf 172037) (lf 140746884087820) (lf 172037) (lf 172037)) (lf 16577454231) (lf 974931) (lf 1144009971790233646)) (node (node (lf 401425) (lf 1153029268558086192) (lf 401425) (lf 401425)) (lf 516153) (lf 14093884496544902529086) (lf 6442811420)) (node (lf 102265185853578) (lf 122059751022734) (lf 3522875) (lf 136347764326428)) (node (lf 3825541159) (lf 140202699579599) (lf 3408255) (lf 113256140849230))) (node (node (node (lf 335877) (lf 78071500079118) (lf 335877) (lf 335877)) (lf 94905178115550791936065562) (lf 8389566565) (lf 113258623778892)) (node (node (lf 12013707411) (lf 8560172056890246201400) (lf 12013707411) (lf 12013707411)) (lf 98531217785703672605851654) (lf 3547567) (lf 1144009971319816220)) (node (lf 1302559) (lf 14564237461) (lf 3244369) (lf 86868130267166)) (node (lf 15637815465) (lf 57731139018789) (lf 102263507337244) (lf 139646433230938))) (node (node (node (lf 1646761) (lf 7010456384819777716246) (lf 1646761) (lf 1646761)) (lf 4094074909) (lf 2089207) (lf 8926298208)) (node (node (lf 10256777031044749778950) (lf 122059749982268) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 7047028805) (lf 3178773) (lf 102261024309276)) (node (lf 122608365592719) (lf 119311441649815) (lf 3408225) (lf 927837187193028654)) (node (lf 97318524477583) (lf 13282128667113555558440) (lf 139647037456412) (lf 90166597746724)))) (node (node (node (node (lf 1597573) (lf 999883789067042828) (lf 1597573) (lf 1597573)) (lf 93091568025198314593337380) (lf 2105553) (lf 126452763508780)) (node (node (lf 6420178585566483398790) (lf 7969822193439333613606) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12819325103) (lf 9445854497302006923448) (lf 963857187447488540)) (node (lf 50029859676187) (lf 51132458639373) (lf 3326247) (lf 6443188252)) (node (lf 92370051022980) (lf 104576584816600607743361050) (lf 3473785) (lf 102261024571450))) (node (node (node (lf 1220741) (lf 5682272792713718054926) (lf 1220741) (lf 1220741)) (lf 1107986675349635222) (lf 111830139851395718072385586) (lf 8926216244)) (node (node (lf 11879456911) (lf 972874282710007856) (lf 11879456911) (lf 11879456911)) (lf 466993) (lf 141304358756543) (lf 139646432804892)) (node (lf 4093878299) (lf 114912791167120) (lf 3522881) (lf 86867861471262)) (node (lf 7046766629) (lf 139652943757518) (lf 3539327) (lf 1117005965608026190))) (node (node (node (lf 598057) (lf 693635710502256660) (lf 598057) (lf 598057)) (lf 12752216218) (lf 8523817079) (lf 113258623877198)) (node (node (lf 14161207443) (lf 1153035866164822072) (lf 14161207443) (lf 14161207443)) (lf 127008023109831) (lf 3227913) (lf 117653515960348)) (node (lf 2080563215) (lf 118761350267028) (lf 3211609) (lf 1035914784036143134)) (node (lf 3959791659) (lf 1892455) (lf 117656804573212) (lf 1117019159478976608))) (node (node (node (lf 1812045835) (lf 1153018271696814102) (lf 1812045835) (lf 1812045835)) (lf 8389107741) (lf 2039929) (lf 139646903238752)) (node (node (lf 204823) (lf 14898921532) (lf 204823) (lf 204823)) (lf 13490512069) (lf 3162391) (lf 102262903357468)) (node (lf 999903581552427150) (lf 9076798002144061571222) (lf 3457381) (lf 95663954804782)) (node (lf 855780697969049742) (lf 1117020816129196200) (lf 927828393583034398) (lf 104460248924220)))) (node (node (node (node (lf 1335435) (lf 6789194529629104635916) (lf 1335435) (lf 1335435)) (lf 12819308723) (lf 15638077617) (lf 95666437521454)) (node (node (lf 7600842271574514024582) (lf 828759094633889840) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 140200551866543) (lf 1007707) (lf 1035914782559158300)) (node (lf 50031738740763) (lf 44535523106831) (lf 3359023) (lf 126450683084828)) (node (lf 10847144907794593103878) (lf 53332555816989) (lf 3391869) (lf 102262903668794))) (node (node (node (lf 188423) (lf 7010456380421731205134) (lf 188423) (lf 188423)) (lf 3825639465) (lf 2023635) (lf 136348368306228)) (node (node (lf 14027202705) (lf 140752387964976) (lf 14027202705) (lf 14027202705)) (lf 14161600707) (lf 17249067257) (lf 927837185984806940)) (node (lf 51131384569883) (lf 1761491) (lf 3227973) (lf 86867459014686)) (node (lf 11342766245) (lf 6510321753) (lf 86870344319004) (lf 117656066457686))) (node (node (node (lf 1253509) (lf 792714902304587796) (lf 1253509) (lf 1253509)) (lf 4094124077) (lf 8523800663) (lf 117656670388310)) (node (node (lf 83417800140907063963435012) (lf 122058541875260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8486466157489772093574) (lf 3178765) (lf 126450682724380)) (node (lf 87421577519247) (lf 134154915709076) (lf 3359067) (lf 113256140750892)) (node (lf 11068316686594672508940) (lf 128108608413863) (lf 8926298140) (lf 1144050653250650208))) (node (node (node (lf 10403029131) (lf 140747555438614) (lf 10403029131) (lf 10403029131)) (lf 68723570745373) (lf 13872496543863466033208) (lf 139646903238756)) (node (node (lf 3825410069) (lf 140753058463804) (lf 3825410069) (lf 3825410069)) (lf 14027399365) (lf 3326231) (lf 8322121756)) (node (lf 6509813777) (lf 66526963769417) (lf 3359083) (lf 1035923580129165358)) (node (lf 11879702697) (lf 811051) (lf 86870344892446) (lf 118753900298300))))) (node (node (node (node (node (lf 90119) (lf 6051171644292049518604) (lf 90119) (lf 90119)) (lf 3557187603) (lf 7449927727) (lf 8925904940)) (node (node (lf 79174300680324) (lf 122056126201882) (lf 79174300680324) (lf 79174300680324)) (lf 4228243487) (lf 136905641238713) (lf 139646903238780)) (node (node (lf 12416393367) (lf 122059750080592) (lf 12416393367) (lf 12416393367)) (lf 6107537483) (lf 3244321) (lf 117653784674332)) (node (lf 2617548835) (lf 16711885015) (lf 3424627) (lf 6443188276))) (node (node (node (lf 7158066364012550996100) (lf 1153022669072302092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16577405079) (lf 958547) (lf 95666437914670)) (node (node (lf 139277) (lf 140749300006960) (lf 139277) (lf 139277)) (lf 140200551768223) (lf 1711436586065559612) (lf 3490021404)) (node (lf 837756402512576650) (lf 122609573945487) (lf 3359035) (lf 8322318364)) (node (lf 1384489) (lf 53332555702301) (lf 3539325) (lf 6711672908))) (node (node (node (lf 1368199) (lf 1153018271159943182) (lf 1368199) (lf 1368199)) (lf 94905178124558541550665770) (lf 8389599349) (lf 102263507599418)) (node (node (lf 3422773267) (lf 140749836877880) (lf 3422773267) (lf 3422773267)) (lf 109964384813188) (lf 3260675) (lf 1035923578652311580)) (node (lf 6241361933) (lf 14564352149) (lf 3457357) (lf 963857188119035934)) (node (lf 12416524453) (lf 843875) (lf 95666571690012) (lf 126450683084890))) (node (node (node (lf 1646737) (lf 140747420958740) (lf 1646737) (lf 1646737)) (lf 68723570860077) (lf 2040055) (lf 9060483162)) (node (node (lf 1237015) (lf 140750776483900) (lf 1237015) (lf 1237015)) (lf 7047028807) (lf 3211535) (lf 927843783054671900)) (node (lf 122608365592731) (lf 119311441748119) (lf 3539291) (lf 136347495694380)) (node (lf 91277957943850287122169894) (lf 66527500755045) (lf 8926494748) (lf 81370504724500)))) (node (node (node (node (lf 1138821) (lf 1153002877862707212) (lf 1138821) (lf 1138821)) (lf 12550824099) (lf 2105577) (lf 117656670355500)) (node (node (lf 81604190059559036492267526) (lf 122056797028388) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 69823216705583) (lf 9445854497302812360888) (lf 837756396002066460)) (node (node (lf 14564139161) (lf 17181687900) (lf 14564139161) (lf 14564139161)) (lf 42336231399437) (lf 3211559) (lf 1117010363385823260)) (node (lf 88255274378863047984037892) (lf 12765696388745191374922) (lf 3408249) (lf 102261024456762))) (node (node (node (lf 303109) (lf 855760901188861964) (lf 303109) (lf 303109)) (lf 855785096216887446) (lf 974899) (lf 102263507337268)) (node (node (lf 663569) (lf 891809489417191472) (lf 663569) (lf 663569)) (lf 516145) (lf 1720444884832141374) (lf 6711246876)) (node (lf 102264984453258) (lf 53331750412365) (lf 3350935) (lf 139646433460252)) (node (lf 7046766631) (lf 122609976598687) (lf 3441023) (lf 1117005965339394126))) (node (node (node (lf 598021) (lf 122055320633358) (lf 598021) (lf 598021)) (lf 94905178124557991190806554) (lf 8389566517) (lf 8926298188)) (node (node (lf 14161191059) (lf 1153029269094957112) (lf 14161191059) (lf 14161191059)) (lf 98531217821732469624815622) (lf 3383707) (lf 102258474123292)) (node (lf 2080595991) (lf 16443449493) (lf 3260753) (lf 1116979577060327454)) (node (lf 15637881001) (lf 13134604255219359170628) (lf 9060319260) (lf 139646433460314))) (node (node (node (lf 7379454317793767374980) (lf 999883789738131478) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 8389107765) (lf 16577781975) (lf 126452763508832)) (node (node (lf 14429708439) (lf 140751447654460) (lf 14429708439) (lf 14429708439)) (lf 5973352521) (lf 3195157) (lf 102261292744732)) (node (lf 855771350710796430) (lf 122609976631447) (lf 3490145) (lf 927837189072076846)) (node (lf 105015240155279) (lf 108807751456828358694338600) (lf 86870344433694) (lf 91266109374502)))) (node (node (node (node (lf 1138823) (lf 1153006176397639692) (lf 1138823) (lf 1138823)) (lf 93091568025198314593337364) (lf 2105521) (lf 136348368306220)) (node (node (lf 7600770206283894702214) (lf 1153022670817132582) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12819325087) (lf 9445854496202495295672) (lf 86867458637852)) (node (lf 32437539397643) (lf 12249052440094493458500) (lf 3375405) (lf 126450683035676)) (node (lf 1368103) (lf 12765696388194831515674) (lf 3187075) (lf 102261293006906))) (node (node (node (lf 1351813) (lf 7010438366023221690382) (lf 1351813) (lf 1351813)) (lf 1107989974287171734) (lf 2023669) (lf 8926265396)) (node (node (lf 14026940559) (lf 1153040263674527792) (lf 14026940559) (lf 14026940559)) (lf 1441185969646010416) (lf 140754603131102) (lf 95661001654300)) (node (lf 6241361947) (lf 1728595) (lf 3547567) (lf 837756397210255390)) (node (lf 3825606697) (lf 139652943757470) (lf 117656670355463) (lf 117654187360342))) (node (node (node (lf 79791760605869320014184452) (lf 693635712649740308) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12550815898) (lf 8121147495) (lf 113258623926350)) (node (node (lf 12013756563) (lf 8560262128882793775160) (lf 12013756563) (lf 12013756563)) (lf 7896134315035445444742) (lf 3260681) (lf 6040223772)) (node (lf 4228112407) (lf 134154915823764) (lf 3227993) (lf 102258474123308)) (node (lf 3959808043) (lf 57731273252903) (lf 9060433948) (lf 126452159529056))) (node (node (node (lf 2885787659) (lf 1153022669743390742) (lf 2885787659) (lf 2885787659)) (lf 33538661785629) (lf 66527500640313) (lf 126452763508836)) (node (node (lf 3825410071) (lf 127550328897596) (lf 3825410071) (lf 3825410071)) (lf 14027399367) (lf 3211543) (lf 1144016568389681180)) (node (lf 8191210140077751713934) (lf 9076770979996205891734) (lf 3457383) (lf 1116988373153349678)) (node (lf 104465350049934) (lf 909411) (lf 86870344810526) (lf 107758783856700)))) (node (node (node (node (lf 1597579) (lf 1153018271025725452) (lf 1597579) (lf 1597579)) (lf 12416606359) (lf 17248690353) (lf 837765197128482862)) (node (node (lf 1187857) (lf 999900284157624368) (lf 1187857) (lf 1187857)) (lf 140200551866527) (lf 1007675) (lf 1116979577059786780)) (node (lf 85231410240267290920763402) (lf 12322920481182758551622) (lf 3457327) (lf 136347495694364)) (node (lf 15503532199) (lf 68725718605901) (lf 3416479) (lf 1144016568389992506))) (node (node (node (lf 319495) (lf 999883789201260558) (lf 319495) (lf 319495)) (lf 8120639541) (lf 2023603) (lf 8926494772)) (node (node (lf 1204243) (lf 1153049059767681072) (lf 1204243) (lf 1204243)) (lf 1613893) (lf 17249059064) (lf 963865983540641820)) (node (lf 1946329101) (lf 1728707) (lf 3293509) (lf 86867861667870)) (node (lf 11879653543) (lf 6510321745) (lf 86863432089607) (lf 1144031961552781398))) (node (node (node (lf 1384581) (lf 1153018271562596372) (lf 1384581) (lf 1384581)) (lf 4094124061) (lf 7986798679) (lf 117656804655190)) (node (node (lf 10182728842672787832836) (lf 140750239547452) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1646665) (lf 3195149) (lf 136347495333916)) (node (lf 105014032031895) (lf 1761367) (lf 3391835) (lf 117654187327532)) (node (lf 11068316684945203691532) (lf 135255501365446) (lf 126452763508764) (lf 139646433460320))) (node (node (node (lf 10403045515) (lf 792718202986954778) (lf 10403045515) (lf 10403045515)) (lf 1564735) (lf 13872496542763149099064) (lf 126452763689062)) (node (node (lf 5972893717) (lf 936853182272372798) (lf 5972893717) (lf 5972893717)) (lf 15638012101) (lf 3162395) (lf 963883575726948380)) (node (lf 794655) (lf 66526963769369) (lf 3457387) (lf 1116988373421981742)) (node (lf 11879702673) (lf 614443) (lf 1035914784640122910) (lf 6644531260))))) (node (node (node (node (node (lf 155655) (lf 5682263784414951669772) (lf 155655) (lf 155655)) (lf 1532083) (lf 8523735119) (lf 102263507337260)) (node (node (lf 9463480452) (lf 140747823874074) (lf 9463480452) (lf 9463480452)) (lf 8523341871) (lf 141303956054201) (lf 86864371630108)) (node (node (lf 14563877015) (lf 140751447752784) (lf 14563877015) (lf 14563877015)) (lf 6107553867) (lf 3277089) (lf 117654187327516)) (node (lf 11208532131) (lf 16711885001) (lf 3539315) (lf 136347495694388))) (node (node (node (lf 1089541) (lf 76971988451340) (lf 1089541) (lf 1089541)) (lf 12819259543) (lf 958515) (lf 1116988374025961518)) (node (node (lf 3288473613) (lf 855780692398161968) (lf 3288473613) (lf 3288473613)) (lf 516157) (lf 2089087) (lf 102258474057756)) (node (lf 86871821664394) (lf 122609439662223) (lf 3391803) (lf 139646433263644)) (node (lf 2751782949) (lf 68725987057693) (lf 3359103) (lf 8322285644))) (node (node (node (lf 1630343) (lf 7231952417295469838350) (lf 1630343) (lf 1630343)) (lf 94905178124558541550665754) (lf 8121131109) (lf 102263507681338)) (node (node (lf 10134659219) (lf 855785090444673080) (lf 10134659219) (lf 10134659219)) (lf 1630279) (lf 3416479) (lf 1116988373152940060)) (node (lf 6241624093) (lf 14161584277) (lf 3457359) (lf 86867861782558)) (node (lf 15637749925) (lf 811075) (lf 8925904924) (lf 136347495694426))) (node (node (node (lf 1384601) (lf 140747421220884) (lf 1384601) (lf 1384601)) (lf 68723570860061) (lf 17114783975) (lf 126452763508826)) (node (node (lf 10256524826167014998022) (lf 972891874627551292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 5436416069) (lf 3244303) (lf 963872580610506780)) (node (lf 122606218043535) (lf 122610110881991) (lf 3318163) (lf 8322285612)) (node (lf 91277957943850287122169870) (lf 66527500738633) (lf 9060712476) (lf 82470016352278)))) (node (node (node (node (lf 1204357) (lf 693631312455745548) (lf 1204357) (lf 1204357)) (lf 33538930286613) (lf 1908945) (lf 8926216236)) (node (node (lf 81605370651179753903570950) (lf 140748494700580) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 69823216705567) (lf 9445854497302812229816) (lf 86866519113756)) (node (node (lf 1269787) (lf 140753058463836) (lf 1269787) (lf 1269787)) (lf 51132727140421) (lf 3227943) (lf 117656066375708)) (node (lf 88255274414891845003001860) (lf 12765696388745191374874) (lf 3424633) (lf 927843784262795322))) (node (node (node (lf 565253) (lf 122055186677772) (lf 565253) (lf 565253)) (lf 1107989974287270054) (lf 811059) (lf 8926101556)) (node (node (lf 5436219409) (lf 1153030368069730352) (lf 5436219409) (lf 5436219409)) (lf 499769) (lf 1720444884832075838) (lf 126450682658844)) (node (lf 1946378261) (lf 12396644407632502259728) (lf 3375425) (lf 86867861405726)) (node (lf 3288670245) (lf 140202699579551) (lf 3473791) (lf 113258019946574))) (node (node (node (lf 335889) (lf 140747018305550) (lf 335889) (lf 335889)) (lf 12752216242) (lf 7852564533) (lf 126452763508812)) (node (node (lf 10403111059) (lf 7969885253729721565240) (lf 10403111059) (lf 10403111059)) (lf 98531217821735768159698950) (lf 3178761) (lf 5100699676)) (node (lf 2080595983) (lf 16443285653) (lf 3424599) (lf 86869740879902)) (node (lf 3154485291) (lf 13134604255219359170596) (lf 113258757996572) (lf 136347495727200))) (node (node (node (lf 1138699) (lf 1153006177068728342) (lf 1138699) (lf 1138699)) (lf 4094009373) (lf 2023655) (lf 8926494816)) (node (node (lf 7895918115861830975622) (lf 118753430536252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7047094345) (lf 3277077) (lf 1035930175722176540)) (node (lf 999886538786652302) (lf 122609976533143) (lf 3514795) (lf 963865984212058158)) (node (lf 104465417232550) (lf 16712016103) (lf 86870344499230) (lf 96763667513392)))) (node (node (node (node (lf 1204359) (lf 6789140486433576091660) (lf 1204359) (lf 1204359)) (lf 93091568007182266614972436) (lf 17248886993) (lf 8926494764)) (node (node (lf 7600842263877932630150) (lf 91265639612454) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 17114325179) (lf 1024123) (lf 86867861291036)) (node (lf 50029725442059) (lf 12249052440094493458444) (lf 3391789) (lf 8322236444)) (node (lf 10846892702916925472774) (lf 53332555817037) (lf 3219847) (lf 1035930175722487866))) (node (node (node (lf 1613957) (lf 999881590177972238) (lf 1613957) (lf 1613957)) (lf 1107989973884518550) (lf 2007251) (lf 8926298164)) (node (node (lf 11879456909) (lf 122057602596912) (lf 11879456909) (lf 11879456909)) (lf 4765294659) (lf 140754603131070) (lf 837765192095219740)) (node (lf 15944730714125) (lf 6107619411) (lf 3178821) (lf 837756398552432670)) (node (lf 7046832169) (lf 139652943691934) (lf 8926265351) (lf 1035945568885276758))) (node (node (node (lf 1187975) (lf 1153006176934510612) (lf 1187975) (lf 1187975)) (lf 104466155454618) (lf 8121147479) (lf 1035941172919189582)) (node (node (lf 1220629) (lf 891817184522125372) (lf 1220629) (lf 1220629)) (lf 8486430125394151096454) (lf 3293449) (lf 6442876956)) (node (lf 4228112399) (lf 1098997070428668052) (lf 3277145) (lf 8321925164)) (node (lf 26941055082509) (lf 108203214782563847118798918) (lf 8926265372) (lf 1144040757645852768))) (node (node (node (lf 1812062219) (lf 82469546590230) (lf 1812062219) (lf 1812062219)) (lf 68723570810925) (lf 13872496543863466164312) (lf 136348368306276)) (node (node (lf 5972893719) (lf 17180622908) (lf 5972893719) (lf 5972893719)) (lf 14564270279) (lf 3227927) (lf 6040420380)) (node (lf 253981) (lf 1777753) (lf 3309929) (lf 95665833902126)) (node (lf 1450033) (lf 909387) (lf 86870344859678) (lf 108858295500860)))) (node (node (node (node (lf 1335443) (lf 7231952416195958210572) (lf 1335443) (lf 1335443)) (lf 12819308711) (lf 140753059315888) (lf 95666437718062)) (node (node (lf 1140973581) (lf 1153022671488221232) (lf 1140973581) (lf 1140973581)) (lf 12819226783) (lf 1711436586065756252) (lf 86869740339228)) (node (lf 85232590831888008332066826) (lf 12322920481182758551566) (lf 3375413) (lf 8322285596)) (node (lf 15503515811) (lf 51133398229021) (lf 3441021) (lf 117654187327564))) (node (node (node (lf 581639) (lf 1153006176531857422) (lf 581639) (lf 581639)) (lf 16711622825) (lf 1728691) (lf 139646903238708)) (node (node (lf 1543675923) (lf 855785088431390776) (lf 1543675923) (lf 1543675923)) (lf 55530505150531) (lf 3162371) (lf 95663551791132)) (node (lf 4093878293) (lf 14430134467) (lf 3342661) (lf 1116979577060163614)) (node (lf 12416524455) (lf 6510288977) (lf 86870478536732) (lf 1035945570361720918))) (node (node (node (lf 1646725) (lf 7231952420594004721684) (lf 1646725) (lf 1646725)) (lf 8389107771) (lf 17114800375) (lf 117656670470230)) (node (node (lf 10182836929063844724740) (lf 140750642249788) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 4899528773) (lf 3244301) (lf 8321925148)) (node (lf 122606218076311) (lf 48934106488855) (lf 3440987) (lf 6443188268)) (node (lf 1433647) (lf 135255501365414) (lf 126452897726492) (lf 1117019159747559526))) (node (node (node (lf 42334217805837) (lf 1153018271965249562) (lf 42334217805837) (lf 42334217805837)) (lf 4228341807) (lf 141303956299993) (lf 1144040758115811430)) (node (node (lf 466969) (lf 972881979291402302) (lf 466969) (lf 466969)) (lf 14564335817) (lf 3277083) (lf 113255738097692)) (node (lf 794653) (lf 12691792317210438467608) (lf 3285391) (lf 102261024309300)) (node (lf 97318457376912) (lf 13355992208999971373098) (lf 1116979577932939294) (lf 14898978876))))) (node (node (node (node (node (lf 155659) (lf 666609714691473420) (lf 155659) (lf 155659)) (lf 1466531) (lf 8523735087) (lf 8926101548)) (node (node (lf 9664831620) (lf 1153018272636338212) (lf 9664831620) (lf 9664831620)) (lf 8523341855) (lf 136904835801273) (lf 783713199668314140)) (node (node (lf 12416393365) (lf 122060286951512) (lf 12416393365) (lf 12416393365)) (lf 6107521091) (lf 3326241) (lf 117654455762972)) (node (lf 55528894308389) (lf 16711884953) (lf 3252619) (lf 8322285620))) (node (node (node (lf 106501) (lf 122055186415628) (lf 106501) (lf 106501)) (lf 12819161239) (lf 974947) (lf 95666438111278)) (node (node (lf 5435957261) (lf 1153025970023153712) (lf 5435957261) (lf 5435957261)) (lf 4228325425) (lf 1720444884832141422) (lf 5100634140)) (node (lf 102265185853586) (lf 114363102445710) (lf 3506491) (lf 126452159528988)) (node (lf 3288670247) (lf 68725718491165) (lf 3383707) (lf 963883576398102606))) (node (node (node (lf 139269) (lf 8560117990604973473806) (lf 139269) (lf 139269)) (lf 94905178124558541550600218) (lf 8121131061) (lf 102263507877946)) (node (node (lf 10403094675) (lf 1153025970560024632) (lf 10403094675) (lf 10403094675)) (lf 56630687948871) (lf 3514795) (lf 95665833492508)) (node (lf 51131384569877) (lf 16443449541) (lf 3211601) (lf 86869740830750)) (node (lf 12416589993) (lf 811043) (lf 9060122652) (lf 8322285658))) (node (node (node (lf 1646745) (lf 140752387735572) (lf 1646745) (lf 1646745)) (lf 4094074925) (lf 17114783959) (lf 139646903238746)) (node (node (lf 84023517438318590189256710) (lf 114355383959612) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 5973286981) (lf 3293455) (lf 102260621656092)) (node (lf 122608365592727) (lf 122610110881943) (lf 3375457) (lf 139646433230892)) (node (lf 105015240155303) (lf 66527500738601) (lf 139646903238684) (lf 84669039607834)))) (node (node (node (node (lf 1335429) (lf 693631314603229196) (lf 1335429) (lf 1335429)) (lf 31339638464533) (lf 1908913) (lf 8926298156)) (node (node (lf 113811198828687) (lf 1153018272770555942) (lf 113811198828687) (lf 113811198828687)) (lf 69823216607263) (lf 9187586568371679461560) (lf 927828389891653660)) (node (lf 32437673631771) (lf 44535388872717) (lf 3309863) (lf 1144031961552699420)) (node (lf 92370051022980) (lf 12765696388745191309338) (lf 3449251) (lf 963872581281824826))) (node (node (node (lf 1155205) (lf 140746884349964) (lf 1155205) (lf 1155205)) (lf 1107989974287270038) (lf 679987) (lf 117656670355508)) (node (node (lf 9731956877) (lf 1153035865627951152) (lf 9731956877) (lf 9731956877)) (lf 499761) (lf 14093884496544902529086) (lf 8321859612)) (node (lf 1946378253) (lf 12396644407632368042000) (lf 3408193) (lf 783713203023888414)) (node (lf 3825541157) (lf 140202699514015) (lf 3506559) (lf 1035941172315209806))) (node (node (node (lf 598033) (lf 140747018567694) (lf 598033) (lf 598033)) (lf 104466155454618) (lf 2040053) (lf 139646903238732)) (node (node (lf 12013723795) (lf 1153030368606601272) (lf 12013723795) (lf 12013723795)) (lf 127008023044291) (lf 3211529) (lf 113254932578332)) (node (lf 4228112411) (lf 134154915823812) (lf 3178841) (lf 1144001175227203614)) (node (lf 3020251171) (lf 13134604253569890156580) (lf 117653515763719) (lf 8322318432))) (node (node (node (lf 1006739467) (lf 792716003963699222) (lf 1006739467) (lf 1006739467)) (lf 8389107757) (lf 2023639) (lf 9060712544)) (node (node (lf 1677910037) (lf 140751984590908) (lf 1677910037) (lf 1677910037)) (lf 7047159881) (lf 3326229) (lf 1116994970222805020)) (node (lf 999903581552459918) (lf 9076798002144061571270) (lf 3375461) (lf 963865986091106350)) (node (lf 104465417232526) (lf 16712016041) (lf 86870344695838) (lf 101161714024504)))) (node (node (node (node (lf 1204363) (lf 738667308729532428) (lf 1204363) (lf 1204363)) (lf 93091568025196665124454420) (lf 17248886961) (lf 139646903238700)) (node (node (lf 7600842271574581174406) (lf 140748628918310) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 105015911243935) (lf 1040507) (lf 86868129726492)) (node (lf 50031738724379) (lf 1695823) (lf 3457325) (lf 6711672860)) (node (lf 10847144904496058220550) (lf 68725987057755) (lf 3375485) (lf 1116994970223116346))) (node (node (node (lf 122887) (lf 1153003977508569102) (lf 122887) (lf 122887)) (lf 1515577) (lf 2007219) (lf 126452763508788)) (node (node (lf 14026940557) (lf 140749300269104) (lf 14026940557) (lf 14026940557)) (lf 13356277955) (lf 140204243140798) (lf 95662612267036)) (node (lf 33537051025429) (lf 6107586579) (lf 3195205) (lf 837756400431480862)) (node (lf 7046897705) (lf 1144036915261587614) (lf 86863432089605) (lf 1117010363385905238))) (node (node (node (lf 1187973) (lf 6789140490831622602772) (lf 1187973) (lf 1187973)) (lf 4094124085) (lf 8523800679) (lf 113258624155726)) (node (node (lf 29139004465171) (lf 104459779162172) (lf 29139004465171) (lf 29139004465171)) (lf 8486466154191170060422) (lf 3326217) (lf 6711312412)) (node (lf 17044242358287) (lf 134154513055892) (lf 3342681) (lf 102262903357484)) (node (lf 11068316686594672508964) (lf 108203214782563297027211302) (lf 9060483100) (lf 136347764326496))) (node (node (node (lf 9597722763) (lf 140747555176470) (lf 9597722763) (lf 9597722763)) (lf 68723570810909) (lf 13872496543863466164280) (lf 8926494820)) (node (node (lf 204821) (lf 17181687868) (lf 204821) (lf 204821)) (lf 15638012103) (lf 3277079) (lf 6443073564)) (node (lf 6509813789) (lf 66526963769431) (lf 3342697) (lf 1144009971320225838)) (node (lf 3288719405) (lf 909355) (lf 86870479077406) (lf 114355853721660)))) (node (node (node (node (lf 1597587) (lf 7674674273965792755724) (lf 1597587) (lf 1597587)) (lf 12819308695) (lf 974965) (lf 963865986695086126)) (node (node (lf 139279) (lf 96763197751344) (lf 139279) (lf 139279)) (lf 17114325167) (lf 1711436586065756220) (lf 1144001175226662940)) (node (lf 102815008776339) (lf 122609573945543) (lf 3424565) (lf 139646433230876)) (node (lf 15503581351) (lf 68725718605853) (lf 3473789) (lf 6443188300))) (node (node (node (lf 1171591) (lf 6789140487533087719438) (lf 1171591) (lf 1171591)) (lf 136351858360472) (lf 135256306499762) (lf 102263507484730)) (node (node (lf 1812111379) (lf 101161244262456) (lf 1812111379) (lf 1812111379)) (lf 11953832472922519257092) (lf 3195139) (lf 95663954444316)) (node (lf 6241361941) (lf 14430134419) (lf 3162439) (lf 86869740716062)) (node (lf 15637749927) (lf 1585320401323098192) (lf 8925839388) (lf 1117010363654537302))) (node (node (node (lf 1253521) (lf 8560117993903508357140) (lf 1253521) (lf 1253521)) (lf 33539064504365) (lf 16712130791) (lf 1035945570965700694)) (node (node (lf 10182836931263069331460) (lf 108857825738812) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 5436416071) (lf 3260685) (lf 139646432870428)) (node (lf 105014032031887) (lf 12618104419557713788998) (lf 3473755) (lf 6711672876)) (node (lf 26941189316623) (lf 135255433986214) (lf 136348368306204) (lf 76972458213388))) (node (node (node (lf 80999653353768227677749252) (lf 84668569845786) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 4228341791) (lf 136905775456441) (lf 136348368339064)) (node (node (lf 729113) (lf 140750239793214) (lf 729113) (lf 729113)) (lf 15638077641) (lf 3178785) (lf 113256140750876)) (node (lf 794641) (lf 12691900403601495359512) (lf 3482023) (lf 113256140750900)) (node (lf 3959857203) (lf 8523735143) (lf 86870345089054) (lf 127550328954940))))))
set_option maxRecDepth 524288 in
private def p15089 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23601b808c832f00ec0cb4195807606520ccc03b0331037e01480de81b700a406d42c9807a0b22165c03d05950b3601e82cc8957125c25545158b36145226ac5a709a900262be800889bf15f426f454b8afa152a260c587098114e62c385388a1b161c28644f58b0e13d21fec57f07f914f62c7858c8a3f163c28f452b8a5614f22b2c52b0aed155e29585568a8314ac2a045378aca15d2287c5650a1d12fe2ca84be89af165429b433f8b260cfa218c585086113562c0843080a7135c02944cf89aa014a266c4cf00a5130e26680528013130c00444c18982002225fc4bf0011156e1468119048a10bc24b824707f610ac1fb89530b52166c2ad839292fb125c4be42438936090a125c49b0495091624d82448493126c124449d892a1272251c49509450e3e24c838e872712641c9438b89320e2a1c6c49907190e4624c8390879b0f041e6495b807e256a0dcc045037124fe2028956927700c449f4925806224ea0d0c04303410b5e02282d685ab011416a42d3808a0b4a16cc04505b10216017808481c300c40704095807e025204cc03f013103b602080ec812f00fc04b4091807e0242049c03f0125021e0178086832300cc0c842c3806a0b0a3e5c495124912f624a87ca867f12f4004432d85be0cb219ec33d067e008a4e4c8eb077a23ba4e3c8c30562228a4e2c8df07a622524e1c19f136527060c481d6937f081414989708f97126424b87ca937b11841f689908f7b115c22c87bc892721f4097881a89231184227838309190fbe2488433092508f623183ef047a122a4c0c013002a0492299c5330ae305d40bd871c8a671d340be869c8a5314a429985708adf12544c0452383a612a61458407092a12a2265c4cb0a4514761e0856f0a3a0f3410883e1046e122a4ddc449093f125424f49b988ba12d24dbc9af10a1145e2bf8516936b09c42e244a1892a1282491c1d3124526ce1f6845f07b926c62fc817b0cd1252e19a838c8953127c4a584a88a8b15fc2a245a58b2e169c2d284a6935f04b409d880c93032604291496f892a25bc24f49ad83fe08422b8c5b112d9148610885710afe14820f1c1f703c514662d385189357015c02d81fc9007027c01780330146200a4d4c3ad096514b649a852c83c707340f145e38cda05f42f145498afe15c2268c58709a2014a196c32d0a92014a4d3c10300d5079e0f381a08a9f153c278c59309e1258e1cb89628a07060428184f4934b1544275c59509d5268e029807f09b6133a4d0c0bd01cd267e020804304691d56134826d0ea9160e2c78583086115b627f84e18b2613822a9c5530a07161c28144db8b2a136a2b0c26304c2180a269c05309a615522a4c4d10b0e1522257c10b00d50dc61c183708253116419a838d0ac215b429385af048e0fdc25741278252005c093499d83a2098c1234999848e26641c94359846a08b4066810301d90d461a8843506b1266e13784a2933314a42998562932f119425a454d8b1e15324cac0b900d5264e29985288ae715fc2b9499185a20f6a254c5a50a46125c254842b0485262e49a85969273126c13f8119131609141fd8938931f0cd41c5498d893604641c7498b84fe245a1ebc3c307ad262622b83ff094d256e058809287ab0b1c1ea456b8ad6256a4c3c1c7047d26161b682348b330bec03544fb8b2613ea2bdc4d300a5132e265851287fb15ec1fe44c5898a16624c1c20512a1255624c830312a926062658597093d15662d3855892b712641c7838d07ea256a256c497095925fe168891092fb1014256456b892a16942d484cb098a165c2ad897c898f131c2b5497d871a108c24e497b819a049236dc78502fa1b6a4bcc2050526093a4b5c96b094d25de14d84b692eb0a544874973852a12da4b8c46f01d608d24b7c94f12db125c22b83ff095125ae4a784a292d30a7c25a457987fa165c2d3857892cf131c2b049658736258e24b8961093a165c26585590b4a14c24b0c305080a125c20f8423094e24cc1c5495f8b36156a499c9330ab5257600f812492b710a42534959840a09524abc459094d150e2bf854292ab16a4262855b0b4a132c2cb839b093a108c1c54953892e12a20f7c08f052e07ba4a8c46f01d608ba4a7c94b0b49252624b81cd12910f5e16383d692930a140fb84af1292078a253c497094d25362ac894b8b4e165a28dc57f0a35252628d857f0b59134e2be84d283730adc16a418f806606e40c740cb89d6165428040c98196032421f4947809a0124038807e928b00c410480e0922311b448849438062041c035418f830a063a4a0c043037a01aa49fc0c7020e038249ec04505ee01aa49dc0c701c1020e01780828a131654284453f8b2614fa49cc42f072124de17f806a926b169c2914933898a16a20b9c0eb02e50c56195830106290f3e1e0844d079d24c619c80eb06e124be237843e8a63125c2028305094e10a41c544c9899214c2496c205087d159e4898566924b112c13a849e8a4b125c49284cb0b2e24ac29284c50b5212ac20f849e92570914212849e925316a4493c59b0a49249624b85230b4a091421584aa924707fc1214921840a09321e7c189079d247e19583be923b125c2ac84cb0b2e127248dc37708aa2466223823b08f1245e24c8119048d24560fb8407050a0acc254852d1227169c2d24911833e0f7a487c469096d) (q (ReplayFast.packedGroup 6 0x14140c04abd8af613dc0724abb806e29fa55cc10b15512ade053830f01012ad603880809567119c1d484b6956303c40a5850301cd2a060e5806a944b03bc5128a80845301bc04e808c844b0894114843e937312e44dc4aaf85ea0b4a556c0bd15152aae1a1834b14852aa60e5823e949700f45254aa78016004c0354aa382ba2a8a552c03901de29fa064c0e1089e0322196c1af005603f4055832c94a303dc5284aa386ce282a550c1e101152a7e18c808c953b055c5174a7f805229fa0afc15f13a9282e0828a0a9537095c13e85849533110c24f49f9875227e254bc15d1415154e0c0855306f92a56082836701d92a4e2878196943700ac07a803905de286a548c0f10182052c28180e4951f03ec06d89a506f92a3619c8383089e0d52512ca2501b52a2e09f80cb8302032c06d4a8985e20c944eb4937817224da543c02d05ce15ea402c0750115161e2c388050262201a542c35d146f027c51b4a8381de2a0605e80e494ff15ec27680da94bb133451ac4eb01bd025603b809494530184514406780ce01a411f454f81ce153c1be46a182021a824cbc01701c1171e1918a3a8b8b17142e3806a8b8717042e1806a92e70be4161492d816e0cc2362c44d07920842361c1110f211b060ba874a8d6f0c141c746b3875e243a269c4d306f91a8606280e08a6302d4041424d866a28d2105c20b049911ae0848924850f0a1c364846b14fe1aea23cc10d066a0e4a143c28712e911ae35f84790d921b1c14383390d4216742cb853d0ab2244c4c486c30d6e0e842988a63137a264423586c507c20dd422884748a631ae429886bc8d431acc52e86c688f30a1c233897287df0e0c24442878d6624b44cb86c908f21aec14386c50d821a84363818908c2298c3e582750b3e16742cb85490a3e244c1e6898907c21b0c4de83db0d720d9420283ef14f608dc2158210850f1afc36382870b52131452eca5d14c609ac2504287932e1b2423c86bb08a2284c2538287080a1a1c1d586b8925b11e435d83391502113c4964a818976265e23c86bb075a29dc343447994ee1a1c53f86c905360ebc35f86bd0d721b1c19a8a63072e23342ae89670a9a14f42d0899709721284362845506ee0ab423c4997866a26e44cb86c50d860b1c51a4a7f94c61afc36386bd14f3116419a8a7894fb248c1cd896a94f727642534a75866a29d253cc3970b490f561e183d494ef05ec35f4a75872e29ce24e894d119929c61d7897694df11541cb8377093a274c23a446b85a211ac1b7492d88c624b2497c44f067224ba536c95307ee090a4d6c23b135929ae23484b294d3259c2d084a294c7298c3634a6782f61a1a296c52d056529960e8824294c7112c3594a6186720e2252fc44b04c2127a52ec3970d79296e1f682d894b307840ca40cf81a2033c21f4a57820a0da407642538416094a52ac0a3004e00e405e84cd09d6294e09d80da94a302fc09680da949f017c1c44a4d8a5613ba525c2e309a108ce236819f07b908ae119843b045529261c4844f08be10fa523c0bd01b529160e2801d0321290e111821b087d290605f813501b528fe03c8082947b01bc046808109b6138a104c209004528b651684e4947701dc0578092885b109c21689531252090a51cc39b073e1bda51bc15101e228bc06084e509ea039a2ccc0350b3128d622a837706bd135626a85888a2b14541594a338856090a518c0c101c928be03a808c945b13d40724a2b88da0f7a514c05f047d169e17885a684d3095c13382690d491d4e137825d04d61d4a513c279094524be102892e942b081450a4a2589d613ca511c0790249288603d8124943f02bc043452f880e254a28ac5150a5d2876102822e943706c42bd4a198886128250bc205052a093a26fc4df09d928561488254942315ec5084a1388a212aa508c55506fd283e22c84aa941b067c11a4a0b819a03b2504c42907ea0e2a503c4ab083e1272502c469052a12d2501c1d3122d264623589909403062422683cc93ff0fec125428f851e12aa4fec2610b0927ee20384ac92d311a44b449f9853212da4fbc49d129e12aa4fac44b13e904a608b812893eb09d425049f384ee27c622584a093df14f423c49ed8886263a4f5c3fb072527a64a6838e93cf0a1c25549e588a2110c2d249e3889212724f0c44b0b49277e23284b293bb09bc24f45a5923a0e2c1fa85a50939276e489838b07ea129a4ecc94f093d275e15b82d2898f0e844c7832b098e16824eac07b0121274e262858a93a311141f18476939f0d7c4e6c54d0ab9272e0d584d09343041c070499d819203824cdc07b012526661ca83030aed24561ca8914931f0e8424e496b929a12824a5c39b124625264a6849c92570d941c444c7898e0efa491c33507362456181838a919b0c141c5489186ee11d21e9c89107a623322d3c2b705ad1476226851c865b00f4196459b893626622cac49512d50d664cf83588253126c0944593892a24aa2c7c49712290f5622d83d48b1b101c4a44587827a26ba2c2c49b1245160601c89a083cf010c0f3457f892e252a2bec49b133915de24c898e8aeb12544cd42478936091a1e5c3c10795036601480d8831700ac0c5418d8056063215fc02d057d0b0601682c080ff009c03f4081804e0202073c03901cd03a601c80e881cb00e407240dd80520372045c0370115) (ReplayFast.packedGroup 6 0x2323e2c2af0556236a3dbc04515811eae19583a112091e5e102819f142a256c488822d02062a5a3c2c5a9124e1d2e1408a6489972a6c2658ad28b630e6c24e43f784f21282118c22d02b608c21ebc1930ae60f5a125c3350b6227fc12585a907ee254a38dc33515d10f5e22d83d684cb09943e245798502116419a825b022e0e4c2d88afa8ad709f445342658fae2d0c1324527878215e44dd42658a4e1d2c132871b16161eda293c56b0f2e09742938967168624e43b9c9930b46128a2b7c56f04911c6e2938967168909962b5879704ca1f642b5879705021c6a3b1c54914011c6e3ec87cd08921dca293c7d70e361e142d089f3073e1f12212c26303a2149c2d0839f022e128421282488ac7259c2d7856313261d06140898a8ad72d1c14982510ad61f12360c87702a221322b5c56b0fb21c6c3a0829b0d811d063eb871b0ad61f640868763073e11a425b85750b2e15641c68ab3071e0cd418287408ad715ac38d477393b21dca2b5c56b073e1f5a2b5c9210ee616a44af810d0ad61f5a3b9c97d095a12ac4c487ab080e11643e8877312fe1eda200c19f15a90fd64898559066a0fd44ab43d788020f5a490cb41050a24843ec45a5866a11642d24b478e9605d438d4ab3873e04441c7838d060a0cd43d58ab30f6d2d1659486b30f552d0e1cf871a968325743b94b3f885e10a4211825d15970a045568acb093d2cf61d6897687ab0f8c1ea489188aa224259dc8a90792221a59cc3e1166f0b1459340a583b602940eb4a6d888210dc53649db8ab2276a3b7c2330edd28ce14289fa84cb099438d498b895a12ac1fb8a32848f0974123898b15312bd64a6858e926710dc2198af48aff24cc2bf4b3585ea0b5a4a4c3950852107c4a4891495030bfc5404b3386ee2462598c463091d2cbe25c84b4965b0e7c5944b2b88a2129a4f1c3e114011e561cb89e28ddb1bb43ca437186720dc2463c019003a04aa0b8c08f07560a74075817082e7023c1d581728ddb05f4376452180de022a27ec2ab118d038600b805f01c109ce13985208013002427e811a964327d413a818916421672594c335119900062a7800109a5156e18183fc851b0a342ad4521940206242904b2788ca0f6a2b4c32b06010efe2b483be964b074c1214abd84b6095c36e42c3856e0b0a4ffc92712be27fa4fbc39713ed153e07a854e93ff27fc1c94929830a27e2194ca1f0651156e2ad8929157916c64c985b10a4e259c19a895307eb0fd41c9476b880e10143b54b23822e1d12590c51f042128860b08a20963f010401f816a963b0cf41b94409860a1022254c26303a212a2501c95d04160682144c28913f908261448a02840f081c1044b1b91de23e423988c295b308ec22884308a5b08ec296410182022b6258cc2850a5d05ce14e8172962309c412d879887e7125c1f94a6d853a2b6a2c7c2710941145658882710dd110c6133858e87f3099c56981f70a290fce1f984310b06264c2d58a6c87e70fe41f94b0f961e1e1c1338764962f09bc5564b15813e2a42589c865027620ba588c25704b61b5225ac469054212d2587c27104d61b523a0cacd0e820ea43a14acd82920ebc5664b0d8542243a585c2a1075a243a584c2a3075e12da583c467075a0a8c25b4af393ba07dc0e68af30b3d2c16236822c91332bfc44c4b0388be0f6a204c40907f90f7e021804507bd2c060868a1495ff0aa4452408d811a2bf62b6818081b302fc06c4921852a2482578c3c315e1091e13e81d3048d0e461c88afb87f6091a4d6c25713592be6097858695ef01e40954af5833e08b2579c51703b114b612c852d14c92bc622d858295df064c11b822c95db0a7c4874aeb90c204ec4124ae9860a0e4a573c0b5010d25761488920859f006c4ae4023808a0b3c0114ae5837a0682571c0b7147d283608280ec92b711b450641ed83da256c0f94ae1852e095256fc967071d2b7603c808495b7067c2368233045a0f8411b847695b3031407643cd88920f3256bc303073627a44f14ad384ce07dc0e689c09597165c1fb8ad2957b046425684ab07ee0fd4214859a902f01f41398816955b27644a949fd94be262c4fe4a6583fe097c53240cb81ee032a545c0f115590dfe07d837e945b03dc545415782ae28b2558c0c115612a7e2288aca94ab030455e442d81e229521f9c3f3085902860508a9e94a703dc5294a3d813a28f251cc3971471274622989d085ab0bdc16a49f9838a06424d4c2fb0585160623389f887ab10041ea40ef81de160235ac4671351079e0dd81e6850f0a1c35a4095815e0252359c2a10d65275e17889d683730bc40dc4ad5811e07ca4d6c447135912ce22e84b295a724d41214985852a26e2499c93312a52446488819f130912be0e384ae95a302dc04342d985e60c7c16c4345868a0d3421f418b8306062a16ac3d905a92b3e0598323133705844cd4a5b816a28fa527c31f06ca296c1c44805829a20124e9c0b7010524de0e48936896712e4259431384d608ec4dd89d313a10c061808312945b2a740608a2c80c7018c5274acd8e820eb43d34acb888629ea564c11d09f613a2512c0bd14492b1e1b680ec87bb0f7416b4ac580de02740404ac3856a0b7415f4ac185ea01aa54fc075153d2af601380ab01e2052c01c8abc8b8f05942e349a585e60c84169437f81b626941bf4abf8af6))) (q (ReplayFast.packedGroup 6 0x101c24b81cd022212a42cf862b0a92145c1fe827503120f3c18581da857b125c03986190c02188c30d82bd0f960f040ff859d167e160a180c449089618d215ec073006200d422884590c4a2a3430f42a38c5a192c039861d04d626ec2cb8913146509de2038a9e842326dc018802f15f101ce13b821100e618ec4ae86470f0a1852039c073042226244e1867a84ef0a8c13b860e854709dc15189bb12ba1d4a151c2110b2e244c4c482a30c2109de039803500622a3410882a3057a262432f863708b2112c253864d129609da15ec5a9098a1f2c31a844912ba0442151c9c300e509de039821107fe270c33242638892263a12ac2770b7d05ce18788d082231f2c24f82630c5501ce1088031006a016c02e85b90bbe1144039817307c20fc408887d10c920d4402c805d08d905ce03985b90bbe084422882330c9a0f8c088898880e7177c2dc807302e60f841f182330cc9073e3e8894f13d905ce03982110bbe11442dc8111054601cc10885df08a216e40888989095609ec108866506660a043214111888a00c401a85ab0a7a11d41ba835080e7084403981110ca62594336411180b201742dc85df00e604441c48375088a0844228817308ea162448981cf12fe19aa0e7c989042105ce1f083e3132219aa088c031006a0d42039c3030b72177c1e08211092e0774012839502e6044412a837906f6195c202832b0fa216b42d485430a8a0ff44af831506020c6c18e8073122a0e3c09780a3057a00f4402833709ca138c26084d109b6073c4a34255822208442ef8173072a195c48f85670fa10446088827b05220d62088c11102e616e42ef844504221144018803500b6017412a844107c20fc4200847508ee0dd411b859112660d522c8c21108a210f456d44018b7210042c8446d92fe0e22220c359022205cc10885b9046611b42ea8989088117562d684018a921002220c441042111b62ef85b904220f8c220c2810dd90d6608882110b72177c0b98451095616b42d4854912be249c48a842f08020f841f1823306b11006500863a86b31bb40e882590485095612a8395060616a44af8b01071d0956108898904a90cce50a820512fe067c2368ad506b109561ca8211060616e42ef844508a22854102810d071e157429e8adb02df05f42ed41118422177c228800d001604444b385af131212ac308827b02de181450a8401024905be1408210822316fc1ca8303122a0e3c199810d0222045c2f58605052e05ba0b9c2110b72177c2228965129625544c481730c1218444bf860a82e716e41088ad7021a108c2c585df08a211141ca8955131224744b2830302e6195412a85f1046629b41f085d484ab263450a864082e716e41088ad7021a108c2c585df08a211144fb895513120e544f28173152609542208263051a25fc2fd425584f60952220c211131225fc376425584aa10dc22041738b722b5c0868333042225544c485df088a252c2288059006200d402e81730712197c536835482df023c02c8031006a0174570843706aa0e241d5816e8bbf177c0be82648b7316e433445d588a200c401a844313da16742cb853d0ab211d4448837506aa0ccc19c89150cb116e60be85d885471f44328421185460844327444180b200c401a805d06a229841ab421185461a0c1518667073618f415184410cf2185c4fa859f0a9228041f08233042111061518667006a00c454686610ce2193c4cc89670b420e5431e861713ea1a0a151c5d508820a8c2f78b090b7117be02c8031006a01742198a0288830a8c02c8031006a0174220833914dd110622085ff0546175402c8031006a01741aa837507122c1c2fe85f10bea110c26385ee888317fc15185d500b200c401a805d08822a5c2fe85f30be217d42f685f9072e29cc21785eb04762c822ffc2a30baa0164018803500ba17fc54bcb0714dd0a8e54b82a313712a5e2ea85b98bea17540be85b8952700c401a805900ba29be1c48350936f00c401789b6940710e4233838906a927fe12e8abc8bab05ec0ba85d493e7201c0978850932f110c53742f181660c8419842c385e20b0a041c06100ca265c04149d986860d2c21f49d59312101c376897f050d26fe1cf87c0809b060c0268a92933f02fc0a680ca82bf02c40af498b825e2ad24c1c12d12df02fc53f495b839616622a7c14b0a9d255e1ae84d28a9f03042a749438396250a273c50f09cd1e8625883b48df311244b7439d94721be41cc839d0f491be651c871d072a1be21d1c71507421bd20f5c3a3074a1e820afc1eb02bd254e2758a50924305644ea481381560602405c0b5154e020a2f3c5e702fa19c2189c45306251a060df81a08cfb09bc57942618742128a108c67d07c61a020dec1ff04c208420cec0f7014613442bd84dd09da01fc0038a52824304cc0a18812823f04fc0a1880a80471f5c4df8293130606f42378205133e03ac490810b12f2048408f8a0308de06740118b1c924326fc1498983037a24bc11f4911916e0aac47f47d984ea09e42e247d7852626fc4c181bd00b208fc0188035151916c619a89e4877f0cac1cb83bf0847257c2628915084616c23e8c40516550f7e23283de8aeb0fb45814427839a0a14203849707360c0c2ba859f0b2e0ff448984270a5d1f3613782850a5e07dc0e685ad0b52145c26281d90286128a046c13b00de) (q (ReplayFast.packedGroup 6 0x27ca1e6c86902a220e21e5c14f029a052c419437b829a052c41a437186e21cc40be868886e305ec0ba86d486b306bc0d9888686030cd44e78b2883cb04642ac893513d6245a0ecc5170a360c040ec8a3d03c90d560638a2286a702dc17c8330867b03fc2a9416f83fe095c225816e866711444f34321816201aa087c10f0d2a2c8c39a410f821e1b0c374410f821e0464388431d88c20322115c041008608aa18dc043037e01aa18ac46106e10c2e1638758848721ac0a8883a83e707fc12b824283db1d7c0be86aa833f0a440cf8a15040607b403d81f285e70b9c16042f1863e0ec20b8c171095612b44b38a08813b027457e81da82e305c42d785a1072e281a0bbc2f305e105c60b881770b5e0c520b8c30b0b5e25b43bc897d09561ebc0b887bc862b12ac256845906350c2e2d789fa82ef16bc509831512da1f740bb84ad080e101418543158b5e284c2d08397062909162178244862b12ac22c896d12fa12ac256841f080e127418a41778b5e283a0b8c1710ea205dc393431b880e0fb43b789bd13861daa18ac7dd06171efc3bd897f0f6106560f184e703290c0624c855a815f00fc057894285ff271447942d784e20e7c25142d3873a07ac3e3400380061eda103c003040d0af600184ae8547000c49b429780060cf2147c003128109d6001893c80d7000c035427381ea255a10bc407042d09be22484a084bf000c17e899481e703cc072424b88ce2cf2124c4590495085e22c857e842311341394091825a02420dec44b037907ae1cc81ea80e702cc039420984de2a62101c2910665078e04f880483b7027429041d7893210220d0c2b115fd067617f8a4e830f0aa4461408f84e2023a0b9c4c514bd05be22c8aca826b25144ec403586720e0c01a412382ce03b2088c003040e25c2073c003150102960a580e68123027c4cf408f84d609bc351407f856a0b7416040738642024a02ec3251475016e237836f06e603ac1da4059858e093202bc08f052e07ca01ac44f06a500ce051898a80630cd41cf8a72805f118422783ee804b097c0e881ff031211342cf859d0b2e152428b851f126a0f3c0eb80a503b606f410b824905d206cc09a80f912dd007e00d801f0255004615884fc801f156449a8938801b000c05c8937095e122a005c0030082269a001c00b000618ec24a80730c32044431e8035001a18e425c83ed0c6a18dc224840f080618b430181cd03ee09bc5798527061622a2006c00300e61864006862b0c760974221805900ae00c402d805d1356180c0fb81e315e50036001800b022218f42058a048017000c31d86350892002c2c584c513ba180a005c0030c76003431c86350892002c088863d0c6622443178b0b02f617b2006c003001601cc30c81110c7a12e44d5860303ee22ea005c111000618f40398619006600d431a800b0c7212e44d5860303ee2cea005c0030c760f8431a81110c7a01cc30c805900b611c41f1823f0c6e119459382110bda003c4dd8597126a002c31582090c61002e02c800d0015003e00189b50c75000e08880030bcd002e14a8975040a2b1c11740038246016c02c823f0bc6000c039862504d619d44dd859f0a2e2b4c309400384d6112c02d805d0476003c4dd859f0b3a152428f853d00160f841f8847714020f341e5847b085611540c382e70426004420b841501f60094017813b000500be01780251032207c05483bd0b6a134a001c0a3033a000c002807f09be294a008c02f004a208c4ef813b085a0674439803d0b660db4467400b8476003c13589bb0b3a14f44e8851f0b3e1524225807300ae00c40178025001600cc01a8011012205bc44488211192217c4238a0108f6061c09d803705ce06720b7c23b006200bc012803507ce0f940b783cf10ba207442280f70276028c01b806f134505be1f283e7047600c4017803307921b1442b8815107e200c10180f702762aea008c21102de19aa007c173047601cc02c800f0022016c02e8669136208440d0867316160b5c1c4865d06ee0f4c4694173847600bc01a840b081a192c465817310450846232801100ba0f6c58586b305a5048e088807302461a0c31386771372185426582950c8d048e0398123042226e4303864b0c3a132c14a863e842304443274123889e04440398463024618a431184b9137209ac502827b0c3618040ff8a65031224d428e4123801a002c13a84b9096a28143a98123042217242ec84cb0b7d09d601a8031151a0444330811104d6112c33883a10942165c2ac89990ccd0956102823483270a6c4dc41118222064c31d41e390b204ec2e2419384ea0954142840702222b6414784570cfe19ec33b89b315a6064c289851903c50a3e12a827502222c642d6851715a619da13ac1110c290956039805900ae016c02e85c302fa1882088c2a300e6044430c86010c46062403986010c3200bc01988170b8104461808111054609d4307860304aa26ec2cb8913051e182c53e860c851f00c401a8a8d0fae184c2f58451051d09d61808031006a0af431a8275062a114422c8675151a197218ac40714f50af602c805700b601743ec81cd080e0a8c24b805900ae016c02e89bb0a4e167c2a482bd00fa0c2c1e785c4857b26ec2cf85170546073420384970a4e0c0c0ed81890c61044615182bd062a18140888644862b158429141118782) (ReplayFast.packedGroup 6 0x15c35f8407039a2c3c58c81f702dd01f600d85190e39006e03e81210762113c0a2827115a22b9c50f8085064e107400d83ed1669051623e840f026104b6431812d110101f6090810d00fa1c7c38281450dd20ec43888387070a015c35f828505a6085a0a2c07d028a1c7c382810d05020924388414583fe1b5203ec07d0f761f2419a810d0fb605141c689670b42289c3b3405783de015c02181f880fb04841c2838702c604340d08a5b05a601f411e87b30cb61e743ad81f9084e1db203ec66f0eca1e940fc807d0eea0a14415423d88b20ab433181f904790ab61fa859705ad08f63b887cd0eb9068616981a1090a24420fac7b3073e1ee20ebc829028623d2090c4b3055a04843828711070e0e1438f84590bae07d40a4871d03f21aa458786bf16320734203816f850a16b453d842103ad04860b782ad047a0ca457381208653106c1948270847b113c1c2838702de0ab458784c11016071c11e841b0a62202c50f801b03822abc470888b118223a44258319065905be1568b0f14b605ba226c18711b50ab6226848505590bc625582f111e912f6440813311e912be50f8268892f0b1c18042b9966a169c15c42ad855a230415888a08907053451e42af835206cc44742ad855e0ab444d447f890611fc21f40d9817e2b2406c42a58f8a228c15288a6889b23dc15788b888231d341cf874482df23c40a18826828b05bc3ed41418282051441742f1895604f443241fb83f60bc21f9c4d516650bc647683bd11cd07ee1dc83bb11c904a65218b30811b04a416981fb05e223c41d88317076605244bc8add02c2058c412884911ae0234236893b10c10bfe25d88f485e32c3c0fdc2d303f623b41de88e7082223d20fdc12905a607ec1f983b1062e0ecc15782a505fe106c1788323114a210445888ab02ce058c4378a8510f50bfe17f83bd052623f217fc29311f507ee0fd890a84af258453c41fb920e0ef41578903083622d2094c25703f604a40be86f083f704a416989ff03f5095e09482d304ae113447688f5077a12ec47888e705e2105420d8575113e1bb415582b105fe235c10e88be889b095c135817d0d950fce48482a5077a23fc482890b05e20ecc1d8890102c6059c0b4831710f20d7424b425785a609740fdc8f511da0ef447388f108360ecc1d882f10646227c18b88df10920aac46b816302ce21fc542887482df146c3e4412982de04a43c7879b0f321df43c88459066a2782094c25707e612f40fd87b90f8e1f6c14081290e3907ee22681fb0f761e2419a81ff089612842ce859715e224d43ea8a9b13861dda0fdc44d0502149408b88d711e214941d9816702d221d458a884882df095c0fd816f0f721f1c25787da82df11341cf816f0a370e7c38f416f8e0a05bc36a444d889a1e0a257c5630af21c721f9c26504ae12bc3dc87990f0e1f1c3ed8455066a111c0ff828107e512be25d825711ea23dc1d984af110204cc28cc7050daa1ba40b7871e895f05240ae816302c221dc46d884d030e0aac04f88a31516261c0838862889b1ecc0b787c884af14543cc82570f0d07664dd89be83af075c0ec4067840a019c117425581660cc20fdc4af0f15042e085898680cf042c5148067051e09520d0c1a1089a22620fcc1f903f601aa289c397050213f60b885a9098a128a273c27d164900962cf80250ec5125e4278879146e2212245c2b505ba0b2a1bdc49710b5090e1bd8242814b03040524295819a288a046c0f70119029607880a485230a443cb41a588d20a520c5c487157103d60d2818a800303d4000400d85fa0032046c0a301190046008848b114d034e069895089c70eec40944df840e2c1226dc0f701b51306260813302862042238c04102da16f2098c4db09be11c4098885289bf04f426dc4db08e2218226dc471025a21fa260c82d025e220a257c79107361e62090c121105e04bc442441f80f2107a255c13f0955047e08f8b12895b21c40a988a68957051443144a990e21266512885a892f04ec40d448b855222721eec33b07b9096612d825887cb0f944e382ad1139100e201883d02a221b223dcb3b1175100e0a6814b106d100620184010e7e0e5c39c437386e621f223ac85b025a21f2169c1eb05a511c609f814502662142220c69b0d2a1a4c34889970d3910b61cb8692874f056c505427184e21104412812f10fd09c609881450859096e12d827104da1d5a1d1c08f0d5e099c36e42d3873a0e8c38841eb83d60b4c1d3839f0f3d11b615282a9117d113615588c4888b096c13887368883050c099880c86430724190442d8282203a1c4c10b00ce0e22215c17502fa17da20fc0c70255105e20b8141027a0514404441795d604fc0a18806881f04244ce4295852a287207cc0f914fd103607b898288130bd449544038e761d141cd874c88030e541d0874687fb0c343d141bb808606ec03543f1908605444384373829621c21b7c36f06e50f360148a5c864300fc19043cb87960f340aa815310610f8e17c83e287df0eec45740919086216c048887c87c702dc1f143e583ea0abc4e34357829a08a215cc2b906ad09ce01c827287c72a9c4e9432b85ea0da40828388814f12c425d4081814e130c26884e109ba08a4195808087a7224c0d3889c879f293403f436f82ba0dba134c3cf0282161a12cc2690d96096435143cf935e)))) (q (q (ReplayFast.packedGroup 6 0x2cc45783bd05d6080c1ad8a8e81f305240e281c91172229c44e8aa3152a0d9c43e801701760314113814d10b611d44478111108600ec0fc80f90132080e4b483b681f30c8c19288af115a0b7c07c41f9813602ac0498323115d07260e2821f114d07160a7887d154622e2080c0ff01fa03c407b88b3113a21c442d81010446086c1a58363087d06fe0df8a1f108506fe0a48089029a0fc414a887c81b3072c13a4091826604340e481cb113a03f40e28887005606fc447803b03460184044809f0122021c0fc4091908621f403a885b0122083c1ca80d883f3206c18888a9069222cc1dc81f9058622b20fcc2e102422afc269887102920d6c080408188b216345778430806f01bc01b80a3004e020455f41e5875a006a0bfc935023209fc12281e481f726b4109891908ee03ec1bc81b102fe29fa0fac461089e0ce421f41ef8d7a0a1c0eb86c90d7e04b436341d78d7e0a1c53186bd03ae07bc35c830514ee1a1c1d686bb066a1b1c1cb825d12d60e2a0f7c6bf0d66299a0ebc6c70d7a1afc1438a63072e09742508597001e2c3434341a58e26080c35e41a1818e28820a3c10713390506344826b0d3904f621b81a080c70974031413992e61072098c39704ad04be0978482825b09742894081806e0202090c2e104e5045e01f847081cb08ac26f40c981720bf415e4083888a1a7412e868a80f303040a580e480cf059c080405b80f2016c50b801f00f2032403386a103a6020a088c2af07a501e600f80c900f2016c08884bb147e28a44bd81a48223007c064835505e10326064827081a7048411740c9882e24ec350805b034a12ec042c14103ad016e064805b010a04c2064c05b04e1020e25d83b3076a220443b835b062e287c51b884c80cf12ec09b405b803e049a02ac41107320e943a3401f822e007c1c18082803f045c2378931022e008c03380d31276032408f80d30106016c08b836100ce007c0648a3f00f20154103813c80b7019c0b180d31276045c1d583ad0192047c463801f147e296c03c8ae300aa0a5c088813900b5020e03380d3127603245148a3f023d019e08b8023010603240334083822e008c04180c904b604b2041c11701a6041c041831d047d04f623f802e82730b5420e40d3822e0324248813901a6032409e40d38192045c2488139022e008c08b80c904b6047c096816301a504e608b80c90d6a008c12d82ff028604cc414841f110104de09681370272051c42a40d381a62bda052c0a5110104f6433813d11ed04de4328885026e23d20dcc85b027e22da033c25b00cd042e242810a8193104c064416f87b21a02064c0c9022e03ac0b781ee8193045c1d5816f097603240dc80348193045c011825b08de07ac098889f0192041c15888be83731184235893b0672113c1b7834f091e0fb40dc41ef862a12ea000c03900010766075831483a7023c3aa41cd912a235c0f0884882df2c2c08bc17d006103861f082c5164e1bb2042c08501c2021a033c829025e2202031c2810ee6164c4a681ee80af1144297401b8062006c38e82a10062006c38289b900ce0992018c05700621f4c031801b05361ee43e383350d6611a448782050f5a2564182810d02ba0e4c0e9823480c700c402b87d300361e643e381170f720a8435989b90f5a05bc132855f0ae60f543e74031803611a400d8031053626e4132844314e2256408680630f6607d43d3858f060a27a2031c01b00620a6c4dc826512b204342218063073e0cd457a838c80c700c402b801b053626e40ec82648063006c5888063088600c43c781cd0f6500c600d8b1100ae018c22186b3006207340ecc7c30f060c4c3e04063965e099202bc01b165e099423280630f0e08ec58782a10d66243c02b82050522093c3ba810d02de157c28b87cf15a61d9202bc0570f3208cc0ff876507c208443e74063803611945878063053625dc5388b2f04ca0814148824f021a110c0fc81d9094107e62cb855903f20e7c1c7838d060a0cd43d341f98b3e145c3c187710f822b4c3ae41ef848a0e42031c01b0d662cbc1328b11088607bc24f801b0d66165c2ac80630efe1e0c596878080c7165c00d84b50d66018c205823283df1e3c018c0310f21074e1eb855e806300c43c641cd893e165c2ac8117073e0e3c1c683fb085e15ba02bc7b90f321f1c3ba87ad022e0cd4182805680c724d42ac81ff09ce018a0d0c43b091905be3dc87c70e361eb20a2c12f0cf9006e00d808c82432b9411a40638ee21db43b481170e35006e03187050036099403ec71d00cf110c3888b0f14fa1bda031c07d0542019c03e801b00c605142348087024105160828109095e05aa090c13504d1019e090801b00fa0a6c58684691546019a090c07d0542007c03e801b04ca12d4359846902422abc0a2845308aa1ed2090c07d00360994086801f16220dd425a8b0d0d6611a4557814502422b343d987b903ea1e3c3ad830515be1092090c1210f8e1eb43e98335060a0b1c1af89cd0725048622181210f521d743e182c7041223542ce82a913dd051620583da82430cd4221839f071a15744b3854d0b420d7c1fb830b0ec101f603e801b04ca1c74382871f0e220b4c2d8407d80fa006c25d8b0f097901f600d84bb08d60bc202bc1d304fa166a00dcb2f00361c7438f870508b204840a48387070a1aa403e83b10e22) (q (ReplayFast.packedGroup 6 0x15434983970946165c2ac857706120c1c19a838d001207fc3444009818616dc2dd800904021a22012c68f00aa1a7434285bb0d121f2c2cb85590d260e5c182838f021a094434580250d2d00be25c869a802329ac00880550d3a0ea4348869300621a22008c02f07c21a3c34e868d00f601dc34880550d261eac21189490832162c00880350d36110c1588476806b113c2488147006901de349869d010e252a017c68f0d3a020c346802f0d2201dc34d844f091201541ba84c7010f112434b40778d3a110c03b402f8d3a1a34347802f00aa0b4c349869b077e27b4486844306ea167c2ce847314e6150c28f842f0ad20aec1a8869701aa0f2410a868881071a3403dc69d08ba1a6c22184670d2201de4a586928027004c06440758026256a035c01304bd0036009800c808b004c073404380260a8a020c0130b3100fe009806a8063112c4a5839704d612842ce85970a7a156449a891b0aee1cf41fd89b904f607cc4c28732802b00c402a4013802610ac00f80138bca0114021801314561772009c0130bd2175c4c485a90b96108c2e94013802a00fc00982a1163d00fe58680148027175c00a83df0bba004c2e8845b075e058c2e985cd13720e5c16385e106ee0c0200ac5bd130200fc020807680270054009803f008201d42de812500ef0f2c20182430972029a03ac0150026052412583ad0256045a034c923073629a2031c0830e81016e34d823b0d11015602a874f00b612cc132872d0d2a2bb44ba872f0e6a1d342218145048d016e39680550e9e1a5402d84b90e9226144b487350e5e132c398405580aa1cb434a874d04f2099403182770e5d018e031895d0e6901563a4869500d20154396874d04f209bc2cf854900ee01d43a14077889e0ce41c183150252278c39840758d2a01543a684490b4a1d12034c0630e6a129449783b280c71a543a6824100aa043c031874480cb006c34a406182662ac2013c3cf01b5005e01d89ca802322dc00b84010022210c45c816905490046013887d1172058c0ae8871003e0524008893b0931009e032806910e20434044816d004e03c404f82a102ae0c5c1d8402780ca018401383e5020e08fc10c81f480d301940b388b880cb018408680890d4205aa030c06100ea04340a4885b08ea02fc032887100d213a427d88b90236059c2b5406994a2216a032c85b00ca254c2794065829200da030c14903c6139427a8061006e21c2030c06100ca08840084065844e0186044802b053a07c201bc0f1146100ae00f81ee804f009c032887c804f009c015806100d2052403b8843006e0cc418f88b8806f03f408681a300c222bc03d80871036124c01b407b85ca0b0c4544077804e05dc4578a1f1036068c45c816510e201dc52a402780f6206c051802700ca00ac07e887d115a068c0308069029222dc07c884301c622bc1988317025e28bc2728a4b012222ea07cc02b055222e40b488a681c704042b680a080f7018404340659172058c0158237002100ae0a4889d01c622bc05581cb01f2070c443802b00c201a4032828f111e00ec0d188b700f60fbc55f80ff01ee22cc42d8349115211ec1fe4101916e01ec27140e395a2038a07cc8bb05d20b8c45488ad056e04e2071c89d0386221c015806100d20194147888f0076072c45d881b01c603e445c816702c605a4438887d1086040417682ef05d20b8c45788b3115222b41b280928203028c0d1806100d2130c52a84e1115e0d5c18b833081f303c410f887081c7206c0e1888700c201a4032828f111e060c0d18149114e03e442180e310e2059445c40e38292068c030806900ca0a3c0e581c3110e223c0c1881b114e03e442180a3117603c407188b3143613dc518887d02c222e2071c0f101c6206c05181cb117601840348065051e223c0e181a302020dec2544101910e00ac01d834911520ba42bd84f7146224ec43e40f98146223c0378aa109ca143452c40c78646095204cc3171539024e18f89d680f722dc0dc8133028621f440d801f06a9005e00b837307e222e403d8a1f03420dea03dc3e5002e0fc445c8373159e22bc03b814900f607e4256817b037e206c51082cf0176031c42d80f9012622ec26d84ed01320c3c4d488a881f3005c1b983f110e222e451080c710b602ec0a48acf115e01dc03d81f9154902662a5832e812706ac10e888e80ef0bac16f82e5116622b4454832506ca275a00bc8b90292005c03b86a108ea288c1bd407782f203e4459809306da22b4170803d0292040403b887d0d42216c08883bd115e2b3c4218155114e087c44e88a3041a02641e64111829203e4459809306b60db445686a110b600a40bc82e1007a040408884d282f302ac051809f115e206c2e38842822305e444e8111031e0d620bcc09306d6040c110821b111e06ac45d847f155101de07c88b301260db445682e1007a0dac1ad8149020205340a78843114e087c04c817910b608941a688b711520ee401684d3014607e403b881a82f322cc170803d032205e4206419191660b84066c0bf151d026611381108127052400b80ed02060f9200bc0f9116605240808017018a033423a887d029a053c42188a703f2024c1918325115e22b4175803d043e2274062885b0176007453f81a303220d62049c0cd10fa053442180c508ea216c05d801701f222cc0a480930132) (ReplayFast.packedGroup 6 0x743f080b100061fd416487fd062e266c01bc0370fcd007600387f900f21f8c084853909ba14d429f802d009a1fd400e80b50fbe01bc55b81430ff501361e283c3009901e6016852b007614d4278805f800a2a0c3f2404d86320b2201dc0050fca00e4034814b02a2054c3f387e10fe2057c3f680a900a606cc0d387ef043a1faa003c52b09de00143f280070fc602f400c84da800f0f0c00287e50a6a14fc03c87f5005a14ac01d87e709e2138429d8537007201a4026805f020e1fbc03e87ff00ea014c0d781a903661fa43f587ed030a0f640b781e703ba07a43f887e102a603cc003808a80f30d742454075814628fc3ef404d8a6a00ec49287e680830df40c0835b002900ee27880050fca01a403c401d8a5614ec00287e5007201a41e182f50006068c02980ad0fda06ec0e087eb009a1fa2005c1c70015006609f87fa800b01a400287f900fe1fac00c8103043e1fc400e87f300f61f8c01d81a30356069c3ff87ed0082010c05880b50fee1f843ef83bd027605540f0809c807701ec3f18029003a1fcc00c807f0fd600ec00287f900d20f1c1e181970a1e01d40e180870fda002c3fb82eb0156133a005c2f90172002a043c019043e0aac3f84075878e0f0c03f87eb032e142c284801d0fe6006408180050ff20f043f480f500ea0bac17787f70ffe010c0e587ed07c607543ef4075878e0f0c03f87eb032e0f0400c807b0a22159428787e3005200743f98103007601a4267809b00ea0fa43ff407b803a1fcc00c822304360d1200ec019043e1fc4081807f0fd600143fc83c7078a0f0c1e082e7003a1f8c06280870356069c3ff87ed058214ec29a850f0a7e06640f087e106420bdc3fa82cb06b61ff40b280ec803b00143fc82e70032087c3f8810300fe1fac03483c7078a0f0c03d853b0a6a14ac287853f09de065c0cc81ab034e07740f087ff0fda1f8419080b105ee24843fa87e70592290418b80950fbd00663f7807f0fd606a41e383c3032e142c27580050ff214442b2807d0ffe1a843f1850901121fa404889f90042007400c803b00d20f04053872101b6039405f87e702b60492053c9f9003a006401483c7078a0f0400f80d7097e04943f38253022a044c3c9409193f2007400c806901ba037c05f801f024a1f9a044c3c70782083c0c64087878e0f0c03f87eb032e142c26b80050ff20f141e082f280ff089c3f8822105521fba03ec3c3078211cc0db82ef07d501ee1e283c10581001600283470682290c11280890fdd001635087e3078e0f0c1e087f3000a088403e87eb0ff604fc03d81970a1613ac26b84db00fe02ec52b87f4800b1fcc35087e3078e0f0c1e087ef010e0014219843701221fac11681970a1613ac26b8a5100fe1f9c3fa8369074d02461138088800b1fcc002822501130aa43f84087835206bc041c7eb031e1fa2002c10500d20f141e080d106c628343fd8149003e01f43f78005034601440d982c10fda135c035850109c61fda002c36301a2283403e801f067610e421e84350d421f8c014810500d20f141e080830582135c29584ef14a2136c3f3800502b2133404f87e081070f1c17282e905ba1fdc3ff87f500860ae44d287ed07b21f843f5823103be06543f3407d803e052435087e3078e0f141e183c1043e08843f887eb00f6065c285850d09d6135c2728a5109b60b043f38007009e056455087e080f7069c3f6810b100101a607b80ff01fa03c43f187f90fde2aac3f24065832e1faa02bc01f005f1c4438e8b0f005e1c1403486f6805f1c7402b86a900ca1c7c017826500f624bc374402f805e0822032c06503de01ec37486a90e221c7414c89b904a2099408682090b2e156403e87050b021bfc16986b680f72c3c354871100ae1c7413f81190afa264c2d1820904ca015c0a48241024e1c4408c828d110212e438f406580ae0a0c032871f080e1c7403d82650886114458b86a880f71c5c38e86d504d6112c032871f080e015c14189bb0df22ab42cb871908b2244c2ba870512fa0b4437f406580ca1ba44c2826500ae0a0c36a823b0e2e0fe435440658daa1c74144805780aa019402b83ab0dfe079438f87110e3a259437b405780ca0154011805703de1ba403d871f00aa1c7428a8281053a236202bc05704ca01940ec805480af01ec38f86e905161c7402b85a902e61b5203dcb0d00a9018e02a817d0021016e11986d8801f2c1c00840098e1a1b9412e805b0e1e002438584b9096a1c1c00889bb0b2e05fc38140098e1a1b9412e805b0e1e173c22187050e060e5c50c859d0b2e147c29e8009085210bc19b86d1047603ea004c55904ba0e5c0078063001101de20381ee80b71c34372805b0e09018e3598703119a1bea02dc12d0e0500d60bd801080630e5c251402f929e0cca012c0f10a0603a2008c69d0022165c49a891300121a7c01280630d15009634e80090d3e00442cb8913004a28cc0f740258d3a002434f80110b2e244c4c4819f0d31004602a842d0d1205044f84009828211a40048011053e075a008c6850d3a004425c869b0412168c2648469001209ec0fb805b056500260088025096e0ea4004869909721a7402a8693072e128c2ce854d0d221a6c2208b390499002601284b707521a4402a86930d3a0e5c00884a30b3a0cd424a800915e2110c0174009804a12dc1d486910d3a))) (q (q (ReplayFast.packedGroup 6 0x1c006817d1449003600588770002218c05e80cb00aa058409b400782ea00160bd802e8003004c00b800106b6001c475800511ba0d2447789c911ea0bac0f5833c800b001c475800111ee004c00288ef06ca23d447183bb061a0ad400c400780020d6c47b8013001a002c43b80f1007202dc00a88dd005a001400388ef02120e0401f81a3098613c457180a4802b000400b800d11ee0d241a988ef11ea0eac1dc8054800f0b9c16e88ef06ca238a000c8f7000223bc084834911ba23d400383bb11d6005417482dd11f206744714015800223bc084800d11ea001c1dd88eb016e0bf401f81a3069223740168013001621dc078803909a2139400088ef11ea001c1dd88eb05fa004c006800b10ee287c571892d109a02644404007802e0052000c01711ee004c0068375000a237447a808d0772001c02a8001075e0bac1a988ea802f00340058a1f0d810006005887700aa00041d7835d13ae238a003c01711f2001446e800711ea0ee4006800b05f602bc360801580360152002c37500260034005887705ce001445180b5002a007446181070042036402288e313920d742a78a3f1101008647c8017836206ac00b401d835e06a400bc88d031e225a002c0a9002a06cc00288c2802b003447b8021001621dc0788039150e155428282e7005a048402088e3029201743604005836a06b444680051341003647a8085002e23d447b800b02120d241a5834311ba00541dd88eb05fa003406386c0801b23d41dd88eb10520c44042800b10ee003444080c100e200cc26c84fb073a0472006c2fd159e213456284dd0a722b0c471840906ca0b6422f800d14920a9410c83e480330b9415f84d70a8e0cba00bc8ef077200ba00ac085005d002e00588f68027028c04f80151051002e0128027004a006400581650069002e5518881003a21340a6800b11c600dc431802901ee00ec10f88db0556228c00988eb05be0284272818b044223e400b889680772a8c440884d029a00640c388db02ce0042005c00b0656113c01d8463089e041400580cf0246113201dc2f5090e120411083dd148500de082800b00ce236c0c382230269001e46181af000d002e00e801906b60d9c1b688ef11c603fc01e82e10d42218c014800b118600dc269837d0aa208e451a4007800e223201bc8ef05c200f407f89c907ca230c431802911de106447c8b1b036e2842005c00b01d600dc14a8880806f00dc350886306ce23bc1b688e305c20d6c00c80cc806f0d9c013c8ef00430ee447a400b82061a84431836711de0db447182e1007a03fc1ad801d003200840a4815d02ce220446d833d017e0aac4e488a30016010c46e88f9004e10341f3837e804320a41b38019004a272401b8021043e236a01bc1030d42218c014836711de0db447182e101fe007410f8acf11b60884426889702aa01bc55082ab09ca228c00b804311f1009600c802e804322040a78010803b02ac051809f11d620a42e3884c80331a8409b811f02ba0a5200aca1f1099001e46181a9036e225c49488f8800b291447c400380061fcc00a82f9000a1f8412a8015000a1f8419187fc800b0f141e380050fca00643f180bd003a00e401087df00de12fc2798a83000e0052010cad10029006600187f306921fe400c8015000a1f943fd80210fbe001c1dc80a302860092010c7fb0032005400287e515c600843f3401986b60062010c3b900c2013c2a74019802a000c3f9800500321f9200ec01500061fcc00287e50052012402580470fc6001c1a487f90ff60ee4000835b00330d743fe80930fe9005600187f3002a1fe400e8029003100763fe8021003a058401b87f700aa0eec3fd4037900200143f287fd02a61fc40a480210fee0f141e184b10f420ecc18b832506b61fd416f82cd0a8200ea010c0210fc61fec00287e5017a1f840a887f701560eec5164021802a1fe400183490fe5007600287e50fce1fdc055801d0ff60eec548401d82661fea00cc3490fc500563fb82eb01560ef400c87e30ffa00a401087df003a00dc1ad80050fca02f400a80ca806f00143f280ef006e13e200ec0050fca05240a8803b0fc2150451d801d064a1fd2010c0050fca00a409d804d00a205443f08021006d014609d80050fca02f4014803900d20f1c1e2818109fe13c419f80ef00de00843f0404d80d2141c01d8180806f01a42ab837c803300143f28019029605443f387e103421ff2010c0030fe600143f2835b06ba2a243fa401980321fda00ec3c507860d741654019877a015c02a4007800a00643f2400380060f141e080070ffe0ba4160400780060f141e082c105ca001c3fb4019829605443f387e1159e1ff2003c4151001000e01680050fca14ec29a850f09c2000c16d805105ce0b9417482dd0ff21fdc3ff87f5000e1fb400e87e3003202cc05b87e10fbe05440ed822903ba077c18b87eb05aa00840b7401d89e200143f28039078e0f1405e805f067e05240a8806d00e61f8200cc3c70786042418d8064800f000c17487ff05ca1fdc17387f90a5613bc00287e500d2010c08487e30032291a001c53509e214ac01680050fca00ec001809b00ea00da001c02d0a5600143f2803900d2014c00187ed034e06b40414003800a1f9401c80690a5600b402981a3000e1fe403c87e3021200ec29a84f10a7e0f141e1806b0fee) (ReplayFast.packedGroup 5 0x98437a40058006008c0024009804a023c0018015001211a414d819305a6082c46b8a17040a003c4ae816102ba073411780d30556066c51481fd113d005600586b1005e009c392859f0a2e000c569800e8023023c380400f92ba00aa006c00d003a000a006c01f000500060068000800f0e5c003400d83a60e8a004c46912ed001e04784fc8007006400680170e2a001c4ff800300320054394800b088e07fc017849b001e00b4004400f80320054394800b0476001c4ff801b08ce003c01b8021096e087c51482a1053e025c0084037806e006a006c01b001a00642b8400f84fa09fc007403780320eb429940198032006e00a801a803300dc00c84b9000e0974017829f05a6235c0128b07055611b444f841b071207ea01bc01503de001c13e80370e521abc0fb852d001500de0f7800704fa27f40054015800e00bc12c801503de002c13e85851326168c01386af09961c8a013c44b0075005600b84b9000e270c013800b0896096424f859f0b3a165c28b851f126a096400380370d6207b435680150df100de3a580370e49009e4e1872b0d5e1c9c013800a802f005c003c02f007e1bcc00386b30049001e378800708921baa003c6e3007e1bcc01c86ef0de21b9c53a8007001100e637186e7004a00fc37986f100722c2c004403f8de20104377803f0dc6073c370403f80821bbc37886e113da165c4898041007e1bba020c6f10dc20e8402086e300861b9c2cb8955060615644c485770dda26f400440418de21b840208405094e16a426282630dd5010e37886e107421274225800a80831bc422c845700121bb44de86e312c61b9a01fc6f108861b9c53c8b2b13aa002201ec0230e1900c626280308077263c3e586a680730e5c19a88cd0aba15344cb824d00b2038201bc18904d6074453281bd054e270201ac4bb000100ce00f8024805b115419a83f2805309b4133800a804f0a04294874a804b00740024021918212c445e401d82ea018a00dc4bb00330964000401585021a92008c011024e090a007c00f03dd004e22c833513b6165c251400b80161b3436986cf00261b7c4b286dc801700bc36980130dbe00544c486d90dba0e5c0b8800b0db62cac2d886d100ee004c36f898912fe1b62005c01300161b7a00ac6dd0b52131436987950dad004e00a801309721b6a009c0130da2115436e802f06ee006436786d3072e265c24b830107c22cdc36c40198d6600160028010802f27fc0004015896a0dc2009cb0b06e10036359801080170f441f6805b050a07ba003c38303ea12e44dc8219027900060098007001621dc00088630d820bc4512400791ee0004431800b10ee)) (q (ReplayFast.packedGroup 2 0x1c54006800b004a092c0c986b30e1a1ca4380891b060a162c4af8479142d00060048005094a12ec00040058022023c004802f000a1c0c0038031050a16a40f7898913861c22008c02f002a0b4c008800908b2000c04780130b2a101c1ff81a48023002400886fd1472004a00ac009026224fc2d4808f098a) (ReplayFast.packedGroup 1 0x19802f000205ec03140018006000401e8001000a1abc01480350016003c00080050e561abc231820505260202002c001005e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15089 : (runProg 6 (evenMask 217) (s15089,get4 s15089 0) p15089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h47 h64 h78 h90 h91 h96 h106 h109 h112 h118 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u94 := (R (R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96) u126 126)
  have u110 := (R (R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112) u126 126)
  have good : Claims4 f s15089 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6565 u64 64) u94 94),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1244 57),(R u53 Z2818 53),(R Z4122 u86 86)⟩,⟨⟨Z250,(R (R Z7361 u64 64) u94 94),Z250,Z250⟩,(R u32 Z1557 32),Z3088,Z4726⟩,⟨⟨(R u68 Z574 68),(R (R Z7829 u64 64) u110 110),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u53 Z1874 53),Z3470,(R (R Z4857 u78 78) u126 126)⟩,⟨(R u16 Z780 16),(R u106 Z2270 106),Z3833,(R (R Z5383 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6837,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1375 91),(R u57 Z2916 57),(R Z4226 u112 112)⟩,⟨⟨(R u4 Z341 4),(R (R Z7649 u47 47) u94 94),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u91 Z1598 91),(R Z3181 u64 64),(R (R Z4751 u78 78) u86 86)⟩,⟨Z639,Z2010,Z3568,(R (R Z4889 u78 78) u114 114)⟩,⟨Z966,Z2362,Z3878,(R (R (R Z5685 u102 102) u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6978 u110 110),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1447,Z2946,Z4378⟩,⟨⟨(R u1 Z398 1),(R (R Z7694 u47 47) u94 94),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1736 u42 42),Z3321,(R (R Z4778 u78 78) u114 114)⟩,⟨(R u16 Z666 16),(R u106 Z2164 106),Z3651,(R Z5005 u112 112)⟩,⟨(R u68 Z1008 68),(R u57 (R u53 Z2512 53) 57),(R Z3982 u78 78),(R (R (R Z5817 u109 109) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7133 u94 94) u110 110),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1507,(R u121 Z3028 121),Z4618⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z7751 u47 47) u94 94),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u4 Z1827 4),Z3382,(R (R Z4814 u78 78) u102 102)⟩,⟨Z746,Z2216,Z3739,(R (R Z5173 u86 86) u112 112)⟩,⟨Z1146,Z2666,(R Z4040 u78 78),(R Z6061 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6744 u110 110),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u121 (R u91 Z1277 91) 121),(R u53 Z2822 53),(R Z4146 u86 86)⟩,⟨⟨Z281,Z7520,Z281,Z281⟩,Z1567,Z3099,(R (R Z4735 u78 78) u90 90)⟩,⟨⟨(R u68 Z587 68),(R (R Z7845 u64 64) u110 110),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u53 Z1891 53),Z3489,(R Z4871 u78 78)⟩,⟨Z882,(R Z2293 u112 112),Z3858,(R (R Z5402 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z6847 u64 64) u94 94),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u91 Z1386 91),(R u57 Z2921 57),Z4250⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z7666 u64 64),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,(R u32 (R u16 Z1612 16) 32),(R Z3233 u64 64),(R (R (R Z4761 u78 78) u86 86) u112 112)⟩,⟨(R (R Z649 u78 78) u109 109),(R (R Z2027 u101 101) u119 119),Z3596,(R (R Z4901 u78 78) u126 126)⟩,⟨(R u4 Z978 4),Z2444,Z3882,(R (R Z5725 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z6997 u94 94) u110 110),(R u4 Z150 4),(R u4 Z150 4)⟩,Z1472,(R u57 Z2951 57),(R Z4470 u102 102)⟩,⟨⟨(R u65 Z421 65),Z7710,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1788,Z3339,(R Z4783 u78 78)⟩,⟨Z705,(R u106 Z2177 106),Z3691,(R (R Z5036 u112 112) u114 114)⟩,⟨(R u68 Z1015 68),Z2576,(R Z3994 u78 78),(R (R Z5822 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z7179,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u32 Z1512 32),(R u121 (R u91 Z3038 91) 121),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨(R Z518 u27 27),(R (R Z7756 u47 47) u94 94),(R Z518 u27 27),(R Z518 u27 27)⟩,(R u4 Z1834 4),Z3412,(R (R Z4819 u78 78) u112 112)⟩,⟨Z751,Z2224,Z3759,(R Z5261 u112 112)⟩,⟨Z1161,(R Z2689 u56 56),(R Z4048 u78 78),(R Z6361 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6776 u47 47),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1310,(R u120 (R u118 Z2899 118) 120),(R Z4170 u86 86)⟩,⟨⟨Z328,Z7583,Z328,Z328⟩,(R u91 Z1590 91),Z3103,(R Z4742 u78 78)⟩,⟨Z603,Z1942,Z3506,(R (R (R Z4876 u78 78) u109 109) u112 112)⟩,⟨(R (R Z914 u90 90) u114 114),Z2320,Z3862,(R (R Z5559 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6901,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u91 Z1391 91),(R u57 Z2929 57),(R (R Z4282 u90 90) u109 109)⟩,⟨⟨(R u68 Z366 68),(R Z7678 u110 110),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u32 (R u16 Z1623 16) 32),Z3247,(R (R Z4767 u78 78) u86 86)⟩,⟨(R u16 Z655 16),(R (R Z2078 u102 102) u112 112),Z3619,(R (R Z4945 u90 90) u112 112)⟩,⟨(R u4 Z986 4),(R (R Z2448 u109 109) u112 112),Z3886,(R Z5750 u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z7058 u94 94),(R u4 Z157 4),(R u4 Z157 4)⟩,(R (R (R Z1497 u85 85) u94 94) u125 125),(R u57 Z3000 57),(R Z4522 u109 109)⟩,⟨⟨(R u65 Z428 65),(R Z7722 u64 64),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1808,Z3353,(R (R Z4790 u78 78) u90 90)⟩,⟨(R u16 Z710 16),(R (R u106 Z2184 106) u110 110),Z3726,(R Z5049 u126 126)⟩,⟨(R u53 Z1032 53),Z2613,(R Z4016 u78 78),(R Z5844 u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z7237 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u32 Z1516 32),Z3052,(R Z4670 u112 112)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R (R Z7763 u47 47) u94 94) u110 110),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,(R u68 Z1848 68),Z3422,(R (R Z4824 u78 78) u126 126)⟩,⟨(R Z756 u80 80),Z2238,Z3780,(R (R Z5285 u109 109) u112 112)⟩,⟨(R Z1180 u119 119),(R Z2716 u114 114),Z4078,(R Z6533 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6818,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1368 91),(R u120 Z2904 120),(R Z4190 u90 90)⟩,⟨⟨Z333,(R Z7639 u110 110),Z333,Z333⟩,Z1594,(R u57 (R u53 Z3122 53) 57),(R Z4746 u78 78)⟩,⟨Z615,Z1984,Z3536,(R (R Z4884 u78 78) u112 112)⟩,⟨(R Z943 u27 27),Z2352,Z3874,(R (R Z5570 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6923,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u32 Z1405 32),(R u121 Z2937 121),(R Z4302 u90 90)⟩,⟨⟨(R u68 Z379 68),(R (R Z7686 u47 47) u64 64),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u65 Z1700 65),(R u120 Z3295 120),(R Z4773 u78 78)⟩,⟨Z662,(R u121 (R u106 Z2112 106) 121),Z3635,(R (R Z4994 u102 102) u109 109)⟩,⟨(R u68 Z999 68),(R u16 Z2467 16),(R Z3974 u78 78),(R (R Z5800 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z7108 u94 94),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u32 Z1502 32),(R u57 Z3011 57),(R Z4590 u109 109)⟩,⟨⟨Z461,(R (R Z7738 u47 47) u94 94),Z461,Z461⟩,Z1816,Z3372,(R (R Z4794 u78 78) u90 90)⟩,⟨Z742,(R (R u106 Z2188 106) u110 110),Z3733,(R (R Z5141 u86 86) u112 112)⟩,⟨(R Z1100 u54 54),Z2649,(R (R Z4026 u78 78) u114 114),(R Z5851 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7289 u64 64) u110 110),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1520,(R Z3075 u64 64),(R Z4690 u114 114)⟩,⟨⟨(R u4 Z560 4),(R (R Z7768 u64 64) u94 94),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1857 68),Z3430,(R (R (R Z4847 u78 78) u102 102) u126 126)⟩,⟨(R u16 Z767 16),Z2259,Z3801,(R Z5305 u126 126)⟩,⟨(R u120 Z1215 120),(R u53 Z2732 53),(R Z4098 u114 114),(R Z6549 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6717,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u57 Z1245 57),(R u53 Z2819 53),(R (R Z4126 u86 86) u90 90)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z7392 u47 47) u110 110),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,(R u32 Z1561 32),Z3093,(R Z4730 u126 126)⟩,⟨⟨(R u68 Z580 68),(R (R Z7837 u47 47) u110 110),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u53 Z1879 53),Z3471,(R (R Z4868 u78 78) u109 109)⟩,⟨(R u1 Z814 1),(R u106 Z2271 106),Z3837,(R (R (R Z5390 u90 90) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6838 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u91 Z1377 91),(R u57 Z2917 57),(R Z4230 u114 114)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z7651 u64 64) u94 94),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,Z1599,(R (R Z3182 u54 54) u64 64),(R (R (R Z4752 u78 78) u86 86) u90 90)⟩,⟨(R Z646 u78 78),Z2012,Z3589,(R (R (R Z4892 u78 78) u114 114) u126 126)⟩,⟨Z970,Z2363,Z3879,(R (R (R Z5687 u102 102) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6981 u64 64),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1469,(R u57 Z2947 57),(R Z4390 u109 109)⟩,⟨⟨(R u1 Z404 1),(R (R Z7696 u64 64) u94 94),(R u1 Z404 1),(R u1 Z404 1)⟩,(R (R Z1761 u102 102) u114 114),Z3323,(R Z4779 u78 78)⟩,⟨(R u16 Z667 16),(R u106 Z2166 106),Z3675,(R Z5022 u112 112)⟩,⟨(R u68 Z1010 68),(R u57 (R u53 Z2518 53) 57),(R Z3984 u78 78),(R (R Z5818 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7136 u64 64) u94 94),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1509,(R u121 (R u91 Z3029 91) 121),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨Z493,(R (R Z7753 u64 64) u94 94),Z493,Z493⟩,(R u4 Z1828 4),Z3384,(R Z4815 u78 78)⟩,⟨Z747,Z2219,Z3741,(R (R Z5175 u86 86) u112 112)⟩,⟨Z1151,Z2668,(R (R Z4042 u78 78) u126 126),(R Z6129 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6747 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u121 Z1279 121),(R u120 (R u118 Z2896 118) 120),(R Z4154 u86 86)⟩,⟨⟨Z302,(R (R Z7528 u47 47) u94 94),Z302,Z302⟩,Z1568,Z3100,(R Z4737 u78 78)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1931,Z3500,(R Z4873 u78 78)⟩,⟨Z887,(R Z2316 u47 47),Z3859,(R (R Z5525 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6852 u110 110),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u91 Z1388 91),(R u57 Z2922 57),(R Z4258 u90 90)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z7669 u110 110),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,(R u32 (R u16 Z1614 16) 32),(R (R Z3234 u47 47) u64 64),(R (R (R Z4762 u78 78) u86 86) u114 114)⟩,⟨(R (R Z650 u78 78) u109 109),Z2032,Z3613,(R (R Z4903 u78 78) u126 126)⟩,⟨(R u4 Z980 4),Z2445,Z3883,(R Z5735 u112 112)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z6998 u47 47) u94 94),(R u4 Z151 4),(R u4 Z151 4)⟩,Z1473,(R u57 Z2953 57),(R (R Z4490 u102 102) u114 114)⟩,⟨⟨(R u65 Z422 65),(R Z7711 u64 64),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1789,Z3341,(R (R Z4785 u78 78) u90 90)⟩,⟨(R u16 Z706 16),(R u106 Z2178 106),Z3692,(R Z5039 u112 112)⟩,⟨(R u68 Z1016 68),(R Z2581 u54 54),(R (R Z4004 u78 78) u102 102),(R (R Z5837 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7185 u47 47),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u32 Z1513 32),(R u121 Z3039 121),(R Z4654 u112 112)⟩,⟨⟨(R u91 Z538 91),(R (R Z7758 u64 64) u94 94),(R u91 Z538 91),(R u91 Z538 91)⟩,(R u4 Z1836 4),Z3413,(R (R Z4820 u78 78) u114 114)⟩,⟨(R Z752 u80 80),Z2228,Z3762,(R Z5266 u126 126)⟩,⟨Z1163,Z2690,(R Z4050 u86 86),(R Z6409 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6778 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1311,(R u120 (R u118 Z2900 118) 120),(R Z4178 u86 86)⟩,⟨⟨Z329,(R Z7587 u64 64),Z329,Z329⟩,(R u91 Z1591 91),Z3104,(R (R Z4743 u78 78) u109 109)⟩,⟨Z607,(R Z1945 u54 54),Z3527,(R (R Z4878 u78 78) u109 109)⟩,⟨Z917,(R Z2321 u47 47),Z3866,(R (R Z5560 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6908,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u91 Z1392 91),(R u121 Z2930 121),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u68 Z367 68),(R Z7681 u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R u32 Z1628 32) u64 64),(R (R Z3258 u119 119) u125 125),(R (R Z4768 u78 78) u90 90)⟩,⟨(R u16 Z656 16),Z2083,Z3620,(R Z4967 u102 102)⟩,⟨(R u4 Z987 4),(R (R Z2450 u109 109) u112 112),Z3939,(R (R Z5789 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7064 u110 110),(R u4 Z158 4),(R u4 Z158 4)⟩,(R (R (R Z1498 u85 85) u94 94) u125 125),(R u57 Z3001 57),(R Z4526 u112 112)⟩,⟨⟨(R u65 Z430 65),Z7725,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1813,Z3355,(R (R (R Z4791 u78 78) u90 90) u109 109)⟩,⟨(R u16 Z711 16),(R (R u106 Z2185 106) u110 110),Z3727,(R (R Z5074 u86 86) u90 90)⟩,⟨(R u53 Z1038 53),Z2623,(R (R Z4020 u78 78) u109 109),(R (R Z5845 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z7247 u64 64),(R u1 Z181 1),(R u1 Z181 1)⟩,Z1517,Z3072,(R Z4674 u114 114)⟩,⟨⟨(R u4 Z554 4),(R (R Z7764 u94 94) u110 110),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1851 68),Z3424,(R Z4825 u78 78)⟩,⟨Z757,Z2239,Z3789,(R Z5295 u112 112)⟩,⟨(R (R Z1181 u85 85) u119 119),(R u53 Z2726 53),(R Z4090 u109 109),(R Z6537 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6828 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u91 Z1370 91),(R u120 Z2905 120),Z4198⟩,⟨⟨Z334,(R Z7640 u47 47),Z334,Z334⟩,Z1595,(R u57 (R u53 Z3123 53) 57),(R Z4748 u78 78)⟩,⟨Z620,(R Z1998 u47 47),Z3540,(R (R Z4886 u78 78) u112 112)⟩,⟨(R u91 Z952 91),Z2356,Z3875,(R Z5571 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z6929 u47 47),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u32 Z1407 32),(R u121 Z2938 121),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z387,(R Z7687 u64 64),Z387,Z387⟩,Z1712,(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z4775 u78 78)⟩,⟨(R u16 Z663 16),(R u121 (R u106 Z2117 106) 121),Z3639,(R (R Z4995 u102 102) u112 112)⟩,⟨(R u68 Z1002 68),(R u16 Z2469 16),(R Z3975 u78 78),(R Z5801 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z7117 u64 64),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u32 Z1503 32),(R u57 Z3013 57),(R Z4596 u112 112)⟩,⟨⟨(R Z462 u42 42),(R (R Z7740 u64 64) u94 94),(R Z462 u42 42),(R Z462 u42 42)⟩,Z1818,Z3373,(R (R Z4796 u78 78) u90 90)⟩,⟨Z743,Z2189,Z3735,(R (R Z5158 u86 86) u112 112)⟩,⟨(R Z1101 u54 54),(R (R Z2660 u113 113) u119 119),(R Z4030 u78 78),(R (R Z5852 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7339 u110 110),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1553,(R Z3078 u64 64),(R Z4702 u126 126)⟩,⟨⟨(R u4 Z561 4),(R Z7783 u110 110),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1860 68),Z3441,(R Z4850 u78 78)⟩,⟨(R u32 (R u16 Z768 16) 32),Z2261,Z3806,(R Z5310 u126 126)⟩,⟨(R u120 Z1218 120),(R u53 Z2735 53),Z4102,(R (R Z6553 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6732,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u121 (R u91 Z1274 91) 121),(R u53 Z2820 53),(R Z4134 u86 86)⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R (R Z7394 u64 64) u110 110),(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,(R u32 Z1562 32),Z3097,(R (R Z4733 u78 78) u86 86)⟩,⟨⟨(R u68 Z581 68),(R (R Z7839 u64 64) u110 110),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u53 Z1885 53),Z3472,(R (R Z4869 u78 78) u112 112)⟩,⟨(R u65 Z840 65),(R u106 Z2282 106),Z3841,(R (R Z5400 u90 90) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z6844 u94 94) u110 110),Z35,Z35⟩,(R u91 Z1379 91),(R u57 Z2918 57),Z4242⟩,⟨⟨(R u4 Z346 4),(R Z7656 u110 110),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u32 (R u16 Z1609 16) 32),Z3211,(R (R Z4754 u78 78) u86 86)⟩,⟨(R (R Z647 u78 78) u109 109),Z2021,Z3591,(R (R Z4893 u78 78) u114 114)⟩,⟨(R u4 Z973 4),Z2364,Z3880,(R (R (R Z5691 u102 102) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6984,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1470,(R u57 Z2948 57),(R Z4398 u114 114)⟩,⟨⟨(R u65 Z415 65),(R Z7701 u110 110),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1765,Z3331,(R Z4781 u78 78)⟩,⟨(R u16 Z668 16),(R u106 Z2171 106),Z3684,(R (R Z5029 u109 109) u112 112)⟩,⟨(R u68 Z1012 68),(R u57 (R u53 Z2524 53) 57),(R (R Z3986 u78 78) u90 90),(R (R Z5820 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7169 u64 64) u110 110),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1510,(R u121 Z3036 121),(R Z4630 u109 109)⟩,⟨⟨(R Z514 u27 27),(R Z7754 u94 94),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u4 Z1831 4),Z3385,(R Z4817 u78 78)⟩,⟨Z749,Z2220,Z3756,(R (R (R Z5176 u86 86) u112 112) u126 126)⟩,⟨Z1153,Z2680,(R (R Z4044 u78 78) u126 126),(R Z6193 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6769 u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1300,(R u120 (R u118 Z2897 118) 120),(R (R Z4158 u86 86) u109 109)⟩,⟨⟨Z303,(R (R Z7530 u64 64) u94 94),Z303,Z303⟩,Z1569,Z3101,(R (R Z4739 u78 78) u102 102)⟩,⟨⟨Z599,(R (R Z7851 u64 64) u110 110),Z599,Z599⟩,Z1935,Z3501,(R (R Z4874 u78 78) u126 126)⟩,⟨Z888,(R Z2318 u47 47),Z3860,(R Z5535 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z6878 u47 47) u110 110),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u91 Z1389 91),(R u57 Z2927 57),(R (R Z4266 u90 90) u102 102)⟩,⟨⟨(R u4 Z353 4),(R Z7672 u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u32 (R u16 Z1618 16) 32),(R (R Z3235 u47 47) u64 64),(R (R Z4763 u78 78) u86 86)⟩,⟨(R u16 Z653 16),(R Z2055 u56 56),Z3614,(R (R Z4914 u86 86) u112 112)⟩,⟨(R u4 Z982 4),Z2446,Z3884,(R (R Z5736 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z7000 u64 64) u94 94),(R u4 Z153 4),(R u4 Z153 4)⟩,(R (R (R Z1495 u85 85) u94 94) u125 125),(R u57 Z2955 57),(R Z4494 u102 102)⟩,⟨⟨(R u65 Z424 65),Z7713,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1791,Z3351,(R (R (R Z4787 u78 78) u90 90) u102 102)⟩,⟨(R u16 Z707 16),(R u106 Z2182 106),Z3719,(R (R Z5040 u112 112) u126 126)⟩,⟨(R u53 Z1027 53),(R Z2582 u54 54),(R Z4008 u78 78),(R (R Z5840 u112 112) u114 114)⟩⟩,⟨⟨⟨Z175,(R Z7187 u64 64),Z175,Z175⟩,(R u32 Z1514 32),(R u121 (R u91 Z3040 91) 121),(R (R Z4666 u112 112) u126 126)⟩,⟨⟨Z541,(R (R Z7759 u94 94) u110 110),Z541,Z541⟩,(R u4 Z1837 4),Z3417,(R Z4821 u78 78)⟩,⟨(R Z753 u80 80),Z2233,Z3763,(R Z5278 u112 112)⟩,⟨(R (R Z1177 u85 85) u119 119),(R u120 Z2697 120),(R Z4058 u90 90),(R Z6453 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6795,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1312,(R u120 Z2902 120),(R (R Z4182 u86 86) u126 126)⟩,⟨⟨Z330,(R (R Z7593 u94 94) u110 110),Z330,Z330⟩,(R u91 Z1592 91),(R u57 (R u53 Z3110 53) 57),(R (R Z4744 u78 78) u112 112)⟩,⟨Z608,(R Z1948 u54 54),Z3528,(R (R (R Z4881 u78 78) u109 109) u126 126)⟩,⟨(R Z938 u27 27),Z2350,Z3868,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z6914 u47 47),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u91 Z1393 91),(R u121 Z2933 121),(R (R Z4290 u90 90) u114 114)⟩,⟨⟨(R u68 Z372 68),(R (R Z7682 u47 47) u110 110),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u1 Z1663 1),(R (R Z3259 u119 119) u125 125),(R Z4770 u78 78)⟩,⟨Z657,(R u57 Z2095 57),Z3632,(R Z4972 u112 112)⟩,⟨(R u4 Z989 4),(R (R Z2451 u109 109) u112 112),(R Z3947 u112 112),(R Z5797 u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7067 u64 64),(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R Z1499 u85 85) u125 125),(R u57 Z3002 57),Z4534⟩,⟨⟨Z440,(R Z7734 u94 94),Z440,Z440⟩,Z1814,Z3357,(R (R (R Z4792 u78 78) u90 90) u112 112)⟩,⟨(R u16 Z713 16),(R u106 Z2186 106),Z3729,(R (R (R Z5086 u86 86) u90 90) u126 126)⟩,⟨Z1088,Z2634,(R (R Z4022 u78 78) u112 112),(R Z5846 u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7253 u94 94) u110 110),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1518,(R Z3073 u64 64),(R Z4682 u114 114)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z7765 u64 64) u94 94) u110 110),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1853 68),Z3425,(R (R (R Z4841 u78 78) u102 102) u109 109)⟩,⟨(R u32 (R u16 Z761 16) 32),Z2242,Z3799,(R (R Z5296 u112 112) u126 126)⟩,⟨Z1182,(R u53 Z2728 53),(R Z4094 u112 112),(R Z6541 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6831,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1372 91),(R u120 (R Z2910 u119 119) 120),(R Z4206 u102 102)⟩,⟨⟨(R u4 Z335 4),(R Z7642 u64 64),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u91 Z1596 91),(R (R Z3179 u54 54) u64 64),(R (R Z4749 u78 78) u126 126)⟩,⟨Z621,(R Z2001 u47 47),Z3563,(R (R (R Z4887 u78 78) u112 112) u126 126)⟩,⟨(R u91 Z958 91),Z2357,Z3876,(R (R Z5673 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6931 u64 64),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u91 Z1429 91),(R u121 Z2944 121),(R Z4310 u90 90)⟩,⟨⟨(R u1 Z389 1),(R Z7688 u94 94),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1718,Z3317,(R (R Z4776 u78 78) u109 109)⟩,⟨(R u16 Z664 16),(R u121 Z2123 121),Z3641,(R Z4999 u102 102)⟩,⟨(R u68 Z1004 68),(R u16 Z2472 16),(R Z3976 u78 78),(R Z5809 u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z7120,(R u68 Z167 68),(R u68 Z167 68)⟩,(R u32 Z1504 32),(R u121 Z3026 121),(R Z4598 u114 114)⟩,⟨⟨(R Z464 u42 42),(R (R Z7747 u64 64) u94 94),(R Z464 u42 42),(R Z464 u42 42)⟩,(R u4 Z1822 4),Z3375,(R (R (R Z4797 u78 78) u90 90) u126 126)⟩,⟨Z744,Z2198,Z3737,(R (R (R Z5165 u86 86) u109 109) u112 112)⟩,⟨Z1129,(R (R Z2661 u113 113) u119 119),(R Z4032 u78 78),(R Z5866 u126 126)⟩⟩,⟨⟨⟨Z248,(R Z7342 u64 64),Z248,Z248⟩,(R u32 Z1555 32),Z3084,Z4706⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z7787 u110 110),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,(R u68 Z1862 68),Z3446,(R (R Z4851 u78 78) u109 109)⟩,⟨(R u32 (R u16 Z774 16) 32),(R Z2264 u42 42),Z3823,(R (R Z5333 u90 90) u112 112)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R u53 Z2736 53) u54 54),Z4110,(R (R Z6557 u47 47) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6738 u94 94),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u121 (R u91 Z1276 91) 121),(R u53 Z2821 53),(R (R Z4142 u86 86) u102 102)⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R Z7511 u64 64),(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,(R u32 Z1563 32),Z3098,(R Z4734 u78 78)⟩,⟨⟨(R u68 Z586 68),(R (R Z7843 u47 47) u110 110),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u53 Z1888 53),Z3475,(R (R Z4870 u78 78) u114 114)⟩,⟨Z879,(R u106 Z2284 106),Z3854,(R (R (R Z5401 u90 90) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z6845 u47 47) u94 94),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u91 Z1384 91),(R u57 Z2920 57),(R Z4246 u126 126)⟩,⟨⟨(R u4 Z347 4),(R Z7659 u64 64),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u32 Z1611 32),(R (R Z3232 u47 47) u64 64),(R (R (R Z4756 u78 78) u86 86) u102 102)⟩,⟨(R (R Z648 u78 78) u109 109),(R (R Z2026 u101 101) u119 119),Z3595,(R (R Z4896 u78 78) u126 126)⟩,⟨(R u4 Z976 4),Z2368,Z3881,(R Z5718 u112 112)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z6990,(R u4 Z148 4),(R u4 Z148 4)⟩,Z1471,(R u57 Z2950 57),(R Z4414 u126 126)⟩,⟨⟨(R u65 Z418 65),(R Z7704 u64 64),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1782,Z3337,(R (R Z4782 u78 78) u126 126)⟩,⟨Z671,(R u106 Z2176 106),Z3690,(R (R Z5034 u109 109) u126 126)⟩,⟨(R u68 Z1013 68),(R u57 (R u53 Z2525 53) 57),(R (R Z3988 u78 78) u90 90),(R (R (R Z5821 u109 109) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7171 u47 47) u64 64),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u32 Z1511 32),(R u121 Z3037 121),(R Z4646 u109 109)⟩,⟨⟨Z515,(R (R Z7755 u94 94) u110 110),Z515,Z515⟩,(R u4 Z1833 4),Z3388,(R (R Z4818 u78 78) u109 109)⟩,⟨Z750,Z2222,Z3758,(R (R Z5177 u86 86) u112 112)⟩,⟨Z1160,Z2681,(R Z4046 u78 78),(R Z6253 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6775 u110 110),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1302,(R u120 (R u118 Z2898 118) 120),(R (R Z4166 u86 86) u114 114)⟩,⟨⟨Z327,(R Z7577 u64 64),Z327,Z327⟩,Z1573,Z3102,(R Z4740 u78 78)⟩,⟨Z602,Z1937,Z3505,(R Z4875 u78 78)⟩,⟨(R (R Z913 u86 86) u114 114),(R Z2319 u47 47),Z3861,(R Z5552 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z6880 u64 64) u110 110),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u91 Z1390 91),(R u57 Z2928 57),(R Z4278 u90 90)⟩,⟨⟨(R u68 Z361 68),(R Z7677 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 (R u16 Z1620 16) 32),(R Z3237 u47 47),(R (R (R Z4766 u78 78) u86 86) u126 126)⟩,⟨(R u16 Z654 16),(R Z2056 u56 56),Z3615,(R Z4930 u112 112)⟩,⟨(R u4 Z984 4),Z2447,Z3885,(R Z5745 u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z7033 u64 64) u110 110),(R u4 Z154 4),(R u4 Z154 4)⟩,(R (R Z1496 u94 94) u125 125),(R u121 (R u106 Z2975 106) 121),(R Z4510 u102 102)⟩,⟨⟨(R u65 Z427 65),(R Z7717 u64 64),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1805,Z3352,(R (R Z4788 u78 78) u90 90)⟩,⟨(R u16 Z708 16),(R (R u106 Z2183 106) u110 110),Z3725,(R Z5041 u112 112)⟩,⟨(R u53 Z1030 53),(R Z2585 u54 54),(R Z4015 u78 78),(R (R (R Z5841 u112 112) u114 114) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7234 u110 110),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u32 Z1515 32),(R u121 (R u91 Z3041 91) 121),(R (R Z4668 u112 112) u126 126)⟩,⟨⟨(R u4 Z548 4),(R (R Z7762 u64 64) u94 94),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u4 Z1838 4),Z3420,(R Z4823 u78 78)⟩,⟨(R Z755 u80 80),Z2236,Z3775,(R Z5283 u126 126)⟩,⟨(R (R Z1179 u85 85) u119 119),(R u120 Z2710 120),(R Z4074 u102 102),(R Z6493 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6796 u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1313,(R u120 Z2903 120),(R Z4186 u86 86)⟩,⟨⟨Z332,(R (R Z7596 u64 64) u94 94),Z332,Z332⟩,Z1593,(R u57 (R u53 Z3116 53) 57),(R (R Z4745 u78 78) u114 114)⟩,⟨Z609,Z1977,Z3531,(R (R (R Z4883 u78 78) u112 112) u114 114)⟩,⟨(R Z941 u27 27),Z2351,Z3873,(R Z5569 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z6916 u64 64),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1394,(R u121 Z2934 121),(R Z4294 u90 90)⟩,⟨⟨(R u68 Z373 68),(R (R Z7684 u64 64) u110 110),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u65 Z1689 65),(R (R Z3263 u119 119) u125 125),(R (R Z4772 u78 78) u102 102)⟩,⟨Z658,(R u57 Z2102 57),Z3633,(R Z4977 u126 126)⟩,⟨(R u4 Z990 4),(R Z2452 u112 112),(R Z3973 u78 78),(R Z5799 u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z7084,(R u68 Z164 68),(R u68 Z164 68)⟩,(R u32 Z1501 32),(R u57 Z3010 57),(R Z4546 u126 126)⟩,⟨⟨Z446,(R (R Z7737 u94 94) u110 110),Z446,Z446⟩,Z1815,Z3359,(R (R (R Z4793 u78 78) u90 90) u114 114)⟩,⟨Z716,(R (R u106 Z2187 106) u110 110),Z3732,(R (R Z5113 u86 86) u126 126)⟩,⟨(R Z1098 u54 54),Z2639,(R (R Z4024 u78 78) u112 112),(R (R Z5850 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7256 u64 64) u94 94),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1519,(R Z3074 u64 64),(R (R Z4686 u114 114) u126 126)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R (R Z7767 u47 47) u64 64) u94 94),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,(R u68 Z1854 68),Z3427,(R (R (R Z4842 u78 78) u102 102) u112 112)⟩,⟨(R u16 Z762 16),Z2248,Z3800,(R Z5297 u112 112)⟩,⟨(R u32 Z1184 32),(R u53 Z2729 53),(R Z4096 u112 112),(R Z6545 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6833,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1373 91),(R u57 Z2914 57),Z4218⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z7648 u94 94) u110 110),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,(R u91 Z1597 91),(R (R Z3180 u54 54) u64 64),(R Z4750 u78 78)⟩,⟨Z637,Z2008,Z3566,(R (R Z4888 u78 78) u112 112)⟩,⟨(R u91 Z961 91),Z2358,Z3877,(R (R (R Z5680 u102 102) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6948,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R (R Z1446 u90 90) u96 96),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R Z4374 u102 102)⟩,⟨⟨(R u1 Z392 1),(R (R Z7693 u94 94) u110 110),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1734 u42 42),Z3319,(R (R Z4777 u78 78) u112 112)⟩,⟨(R u16 Z665 16),(R u121 Z2125 121),Z3642,(R (R Z5000 u102 102) u126 126)⟩,⟨(R u68 Z1006 68),(R (R Z2475 u47 47) u64 64),(R (R Z3978 u78 78) u86 86),(R Z5814 u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z7126,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1505,(R u121 Z3027 121),Z4602⟩,⟨⟨(R Z466 u42 42),(R (R Z7750 u94 94) u110 110),(R Z466 u42 42),(R Z466 u42 42)⟩,(R u4 Z1825 4),Z3376,(R (R Z4798 u78 78) u90 90)⟩,⟨Z745,(R Z2210 u47 47),Z3738,(R (R (R Z5172 u86 86) u112 112) u114 114)⟩,⟨Z1135,(R (R Z2665 u113 113) u119 119),(R Z4038 u78 78),(R Z5989 u94 94)⟩⟩,⟨⟨⟨Z249,(R (R Z7358 u94 94) u110 110),Z249,Z249⟩,(R u32 Z1556 32),Z3087,(R Z4722 u126 126)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z7793 u64 64) u110 110),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,(R u68 Z1863 68),Z3469,(R (R Z4852 u78 78) u112 112)⟩,⟨(R u32 (R u16 Z778 16) 32),(R Z2266 u42 42),Z3830,(R (R Z5366 u90 90) u112 112)⟩,⟨(R u57 Z1242 57),(R u53 Z2817 53),(R Z4114 u126 126),(R Z6561 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15089 ok15089)
