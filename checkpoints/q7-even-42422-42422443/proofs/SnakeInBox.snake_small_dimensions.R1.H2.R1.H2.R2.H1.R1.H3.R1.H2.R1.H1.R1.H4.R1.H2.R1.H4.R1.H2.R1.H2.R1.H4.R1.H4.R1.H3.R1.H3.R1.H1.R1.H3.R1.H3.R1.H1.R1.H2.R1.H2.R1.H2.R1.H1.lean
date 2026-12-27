import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s31122 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 3825541157) (lf 1144040757645852700) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1044959917515800588) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 828750302433181718) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 94566926483500) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994347) (lf 1116988373153087534) (lf 34637904994347) (lf 34637904994347)) (node (lf 131406606491847) (lf 846766896543399972) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056419) (lf 855787294031331388) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 113258623926350) (lf 14161191059) (lf 14161191059)) (node (lf 104465551376534) (lf 1144016568389730362) (lf 104465551376534) (lf 104465551376534)) (node (lf 103367511432038389123694614) (lf 1022438075651555408) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249059064) (lf 1153035864956862502) (lf 17249059064) (lf 17249059064))) (node (node (lf 10805764239) (lf 1035923578652311580) (lf 10805764239) (lf 10805764239)) (node (lf 17114325167) (lf 1144026463994871884) (lf 17114325167) (lf 17114325167)) (node (lf 827491) (lf 846764700405825550) (lf 827491) (lf 827491)) (node (lf 3309873) (lf 8560181070686570725444) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1035922479140732972) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 140752723230734) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 892973) (lf 1153043560464629782) (lf 892973) (lf 892973))) (node (node (lf 81000834017453136398098436) (lf 1144009971790233646) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7010555477762724118670) (lf 1035923580129165358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223377) (lf 1022424879364341808) (lf 6510223377) (lf 6510223377)) (node (lf 8523817079) (lf 972891879459455056) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252013892092182534) (lf 1144031962022789206) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916399648923) (lf 1116994970223116346) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900407449987383320) (lf 720654015100207116) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260681) (lf 7674737344151785357360) (lf 3260681) (lf 3260681))) (node (node (lf 999887088542466190) (lf 918836583665713180) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14161600707) (lf 1035945568885276758) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 1153025967741452302) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 1153043565162250332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3539327) (lf 122887) (lf 122887)) (node (lf 26941055131661) (lf 963864884700430380) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960662733) (lf 846759199962005526) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927759) (lf 1153043560733065242) (lf 7449927759) (lf 7449927759))) (node (node (lf 96216999387275) (lf 918836587625283642) (lf 96216999387275) (lf 96216999387275)) (node (lf 797232803100295312) (lf 126450682822708) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832836819) (lf 1022424880169648188) (lf 14832836819) (lf 14832836819)) (node (lf 136905641107641) (lf 6936768495413189017636) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10268893333) (lf 1117018060839911524) (lf 10268893333) (lf 10268893333)) (node (lf 33539064438813) (lf 1144027563506122816) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389369933) (lf 140748226920460) (lf 8389369933) (lf 8389369933)) (node (lf 3227925) (lf 1153043562746331192) (lf 3227925) (lf 3227925))) (node (node (lf 55528357437477) (lf 8322023452) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687948871) (lf 126452159529056) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 882793497827508244) (lf 1908841) (lf 1908841)) (lf 3457359))) (node (node (node (lf 1253511) (lf 126450682527751) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 918829986595897390) (lf 103915728511141) (lf 103915728511141)) (node (lf 43435743043599) (lf 124806919094328) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657385142991847472) (lf 828759099197292592) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 11879456911) (lf 117656670355520) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 1144031961552699444) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854691524) (lf 1022439173955239998) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 14020088509751603462204) (lf 8191291207615796346916) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15944730714125) (lf 918828887084204060) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685099180) (lf 136347764326464) (lf 12685099180) (lf 12685099180)) (node (lf 8523604055) (lf 7674737324360576057356) (lf 8523604055) (lf 8523604055)) (node (lf 3260709) (lf 1153040264479834172) (lf 3260709) (lf 3260709))) (node (node (lf 10847144907794660253702) (lf 117654187327516) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489704943750) (lf 1022398488668962828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425576) (lf 1153018271562596372) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375457)))) (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 783720896652492844) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1022399588314824718) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 1044923084547358742) (lf 2056431) (lf 2056431))) (node (node (lf 11476770955) (lf 837765197262700590) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 927837187193028654) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 1022439172210409508) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1728691) (lf 990895282852692028) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 1117005966212005966) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 9150503897146556252218) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631495) (lf 140751447810128) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105592) (lf 8560118009296671146032) (lf 2105592) (lf 2105592))) (node (node (lf 14966595727) (lf 102258474123292) (lf 14966595727) (lf 14966595727)) (node (lf 35738356260913) (lf 963883578277150798) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876195) (lf 140748226936846) (lf 1876195) (lf 1876195)) (node (lf 3309881) (lf 1153042464039993412) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 7896044227642150830124) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 1022418280415428628) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 990879889287249946) (lf 8389501005) (lf 8389501005))) (node (node (lf 774698310208405636) (lf 112159112134708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715618958) (lf 927843783054671924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 941365585509941392) (lf 1022435874480783408) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 140751448309840) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253527) (lf 126452763508832) (lf 1253527) (lf 1253527)) (node (lf 9224227824150620029082) (lf 9150620990736868098106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 6051198665889813790732) (lf 16711884953) (lf 16711884953)) (node (lf 3195149) (lf 1153035865627951152) (lf 3195149) (lf 3195149))) (node (node (lf 999903581216882830) (lf 1026922976333217820) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 97926681079912863791333380) (lf 8486529212276024311894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1153030365788028942) (lf 1892455) (lf 1892455)) (lf 3293509))) (node (node (node (lf 1171591) (lf 3489890311) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 1026915279752134700) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 1022435872735952918) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 846766900637040676) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 963872583899070522) (lf 13892706443) (lf 13892706443)) (node (lf 97318457376912) (lf 927853678659469364) (lf 97318457376912) (lf 97318457376912)) (node (lf 14832787605) (lf 990895278759051324) (lf 14832787605) (lf 14832787605)) (node (lf 136904835801273) (lf 6936804524210208047140) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805780629) (lf 1117019160351539302) (lf 10805780629) (lf 10805780629)) (node (lf 35738221977629) (lf 117656066375744) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555702301) (lf 1153011673955860492) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162391) (lf 8560145037491505184828) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414891845003001860) (lf 112156629106716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848774) (lf 139646433460320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121032807) (lf 990879888884596756) (lf 8121032807) (lf 8121032807)) (lf 3424599))) (node (node (node (lf 1253509) (lf 9060712476) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 1026916379263402030) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364581849158054887438) (lf 124807321747518) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958547) (lf 990888685782925360) (lf 958547) (lf 958547))) (node (node (lf 14026940557) (lf 8926494784) (lf 14026940557) (lf 14026940557)) (node (lf 12416606375) (lf 8322285620) (lf 12416606375) (lf 12416606375)) (node (lf 1098999269451923604) (lf 1022438074846249028) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1720444884563640382) (lf 1153049058962374692) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 51129237069837) (lf 1026915279751708700) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738356244527) (lf 927853679867445324) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967038159) (lf 1153042460281896972) (lf 14967038159) (lf 14967038159)) (node (lf 3211559) (lf 1153043563014766652) (lf 3211559) (lf 3211559))) (node (node (lf 11745435815) (lf 1144031961552699420) (lf 11745435815) (lf 11745435815)) (node (lf 5973286983) (lf 1022407284762116108) (lf 5973286983) (lf 5973286983)) (node (lf 1117020815994978472) (lf 8117414150532183326740) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 8412499018511429255212) (lf 15637749927) (lf 15637749927)) (node (lf 630859) (lf 846754801915494414) (lf 630859) (lf 630859)) (node (lf 1859755) (lf 1153018271696814102) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 963865986695086126) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 963865984212058158) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1022424878693253158) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 936853186835775550) (lf 8121131109) (lf 8121131109))) (node (node (lf 29139004465171) (lf 117654187327493) (lf 29139004465171) (lf 29139004465171)) (node (lf 136351858360472) (lf 927843784262795322) (lf 136351858360472) (lf 136351858360472)) (node (lf 972895731106496662) (lf 140752723837016) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326211) (lf 8117414165925346115632) (lf 3326211) (lf 3326211))) (node (node (lf 14966546583) (lf 117653515960348) (lf 14966546583) (lf 14966546583)) (node (lf 1441187619047702584) (lf 1117005965339394126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 1153012773601722382) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 1153042464174211142) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106501) (lf 3506557) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 927836086473326636) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 1022425976996937748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 6936768489915630878746) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 125353251864628) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622125) (lf 1035930175722176564) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912656949392) (lf 140752723509296) (lf 114912656949392) (lf 114912656949392)) (node (lf 13872496543863466164312) (lf 999920074293493852) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1761431) (lf 8926494816) (lf 1761431) (lf 1761431)) (node (lf 1548349) (lf 963882476215304256) (lf 1548349) (lf 1548349)) (node (lf 1558297154291384346) (lf 792721504743063564) (lf 1558297154291384346) (lf 1558297154291384346)) (node (lf 3162383) (lf 7674692312553558081592) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 1144016568389681180) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 1035945570361720918) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563297027211302) (lf 1153043559927758862) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260743))) (node (node (node (lf 139271) (lf 113254932381701) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651596) (lf 8486529189186280128556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 124805308432410) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 990882088713158692) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140973581) (lf 1026922978682372154) (lf 1140973581) (lf 1140973581)) (node (lf 1532083) (lf 963883575726948404) (lf 1532083) (lf 1532083)) (node (lf 14832836757) (lf 1022439173821022268) (lf 14832836757) (lf 14832836757)) (node (lf 1121530463204868280) (lf 7674692301558441803812) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563942553) (lf 136348368339064) (lf 14563942553) (lf 14563942553)) (node (lf 68723839311901) (lf 8322285632) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 6936804511016068513804) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 7674737350748855124028) (lf 3293463) (lf 3293463))) (node (node (lf 8412490009117514285188) (lf 1144026463994478620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 9372063007504822370404) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751456828358694338600) (lf 6493992585651732906004) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342681))) (node (node (node (lf 1384593) (lf 94566925991980) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 7896044228741662457902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 124809066578008) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 855785095008075832) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252850316) (lf 112159112298572) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416508055) (lf 136347764326452) (lf 12416508055) (lf 12416508055)) (node (lf 48934106587207) (lf 140754334285892) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304358887647) (lf 8560118003799113007142) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51131384569877) (lf 1144008871808172060) (lf 51131384569877) (lf 51131384569877)) (node (lf 1432213954964701230) (lf 963882476886474828) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 53332690051161) (lf 7674512145478718750734) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326247) (lf 8191291221909447508030) (lf 3326247) (lf 3326247))) (node (node (lf 15503581351) (lf 8322285596) (lf 15503581351) (lf 15503581351)) (node (lf 7047028805) (lf 846753702403866636) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 1153025968144105492) (lf 909387) (lf 909387)) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 94562295382060) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1022431474152505358) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 8191201127926667378710) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 1026916381478387758) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 1035923578652721198) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223439) (lf 1022438072832983078) (lf 6510223439) (lf 6510223439)) (node (lf 7852564533) (lf 1044942876427747396) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836929063844724740) (lf 1026938371710943318) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11584834534455804051482) (lf 8486466146488078221370) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769431) (lf 140752723886174) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 8191210149419573297200) (lf 3383707) (lf 3383707))) (node (node (lf 14966513807) (lf 136347495333916) (lf 14966513807) (lf 14966513807)) (node (lf 4765294659) (lf 1035941172315209806) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 7969840194643703595022) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 1153042464845299792) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 94566322012204) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849485) (lf 124805308399638) (lf 121509793849485) (lf 121509793849485)) (node (lf 1040495) (lf 1153024869035114522) (lf 1040495) (lf 1040495))) (node (node (lf 9961593089371192508422) (lf 9060712500) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288702993) (lf 113254932676660) (lf 3288702993) (lf 3288702993)) (node (lf 1728707) (lf 1022424879901212728) (lf 1728707) (lf 1728707)) (node (lf 141303956283609) (lf 140752387833950) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5972893719) (lf 139646433230855) (lf 5972893719) (lf 5972893719)) (node (lf 68723839311931) (lf 113256140750912) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 936836692819181580) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 1153025970560024632) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 6442975260) (lf 12013854883) (lf 12013854883)) (node (lf 15369609413) (lf 1035953265466703968) (lf 15369609413) (lf 15369609413)) (node (lf 1071984270166999206) (lf 792721505279934484) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457357))) (node (node (node (lf 335897) (lf 117656670355484) (lf 335897) (lf 335897)) (node (lf 103915728511147) (lf 9371981911925203976236) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 140752723329050) (lf 1695823) (lf 1695823)) (node (lf 7047094321) (lf 846768000148668454) (lf 7047094321) (lf 7047094321))) (node (node (lf 5435957261) (lf 102263642095674) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 117654187327540) (lf 12550824083) (lf 12550824083)) (node (lf 16443482309) (lf 140754334220348) (lf 16443482309) (lf 16443482309)) (node (lf 1711436585663037532) (lf 1153025969217847332) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10404224881745549475850) (lf 783720896249823260) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 68723570745373) (lf 1144039658134208576) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690001999) (lf 1153024868095590412) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490077) (lf 8191291220809935880252) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 1035941170838618140) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1144040757646032998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915945) (lf 1153012774004375572) (lf 136904835915945) (lf 136904835915945)) (lf 3473755))) (node (node (node (lf 1646761) (lf 94566926254124) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 9371783754641110941742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945487) (lf 17181728928) (lf 122609573945487) (lf 122609573945487)) (node (lf 13651122103079349665842) (lf 990893083829436472) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812127763) (lf 112159112527948) (lf 1812127763) (lf 1812127763)) (node (lf 104465954128038) (lf 963872580610555962) (lf 104465954128038) (lf 104465954128038)) (node (lf 48934106488855) (lf 1022439174492110918) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061709118554302) (lf 1153025969352065062) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805797015) (lf 918829986595848220) (lf 10805797015) (lf 10805797015)) (node (lf 12819325103) (lf 112158508318796) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600517712) (lf 738678309348737038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 1153042463637340222) (lf 3457325) (lf 3457325))) (node (node (lf 3288670247) (lf 125352647884828) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1022431474018287628) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 1153042460818767892) (lf 614443) (lf 614443)) (lf 3211625))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 136347764326428) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 140752723214348) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 846764700942696470) (lf 1941707) (lf 1941707))) (node (node (lf 1812062219) (lf 1144008872278605868) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349391) (lf 95665833639982) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439662223) (lf 1022420480512458788) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056403) (lf 882808891795603516) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 113258758144078) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 7600977394952135344186) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 999913473130086480) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249059064) (lf 1153040263003439142) (lf 17249059064) (lf 17249059064))) (node (node (lf 12819112087) (lf 1116988373152940060) (lf 12819112087) (lf 12819112087)) (node (lf 2089151) (lf 963883576398102606) (lf 2089151) (lf 2089151)) (node (lf 843875) (lf 882793497424855054) (lf 843875) (lf 843875)) (node (lf 3424565) (lf 8191291225207982391364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 94566321913900) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 140754333843470) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 792721505682587674) (lf 8389501029) (lf 8389501029))) (node (node (lf 95117487743115) (lf 102263507337268) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651750) (lf 9371981913024715604014) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 1022425978875985968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 990906277968969808) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777027746147745798) (lf 1144031962157006934) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399583387) (lf 102262903668794) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384969) (lf 7674485122781442850828) (lf 14564384969) (lf 14564384969)) (node (lf 3293449) (lf 1153030368069730352) (lf 3293449) (lf 3293449))) (node (node (lf 999903581619568790) (lf 927843783054671900) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 8338874188302428700867) (lf 1117010363385905238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8707908163813707907236) (lf 7305793436785970806798) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178821) (lf 1153049062720471132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 8926494727) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 8412679162496524402732) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 1022424877619511318) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 1153049058291286042) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 927843786745823290) (lf 11745239183) (lf 11745239183)) (node (lf 97318457409704) (lf 136347495432244) (lf 97318457409704) (lf 97318457409704)) (node (lf 14564352197) (lf 891816086956720188) (lf 14564352197) (lf 14564352197)) (node (lf 141303956185305) (lf 8117360116132747804708) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805780631) (lf 125353252061284) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860077) (lf 117654187327552) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241755165) (lf 6936714439023520940044) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 1153049060304551992) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 139646432968732) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 1144040757645852768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274597) (lf 891800697082265620) (lf 7047274597) (lf 7047274597)) (lf 3490127))) (node (node (node (lf 1384583) (lf 126452897726492) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 927837185984856110) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104534031) (lf 103364831240252) (lf 52232104534031) (lf 52232104534031)) (node (lf 1657384043480219696) (lf 846773497706807344) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 14026940559) (lf 8926265408) (lf 14026940559) (lf 14026940559)) (node (lf 93089501971846011145191444) (lf 125351037239348) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990910679371776148) (lf 1022425980218163268) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2089087) (lf 1153035864822644772) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025429) (lf 927836086473162780) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685099180) (lf 1144050653250650176) (lf 12685099180) (lf 12685099180)) (node (lf 8523604047) (lf 8117504218126684389388) (lf 8523604047) (lf 8523604047)) (node (lf 3309861) (lf 8191345264005464424508) (lf 3309861) (lf 3309861))) (node (node (lf 10847144907794593103878) (lf 1035945568885194780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 1022399588180606988) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 7674674278363839266836) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408225)))) (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 7600842279266732589100) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 1022401787338113038) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 140748227002390) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 95666437619758) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 8486430111093989425198) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 140752723410980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1126034062429536434) (lf 999902482107449404) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14161240211) (lf 113258624155726) (lf 14161240211) (lf 14161240211)) (node (lf 11511308769138242289688) (lf 918836586887086138) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 122609976533143) (lf 140752723771472) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 1153022671488221232) (lf 3162371) (lf 3162371))) (node (node (lf 14966841505) (lf 4295393308) (lf 14966841505) (lf 14966841505)) (node (lf 35738356228145) (lf 9371909873022863589454) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892579) (lf 7674584203072756809742) (lf 1892579) (lf 1892579)) (node (lf 3359035) (lf 1153043563551637572) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 3959775243) (lf 8412553061706957799468) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 846758100450377748) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389500973) (lf 1044923084815794202) (lf 8389500973) (lf 8389500973))) (node (node (lf 918813498284261508) (lf 113258623778868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 963872580610506804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 941365585509941392) (lf 1022438073504071728) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798679) (lf 990910676015480920) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237139) (lf 126452897726560) (lf 1237139) (lf 1237139)) (node (lf 9224227824150619963546) (lf 1035930177198932026) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117012018962432152) (lf 6936642381429482881036) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3244301) (lf 1153040263674527792) (lf 3244301) (lf 3244301))) (node (node (lf 10805772432) (lf 1035930175722176540) (lf 10805772432) (lf 10805772432)) (node (lf 11953940559313576148996) (lf 9150611998930776129622) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 1153035863346249742) (lf 57731273252903) (lf 57731273252903)) (lf 3342661))) (node (node (node (lf 1237127) (lf 9060122652) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 1116987273641721900) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629901) (lf 1022438071759241238) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 855774099891798052) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892968591) (lf 102263507648570) (lf 13892968591) (lf 13892968591)) (node (lf 97318323159184) (lf 112156629106740) (lf 97318323159184) (lf 97318323159184)) (node (lf 14161584277) (lf 1022438074309378108) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410180968664) (lf 7674674287159932289060) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12416393365) (lf 126452763689062) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311925) (lf 1144031961552699456) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 6936768482219049484300) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211543) (lf 1153025970828460092) (lf 3211543) (lf 3211543))) (node (node (lf 125905692565667) (lf 1035940071326973980) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 1035953266943115364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274537) (lf 999887088139354132) (lf 7047274537) (lf 7047274537)) (lf 3178841))) (node (node (node (lf 1384581) (lf 139646432673799) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 1035923578652360750) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 124807724400708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958515) (lf 1044931881311469616) (lf 958515) (lf 958515))) (node (node (lf 11879587985) (lf 139646903238720) (lf 11879587985) (lf 11879587985)) (node (lf 12416606359) (lf 139646433230900) (lf 12416606359) (lf 12416606359)) (node (lf 1098999269854576788) (lf 1022439174357893188) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1720444884563509310) (lf 6789194543922755797030) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 51131384569883) (lf 1035922479140667420) (lf 51131384569883) (lf 51131384569883)) (node (lf 69823350956091) (lf 8412643151291691417676) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587351) (lf 1153043559793541132) (lf 17114587351) (lf 17114587351)) (node (lf 3227943) (lf 1153049060572987452) (lf 3227943) (lf 3227943))) (node (node (lf 15503532199) (lf 125351037239324) (lf 15503532199) (lf 15503532199)) (node (lf 7047028807) (lf 1022408384273760268) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 8191201126827155750932) (lf 909421) (lf 909421)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 783720901484331052) (lf 11879653541) (lf 11879653541)) (node (lf 647243) (lf 1022424877082640398) (lf 647243) (lf 647243)) (node (lf 2056395) (lf 1153022669743390742) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 963865986829303854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 8486466139891008454702) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750412365) (lf 1022425978204897318) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131061) (lf 140750240350270) (lf 8121131061) (lf 8121131061))) (node (node (lf 29139004497941) (lf 117656670437462) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 8486430117691059191866) (lf 1531963) (lf 1531963)) (node (lf 999917878962077846) (lf 1022439175968505948) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3416479) (lf 8191201142220318539824) (lf 3416479) (lf 3416479))) (node (node (lf 12819062927) (lf 6442876956) (lf 12819062927) (lf 12819062927)) (node (lf 1441187619047702576) (lf 113258019946574) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 57731139018789) (lf 7674638246268285353998) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 1153043563685855302) (lf 3522875) (lf 3522875)))) (node (node (node (lf 172037) (lf 3539325) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 963864884029161516) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082885) (lf 936830092997951508) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 7674638252865355120666) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 126452763508788) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 102262903357492) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 140754334122032) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 1044956070567280732) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1253401) (lf 9060712544) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 112158508154944) (lf 35738222026805) (lf 35738222026805)) (node (lf 1558297154291318810) (lf 828750301762093068) (lf 1558297154291318810) (lf 1558297154291318810)) (node (lf 3211535) (lf 8117414170323392626744) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 112155286831132) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 9371981935014948159574) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 720658413683654676) (lf 128108608413863) (lf 128108608413863)) (lf 3293511))) (node (node (node (lf 204817) (lf 113258623778844) (lf 204817) (lf 204817)) (node (lf 90673421238057828838834188) (lf 9150611975841031946284) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 1022413882771505178) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 999889287967916068) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 1116994971095728186) (lf 3288473615) (lf 3288473615)) (node (lf 1466531) (lf 113256140750900) (lf 1466531) (lf 1466531)) (node (lf 16443449541) (lf 1044938474623098940) (lf 16443449541) (lf 16443449541)) (node (lf 1153058409375531192) (lf 8560136017098110894116) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14564139161) (lf 1144050653720461432) (lf 14564139161) (lf 14564139161)) (node (lf 33538661785629) (lf 139646433230912) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338135) (lf 7674692288364302270476) (lf 6510338135) (lf 6510338135)) (node (lf 3326231) (lf 8117459208518689669180) (lf 3326231) (lf 3326231))) (node (node (lf 1026913085091496068) (lf 963883575726948380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007486173379) (lf 1144039658134405220) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835916005) (lf 6936714443421567451156) (lf 136904835916005) (lf 136904835916005)) (lf 3359067))) (node (node (node (lf 1646737) (lf 918828890909671468) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 837765194645454894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945543) (lf 124809335013468) (lf 122609573945543) (lf 122609573945543)) (node (lf 811091) (lf 882806692772347960) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 1026932874152804428) (lf 1204243) (lf 1204243)) (node (lf 12819259543) (lf 139646433460276) (lf 12819259543) (lf 12819259543)) (node (lf 52232775721031) (lf 1022431477910601798) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358887615) (lf 7969840207837843128358) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 51131384569869) (lf 95661001654300) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325103) (lf 963882478765523020) (lf 12819325103) (lf 12819325103)) (node (lf 53332690051153) (lf 1153002877996924942) (lf 53332690051153) (lf 53332690051153)) (node (lf 3375405) (lf 8560226103384309628990) (lf 3375405) (lf 3375405))) (node (node (lf 8486285992611741450374) (lf 139646433230876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 1022421578413490188) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 7674728321559367811092) (lf 909355) (lf 909355)) (lf 3408231)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 927836086473228332) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 1022438071222370318) (lf 13758980235) (lf 13758980235)) (node (lf 893029) (lf 1153024868766679062) (lf 893029) (lf 893029))) (node (node (lf 81000833945388945089052676) (lf 1035923580733145134) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 1116988373153349678) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465169) (lf 1022418282294476848) (lf 5436465169) (lf 5436465169)) (node (lf 16712114405) (lf 990900780410830918) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836931263069331460) (lf 1035945570965700694) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11584834534455803985946) (lf 963872583160873018) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287348761) (lf 140754334498910) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 1153025970023153712) (lf 3178761) (lf 3178761))) (node (node (lf 14966841495) (lf 8321925148) (lf 14966841495) (lf 14966841495)) (node (lf 13356277955) (lf 9371981930616901648462) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644005) (lf 8117414147233648443406) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408193) (lf 1153043564356943952) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 1144008871808335916) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 1022407285433204758) (lf 121510062301381) (lf 121510062301381)) (node (lf 909391) (lf 1153025968546758682) (lf 909391) (lf 909391))) (node (node (lf 81605370723237347941498886) (lf 139646903238708) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91880723694654925561987088) (lf 117653516058676) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 936849884207251512) (lf 1728659) (lf 1728659)) (node (lf 141303956283577) (lf 140753058922600) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3825410069) (lf 139647037456480) (lf 3825410069) (lf 3825410069)) (node (lf 33539064504365) (lf 1026933971449659456) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321741) (lf 990879888347725836) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 7674728341350577111096) (lf 3326223) (lf 3326223))) (node (node (lf 12013887651) (lf 125351036977180) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 125352647884896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 828750302298963988) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359055))) (node (node (node (lf 598057) (lf 117656804573212) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 1144008871808827436) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784583) (lf 124805576917028) (lf 52232238784583) (lf 52232238784583)) (node (lf 1657385143260479568) (lf 936839992696242214) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5436219409) (lf 1144016568994218042) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 1035945568885194804) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832672917) (lf 1022424880303865918) (lf 14832672917) (lf 14832672917)) (node (lf 1711436585663037500) (lf 7674728330355460833316) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12550627475) (lf 94561490010140) (lf 12550627475) (lf 12550627475)) (node (lf 12685099180) (lf 1117019159478976576) (lf 12685099180) (lf 12685099180)) (node (lf 69825498701911) (lf 1153025967607234572) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178789) (lf 8560226102284798001212) (lf 3178789) (lf 3178789))) (node (node (lf 10846892702916925472774) (lf 1117005965339246620) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486430125394151096454) (lf 1144050653250683000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 6789194534027151147028) (lf 136904835899593) (lf 136904835899593)) (lf 3490139))) (node (node (node (lf 7379454317793767374980) (lf 1026915281966759980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 963865983540789294) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 17181925536) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007267) (lf 999900283084193848) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 1144026464464650316) (lf 10134659219) (lf 10134659219)) (node (lf 104465954128022) (lf 102261024358458) (lf 104465954128022) (lf 104465954128022)) (node (lf 52232641372183) (lf 1044959921408114758) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061709118423230) (lf 7674728331454972461094) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10805797007) (lf 927837185984806940) (lf 10805797007) (lf 10805797007)) (node (lf 140200551866543) (lf 1144026463994642508) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457348696) (lf 747685508603494414) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522861) (lf 1153043563148984382) (lf 3522861) (lf 3522861))) (node (node (lf 3825541159) (lf 1144039658134208540) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1022435872064864268) (lf 14027399367) (lf 14027399367)) (node (lf 13355938164704931299370) (lf 1153043560330412052) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3342697))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 3825606697) (lf 1144050653250650140) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 140754333827084) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 891800697216483350) (lf 1941675) (lf 1941675))) (node (node (lf 9597722763) (lf 95666437521454) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 1144009971319963694) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 1022424878559035428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 936852087324147772) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 1026933973664432206) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 918836585008037946) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610110881943) (lf 1022439175163199568) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105598) (lf 6936804530807277813808) (lf 2105598) (lf 2105598))) (node (node (lf 14966595735) (lf 95665833492508) (lf 14966595735) (lf 14966595735)) (node (lf 17114325167) (lf 8412679181188222074958) (lf 17114325167) (lf 17114325167)) (node (lf 811075) (lf 936836692953399310) (lf 811075) (lf 811075)) (node (lf 3211577) (lf 8560226106682844512324) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 3020251171) (lf 1144008871808237612) (lf 3020251171) (lf 3020251171)) (node (lf 42336231399437) (lf 124805308383252) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 846764701211131930) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835723) (lf 102263641554996) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 1144009971320455214) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858316945) (lf 936845486160740400) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147479) (lf 999913477223727184) (lf 8121147479) (lf 8121147479))) (node (node (lf 1252047977019793414) (lf 125353251864672) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 102816351084699) (lf 1144016568389992506) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885015) (lf 1152999579327774732) (lf 16711885015) (lf 16711885015)) (node (lf 3326217) (lf 8191291214212866113584) (lf 3326217) (lf 3326217))) (node (node (lf 999903581619568782) (lf 963872580610506780) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1613893) (lf 117656066457686) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 7674728318260832927758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195205) (lf 1153049062854688862) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 95666571690012) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 8486466138791496826924) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306960629957) (lf 1022425977131155478) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735119) (lf 792723705108496420) (lf 8523735119) (lf 8523735119))) (node (node (lf 13892722831) (lf 927843786880041018) (lf 13892722831) (lf 13892722831)) (node (lf 797232803100295312) (lf 8322023476) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564352149) (lf 936852083230507068) (lf 14564352149) (lf 14564352149)) (node (lf 141303956185273) (lf 8560081973902582349860) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416393367) (lf 1144039658604183652) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860061) (lf 1026938369496236096) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369885) (lf 7674584201973245181964) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 7231979464182001549372) (lf 3293461) (lf 3293461))) (node (node (lf 88253503491431971867082756) (lf 927853678659469340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 136347764326496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 936836693356052500) (lf 66527500755045) (lf 66527500755045)) (lf 3178833))) (node (node (node (lf 1646727) (lf 136348368306204) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 963865983540690990) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 124807187529788) (lf 52232104501263) (lf 52232104501263)) (node (lf 974965) (lf 855780696961564720) (lf 974965) (lf 974965))) (node (node (lf 10805715085) (lf 125353251864640) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 126450683084852) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854691476) (lf 1022431477776384068) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 69826975096895) (lf 8191345250811324891172) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 51129237069845) (lf 963864884028997660) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548460) (lf 139646433460288) (lf 1548460) (lf 1548460)) (node (lf 69825364418639) (lf 8191291194421656813580) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326245) (lf 1153042463503122492) (lf 3326245) (lf 3326245))) (node (node (lf 96218610196643) (lf 1117010363385823260) (lf 96218610196643) (lf 96218610196643)) (node (lf 4899528773) (lf 1022401787203895308) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 8560117993903508357140) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 7895990184446622285868) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 124805308334094) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 6936768487716607623190) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 918829990421299246) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 927837189072076846) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125265038) (lf 140754334023716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 1044938478381236284) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 1144027563976278094) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 9371864826031473524794) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962176198) (lf 1022438076188426328) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3195139) (lf 7010609521500759752752) (lf 3195139) (lf 3195139))) (node (node (lf 10403111055) (lf 112155286732828) (lf 10403111055) (lf 10403111055)) (node (lf 35738222010417) (lf 1026933971449806926) (lf 35738222010417) (lf 35738222010417)) (node (lf 1859779) (lf 8191093037137563779086) (lf 1859779) (lf 1859779)) (node (lf 3391803) (lf 1153049061109858372) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 837764097012875308) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 1022420479438716948) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 140748227035162) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 117656670355508) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 102261024309300) (lf 1450033) (lf 1450033)) (node (lf 114912791199888) (lf 1022439173015715888) (lf 114912791199888) (lf 114912791199888)) (node (lf 2039929) (lf 999917875270238296) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 136348368306272) (lf 14429642899) (lf 14429642899)) (node (lf 9224218816401005428890) (lf 9371981919621785370682) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376103963) (lf 7674512144379207122956) (lf 6376103963) (lf 6376103963)) (node (lf 3260685) (lf 1153042462697816112) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 1116994970222805020) (lf 1335331) (lf 1335331)) (node (lf 11953940561512599404548) (lf 9371972927815693402198) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798918) (lf 1153040261392826382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439))) (node (node (node (lf 1368199) (lf 102263641554972) (lf 1368199) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 94566322274348) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 1022439171270885398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 936838893184614436) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 102263641866298) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 112158508154932) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 1130524465366270012) (lf 14832836805) (lf 14832836805)) (node (lf 1153058410180968632) (lf 8560118002699601379364) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14563877013) (lf 1144040758115811430) (lf 14563877013) (lf 14563877013)) (node (lf 35738221912093) (lf 126450683084864) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718491165) (lf 8117360102938608271372) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227927) (lf 7674728343549600366652) (lf 3227927) (lf 3227927))) (node (node (lf 125905692598437) (lf 1117004865827602460) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 9371981942711529554020) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500754985) (lf 1044923084413141012) (lf 66527500754985) (lf 66527500754985)) (lf 3227993))) (node (node (node (lf 1646725) (lf 139647037456412) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 95665833541678) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 124807858618438) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974947) (lf 140749300826160) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 927853682350473292) (lf 14027071633) (lf 14027071633)) (node (lf 12819308711) (lf 126452159529012) (lf 12819308711) (lf 12819308711)) (node (lf 1761367) (lf 1044959921273897028) (lf 1761367) (lf 1761367)) (node (lf 1720444884026638398) (lf 8560081975002093977638) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 33537050976269) (lf 1116987273641295900) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823350956079) (lf 9150512914241415659596) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114587343) (lf 1153049057351761932) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 1153030369009254462) (lf 3260711) (lf 3260711))) (node (node (lf 11745419427) (lf 126450683084828) (lf 11745419427) (lf 11745419427)) (node (lf 5436416069) (lf 1022413881831981068) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 8560136008302017871892) (lf 893003) (lf 893003)) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 9371729710346070769708) (lf 12416524453) (lf 12416524453)) (node (lf 614411) (lf 1022425976594284558) (lf 614411) (lf 614411)) (node (lf 1663147) (lf 7674692293861860409366) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 95666437881902) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 963865986091106350) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465229) (lf 936839988602601510) (lf 5436465229) (lf 5436465229)) (node (lf 8389566565) (lf 936856485370658884) (lf 8389566565) (lf 8389566565))) (node (node (lf 83417800140907063963435012) (lf 117654187327495) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638710399003) (lf 9371873833230728282170) (lf 34638710399003) (lf 34638710399003)) (node (lf 999917328870719638) (lf 1044959922884509788) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 1153024870511509552) (lf 3514795) (lf 3514795))) (node (node (lf 14966546575) (lf 125351036878876) (lf 14966546575) (lf 14966546575)) (node (lf 1441187618913452080) (lf 1144027563506270286) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 107598678076773038304280644) (lf 1153018271159943182) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309887) (lf 1153049061244076102) (lf 3309887) (lf 3309887)))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 94564442964012) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301387) (lf 1022438071625023508) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 1153018271965249562) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 136348368306228) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362477615) (lf 1144016568389681204) (lf 4362477615) (lf 4362477615)) (node (lf 712787) (lf 846777891659677752) (lf 712787) (lf 712787)) (node (lf 13872496543863466033208) (lf 140752253616220) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1677910037) (lf 139646433230853) (lf 1677910037) (lf 1677910037)) (node (lf 35738222026797) (lf 1144026463994478656) (lf 35738222026797) (lf 35738222026797)) (node (lf 1558296054108602394) (lf 846764700271607820) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3244303) (lf 8560136028093227171896) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 113254932676636) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 9372062999808240975958) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 720660612706942996) (lf 131407143297191) (lf 131407143297191)) (lf 3342663))) (node (node (node (lf 335889) (lf 113254932381703) (lf 335889) (lf 335889)) (node (lf 90673421238059478307602444) (lf 1026915281362780204) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 846761398985261082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 1044925284241702948) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957263) (lf 1116994971229945914) (lf 5435957263) (lf 5435957263)) (node (lf 1466515) (lf 1026933971449659444) (lf 1466515) (lf 1466515)) (node (lf 14564237461) (lf 140750105632828) (lf 14564237461) (lf 14564237461)) (node (lf 2089211) (lf 1153024869706203172) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 139646903238780) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 1035953265466703936) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338127) (lf 8117414146134136815628) (lf 6510338127) (lf 6510338127)) (node (lf 3162395) (lf 1153030368875036732) (lf 3162395) (lf 3162395))) (node (node (lf 1026915284114751620) (lf 113256140750876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044291) (lf 1117019159747559526) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659625) (lf 7674584206371291693076) (lf 128108608659625) (lf 128108608659625)) (lf 3391835))) (node (node (node (lf 1384601) (lf 927836090164428844) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 8486340039101441851438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 124809469231198) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 936849888300892216) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1035940073407561804) (lf 1543675923) (lf 1543675923)) (node (lf 12013854871) (lf 918836583665762362) (lf 12013854871) (lf 12013854871)) (node (lf 65427317923927) (lf 1022435875957178438) (lf 65427317923927) (lf 65427317923927)) (node (lf 141304358756543) (lf 8117414160427787976742) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10478164998020038606868) (lf 837765192095219740) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564859) (lf 9371909871923351961676) (lf 1564859) (lf 1564859)) (node (lf 53332690018385) (lf 720658413281001486) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 1153035866567475262) (lf 3391789) (lf 3391789))) (node (node (lf 1384489) (lf 1035953265466703900) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1022424876948422668) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 7674737328758622568468) (lf 811083) (lf 811083)) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 963864884029063212) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 1022439170734014478) (lf 13893198019) (lf 13893198019)) (node (lf 1024109) (lf 1153025968278323222) (lf 1024109) (lf 1024109))) (node (node (lf 81000834017446539126980612) (lf 1116988374025961518) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 95665833902126) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510223437) (lf 846773493613166640) (lf 6510223437) (lf 6510223437)) (node (lf 2040053) (lf 999907979665588294) (lf 2040053) (lf 2040053))) (node (node (lf 10268876947) (lf 1117010364258517078) (lf 10268876947) (lf 10268876947)) (node (lf 11584825526706189451290) (lf 9371909862027747311674) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691792317210438467608) (lf 140753059471464) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211529) (lf 7674728336952530599984) (lf 3211529) (lf 3211529))) (node (node (lf 14966841487) (lf 139646432870428) (lf 14966841487) (lf 14966841487)) (node (lf 13624713411) (lf 1144027563506499662) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 8560136005003482988558) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473729) (lf 1153049061915164752) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 8412643133699505373228) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 1022408384944848918) (lf 130306155323589) (lf 130306155323589)) (node (lf 909359) (lf 8117504225823265783834) (lf 909359) (lf 909359))) (node (node (lf 9961593105863934074886) (lf 102263641604154) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318524526761) (lf 6442975284) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 855787289937690684) (lf 14430134467) (lf 14430134467)) (node (lf 136905641238745) (lf 7674593222366639472676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5972893717) (lf 1035953267547095140) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504349) (lf 1035941170838618176) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389402717) (lf 999887087602483212) (lf 8389402717) (lf 8389402717)) (node (lf 3178773) (lf 8117504242315940200504) (lf 3178773) (lf 3178773))) (node (node (lf 8338730055520019054755) (lf 126450682822684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1144039658134208608) (lf 1630279) (lf 1630279)) (node (lf 1044962122311188646) (lf 846764700808478740) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3408207))) (node (node (node (lf 79791760605869320014184452) (lf 9060483100) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 837765192095268910) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 124805711134758) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657385143260479536) (lf 999890387479543846) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 9731956877) (lf 112159112134720) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 1117010363385823284) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482261) (lf 936853182742134846) (lf 16443482261) (lf 16443482261)) (node (lf 1711436585662906428) (lf 8191237164420267802660) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 12550627467) (lf 837764092583575580) (lf 12550627467) (lf 12550627467)) (node (lf 12685099180) (lf 126452159529024) (lf 12685099180) (lf 12685099180)) (node (lf 69825498701903) (lf 8191237151226128269324) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 1153035866433257532) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 113258019799068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 138001326563388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 6936768486617095995412) (lf 136904835899561) (lf 136904835899561)) (lf 3539291))) (node (node (node (lf 1138699) (lf 1026915282100977708) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 95663954591790) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 1022413883442593828) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007251) (lf 1044936279357980728) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 963883578881130574) (lf 10403094675) (lf 10403094675)) (node (lf 101167016493206) (lf 1035930175722225722) (lf 101167016493206) (lf 101167016493206)) (node (lf 103367511432038939215151174) (lf 1022435876628267088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1148555359906676926) (lf 1153030367398641702) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12819112091) (lf 963865983540641820) (lf 12819112091) (lf 12819112091)) (node (lf 17114325179) (lf 1026932873548824652) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457348688) (lf 792721504877281294) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359023) (lf 7674737355146901635140) (lf 3359023) (lf 3359023))) (node (node (lf 7046766631) (lf 1117019159478976540) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1022438071088152588) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 1153049057888632852) (lf 1958125) (lf 1958125)) (lf 3359083))))) (node (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 139646433460252) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 1022398488803180558) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 990879889018814486) (lf 1958115) (lf 1958115))) (node (node (lf 10403029131) (lf 95666571739182) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 7896134300734210031662) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 936838889090973732) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859763) (lf 972880884343177276) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 1035941172919189582) (lf 14161207443) (lf 14161207443)) (node (lf 11511056563710483300376) (lf 8486421110491804434490) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 119311441649815) (lf 1044959922079203408) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249059064) (lf 7674674293757002055728) (lf 17249059064) (lf 17249059064))) (node (node (lf 12819112079) (lf 1144009971319816220) (lf 12819112079) (lf 12819112079)) (node (lf 35738356260921) (lf 8486466157483194499150) (lf 35738356260921) (lf 35738356260921)) (node (lf 811043) (lf 1044923084010487822) (lf 811043) (lf 811043)) (node (lf 3277113) (lf 1153035866970128452) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 837764092986343468) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140421) (lf 1022407285298987028) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 936836693758705690) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552868493) (lf 8926003252) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 102258876825652) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912791199944) (lf 1022431476434206768) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800679) (lf 1044949473497514064) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252047976952643590) (lf 125353386082400) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9224227824150620029098) (lf 8486529196882861523002) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885001) (lf 720657313635139596) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 8560226095687728234544) (lf 3178765) (lf 3178765))) (node (node (lf 999903581619536014) (lf 102261024309276) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 11953832472922519257092) (lf 1144031961552781398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074083391570215076) (lf 8191237152325639897102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260741))) (node (node (node (lf 581639) (lf 8925904924) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9371909854331165917228) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1022431474689376278) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 828752502127525924) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745222795) (lf 963872583764852794) (lf 11745222795) (lf 11745222795)) (node (lf 97318457409680) (lf 139646432968756) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832787653) (lf 972880880249536572) (lf 14832787653) (lf 14832787653)) (node (lf 141303956054201) (lf 1153018272636338212) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563877015) (lf 1144039658738401380) (lf 14563877015) (lf 14563877015)) (node (lf 35738221977645) (lf 1035945568885194816) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057741) (lf 8191093036038052151308) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326229) (lf 7969849227131725791292) (lf 3326229) (lf 3326229))) (node (node (lf 88255274378863047984037892) (lf 963882476215304220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1144050653250650208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 972865490375082004) (lf 57731273498665) (lf 57731273498665)) (lf 3342673))) (node (node (node (lf 1187973) (lf 8926494748) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 95663954493486) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 138001327063100) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958563) (lf 936845490254381104) (lf 958563) (lf 958563))) (node (node (lf 11879456909) (lf 8322023429) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 136347495694388) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098997070428668052) (lf 1022435875822960708) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1720444884563640414) (lf 1153043561404153892) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 33537051025421) (lf 94564442800156) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564735) (lf 7896134317226884448332) (lf 1564735) (lf 1564735)) (node (lf 140202699579599) (lf 1153035863212032012) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162407) (lf 8560289152679581302844) (lf 3162407) (lf 3162407))) (node (node (lf 11342766243) (lf 117656066375708) (lf 11342766243) (lf 11342766243)) (node (lf 5436416071) (lf 124805308317708) (lf 5436416071) (lf 5436416071)) (node (lf 1117020816129196200) (lf 7674692292762348781588) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3473761)))) (node (node (node (node (lf 548883) (lf 3506545) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 783720899605282860) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 1022413881966198798) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 7674638250666331865110) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 927837189676056622) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 9371873826633658515502) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092016033906830) (lf 846767996055027750) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389599349) (lf 140750106132540) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 1144027564110495822) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 7896134307331279798330) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962176150) (lf 1022439175700070488) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3293443) (lf 7674692308155511570480) (lf 3293443) (lf 3293443))) (node (node (lf 12819062935) (lf 113254932578332) (lf 12819062935) (lf 12819062935)) (node (lf 11806208975238779568176) (lf 1035941170838765646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1859747) (lf 7674593210272011567118) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 1153035867104346182) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 9371783753541599313964) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 1022424877485293588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 6936714446720102334490) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 8926265396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189365801) (lf 1026922976333217844) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912791167120) (lf 140749300326448) (lf 114912791167120) (lf 114912791167120)) (node (lf 66527500640313) (lf 140751985180760) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 136348502524000) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 1144016568390221882) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558297154291384394) (lf 720660612170072076) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3326221) (lf 1153043562209460272) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 102262903357468) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512800755716) (lf 9150621006130030886998) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798886) (lf 1153042460416114702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591))) (node (node (node (lf 1630343) (lf 9060220956) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 1144008871808598060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 1044959918186889238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 972867690203643940) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 1026922978548154426) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 1144026463994478644) (lf 3959857203) (lf 3959857203)) (node (lf 16443482329) (lf 999902478013808700) (lf 16443482329) (lf 16443482329)) (node (lf 1153058410180837560) (lf 7010609514903689986084) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12416458905) (lf 1144040758250029158) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311917) (lf 136347495694400) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810636) (lf 1153018271025725452) (lf 1810636) (lf 1810636)) (node (lf 3277079) (lf 1153029269363392572) (lf 3277079) (lf 3277079))) (node (node (lf 774711505958748292) (lf 112158508154908) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127007486189767) (lf 1117018060235931748) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032805) (lf 140748226986004) (lf 8121032805) (lf 8121032805)) (lf 3277145))) (node (node (node (lf 1253521) (lf 783720902088310828) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 1144009971319865390) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945547) (lf 124808529707088) (lf 122609573945547) (lf 122609573945547)) (node (lf 974931) (lf 846777895753318456) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 963882479369502796) (lf 14027202705) (lf 14027202705)) (node (lf 12819308695) (lf 1144040757645852724) (lf 12819308695) (lf 12819308695)) (node (lf 52232775721043) (lf 140752723673156) (lf 52232775721043) (lf 52232775721043)) (node (lf 14093884494345342271550) (lf 1153018272770555942) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 51129237020685) (lf 94566321848348) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823216705583) (lf 927853681746493516) (lf 69823216705583) (lf 69823216705583)) (node (lf 139652943757518) (lf 720657313769357326) (lf 139652943757518) (lf 139652943757518)) (node (lf 3309863) (lf 8117504245614475083838) (lf 3309863) (lf 3309863))) (node (node (lf 15503515811) (lf 136347495694364) (lf 15503515811) (lf 15503515811)) (node (lf 5973286981) (lf 1022418279878557708) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1153024868632461332) (lf 892971) (lf 892971)) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 837764092583641132) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 936826794463068174) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 8117414151631694954518) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 42334217805837) (lf 95666572099630) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155303) (lf 9371909855430677545006) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436465225) (lf 1022431475763118118) (lf 5436465225) (lf 5436465225)) (node (lf 8389566517) (lf 990899680899203140) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182728842672787832836) (lf 117656804655190) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11584834534455804051498) (lf 963872581281824826) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1777753) (lf 140752723869788) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 7674701315354766327856) (lf 3547567) (lf 3547567))) (node (node (lf 14966841499) (lf 126450682724380) (lf 14966841499) (lf 14966841499)) (node (lf 1597507) (lf 9150621001731984375886) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 7674692289463813898254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 8191345275000580702288) (lf 3350935) (lf 3350935)))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 1026915279751872556) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 1022439171136667668) (lf 112713566560397) (lf 112713566560397)) (node (lf 909415) (lf 8117414153830718210074) (lf 909415) (lf 909415))) (node (node (lf 9961448974183116652550) (lf 8926494772) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362477613) (lf 112155286831156) (lf 4362477613) (lf 4362477613)) (node (lf 1761491) (lf 1022420481854636088) (lf 1761491) (lf 1761491)) (node (lf 141303956283625) (lf 1044957170078908510) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3825410071) (lf 139646903238752) (lf 3825410071) (lf 3825410071)) (node (lf 35738222026781) (lf 963883575726948416) (lf 35738222026781) (lf 35738222026781)) (node (lf 1558297153620230170) (lf 855771899526365196) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3260687) (lf 1153024871048380472) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 117653516058652) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 1144031961553010774) (lf 13758963909) (lf 13758963909)) (node (lf 1071984270166999238) (lf 738678309751390228) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3391821))) (node (node (node (lf 598033) (lf 113258757996572) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 9371972904725949218860) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 1022424877887946778) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315726417) (lf 792724804620124198) (lf 7315726417) (lf 7315726417))) (node (node (lf 3288473613) (lf 102263507877946) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 113258019799092) (lf 12550824099) (lf 12550824099)) (node (lf 16443449493) (lf 140752723607612) (lf 16443449493) (lf 16443449493)) (node (lf 2056379) (lf 7674701308757696561188) (lf 2056379) (lf 2056379))) (node (node (lf 3959660571) (lf 139647037456508) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 125352647884864) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523620447) (lf 8560136003903971360780) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 8117504244514963456060) (lf 3375389) (lf 3375389))) (node (node (lf 1026915284316102788) (lf 1026933971449659420) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023109831) (lf 9372063008604333998182) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 8191093040436098662420) (lf 136904835915977) (lf 136904835915977)) (lf 3440987))) (node (node (node (lf 1646745) (lf 963864887183458348) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 837765196524503086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131406606508239) (lf 127558583844968) (lf 131406606508239) (lf 131406606508239)) (node (lf 679987) (lf 972878685319921720) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 1117004866700378188) (lf 1812111379) (lf 1812111379)) (node (lf 12819161239) (lf 927843783054721082) (lf 12819161239) (lf 12819161239)) (node (lf 52232775720983) (lf 1022438074980466758) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153061709118554334) (lf 1153024869840420902) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 10478164998020038606860) (lf 95661806960668) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325179) (lf 1026932871938179148) (lf 17114325179) (lf 17114325179)) (node (lf 53332555800657) (lf 1153003977508569102) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440941) (lf 1153040264614051902) (lf 3440941) (lf 3440941))) (node (node (lf 2751782949) (lf 1117018059967332380) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1022425976460066828) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 8191291198819703324692) (lf 811051) (lf 811051)) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 1026915279751774252) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893197963) (lf 1044959917650018318) (lf 13893197963) (lf 13893197963)) (node (lf 893005) (lf 1153042460952985622) (lf 893005) (lf 893005))) (node (node (lf 81000834017453136196747268) (lf 95666438111278) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384938639) (lf 1144009971320225838) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 855780692867924016) (lf 6510223433) (lf 6510223433)) (node (lf 2007269) (lf 140750777221190) (lf 2007269) (lf 2007269))) (node (node (lf 83572884127876) (lf 117656670666838) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559963) (lf 1035930175722487866) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900403601495359512) (lf 140754334580840) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3227913) (lf 1153029268558086192) (lf 3227913) (lf 3227913))) (node (node (lf 855771900466610318) (lf 102258876825628) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13624729795) (lf 1026938369496318038) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 1153024868229808142) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522881) (lf 1153042465382170712) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 8486430109994477797420) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1022413882503069718) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 1153042461221421082) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593105863866925062) (lf 918836587491065914) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524526737) (lf 125351036977204) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 882808887701962812) (lf 14430134419) (lf 14430134419)) (node (lf 136905641238713) (lf 6789194542823244169252) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5973155865) (lf 1035953267681312868) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860085) (lf 113258019799104) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321693) (lf 1044923083876270092) (lf 6510321693) (lf 6510321693)) (node (lf 3195157) (lf 8560226100085774745656) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 136347495432220) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1117019159478976608) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 855771900063236116) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3440975))) (node (node (node (lf 1187975) (lf 125353251864604) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 95661807009838) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784527) (lf 124806382223408) (lf 52232238784527) (lf 52232238784527)) (node (lf 1657385143260282928) (lf 140748629737510) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10805715087) (lf 113258623778880) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 117656066375732) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 1022438074443595838) (lf 16443285653) (lf 16443285653)) (node (lf 1711436585126035516) (lf 7674737337554715590692) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 102264984453258) (lf 94562295316508) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548474) (lf 1144040757645852736) (lf 1548474) (lf 1548474)) (node (lf 6376054863) (lf 1153029266142167052) (lf 6376054863) (lf 6376054863)) (node (lf 3227941) (lf 8117540273311982485564) (lf 3227941) (lf 3227941))) (node (node (lf 10847144904496058220550) (lf 1144027563506122780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489772093574) (lf 1022395190134030348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1117020816129425608) (lf 7674638249566820237332) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3318163))) (node (node (node (lf 1006739467) (lf 1116987274514333740) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 1026916379263500334) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 1022418281489170468) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007219) (lf 140749837697080) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 963883579015348302) (lf 12013707411) (lf 12013707411)) (node (lf 104465954029718) (lf 102262903406650) (lf 104465954029718) (lf 104465954029718)) (node (lf 103367511432038939215151126) (lf 990906273875329104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249059064) (lf 8191291208715307974694) (lf 17249059064) (lf 17249059064))) (node (node (lf 14966595739) (lf 95663954444316) (lf 14966595739) (lf 14966595739)) (node (lf 1564847) (lf 1117004866096398412) (lf 1564847) (lf 1564847)) (node (lf 1585320401457315920) (lf 828750301896310798) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457327) (lf 8191246189211708604484) (lf 3457327) (lf 3457327))) (node (node (lf 3288670245) (lf 126452159528988) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1022439170599796748) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 792721505414152214) (lf 1941731) (lf 1941731)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p31122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fba890c53d0aae4212398c04110461cc405c511f8c7e16b238fc8150e3e017287ac05d21ea071288ec7ed103a20b288dc14500f50a5e14b81f2a2331f2c3a4c8230e9133c60a78cf0a22f14f4833511588ba13e447f5113a222289c19f8a18a2230d0c1aa8aa68e7f209439f510f8e521c72886c7810fbe1ce2885c0f50245442688485530aaa155c5c55109a2122e542af8ba6a21315842b18b82a20f2d4c2b08b42a20b2f242b08ba4a207440c1b7836b1505440e552836916c94406025804d060143fe1a4834d144543f634c8813903a204c33c47cd902a1f3287dc8230e61437e86f855b0aca2e4a394c8250e5143e60cd82fc9a3f0544678c0eb00f5323601e803f1a3e32342c98cf0a1ef03b403d4aaf86960ce45574927924a249c03d50f58eba1c72879c14f21e303b40d5472180ba1c843e750ef81d643b60a781aaa1d70124155475f902a1d7a874c945128e01ea873c0e300f543967d6838ea1c7054c03d50e18a4a143a86fc5631711435e133836089ff04dc09f84fe89d70c6c86b853689c7138c33e84eaa1bb0e841cd84e0a1b718ac1a786dea1b30b6416b8418a1af1e4c3d087dca1ab1b5432586f88f9320743e447c38fd61f0a869cf8b0b263b9a868c7a10f251fde40687f6906b20d43c590cf8dd219c63388316a19b3fac41350cb8cba0ab415146018c0217f41c186fca19312d42a9852ea18f20ac3f150c5904e1eee41b87baa05f160c81750c38d4e18fc3735059878216b23f4c7e920b143062e1865ca17f086418850bd869e0ac41c950bb882e113285cc40500f51d564118754a16f1c8402e4789842e179a3b9c7df0f111c6638c8772a16b18e43e950b3a0521b9a400c6390dcd17ee40085fa8e271c4c41450b1892a197a857c2d1207140a62a2883510721c6438988270faa40a4856c5ed0dbd411e2088629208d42ae38c88270db542a620c8616a14f1b5c1bd86530df94296065848aa1470ee422647d38fd21f4c82c50a1896e143a3e9c7d30dce1c6433288270db1427e1818394a13b20dc3e950598a6614c42f89058a1371f8c2be5099893a15f284bc3d71f51425632286eca1270e4c848c82910561e6a7f2cfe50f751fa641a88390e321c4c41387d521211c5638a87e89f831b5c7e050918a6614c42f6908f8cd21b62846c23d02ba41561ba9054a1171f4c38c87e10af9422636b82d106ea0ca2843c60d2105421631590710dcd0b1e25c84bb00590b0e16380710585420e36b83770df942060988300a0ff1f4c38c88050cbd41f60988512a0f7107c20e802ca0f340dc83bc6a70c7e1ba22d8c5830b6141d62c5864d07ae16fa839c417209141c681b86dea0df0e0437c506d8b16163c0f947fd8e321ff42fd506b8bf6209c41b87fc8fb71c543ed50698c521504833c56320ca1b6441387190fa620d47ea50658ac6104c32286650cd21b9c831c4ad0a5d418641587d4a0bf08c4815c6d705a240aa20cc41b083200b2256c4ad0fa941762e185aea0b740cc41d50598cde1b9a82bc58d0b1e00b282ac6d705a20cba829c6a90aca1b9a3dcc80d0f71414632e904f905220ac403504d9f562012818c62120621974825c77d106e2012824c6332015411e41c87130faa20d438c88270a821b64334852ea08b18e43745043856e197a820c62f0c2d40fe065823706f20a9a81ec237054d40ee2c48631201540e609882faa06f408441a50358d121452819c81d0fe940c611182b305211ffe3ff85faa05f0f042d8502d81ce0b22815c375064d3f767ee86eea053151429786690db9409e2f785f90cbe0a0c235502582a60c42811c7d3204320dc413477f901a1dfa80fc38b060d0c2e185805d0f0e1c864018720a03b0b54345810705f5406e1cd83daa03300f410581b103a5405e07581aa815300e413380a88203040407f868aa02b00ec16a811ea02700ec0a5807a8b6b162c2da8616a02306c40e8500f809e0e7c20b83d888df11bc254500d8c5e178a23ec47d073e0f62805c6d70462185a804c64d082e185a803c04d041e01ea802c0fd0296047a284c5090d15400e1fd8473095d400602783ff00f53ffe75d86591d513ff613382ca9ff7162c36a868a9ff309b47f94ff781fa047a7fac4090d8a179a7f9c03901511d76412875c8f5b208c3d64ff18f161e4438c8715104e1f6c29885330cd217b43704fef881201ea7f6c655091d3fae41b878a9fd306341804fe79f9a15e27f2c8370fc112b63898838894f129c03984ac9fc704c40d44fe187a200b27efc4930af93f767e4831a9f7f160434c86271f7d3f6e29284b71fb304c4287459f8b12167a7ebc74d102a1cd27eac64508261b9c337852e9fa71b9c7e8c5f10a5d1e7e42083930e2f1c5c3cf4fcf85a21a2a7e6cfab0fc13f2e2c483b90b4d3f1634b862b06aa1b6a7dcc6d705a20c9a3c6cfc50e32209c7dc878d0e2620e437586ed0cca17ac36d4fb9863219ac7dc4fc990723f1e415878c9f8b1e2c41a83190ce21baa7e1c2cf062d3f061688237064d3efe0e185989f7b124c2bc4fbb8a2e15fa7dcc31b0bde1b6a7dbc7d30faa1c64389882710721b642f586e69f6b1cc441187c48fff20ac3ff4fb38d1e18a436d4fb18a321a947d7c693060a1ad27d6c7991f5720dc41a4fa98b16193c0f885be9f4f156420783c108cd178603780750595177e2ef80790bc1) (ReplayFast.packedGroup 6 0x47862e085b8a3bf0d5c34b86dca3bb19e441351db8ce617ea8ecc71f0e69475e3479178a3ab185413b51d381ca11428e8c0730775473e25b84e490431c5441051cd80de12c28e5c6310b4d4726167831ca38f195430b51c59f9a15ea8e1c231064d4706414857aa37f1a8434791b0a37b188c34a86d8a37708ec8dcc23d058d46de0448ff2a36b174c8b951b38c560d3c36d51b19f6e14bc2f685f10db240dc37351af8a3215ea7e9cfab1fa546b63ed8530a357145c35851a9a06e1b6a8d3c64f0b6d46960da81cea3470e6c1ec511f8a8e45e4249911f1061468632583fd081616da8cfc4b709c1030611c80c1054d46767548e9f08ba36228cdc3570dc146661d3879700b91ec63d88816a32f3abc74f84f91c15465611b82aaa3271a7429386ce90331c4c40c5191843a178a8c7c6910b8a1aca8c6c21d0bcd462e0a5811ea31308dc1935187a30214ca8b9c62f22e54616080811ea307387427c8f76a303408c370517f8e1a1cca8bec69f0b3d428e31790a2a2f714ec20890c8a21f14ec88751798a8e45de31486d8a2eb18bc34f91738772167a8b8d0230db920462498810a2df1a3c8b6c6290a8244448b3d0230db1456e3e087d8a23f1c542bc5111896a1504887c4110a5d442e10981d6a0df086c2f15059882614ba818c0df00f5409e28c86b0a03f086c2f34ffd8ca21bda3dfc7bf0f9213f27eac2230bf5121e30584869f4f0e6c1ee4cf18b8a1ac241bc031221d20ae3249026904b16248ad4823856640c240ec6ab20b1206e102901e902b158c7ea48118c823e9a237c43508dd20362c1916690170d3c88848038daa41ba3fdc04322151fc62c1911e852f013414b47ed843233c23f5c0e71ff916562c08594822b00cc08a45ad8b0616b20e3c035038d072601a81c8838b00d40e243ad806e0eb21d4c03707510e9e01b83a6875700dc1d5409d8062027204fc031013d02660188098813700c404d40a180620282091c0430245049e0218126824b010c09241218086048208cc033023102de02080b68177010405d40b9808202e205fc041017d02f602080bc83bb01140ee41df808a077a0edc04503b5078e02281e2823700cc08d43af806e0eba0f0c04503c1045e0198116878b011c1e243c7808e0f1a1e1c04707850f2e02383ca8793011c1e445af8b0616ba3bac82b0ee91ede41587b68cf320dc33c47b1906e1fc23d3c8030f4d1db6401876c8ec3200c3b0472d90061cb239bc8030e6d1e8640187b08ed720543b5474d902a1d323a0c8150e811dee3d0877a8eb31fac3ac45fb901a17ea3efc80d10151f4640e881a8f0720743c147ab903a1fb23cbc7970f551f1e3cb87fa8f6b1e5c3e847a58f2e1f1a3cac7970f691e063ef87948edf1f7c3c047678fbe1dba3b1c7df0ec51c36412870c8e4b20943d2470b90461c2a391c8230ecd19e6408867880bb1c9402e471d8e46017238dc71d00b91c4638d805c80231c44008470f8e1e0042386c70d00213f761b7864702ae08a47ee505d8c6e160c82e47d590561f5429b45978b02165a2ccc5810b3145960279164a29b16348a640a981ce02a280dc04f203540fe32a903ea0a71914829447d809e11f2808c20b2021401601d90049fef00ec7fb4ff5843a3fd27fcc0871ff107ce02681f287bb013c1ee43e1809e0f821edc04f07b50f6602783d887bf013c1ef46fb8daa1bea37cc6d50df11bde36a86f68dfb1b5437e41d1807a0742197c6d7065d02be01c80ae815700e405541bd8b1e06f21d1c58d0745047e01d811e819b012406645bf8b1616fa056c039015902c601c80b08b4316242d045a58b1216922dec58b0b7916ee2c585ba8b73162c2dc45b78b1616da0e7c03d039d075e01e81d683a700f40e941d5807a07521ddc03f07750c9e36b832686531b5c194432b8dae0caa196c6d70659168e2c485a28b4f16242d3401f807a007a836c04d20d9352612482451a911c2e38580109427284c54182b31471284e15a82b7142545ae1ee858d07421a2a8b4c68b021a43e225ec4bd097e00b287cc6110c1e024c82b4f53a1f20be277acf530b563bd28b3c63f0b5d45961cf83daa2c719ec36551618c4e070c127515f85a20dd48405155a2aa45760278512a2b7163c30881d304e94566207849308d5455e35386a917613be66d082871df1451e18791469d2f3a5c2c98e50a2ab144c28783a107b5454e25b84e6a2a3107c0648092a29f05440d5514d87fa100c1d1514b8d3a131c3455149882e122a8a3c30d00f545165ae83c11691450e7298dcb05be39ea896cdc51ade11746e1401f80c6007c0e950c7861e04a417d47938f261e84896478b84520dbc3c54829a18e20a23c5c64710690c2e09d830a8e331c643c551418d2a188c36d4779901a1de289fced51bde0b7c79b513d82c2314289dc3c119f13eb67d683909f8708a47e151399b9e05846a051379b9e35040b08e2ca04312d42b08530906b1b6c81088349e8b3d147a447c1901a1f027a2c5931e8944d62b086e6a2671e6c1c951319a6a0584712512f8d3a1b32855d0ab0f1541e683c86daa257070c895512d908241da895c6990b02189c1588223068e165c12787778fda20743bb477d906e1df2887c05d221e0282894cfeb0f31449e01d803f09ce13a428b85390af11fd63fa881d0f7d449616882f8a247149428647ef901a)) (q (ReplayFast.packedGroup 6 0x4c8a98dd3250aa24c6a992c97f0bea12cc970932512f6261430e93298a7a4c9e36c902320b14c964b9931f130d4c8e25b897ca63f19442b69082a63725cc8418986a62746cc82792fc8beb261430e931b12fa25cc4c385f512fe12d497085530a7a1b64413909d0a62055490c45f5866225cc4c389850c3a4c6c4be84b525c21b5c36d882d104e42744bf85530a7a4be48bd852f0a6225ec4bc840d0bea0554328931f2626204c166868b0c220ddc197531f8cf641241b2531b92e6261c2b58973130e0ddc97086fd263619444bd897f130a104c2aa84990a7a187436c882f10621f0438a8467263e15e2990c5ad0d624c7e1de85170a194c4e355931313014c767338e91071639d298dc6350df94c6641787df0cb54c5e32d904f0db14c561eb850ca26b1aa489a497392e625fa989c58b1f9d4c46248930f8b82196a986c5cf0d61260e16d859692e725cc35389810d5225f4350930d130525ce31c85570dce20e4389897313094c362c5930b8d3a4c2625b8fcea013162c80453079f56430a7e5c69f1f9541f62b4907ca5d320147d592e8a60b15b437e53038d664c063e88808a5ff0adc12752fd8c420adc32e52fb842e075a930c63906d64982970d2e113094be629e905925ef1f6c41886dea5eb408c2984ffd8ada3ff2979d129071d4bc61c186fca5df089c18b52cb8c724b2a976c5c122e94bae1c192baa5d318e4973c6a12597155c37351b98d124b2c8dc832ca4474b9441e4a818a8a187436f91df06a2297a4b9c61d12e6488c2a586df0db20d443478a80a5c7494c41d52238c3a488c347853d0db1488e4b98982a2e712dc2954a619f561ba24b9c97322f2199452ec6390aae411c37345db8c5e113422a859f01d217742ed807a92e7298430e86390aae14f43e986d90d2e29740ab897294c3187431c869d25c60cc497386d90cca1a5434b8a6914c2221c44291b5077245cc31785dd14d6169c2e0855720ce1f4c3738a6302aa20f420b92cb0fee1f7c0e785ad0cb608c481d83bd09220cb422b868905b2029491152e78a9625cc9448976a5cb1f7c32e52e38dbe1b6c2a592e18d2e25ca96fc697067e1b6a7e6cfcd0dcd413682686e6a5bb413432d4107894e12c4071848e820b041408386bd8d7a1a2a96dc16924d94b6616f81c4a5af041c082868aa5ab105c32a91f48e771e5439d52d38c9e0a8a968d2c50e214b3e07a811888af17f43058450889f115c301844ea59b112c21c8616a5970b5c11d832ca5931d8c3d4429f853e47d2963c5ab03b94b163a48120a58700c406c8710a583181430a8452a57f102425852bd8d8a0c42246c7950ea5121e243848ca577192c37e52b9a3ea0b2a95bc3a70f2e1cba95ac5e7256701d429552b181de12c2957c06f0a554ab622184b0a55703a4257521580ea4852954c121001a076a953c2c90432086c36952a587fe0f7a951c15125364a8603981aaa53f17f43058452a53b15d479451f58c6647d294dc1510a552ebe2e18baea53301dc0d552978aa6155454352958cb23e92949c07900e212ba398c0830e614a4607582c900ea06aa947c3830df54a36072914ea0a31874828528b81de12bc03c82c8a513187434b834b0db540d6098903521014a1e32781f10b714a161ca865d0fbe1e72941c6030c2a09ca940c201006a010c09b90b6a4ff130c269868a82130424043832102bd49f6084868aa4f703d408b5279822e489c3fd5277836a074a93ac2eb0d1549ce90b8116a4e303dc0b08116a4df021c055475b83be1c8c3ad526d80fe02e404d87338e521cca935c06f095149a616a802ca4cf1ca404d5245a48a1cd2867cfab1fd6433a932c79b0f323f1c7d590cea4c71a1c17e5261a4c217ec3c7883d219d4986336867524bf1ba492ecfc9062d3f8625e92410a1a04b47f0525b8426074a828d0510db1489683d9224a4b308540e852578a8215144e450b9807e42e2007d0b700ba1d3c3ca8123001e0f0a92acac514720cec57f52538fa21aca8dfc561237d19e633c8816a4a344742ca524f868a0d4457e524d81f20482925c0d31ccd492604180b8a48f03546be52458e9a0482921c1af03bd490625e850ea47f1a242874fa787f23e9a91ec7d1107548ee0d781c4a227098c0e84341866a0d044c54a27944e0ccc19d833d12bd289e889895d0692289a889c353068e267a5cfcbad0aae2e7a50bd11310160ce41a58a16a4730d3c4c5523786ae0d2c4af439186920e4291ac359246718ac36f52318c221a2a7e7c6d71f9d48be118832aa45b0b44909522ba06e1b72818d031054d48a607280b0a44f1cfc3a552258c9a185a911c3a30059488606e80b0a43f0b4417d521d8d1e1b72902c2d106ee4814903521b8656183437c521985a20ddc19452178e5a1d0a18cc2cf06660c6290ac06f0591484e1b98237065d483e85b920ea4231f9c2be520f8f9e147a906c1f10601482e3378fd0a41307d42e385e318ed481e1bb86f8a40b183419752038c9a0f5c2db520183861a642cb51ff867e3f0a8fec6470dd9200e3298802a3f71a8c40951f985a607ca8fbc22d054d47d61168616a3e7104c324846ca3e30c8434551ef86a23a3a8f6c69722f1479634b862b23c947ae042802ca3d318ac36c519b8d2e466a8f3c62b06b2093a8c0c62923013ede7db87e8a3cb0d543704fd58c923f528f1c23d0655) (ReplayFast.packedGroup 6 0x183430a848ea92b4ac47e585e8a9270b7c08d549181d2110c937548f885a49b2a46c7430231522e2fe860d04e55226076914ea90f038c06640ad81d202b27f7c21b1fdd5216048808f0c2d520e07684b0a9030244210544f81d2513aa3fc459249112a607184a8a1ef050c87b547d86960c148a08819231d10be207842ea8f70adc8d99479a09e197aa3bc2b50cb951d62c6858b0d0a1434a39c3fb07b54abe92480f924890aa603992ae85430aa430682a0a8e318f414a546f8ba64a1aa36c56b1705516ea2d844ca8d720bc3f78598a8d319fc17d546781ca51960438ff2a8c7187496f54618d1e4c8aa2fc0a528bb08cc04950dfa1be2f22a2dc6331fe6113aa12c1c31d814f5e07a93d6a4fb0fb41cc845b284949ee09a927a95bb1abc16f8adc815b10fc056410b821649f2a2cc42b02de515e03f94569f9718bc7e541e1851e07829abc07526ad515e068809aa8ab06bc0ed545387fa01eaa28c08328211b0621592da82031b04080544f887e02aa9dfc0e9277d07862d581e08d731ae496b543188be02e295bc429256e50c213dc74f024109c6138860504f551362768122a897048c24683c6a89349149f2544782a211eaa22c2d50d15510e1ff83dca883102c295543f8d3e074aa1ec1cf268a074aa1dc0e52873111c055543781ca02aaa1ac0e51fe550ce21f84a8a8630364214809a8acf159c9ff542f843a01ea9f5c7730ea14f5e09a93eb27ad50b6068842908be49b2a15c07f01a202e2179c2f30d1550a61fe83d8a84f021406e80aaa84b13ec1e15423842e4002a10c4070a55005600a801d00f5507e009801b00f50e761ce83baa83b047c34e8100a333011c1cc9198a83717841169214a83308742f254178216057a045c0890116185aa0ac59d0775504e14780b6a683082c9a0541188ba02e2a07c287016d4f3601993cca81b00cc09e83f32799502e4d48995067e27e2a04c3990b560f12a03c07f08520272a02c0dd1fe511ee01c80e500f511c6238847b0c2d500e20384b0a8030f941cc83c3074e1c943d753ff8ca21bf29fec33306d23f0a9fdc68f0db5433e1b58227219d4fe627c812284ab03dc16f8114849b09342f782548b37166c80c53f7835e1d9c3b98763038a076c1588306a7eb01141f585ab0e3a4fce3b381dea7e30f7c1f08073004a03329f7c4b70a4a1a7427353ed826a03d40b29278a7d7489c08b40038f4242dc00183c289070fe424191a2a7d31aec1884fef81de3fba9f3c29903e6008c06653e5810602da9f1c27304f2039c05553df811a415a65bc61127bd30a6024805f05560b22613cc2718fe32dc1708c28a7c30f8c95693bca7bf09e49e38276a7bb1a1433d83a509cd4f6e16e813b02294f6609a93d781ea04829eac687060244049e9c12b21f14f46343818703020c029ded3bd19da0fb468353cf85c248ea9e6d0b70e86045a9e5c03d007209e29e3c589278d4f2603b92a0975f1a1c17c4bab8b12162c5d78baaa78f163c92d53c581d6320e0a481aa985b06241554c27990630b416d8c2699070b7416f8c82a78742dc3c38308a78303940d553bf888602aa9dec3f507e2339287ac1af21e94eee9b792ad080e139a9dcc033006e30ba9dbc01b00be02aa9dac08501994e2663b938918dd212e1fe884aa76731c463a857518dd4ec63a78122a75f4dd468e53ad80e201bc18853ab80ee01e418853a98cb232aa9bac5890b164dd29acc06726b14e9e0be817905f54e9609191190a394dd69ba89f58b92173c4fa53a381a242da9a1c14126854e862c4858f26d54e7e2e485890b162ee62e78bb8a73b1ab49c5539b8d0a19ec27053998b2631aa9cbd01924c54e56023804318894e4e010811ea7231a142c5858d0a22143c23983daa71f0314245538d8d0e162c2c781f307020bea9c5c5890b16177a9c4c65918bd4e1e2c4858f042e074a9c2c553270712d4298538180ce01c407480ef1049212e2c5858d0a060f72423c847109601ea9bfc43b26fb10041dd535d80764d729bdc1ab00ea050c9bcc6870b16163c17d82fd06fe07ca9bbc68707060bea9bac5890b1627de4fb85c313f94dce2b6856b080e4abc257405d80ba1e5c1d75371a6ca16242c589970b8626529b7c40126db03a421f84b08f270dbc3c98fc2a55b03a4956513b82a601ec10c821504e924ae303860f0d0a162c0258049009e24ac28a848f122e44ec481536b842a074a9b4c6e322114d9e2c4858b23214d966308c5b05be30929b1c5890b16178a626ccf91a1e13e4626536187061be29afc6850cf613929aec0fd010e415a9adc5890b1601dc03a85e2a6b301c407580e510494d5e03881aaa6ab104c299513b8aca44ea9a9c40926a303bc25753058ca24c129a7d12907254d3631c86a10dd14d2e2b08557162d1c86390851ca69317f430282a6a68f40649a093458c62167a9a1c0fb023d4d060d881cea67f039c7f9533d83a6406410b85b8a6770b5c11d8326a673052408f4e2f8b4e085c2cf4dd39c5e350c0b08dd2a66f18cc13c5335829a3fda999c0e701de11428e9c0ed23a54cc607284529f9b3f342bd532f809601240d4532d81d6453a995c4b50a6d4ca629286caa64b139c22384e492e71aa425a8972a30344442a09180a64746a4373531b896a4ca24b9c53d236120762c1881c8beb4c6c99285f512e6261c328897b0abe))) (q (q (ReplayFast.packedGroup 6 0x56ce40e8bc0ab63192420787fcaa97104caa555af8c1a09da2d8c63f0b6156b67e0933b03e556ae41891deab5308a418e55a78e12435296fc63103a5477616791dd25bd569630d85faa7cf08349f355a196f212545c94acbab422b2aad1c1b50d1549a616992688f1b0dac3c655a1892a2b4aacbc7090df556561b6959492cf565c4b3559f906245da4b3ca4d06a2259a7f1c37f1fc5567606582a0ab370d4419b8b22ab330394876557faafe2ba41a489f0ab2f0d3c1a689f0a087188482155958c8e1ba2ac9c37f29b5564631c861d23510e461828390ab1f2984413558d86a21b72ac5d58106a2269a539c36d14e556260d381a3011a0332915c64706da0d4491586e8ab0f01fc068809cab0b0dac1b48a9e8583083416055838ad61beaac0c333066e264aabfc3510696264aaacd559065d55f61918616aaf710d430b546d8ada51b2abcc41708a155de1c195758ad61bf2507c2b7056a283aab9c19f0dea0682ab8d4c312c555be1c29304aa53178480b5485a90a54a2697c16d1a5d55b632585b6aa030ad4a8055178ca6545aab5c7df0fcd55a615a9568aa2f15aca8b55698c7a197aab3c03f007a169aab2c5512a31558e15a863d20fd558602f802c897f160c32084130bf504be09784bf021947ee2c191faaabf0b441ba905502ba44040ad9056aabb051485f46759fd619d2aadd055211255661188364aaaf0dfc86555558c9a16da33ac5f70cea0c5aaa8c5c12aa1554e1b2832aaaa30c0c36843a98b260ea2aa7c69b29c9553611b83790655296652b85c314b1552e32485faaa93013402785beaa8f185413a45a38b4622623b6c1db0eda1d3aa85c6372a1555160df81bcaa873e9c24255418c6e172435185ae8b4718c42d1553f8b921a8c359553d8c5e168aa9dc3511355421e1689086aa731724a3b54ef86ee53baa9bc231297d535616994d4885f1254217553586fe483218dc36904520c6aa99c5830c8217ea1d9c02b07665392a98c5f9063554be043815eaa5b07c417c552b871a3a32a94c10b02bd549e1b48f0ca3c31dfc3ef82910cba07648f0552583b25302a91c1d906060be2387c7630e1d548632585b8aa3f180c30a8278aa3b0adc1c9551b807a00e413855198ca6545e1c086fcaa2b1e6c7e3831a96fb187c30d8b7ca4cf499c38d551386623f02a88c2190581543e0b6816f1d1154362098536a16318ec858550b8b921972a84c5cf17a9421e1bb9087065d541e21b84490c2d54162088534aa07039c0584e698bfa182c2264e239c4639a2a80c63d0cb93f061b98fc09c4736e40b28e22942b0adc50a54ff809e0f540165425868e5092a7ec20f03e553ee2e18bd8a9f301cc8aa52d383e24b4aa7bc21b059553d62e48bcc812302440438452a9e7012c02481a6a9e303bc1654a15856a2852a77cfb90c1a1bf2a76c6a30c6e17242d787b10d6553ae3108250a9d318c413085a10b4e101480f54e78bda14d2a72c5a71c5e073a852c6552149418e89a84b50ac2418aa71c087015d538697e94df8ffa2012a6ec7ef0fbe165c122865ca9b707c494382f90b820c0c35954d98b821972911c2b52445535e0628486a9ab08d40f681bca9a7188c34a8596a8ef18f4a3b54d183de06f2a67d2e3269953369d5821d0bd1488e31c861b269a173c91154cb868e0ac41119160a993481c30694bea197193c94381f10b82432aa5ec8270be652f2a63c2311f7153167d4928707fe0f62860c2b52181190e32185c328ed496e319933724b609da3cfc647056a1e7c3765187882215048c35303a60619723bdc35504460acc7e291610ef620ca8d4d1a90dd152c696f90cd23fd4bbe167833b25dd176e34d85daa44b162c9124001808600027f0c5691fc1525610d9494a7ef08049fb519987ca46629fac1fd27e930a60318c28a5f3155497c516b809e45aaa4ec3f72939523e068948ea8f71874a3d54778c3a51da867c335219d07860fe81e0a88b41b4a2254618d425182360c0d50d81503e041940ea5b7034496d52b588164ad2412c5ff1049208e31e88228a430fdc29054938276524a87bc04b21ed095609d8254a8a30354a28541181aa5042a04c3f128114fe609c93f8a80f0354a0353cf83ee4f3a9f3c0e127cd49b6068926ca58f07f496352d984024b621a0c33b0681495e29e9256a46f0d5491b518f8d46463aa50c0e72961517e10b94a0a82b106ca2f5381880a505291dc1f724754d662ff9358a49717fc9c04cb78bfe32da40ec6411039444e1099112a48f035492551b581b6491a4bac69b23692036353880c8ff704d43fd47f18d4e1fc214bc20d052d1fae10c87ea8beb17d44ba5405810a50129dac0dd2769530e1c19304a3470fe48d1501b87f2406a808c03d2021530632a80cb05554bce19982b525e552fe1bb8fb8a5e70da497993fca97b3fac18b54bb82ae14caa5cc22d054552de25686eea96b17ac2f7925ea96715ac95d50e38432438aa58c21304c60b2a388c3f301b61c42964c0e90161137e34f85a489970fc42c980ab1fe6108c11f83af259252aa007c3fb08e60f7a001c4cb09be1a2a000c00f000600049d854af80f201cc16454ad808604e438f54ab83fa164ca54c1af038d529e34d85a0a94b117c05e54a38c06122aa50c59d03a5527e0b28116a93b0824a4dc13f0e3d148609f86af0a4152660739464a92f) (ReplayFast.packedGroup 6 0x191c3548bbf1536425c5d142c1a3620b02a73c1f1298152f67d5909d096a1584aec9134a05f190481742c1a97a2d3c1b38815149609f41b682b1178e0b44573834723620ca4a77817f03220bec18093ad0582398a8d8c81506c9419e3549322925f12d42b086a9236124b610882fe902b2f144f78ae706ae1a5c11886d7125e24b41ba9055169e05542a286dd104e42747d59665178e1c0c810881517462e4483381e91535419e2a286dd104e4274915836d0cde539c8335665a986565c5c8855126a941e6b0694c31721419e5e289ef0a8a419c5c890791ef22efc2a786332011598e7d59044acc3021c01655cf8a8a27baa5ecfc1153552d633b866f0cd20ce41b594b52b9e52f436d55f3abe626c41a88b2ea71f12949c7523b80e606acac450cda19a57d23adc1af0eb648eab2fc04521e942468d990912179409e3529026acbb0ffc1ed53218d464c82b2dc34513855946b28857cacb33c7c2c98ec6acaf038414c82c0903320649fd56558b9e18f41599050aca70ef4ab65651905246f2aeac64d07ae57540c6848eac9f0cc48a051a986720dac8d4564d8c721a84417882d104e1f7c3e88fab0cba1acc1c5934cac970e1c8a0564984a6035c12756478afa094606d80d904a1564e346867f2b253f4e84e8fd2ac8b1a84ae1923d2619590e2a581570aae1fa28fec36d23f9590635489e4ac7f40dc376563d86de1bb2338c6ed0dd617cc338447f8c2a11fc1554f458452552a767cf451d9d58ee2b19094ac731d843c356378bbe3e92b1ac34f137d58ce31c86ecac63170c40e4faf9f5e45dab17c2b506720da48499140ac5b188c993562b87064352b14c4992ad15636811958cac4f04c4aea552d8cfe54b2b11c047008a16c2b10d0b70f0e0c1aadbc6450ac61b9aa5bc561296e408258fc413163d4b8e35092e32b8554ee41787df28ed2f3e2e485c3179d51c634e86cea85f1944242524f890a459e1fe83dca29318a429d866f0cca459c8874fafa09e55a2596c409285d2cae18286930d652c7e3229062963314647d74a758ab626ae35488008f3f0db43cf43cd96562c7c53a8b2d079a2c644d5924f16271aa42ad8b078c7242ca57ec4990c3a15e441486d894eb29d45954ab18706565a53acafd16262c7c1e68b190c3a54ec9478ab106ce0e143798a75056a56dc41788270efe1f7c84e9569093a2c1c8a480b328e217e486455b78c3a588a589c53d163d2ac630e86fd27fe194c5898a7509322ac2a9dcb1f079a2c642b68b13096a54ec97c52ed8a8a583283ec55f22d92c9e35086e6879b2c7c59583cd164e2cb47e6c53d16532ca47ddc827213a3eac40a4b29a0ca57322d0c69f0b410f4629e91bc879b2c4ca618b2d163e04c42b49621096e143c4d585170a4a2ca435085570a7e3f320f4c1310ad21954065837f1fc6069c68183d103da07a47dd924120fa143c04783cd0d120a9c3f682fa9f77054403d83fd080e121a1e8c37f0ad240d484094c107a208e49344d038196195407680eb2b6d2c9e2b5838327fe2c4c58f8b27160e129c30f840f0ad64ffc58984992a2e29d4b108afd2ad220143dd85551ee2340c235828d0ff92c9e2b593ff16262c7c24c951714ea58847dd861b164e26ac57e853f0aaa0ad42be87e70fbe4bb43304fbb8ad64ffc5898b1f0932545c53a96210826155457e9569100a203c3dd871508ce0ef425b8fbb0a19589694f84cd08ad2ac6ab488070e262ac28a4c4910932452458950e1896e4382b11d53b0dbd2ac69448ab0ac4318e431e8b2d2a2e29d2b0fc023004e057ab0ec0cb091143d60fb90f4a5531d343b592a8ac3701fc05b561984ce5262b0bc0e105915856201803f00920384871561382923fdab08c0e70595583e10682aaa38f08dc8e3559f8fb6567ab06c4b50abe4162a69d4d3223a46f2b05c1570a7e15549aa56098fbe1e3aaafc0f527990ea61f883a8876718bc1d9522386da488aa52c0d52949503e069940e92e7155c4b945b18d4e16c2a68c6112abd2df630e8b7ca6d70b4ca6852018c4e4802968c1b526d52a8602292d0951b2a5455083c11519581eac480e1034d34f67588dcb02de34f2b02c33d10270cdc56345f78fae1f7440990d10bee0c72b01c5cf2bf558060658fecabff1f7cafd53018c36173c98693012bf557f63f18578abf718ec24c865aabf3173c4fd55f785662862afac229062d42c630f90b0abe70cdc19c8a06abe3447436c55ef866e0ccc4cd55ed87360eea9a2c69f268957ae3a0927a985b062c61655e98932197aaf3c6390cb53f7e2ae8fdeabcb1a7c8ba83b90b8246ac27053a582724e9224dc49b08cd578e0d8945eabc3182c22a53158ad24c52986c69126192dae24c849d16d52b2624e8ac88e1f1c3c0e355df874a13a2aeec1571381576e32a91f68f2314642bc46efa1a221043c887db096a158437795d98be214daaebc5c9103954162a195049f7b15747de55d587ae1452132c22d0549095e12b82650c2d574e1de8466aba30d144dc55cfa96a46a2ae5c5fd2b95573630e86d8ab974a7c22a8401095d572610c9012ab8f012c024819eab8b17242d655c38d422002ae0d021095b12b489a55bf8c7244d2aded01905fd1dde3bb9160a86f021ca1b55bb86de4d32adcc4bd0a21497e1b786470452497aadbd0a50c2a0a9aadac2390555548eaa095232a7d)) (q (ReplayFast.packedGroup 6 0x56b419888d929a20c0c4e18b5f16ca151436e882d0fa2463c5ac84b70d3e3f3a5cbc23d0d6a16c41ba915f215e083c7c9813116c60c449d5931f0ad6054c8aa46b591b2534434693088b631ad48af8375215e083c7c981d9026212dc812850f0a2215441de85b096b7101c87346b586ea457c857820f2b5a0cc411e8f93060604c45ad8b5d0d4218e430e867128c220b42a887d10d6a1fa628b90a08737494c416423d9f262364a68915f06ea42bc107830303b20b4488081310dae3f4403b806f029e054c0a5812f02aa05740ad91bf2b5a443c1988323096e0e6c27384e30a22143c1b287030d1a1a7c29c854f077a15442b494190c66459430b90030c6a08f42d88b972b864b8c41c85cf20c21fa45e54b9797aa2ca45cb45b1a186416c2d8423d847a2f6c5eb8bd10c3a3ffc678423da9da2f345ec861d1ffe173c942412f86ea42bc0a5815311b2457c10782d1220204c41978f3f025e08f48df51c582de35028dfc1ef29fe56e2887d31f0ad645527e8d15f06ea42bc1078f9306213ef61b682b51e353e4e46c94d126153dce7948ee3048e359a79fd213047607ca780d559065136ae2fe94a299e3170c9424b2786ea42bc16890c702624c7ca8b94b30ad6560c363923b22a9236e1b28fc091b30dd48af90af041e01a4188803b007e4fba468c6310ba6529a466c3390dbd231625a91be918318a434785c9263245da2ddc5bb119922f66d584651f1d22267cd8f9308ba36c22ddc8d90b76013c02488bd118222242ab855511b623143288417091d222645e88c10a7a16ec02780490a2e23444628487082e124424785790ca219343f0888911b5234629e85bb0a2e234424c857891a3104c027804b0fc6418482c90c90966145446448bd8b76013c0248517117a121c4628555092616f245ec5bb0a2e12442de8553119212dcaa245bd8a7a2294afe45bb8a2e23342de88c511b216ec460853d0aa222943f1849d0af122968308713221e19a485e45bb8a7a15440278049082e18744528489092215e43f387e30fbe418438986d90cd23f442dd48a58a7a1544328864d11b60f348e290c28b77013c02680490912124432d85c122ea16eca6788d091134c1c1e645bd919a154428b85bd11b222f433486650a4a126446488890af21f943f087c91f5613f482983c1114923562bc87e320c2583245ec8cd0aa2145c57e888991122332452c8db27f60f322dec8d50b7a1a4c45245bd80c2019429585bd0ad6236a2dec5bd11aa23342a885170d42191441d883f0fa21c5435885c122ea23047de8549109916f622c805f00ca12bc46888cd0aa2145c46c86950b7a235445e882d104e1f447d5864511b64fec1e686a319e119163228b26917b23448de88898a9621322dec8d111b2188c2c088cd0aa2013c02680490c76126445e88db1e7e0f342de85bf0b821b0c32795fb1b563e3c7808889100e118414587fe9e7f188c86185c32bfe20f245ec8cd09322364468862300c601949fd83cd0bc6170cafd8f9d100e1bd436387131ee622f4b258f3ea99f170c1e653fb8c965522981d0a520f25802972c68f0c3a18e435093fb25ca0e1c1c49302a5cb4fec347861d0c721a849a694cf107a0e3497253fb8c3a1a3cb2693faab1f0d5c3385423807a508aaabc119001a0722aa2c04b009e1452a88c1d92a8954368bf80b8a9c310ac240c45f24d90e6e25b850f0d16144434f901b07360d941af83bb090241caa29c04f28a5532e9d690ec861720e47e3883b0f0620f43bc87ef0c4e089c167833b25de1a640e19201049e0b94b2482e706d616641f8820706151c669fe87192995497697c92358ce6552a41ac647106947260aa95c0a17b15048bb50ab85f2063c17e5095896a543283cc3fb07b940be355902ea0d707bc2df4c9f896e589a5e3c41f0192123a377c36b0ac21aa425a833702ae14dc3779530978b055c8e4477f8efe2f125dfc5812b492e8e1c1958297230da478d4b4f8c4253823bfd5cf0efd19d636d882f104e19d47a24b218b02188c83591408eff0a443bf8ba30ad62ac2573d0ab06391dfe3bf87db20f12a6e07492be94974ff4b04950093df162c2c485e48f171fbc9004291978e0a44590861d0c721e2c525822706862d3c1b58835906a27bc335925c93df1ba433288348f172f1c30e829116422b9ca31833f0d2e20bc413878b0fbe3eac54d822d169e18e430e829116420dac83b9557177d205686a81f28eff2f1441882911642518c57346718c3a1b6a16bc7db107e1f7486882c186d619c2158c21703a108ee16b823b065d0a46148909524590a465e28a9b05222f1c40a8a4b169e0b04530429186fa2a6c4f7881514962d3c158822305820a4418193ad298654445c88c9f071e1e74310954a85230df454d89ef102a292c5a782b104460b0416894c317220be432481d905221dfc3ce839293df20545258b4f069a27ba530c647217a42443cc866514c146c63838e6ca12b42545e3837d178a27bc5a79095178e055440a8a4b0a8a565c2a890db104e42742988533096a104ca365095a12a27bc2b08ba30ac62e442a886e3058220545258bc506b215148d886ff1ef20c7c7b251b1978a0b0440a854f082e12dcaea8bbf0c7e1a9cac789ef246a292a84ac9ef212a15145e250958582425441c906102aa1fa45e25095a12a1bb437590c31722) (q (ReplayFast.packedGroup 6 0x1a142c5858d029206ac03980df041e304c2458c5708be0f6c0bc8ce30a2a310c27d8b8284ab33946758005185e15d412a420f800a30bc6728ceb007605542688ce71092083c3e590fb0e923214621804b01f62d6482b808500fa304c06a9430990b03e4b34812296b300ec02580fb030243e2424c005185e04e49a18c4284ab1344673420f99ca33ac0028c2f07e61474b34820f01f6310a107cceb000a30bc01d86070c1e162c2c684ed2cd213cc6218ce300960f845ac9056800b31ac0028bf501ca4dea002c20f04aa00140b08c5718d61a1c9d34255841e32e4102820119424f1c642400599b633941078cb90276001462180f510922fd4660811504aa036c6588ca09983083c65c85890b1e0b7c16e8c85198209b40ea4849800a310c07a8cdb19ca083c65c813b0b12036412a811505be4e5c642425581ea010c672820f197204ec019858b0b1a1cf43a18749216e0f8c1f38ce3289a0f72002ccdb19ca083c65c813b0066162c87788490f0e1d0c87980051826010438d875d04aa321416f8115001a07244cb8309273a592a648c58f0b1a00e4b30425599b633949e38ca1270e1964676400599b6339487988490e8643bc025820f197204ec01985890b1e47646508005190a00f48578c5701ee045416e9019270e07546608c9119da08fc136965d17ea1ca4677400590921d0c8ec8ca119b6339487990ef0096083c65c813b00660b7c12a811518ae001400690af0e3600e43ae8bf5048e07128ecc20f19724f1c6428255031a315a879c0d518260604635484999b633943b0884901b603549de8ca11826324414cc20d053241b2424c03319b63394877820f197204ec85b80451922083c65c85892032321416f8848a1df0f8c1f983e72c12339a677c08101ae026266dcc6b01da4dea107cc6b21e631ac87690ef1942083c6488cef19b61d749de87290d0e039406f8bf51826496403f809902c253b462b4cef841e32448778ca103f2336c3ae93bd008a33bc019817d18ae060c0c38c43182604d48ec940ea4b316242c7823f048e496464250efa1de31aa9decce50b12163c06d80d501b232846098bf52b9e444caff8cc1190a08fc9e7420f99de3394107906d277a036c06a8ca10532304a677c3e319dd4ef69de82f1188604d4b2d80332c2f42dca0cc74f27b14ef6107906d04fa16242c796670e9e1cdc9de8ca10532304cb0d80bd17ea116422e911319c63214929820319d94ef60ff961699b71d2cb338cda979b08743648bcc99df16242c58ce507e64ef467386c92831336e64887692cca0bbc6778ced03fa336c0ed81af2c2f4e846424cdb99b609f414782851826328410c9616accb1d2cb32566989da162c2c684f709f6339c8b38ce2accf0bc4b32d3d91885597602281fd0e35596e022804319220bc46214cef8b12162c67786c50bbd593618496390389592e2e28cecac13141c6715601826e4abaaffc085267d573e04280a8a2bf181c308915f2945413e32e904f0ce143aeae7804d0c0e18441bc90eb2b9f1a1cae755fd8076163c2c6808d01fa00b2a7bd28529ed41f683e8357067a2cba83eca07067e26c2542c69520f9285650a8a84abe3170c5de55d9abb233caaead5d518d94dfe2c4858d26fd576668385ab192d575662e85ab18ed51ae311869528d646f2ae7d24b242556e610c94f0991734746778593191556b65eb8c76a497056c0ae905694b757cc580965b16c928be9258a5b12e20d14517524ba4962cbc1ac89b0a4970d0c92555a581ce507c7f9537ba1da4deaab0cbf508563392a7fc5890b160874a7f5559a64a0eeaa7fc4050bc953ee5f38c5f048e316aa7ac58f0b1a019cab054ed82f20c0240cc8190d654ea610881f2a73348043d5882d1f8944f689e8c24a4c70834836524b866a2d9263ec201040a31f27e8c43f07753456342867b09d1141e2c5858d0a0e0f72658c6870b16163c17d829724c52f5e9cc8c5a97a353ec5e94b598192122a2cad5f10b292bbe9a1850e85cb0b3c19f82e4928f1c144a34a59a75234524a3cbd71fa22d645eb8d1d17a20c348b1894714b20adc65882cb01d631e24a3c58915de2f444a389452496149c8a3524ba6b231e2577cbd12742322c30785890bfe162c2c685c30b26253c4a68aef19de070c20184cd077629648a3924b014e114a5accbd716b234747e8d28521da31e25ebc68717ae1c147e854cf991632c41238c02a947084483653df8d0a1a1c340867b030605f48b45309a50a4c1e9ad81aaa50b16242c58cf180e633c2929c58b0b1a59725e8c58b17a129662c4858b14b12d662c4858b16b2170c5af4a85950a0acc51d4bd78e0a162c33d86cd1a3a2f465e885cf0b862f5a5e8c5890b1653d45e8523b8e0a1b328e2cc6518c20e3462f51bf8b12163c130918f842607428b2d06d0c0e18441bf937903020a9a8afc2f7054d3f4663c8fd105f2060c17e510f8d0a19ec873c40309c942be08193dea063181c308903120d93f462c4858b0cf6177c1088f3f8d9e102c2f14cf180e2178a5eac407095d2f3620489ee972f28144fd85c5140108f650085c9140904be7c9915f06ea42bc107823d025e0c4235ace2d02d235022d8d1c51b9d04be46c82d106ea4404857915f0262054c097815d02b646fa11ec3751f2608f42b59596847b2e5c11e86b50b620dd48af90af041e) (ReplayFast.packedGroup 6 0x439c1dd4c578a72183c1de86070166124424480050b1217fc2c68c5708a60eec4e2840308562fec2bb89d498af001429c8c568f4b183c30380b30922122406a80410b12162c62887a515de30e44eb89d910ae4d746488c2501e604d466f840324124f3266fc53926bd1e9629c80d50922183c2c485ff0b1a114c5f383bb00fe10ac04d84030e5e31c43d2857709451f163e2853d0c1e0ef430380b3092212244ee4cc184220a923e2c60f077a181c059849109121f142a089dc8f8b0f9c06a87c4800300140008cc118a2337c0a08c6f01aa339c6398165184a1354638857707e63394211873118da11743e2c4a30f8a43eca28473181aa162c80d84590e6133960a08c6f0166181c30785890b1a0eec1fc848919ca31b2673c1410b12163426684db088e31ac61283bb02c601cc63280b104ce4e2266fcc5117ce44f40b484db18e53306000800519be330426d80050166183c3088093007e1a1434386810cf6339c086916929ea33a603081aa99cf02cc01f804b27a5330665092a11981339622e8c349983183c2c485ff0b1a0eec22980ed229e339265cccc119713396342867b09ca17fc30785890b1a0eec6218452994316242c6807700ea01bc0a88ca10775338e308860f012600fc34286870d02162c2c7867b009e3e9c87c812d1fc213548b44ce1a0363e9c2b4848a8e63128c39887c499bf001466dc0e50b12163462b844725320eea62bc0e5229e315a668c53f0a8a2e4a62bc0e518ae06ac03a8ca18d0a19ec1db84e50292005408f4c578d0a03942c4858d0cf60eec05584e500ee4e4a61ac5430a8a2dba609d14f26bd2a36223854e920743b436841418b1216342008fd0800302cc00286070c1e162c0a0800112063284043944f0916406c62b8ca115de1a142c580050c0e183c0598087289e122c80d8515182600fc61a8cdb151a337c4a3817d0df92a3657786850a2a30dc67c817119a258640be8cad0166181c308858b19c20a9c14485451519337e3718cc10009336e6898cf709f6312a61ac6070c1e02cc24588ff1712151461a8d131a02312c3fd874f02fa492c39b86fd19be2c3ca52836f128d3286002860f0d0a16242ff858d0cf6328488783bb09ca52242294cc18d0a162c80d8515221132e661b8d1302de2ffa650c0b3000a181c307858b26fe122c80d8b8518af30bc626cd0508ba33e25c2c005099a162c80d86850a1a05e45c18589170a2e1c2e18005099a1a142c5901b0a1a16245c285391712165634a86230b2931266858d190aea34425c1cc4d170613cc27b8c44970733d427d8c48920700040a080b3000a181c30786850b1631d461285c7091631bc80d845f18da240c2668c71276614342798b82982716242c68087088e4744a1c49038b16406c61285c718de31d4639816f0ae6240c5f34aef80962bba481c68518ae240c28a8aef820632422e3c5890b1a10049bf83bb18e610fc2e34001828200142c4858d000210049bf83bb087e05fc6128c730b8f05bc5f3400182fe0002048c5890b1641ba000c141000a183c2c485ff0b1616346128001080613341dd8c7308a602440b88c6501524e2463c86c30bbd000605980050c0e183c2c58001091215a47d3400198de31c41f98141184a04f460980d5000a1a142c4858b203631b422e8aef1922040c2888c3909f22e145c38c6b18ee171c0004c6b8d0a16242c6867b080a5562577c58b000a406c6368c71028230945f3816d02de31946398aef17ce31bc1f98c25027a03546358c25006616242c5906f0bc64644108821718ba316c9b294fb2cbd31ae03f8c6f07e6010463b9389237e316c10192c321f65042577c3b70a9d05060598005007e181c30785890bfe163433d84d501fa136c577814118d605fc6388c7318de304c82b935d01222f9c1dd842b080a0fe463b848918da401422e8c610da21abc5b64c1398de31c405986070c1e012c0278c131872122488a8c6c98d7584c63a4141880205047fb8bab80de12ba0a0c4d5016631ac239856902fe19ec6388c6d200a31847fb814126b630e463b86d109f21abc5d54c6b89aa181c30786850b1631d4635848e95df001426d8aef18e6310c5b44c6b82f2143c7d34b698aa2183c05986070916135434285510b16406c2868c5695df154407e80050c0e183c3428aef26ba021c0279545289e057c2428c2f210623fc2b0894695df00145b484d518d6154426a80b30c0e183c342858b091e2bbc7d34c6b8aa251d462bc5510c0e4da4978894696d315443078539000a135405986070bfe162c2458453203630bc5b485710ae633f25b4c54316d130be22f846519e51cce399809898271a14025804f0a212fd602491ea96f309d41b24849829a5082107d257041e14fc2a18b78841f495c4f8853b139d00161078005185e00ec635814902fe06ac0c4818b00e601c402f80e501d640c49ea420f99d6083c67488490a5a315a424c60f0d0a33ac0028c2f0c0e03f45ac884917ea4d74043804f2a8a057c2479083221121260028c2f16b20254424860f0bfe083c22a8c1319d233ac3038ce5091655842b9845f16d1212642480ed18d521260028c2f194205344244ca1841e4e6a642c4430a9d083e66d820e988705248784b59809257f2424c1ab18d51f2e0df946a84ab162c2c69078841f31ac12a8ce519d6001461786070c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb43b080a1013e035c0048c5f25b258546304147984a012430885ff0b1649eca498c3918c2141c0a3913b200e57544b5411b8282100404882b117ce317c06b85890b1a0eec21184d5179a309463085c702760284395874102364e1c9b242b18b12163c11f82b129f502ee002867b0a161c7c3988505080a02ea282cc2103121c7c28247a58ed60eea398c0050d0a142c38f867b26fe13940a08c2116b2345c601816918b11c7e01f86070c221354266871f02821cc40248189030205ec2ef86f71972454482b476b8c1e17fc07693308e63301c60d816f17bd142e002850b02a243c438f472788ea406a38fc4cd09aa337c01f860f0bfe114c2c7858d18420124042802d0bbf1a14343818102f60432285c0050e3e1624202858b0cf64e2c8c886ce8a0b458c68e8c49273e1dfa0e0c0ed095d02ee9c593670d9d0006002800101760704002860f0b1217fc2c685050a16052426d93c907764f0422945cd8d0a1a1c340867b00be03948b4450b8d0e162c22c901b185e31340bf818b0d0a0614059803f0d0219ec285910122d1142e342867b0a162a34272450b899a183c2ff85890b1a100c1dd928d08a514160028c4326fe03b460941e188b24da20edcbf708ca2ffa0e0c58b08b2406c34285890b1a31b422e846518de31d4200937f02820eec5f3842300620344a2b872b0e821f340e084d518e20fa40ed8c390a2213e4a56813913c607d428f85cd0d5a27bc63b41db8ed62f9c0688031008202cc0f08c770122457c62f8c5d050e07e40ed8727035e31849d08c5a8383181c342867b184a139493d8c39028e14140c8852b18a249c42b7813b0336318436386f88177000400280bb038231b42ef85890b1a0fe41dd84230b163e9c80d804f0166181c30786850cf631bc245884b0a1631c461c83f30f4a111c9928c7326ba15dc3988c508f4b108c30785ff17ce114ca2b84db0e5657ac61245df8b12163463683f90776108c0a0926d17cd070600285890b1a070420081410776108c2ef926d17ed177e2c4858d08020eec2c5901b1f4e108c0a080b319c605e493693910a4a177c9ba8c00838302cc00281c10c1e181c05984890b1200143d284050b16178c05986070c22086c1088ca319260a94143897a8f4b02cc303860f0b12162c0e084890f9633ea38fd163275d0706303860f0b16338205dc00101660014303860f0b12162c1de81c10e3e1e9405d84891a0e1f2e4ec85c313ad02ee2c4858d08020eec211926d028201040598c0107d61fb45f680d3040e02ec0bc814117c61f2c5f081352abd1f2e0a08be308020ef4303860f09aa2fec9c884f913a605fc24740bb81a610040a0803f17ca02ec5f192490e6a1d043a687ca81772f94041820701a60fac07680410166012c87b814321f203cc07d8be1279a04ec5f79007042a2fac5f48287035e02ec96387398ece1ce23f6c141080202cc01f8b8317ca020c5b4805301721cd43a0874d0f962f8c02590f90fda03ec5f7813b17c12da60a0937f17fa2da413e926317d60a3c5f98be50a5a062c5ff4b8382820ef4303860f0d0a05e40bf8be30a2a123c5ff84fb13a52da60a080b3007e2f9404180bf0e6a1d043a687cb17c6012c87c80f301f6045c5f047a5877a10145b480d101a61e940a0809117d92da62c4858d080a0eec21183bd16d21cac39a94570f4a05040488bed017a09f414394a317d51e962c4858d080a0eec05986070c1e1e925b4c5890b1a10141dd8423077a010405986070c1e49b45b487a589122fe42238ca110ae11ec10d82110f4a329c1438c968f9749ec07c8be127f21f2a5b4c1410e821624202858b0bc646440fa821717de2fa401a94930e4e2f843e5c4d517f51e962c4858d080a0eec303860f0c2212245fc844710ae32844bd8cc108f51c9e1f4949a8e3f16242c5858d18de10040a083bb17ce108c018807f01a2026c395872721f602ec13e871f29463174143906f18bd1c7e3a0804118ee0fac0f08c7109aa309493d8c390f4a318409d82090e3d1e961788c5d051e0bbc63441e187d61dac020949d18c24e8462d8203295a30e417782f118d2078462e41c1877a000405986070c1e124424487a50382001463984cd077a16244eb8b690f9617042ca89dc96d331c41de86851872144427c89d28f97162c4ec858913ae19ec63b95d50b8a276c17886d08383001466d81c08b33111c9e483ba8383001400087a50c1e0ef430380b3092212240e08599099a05fc342850d02f22e0c4e945998c1e17fc2298cdf16d205fc68941c18c1e0ef430380b3092212240028857007e17fc87c87cb0382114c66f41c1800a0ef43078607016612442448857007e43e43e586850cf61a1c34091690b3203cc06a8041099a07040c2850d1a1e274c2b0894727be1bf20e0c005099a06144b1858913ae0ef4342858f0a1a274c2798c37281a07d40e081d119111f2e1de868509aa03ec28889d309b6343427c8c4a8f8b0d0c37045998c1e181c244858913ae277431186950f8a05242cc87ab105a1b841988cb68b3316244eb89dd0d2a188c30885ff0b311f162c489d713ba1a543118857000a00fc34286110d0e1a042ff867b22d2050c3e283310dc220bc3f785998b3206fc80b82748f8b27742c489d70c2217fc3e582788f4b0ef41f38001000a1f1462b87a499bf1a142c4858d0cf6) (ReplayFast.packedGroup 6 0x142e10c86070c220b2461695190e090bf606480d10d0e30e417e8c0885631a1415885108a0f032406b80d101b231bc60c8ca705321a1c17ec187060102ee06480bb01b231bc06b932d194d02ee067914f080e032406b80d1019e303462f80bb028e024414c95d518ee31b461c8001074a1a142c4858b18ea145427d8ba9278e2f5a0edc001074a4e6a064c1db17ee2f9c064884b03122f7c06a8bf904aa0ac61fd93908193076c5fb8be70d0a162c2c685070a1e0ac41fe83db01922f7c069932d17d903260278be70b1e16342ef80c9019600b403582fc8a0f181c30786870d02162c2c6867b04aa0f848b5848b214a01e417ed06d27a1076e5f18685077a0ac45f080f505fa154428a84fb0aa200041cc83bd17ce181c08d81db17be061c0f0c6fd03c2251a282d3dd00010bf65ff8be705fa06245ef42fd85622f8c5f380cf01aa034c5fc8bed05fa06ac0488c0117c219ec03b814f02a24e449e38bef0da22fec56e8be885fb034c5f68be709f24cb45fd42b197ce0a760a480cf03550016180821b00721a142c5858d053a00140ce944320020534287411b80a6015c08d41c5a1c632c20a3c4750b161634a3940918812024208dc11b024505061cc83c2825b014c090411d8eda048208dc74f0f420f0a05dc479095d028607b93cc813f087485c40058c0e183c9da819d09090006002809f0002028465080df0355028604f8001014202ec00284cd0cf6037c87686d10c0e1c0c0c381890df900060028001013e0284096811b0b1216342cc8001000a027c08d937f1832047460386070c1e162c5ef8161181605fc60e848b170a406c22d8c14825b046c9bf811d180e04b40a193d7181104b660c8c1f035603ac32c8c0e8237047408d8c12823b136c641811b8b12163403987a48143027c00285890b1a10141dd80a109b61dac641411581f24e92050c005000202ec04f80a1022a1014048811d007e181c308868718d6046c15394a305f1046e0c1817d27be17346744115880a04742c4858b09aa1334361929b180e306c2f284ed04222ebc0c1817d18124fb460540a1813e02ec00284050b120474343858b0bc608440c082fc813f02ec00080050d0a19ec606809f080a0284048811d022a4dfc08d84e4823b1b14a7f4115800a02ec0008c0d0142162404f84050b16178c6308c5f18de309409d858d0b1210141dd8049007e183c2ff858f0422085c62e8c5b26ca045463884cd08a6021401680f302324fdc3a24115808a317c06d8c250066145c1f98c6b056243d2050c5890b1a027c20283bb009200fc30785ff0b1e135426d8c71014231bc22983f301ba021401680f301f6047461c90b9270e04e40fa82110436316c62e8c5f006a036c55040a18b1a162404f84db18e62d6462884d518e210141dd84230b1605043938ff501222f9c2f18c6d18c2317c158816903ea011c1f4813f028d027e02481150802038c050809f2b9205045f3937f18e62d64628816909aa31c42c5872701420a64aea8c770cf6318436886af13f9027e04f8115014231dc9bf86850cf6309427285c72c2a4dc2050c40101c605049bf809f18b61a1433d94fb025a309427285c7014104b60a08be718be035c04f94fb18ee162c3938c6d07d6011c2c4858d08020eec211937f18e6316c10184d516b231c46288169106e04e461c852d033231d208ad389022a31bc024803f0b1e163409680d917ce021401680fb19620454024858d0b1e00fc637812d01b22f9c042802d01f630e426a8c7109b631cc2bb829901c21a142c5821920260fe463695d50a2213e45d0412d813e316c14c8c5d01c2045426a8c7116b231dc63783f5040600d4024803f0b1e16340968be7010a00b407980fb187204e4550412d98ba011426a8c7118ee31bc1fa8c5b040600d409690b70f9e071463084db0a4215dc63941c598ee316c62e8035025a06bc10c901307f24fd4636412d89aa31c409f8c610432404c1fc95d5076e31442c584db18e610ac0b489ca822b31dc63783f5184a04545f380d9271204b409d813d18c25854638412d813e316c14c8c5d008a31dc1018035007e1c6c39f812d24e23142096c29918ba01242c7858d011a42bc0168c3901e62a8208acc25022a04ec09e8c610a1631c208ac0490b1a163c01f8085005a03cc06e8c2518de31dc04f8c5b04061a1433d850501b6317c14c8c5d035e04b413e829d0a3e42bc628871f0e5a045439e87430e461d8496381c518da08fc1fc8507264a4882396cc2518b60b849b287eb18c91c7e0b2943918e5147e14c8687060104b614c80490b1a163c01f8085005a1a1434393b5025a04340c98300825b181c307858b033204b4aa14505a84e31dc04f8c5b040600d463783f50a0a1c6c39f80490b1a163c01f8085005a03cc612844726be04649b2850bac2a4e22282c6850b12163433d8047008631b461c83f90a0e556204fcc77013e4f1c9c4409fa74216242c7809f047e075204fcc610412162c3938c6d07d6011c2c4858d08020eec211814117ce027c26a8c25278e171c09d8c5f028f035c41b409f8b12163420083bb084605045f3937f18e61a142c5867b18e213941fb813f0d5e2d6462881690102027c39587cd0a42147c2b884ed18ea3e9c63684f9033230e205dc001017631e2050c4d5184a16242c683bb08462f9c01f81470e86)) (q (ReplayFast.packedGroup 6 0x51f4475474580d2019c01e803f00d601b42e085cf09be43a20edc5cd052e254c347806900ce00ec01f806b00da071429784b30cde076a398c069007600fc03684e322e613a214bc5cd007e00ec9f78921126e22ec14b88fb22f61f6c41891ed12a90a5e2e6803d1f9625144aa8623126e14f445d869906fe00fc01d93ef1242154c4a3806d052e534c98d81c3121a220c32a80cb045a4b548fb82ab0e0a32340f8906e8e4f160487e45cdaade1734034803b007a00fc03687270ec212dc29584e30a721cc448e89092c1a1f6c41891bd12823f2c2a747318e4e1a3c01d803f00d217340368761096e14ac2718539007a1d1448088fd0aa645bc4768fcb0e611d16ab287270d1e00ec01f80690b9a01b43b084b70a56138c29c803d0ebe244c3a2916f1f9623c23afc7270ebe1d8425984b7007600fc03485cd00da14ac27185390d1e00f439885a70c324c9a3b0c75f0b9a01a401d803f00da139ca8b852a8ebf1c9c2e68069007600fc036868d0d3e545ca8c852b0aa2138c29c87450e62247448489410c464c6a3a2c9131202249425a962c8e6354642a895170e62241448c851915f91cc68de88310e2a1cc48d788fc8e6346f441787df0c46580a393c5cd00d200ec01f806d1262242c4a895170a56247c27185190d4a156429c803d007e1264980857912861f9c26f869f0b4e1f7c2e086192bf5173601d803f27de0e14ab795190aa21734393472ba11645ea393c03d007e238446f88e311d212d429e861d2c1a4c9c3ec86950fbe2394afd85c109bd17362a8803f00764fbc2e6891f1262242c24c88670e3f14fc845960c8b9b1a7430e8551007e00ec9f785cd0e4e08dc39587310b9a1c9c34b9289104e20c484e87150e3e244c47e849925f212cc893471f80ce01b42578039007e12d48c0871f089e14e42978531081a055422886332aa51cc645788ab115a1cb625a92f88e5701a4033806b00da0d441a588468e4f232c46188c70c3a4c6c34b88a28b9b019c03684af007200fc19c85cd0e3e113c29c87270fb620c430e88cc8e4f1c9c47e88592c16244a393c4b52c1a14c40ab88528e3f23c447688ef096a187497c45cd8c52150420888cd104e20c484e8715222214bc48984b30b99179630e86de8bbf12742de45cd893a449a2e3c629230d166672382e11cdd14b634484e88a430ce4af7451f9c9a3a9c2c98e948a171a6c8e545078c6609d214bc5c1250e0a5a265ce971d650ea608d874e874f032ca4b94c085fb188c315887a83c301fc06887332c3507162a8941f002a071403d83a70196078417e85512a3224842a9893683c3071403d83a70752078212ac0cb0caa0dfc15382a10c2a07c498141e1819600642a881e103e20f749818487082e12c20f0c0cb06fe006401e85512a32530415082210c2a08b411b82ad260642949a59287292a1704a37829d0996078412a88768997158448c43a9874e032c0e2807b0aa2507c00a82fd85fa3f8a1d3c1c500f60a640e2807b0aa254644868555126d0bf646c815e8563155c478429d9176155c45742998aae158c48042978b86253212ac8830ab621e20f0d20106761dda0edd1ab09cd07162a895190092013c0e281e1121e3fb41bf81da83c3013c2a89519038a01341bf90350abe248a0eec04d00961a2418041db809a012430a860b055507160e281db0ac6158447f41db809e013402585510a2a1a241bf8300838b013c02680490aa21954a4b837f0555027606b824729561d943af87970e560ea4005809c835f08441ff85b30bc5064e1fc95ec828f056c16c9212823700c402093a2821b01c403a93931fe5032626284d70d1502ee12d91b680af015c34e89ac816b0b7c6f640579312267c18286ad0d3e26a41af89af0e12173c1a58f6b299a3cda02ac5cf0c72188c3508801107a518497187ef130501462ab8fa4801b00347c1845d1efd0036232845f1ef9001600680051872033c983400d800a003406780010b12163c6278051188e035406d8c09187e021414c9113187a132c61d4051801a32140028c39019e453c0ed401182360002002c011000a033c00083a50d0a19ec8a784e680230a74002c00d019e000434286870b12163c0868005001a043462880f90022033c010805118be034c6068001028e31b41cc80ab0846014c02b80c880a300849df8c7318a200041d286110d0e16242c79113012202a4ad68c65065a05aca05401198a2003401c80cf0b12163c05d8c0d01a6020c62f91130122316c0288011009e09541fd81c5056101462c780bb0b160a5c0cf4011800231b41cc8c7700a2015401b8c5d2baa06bc008870d0f2a1da4a0480b503b904360068001074a16242c5858f021a31bc0c98c91017601340278c0d01a6317c88980912b5a575449f4193800200340868c6f292203f408dc3a51a29043606a80db181a317c0c9851e81930e9c96287a2800b31bc06a80db181a317c04282990176444c62e810d18b6132c0028c76817700e42c7858d17e9003606480d70176141c1588255001a328c61f80d7195213e4000839901a2303c62f86070a0a2d6462980f90312061c08d81e11959003665880c901a2033c006829921da3032006ccb10a0e024405d82b104aa0324068805300ae0154067800105fa142c6388c5d2baa31b41cc84f9078e512c3d9800d27e5142e28593d11841) (ReplayFast.packedGroup 6 0xf47e5861d00761cc49f783d12bce17043e743d1900e20143898fab13561ddc1e889128f9f00fc01d873127de019c01c806d089e12bc20b84550c6617f422c803d1f961f3c3f686950b8620342db900308ea351c7728dd71dba36340b7948e8fdb019c017806b058a00f4492889910f614f41598ec28f9f019c017806b058a00e43e787ed124a226443d853d056635323f6c067007200fc34a85c30b2620346ae90030b6d1f3e37180670f9e1a542e18593101a16dc80187ec901b24a44b9891a8fdb00fc3828f8a8f9f18e4492891910f61aa412591208f9b08c482a47cba7de234a3d9c02f007600fc35086a9113a4fbc44847a5845220d23a2c68f0d2e22d22e2c801206e57322c8c60508a1142e01e803f0c5e169a283d0e50dd90c2e31c865c848718e497e41db807a00fc2854051a3ca44747df402f80a2076c01d803f27de090c48f86a90f4a20f43ef802f061624c42c88881045a18e430d85070b82170c3a24507807200f432d865d093a0ab428388f88b2308fc1b2430b8486076c01f805100764fbc48f86a90f4a20f43ef869d007a250c26f85a70c72170430c86310cba220415b88e8805f090c0ed803f00a200ec9f7891f0d521e9441c8fc7107a1fdc2c888b710861a74035806900ce01b40e286ad005e00f47e088d7059e171444082270616250c18b84df0b4e174c1b385c10c0a252c40e880d2a4a242a3d2c06b00d2019c03681c51002076a2e2c1db007e014401d93ef123e1aa401c803d045a4cdca8d93cb11f20ab430c86390dce20f43ef865f093a24c22c8c8b706623f0446b833311d1090e121803f00a200ec9f785c50c3a1e942c883311f82285c11693cb0c622abc47245918db61b7c34b853d115d090e2e280510d3a00fc01d93ef00d601a4033806d038a188c3d291bd228214e419884e309d23f0434487b3003201b41ee83310b22076c3718067007200f401f806b142e08b499b951f2796178c38284b10bfa58742b782428f674a1c0f886c906fe0be23d2c06b00d2019c03681c503b620bc41387df1f56430c3d28639135658cc43b8367045a432a3d2c7b303b51716028803f00764fbc035806900ce01b40e281db0f4a171486187b39356246a2e2c03f00a200ec9f787a503b600f441e88390fbe1c4c7e288b30c7e171445884df0b824bf445345c58c561a548a095130b891e96315805100d601a4033806d038a076ca3792870b821e9441e88390e263f1445886390d2a53748a047a58eee4e644d588ac8eef26ac48c476d855a40fa3b5c69522f11a462b085571225173631c861d264517167e286db0686228a1d3c5cf12850a66208854120c5090e8698fa480a301ac03682430b2217a40288299048617340ed86a100d2019c035806d038a4a1c47a85c521860e9c47c4625807200fc6b68f8d08523e721d3c691007600fc41d88390fa21c4c35891bd0a2e14e42714299848617340ed86250ed6145c1d382992c890e9e034806d04861734312876b0a56145c34881db0d421db4358881f102e1fdc7d583a7212e24a21d3c1db218641dc3f8880d0aa20d9c1de81d9074d1db62e085c5240624a23b5c69103b601a4033803b007e01ac03684e30a721dac480893122ee231441389131f56425c49481c521851dae83489308ecb20fc38a8fde8ec308dca73462583b6090c2e685570c4a18e42e7849d25ba570a3afd09707991736121805103b61dfc47b89510a8e1a548de88271f56173424989090aae45b4861891d212e25222e6c1db00a2090c3bf895111ee151c8de88310e2a151c2ab857c8487173402881db0dc6019c01c803d007e01b43af877f128223dc34f85a70dfe186431884b1048621fa3afc5cd00a2076c3718067007200f401f806d0ebe2494478869f0b4e1bfc49887310c0618c4258868f0a7221e431c905123d20ab44138f731f561254ae189010aa242923afc1db0d42173402886e300ce00e401e803f00da1d7c34f85a70dfe1cc430c8631096214e43b088f910e61a3c8f4863920a220b441382ad0fa23eac7b986b10aea570a3b0c039007a00fc3b082438c7212746b38ee31f0e342432d84250486537a3b0c88123ae18e424e93188ebf173402881db11e618e430f849d25d2196a2e6c03d007e170426f89410b924a1c49e405183b61b8c38181db007a3f2c02885c1052e17344a185c50e8b4a1c4a545cd83b6014414b803d1f9617342e789248b9b076c0288297007a3f2c1cd81db0b82173431185c5222e4a1c48345cd83b63f34482439b852e170401e8fcb0a7a23142e789192406172449e42978b8200f47e5877f1282254434a82970b862524901897312390a5e4a8803d1f962504311877f222e2422028c06b00da00f47e585e903b600ec01c8d6d1bfa01443bf894112a2186c31c82970a7a3e8a14bc9510a7221942ab81610fa5014601e806b00da3f2c2f4803d1dd200ec6fe81db052e24c401d8dfd007235b4433805102c2390c0bf8eba852f076c350861d25ca229c34782e105be20620edc03b007a01ac03685cd052e254c3a281db11f63f2c4a285e90d221d7c4aa88bb0dfe37f477482e105be0e6c8a0475f8b9a0a5c4a986a3250e25320edc1db0b9a22ea0edc5cd052e254c4aa868f0e8a01a4033806b00da10442a090bd105a209c3e8909d03b61a7c0e289450bd214bc943866f129a))) (q (q (ReplayFast.packedGroup 6 0x108c255828108c2005c01e806b001a154401d8039105e1f043ef84670cb60ef42e080132ada07cc44d85ab1d7900ee1408461007600f401f806b00da3b6c6f982df1e760bb41ed806921aa178c0ed85e680d301a403592bc87b70a0401f8461007a3b6c01d8df305be3cec17680010daa1f2c034801900d601b47c283db2ada548486a83d905d24fa428443db805e005c00c803f00d601b40f983db11363bec2d58f7c85db00fc37a8f86858b0bb4a90400d85024bac00640398c521a5c36d86d9085a2032009c02f007a00fc2e085930b450036017827f092a18ec44f862908c21a5c033806d0f96108c2558013019a00ec01c8017003200f401f806b03e60f6c44d800d058a11a42328d651bee3b8477f842d0c5911a6017827f092a18ec44f862908c21a5c033806d0f96108c2558013019a00ec01e8d8b1ae211a46c7862d85c21b842d59318858b00bc44f86290d2e00ec01c803d1ac237d476f842d05c21b84460882f113a1f7c0ed865b0b26226213fc27f092a0acc316822300ce00bc0358819058a1924207806d0f96108c2558ca50ffe201c32f427f903209fc440481980ce01b43e5842309560a04009802f019a00f424a827f1032321c6c5881f07063b5a40fc61f05120a3485895b11009206640c802f00ce00ec03582c911d20ad46ef481988c200bc033806b05be206416488e9056a3c1a40cc819005e01a4033806b059223a418882b503b63ca44a186c50b263c9a40cc02f00ce00fc03582c911d20ad478e427f892a187c033806d0f96108c2558461007600f401f869704fe1b6c36c880d085a3b6c1708df2901b00ec01c803d1a5a0b846a24469807200fc6d2842d1a4509fe24a861f0c92103c033806d0f96108c2558281002600bc0668461002e01ac41788270f821f7c32f865b0b8220342348c17077a56c4ab6827f03e6363a406c4950c3e00ec01e828905060a1cad88c9519ba30cc64382ed05be32ea3f6c61508a11f3e34b95cc8f97530c140c28111d6255401788a108c24a2441787df28ee1874ab489370b820a04475802f11420ad4033806b059200f401f849d0e0a23ecb2c83d112891ece1bb835e8f4b0b7c7224461850222eca61802f110a229c15a806700d60b2431e88b70c3a0a0445d803b0026006401f806d019a22ac45784af093255a46c98f29194a201c38493ef115a0f642ac8f211e4a118437a87ff051a3c5a3cec35f2a3514d625a85348eef0da4a58474586ee4492398cf151a9e092c763469185a20c022d2c4c11f9d137e15a8e6c816b02d479a82e11bc900360068da51b4e116c6d14425a4ca0e4a140c425005e019c01e806b05020b242f48ec685030a042d284de884b0a0426f84250b4b0ad447444258bd20a0426f802f00ce00ec01e803f00d61a4447482c906da378445b842505c20b7c440838f03b61e744a187df0c365964185450b82c238d2212c6910bd20a0426f8647005e019c01c803f00d608fc111862103860b144a18f1f1a9e32bc34d85a50a16201c47c84250ffd1a462f4869105022544034806b11d222dc18883051e151a46017806700d60b222d2c03d007e559c2d2861929b1189617082df1aa117a637187048bbf0b3c92f44df805e0a0444f40b585b602d21e8c03d007e54f21cdc6330c3a00e401e803f04e2547c156845508a214e424894792b990a7619f8290852f00bc0338039007a01ac3198231059209d2148c36f0f490a06017803b007e0a0414888271f560a5c44688f114ea23bc9f788f7269a0dbc46c88be852f0a444138fab0c7200bc01d803f052e225489a891327de23643bf95bb11950a5e14888271f560a741cd82970522209c7d58a75213a00ec01f85572c86570c3e588c6873729d401d803f10b24fbc2ab95c310c90a7614888271f561ecc96542978522209c7d58a75053a0a5c29c861d0c72236434886ed0fa60b441b38155065e22b4118877b10ed0a7601e8fcb0522209c7d5909d00d2019c035806d124e217c53a964312322364467429185020a5c29c803d2b9a46f434b88a91f9622c2140c29107360a04417874522f10a06033806d084612c401c8291093a1b8c1cd86ff1ace00fc7c38425007a3b8c6848639052e14e414e861d005e1f7c2fd865b0cbe17042c984df12822264140934c87370a4431c82970a720a7453a849d0c3a00bc01d803f27de224445686971f5e238214ec49d0c3a00bc01e803f107a20e43ef87130cb6197c3b586df0b820ab419884df2a362264159887a852318e4371803b007e0a7414893ef0532244a14ec02f112a0a5c29c86a10d1e57344138fab2b2a238a14bc6e300d2019c035806d052e108c258829d0dfe1cc434f85e90c4a0ac43e7877e8563151c24e8f98853b0a5c01d803f09c6145c9f78691208e26ac2ef8912852f00ec01f829711e20a749f788ef12e61a5c454429d852e1cc447b868d0d3e22a447982b100a90a5e31c86e300d2019c01d8039007a00fc035806d1f96113c24884af07a21a449f786ff0e6217a4346829d0eee0a5c1cd87cf8b9e249a3bbc61d007600f432d8dfd1dd2201c17087130ce10f46033806d007e00e422784af08b200f47e5803b09c6145c371806900d60f4434e86ff0a5617a427687771f4a3e3480194011f291dde01e8fcb00d2019c035806d052e0e6cb22892687a300fc01c844f0922) (ReplayFast.packedGroup 6 0x277a083c54f19fd031606385570aa61544094827d193e2dd424e8b4b056a041c1e7864d018a12c411681eb0b72086c2ec87071e5103165ba849d0822031495880eb0e0a3aa2062c0c51696187c24e9569100e0ad431e8705195e36543ff8229051a2c741ba8f1a845b12c416487051e5104a606385510aae251c13e8c9f0aa6041c1e7864d2a92403c4388b4b056a095403d82c9052604a45238633201608b458e4293861e053c8d841298aa6155c5a5812905262e7c570862107aa16e417f85c106ea292c58e43d58b6645d2149c5530aae2b843bd8bb684ab2d2c15a807503d616e410d8217043a17542ec8bad176a14ac3838f0b1dde3b1c79583050eb615c443d8bb6845b0da44f4833715c20e4c8948fc2820f555432685bf03b2170464f8107082e21c42478485016612445a58255045a08a436b8b1c845b12442e0822d04420952083c27d193e18f414995550c9a16fc10885c120d655245ba853b093a187c1ea81070c26511444a4107890a102408343d58d1a4c5c5db42938c9a2f1c8359549058d095615a863d0526412c330422d8922251c30b92bf0c5e18cc5db8bad148e1a5431e947a818f15542ab85530aa223ac063864d2a9208b454b907507ae04c40f78bc7097a1452116c64d2a924a1c7d481f1212e0f4c1bf82550196530423f848b045a0f6a063c5550aae44244878a8f06fe04c47d481f10c9e48341ea88b3018e56d2475caa31766253c0f48b9a91d315e4ab5865a91cb187415a90930dbd238e7d38488804f047c01381ce91c30b1c1d148df8c3a41c453a48dd8822418a46cc63f2269235e1a885450dbd234e0188035056e0932467c81d20b6414a465c3030da5231e33b831c9187151436f88bfa0465832096c0f921f61d2409693e48f7f1aac1e086410abe104c25a87bf08cd00360068b5a9177003487548b7801a492a45ac00d28a522ce006926891630034a6848af801a43da456c00d21c522ae0068fee915300348dd48a7801a46e22edc00d0bb5228e00692249143003492044bd801a12f2412c00d1049227e0069168913b003487c489b801a451a44cc00d21b12256006907a8833003420c42c7801a0b1a448c00d200d00b6006802c80f7003403d48798c8e21e2122c249048a3512447cd59048e3b52446c6852bbe00020f4c00d03d11b668b885308be717bc2f9963f0db1222eb1f8670910b194c32581f2902b200c40a4883826e0482251c45f0ae6128c7da942a9103154c98d403b87e600ea43fc54b2ca121ee347965490f31aa4a5b485f8c36217a14bc495052d093e29d824e90ef1b5c8e3487588124d8a3e2c62b0f8921ce34b958e8eb707dc3ad4871882e4e3a23fc65508fd1f0e32987c28f9703dc3e5414187ca05023b0c3730ec121be0fb945490cf0344b0d48658c16572a42fc6372181126e31d849a90b3188497f4853806e4662423c04d185110be30f842e90870034205821b1a3d166e2cd85b322d5098e1319498906f04d407a84fb00164ec201dc5750075168e2d1835906a20d5c50c48358702194c8fb481f826214942b590a08f870b4c1c1823503da1f0c15548198e0a3ae2064d0150191203e2fe8603091120362bb8ea48feb45ec8ad88108f97058c9ed47c3aa320664180479d8f86203a3c8c00d203a42a238cc45508a61b8620080e3095d18b6124816719dd189e0068b2c8b5727e450389c124462612017c02f1406150c5bf402f8a8200ba2d1d2372472256a005c7370f4202e400583c28a9b00c406c871c8a130c3417c44e5896e448a255c07300e2179a234c5ad0fea119a230c2ff23f20bea1edc00d0bc23fba1e8c0cb0caa0de48ca43a78d76042a1cdc69d09c90bf61f683f51f010bb601980311a4d0b9e25a855f0a8a4c9a172c6a50a324c3214bc40f0c76119a140c0db0e4109fe13f8bc90a92281a13fc5470a9a27ca129c69d2651093e24e917b0aa642743f0879081430cec11382cf03861a64313882f105a209c3f787790f063fac7df824f2c92094c17282e7063a0fc41028161027602820edc157063900a6012802902bd0236749838b1cfd01b6046815e80d704e40914069893a125458840679e5a540c6b4403f84e209dc0d981d2807b003403d90e304361b3201dc13d09ee147488c87fa80730034025911a805f15144e640198bfa183413c40139cca35f41478e56801b00bc00c806d08c21f2c140800d0026170401d889f11f223a41e8803912860e9c44085c30e3225444a588d72ada2c9c1ec403b801a00ec3e588ed11ba00bc446861d08c24a2441787df2ad21264478403b8026170401787cb08c20f4401c82fd007621bc4388875251220bc3ef962910f100ee2308697005e1f2c01d888f111618eca3d8499112900ee23080130b820f4401d877b11c900ee00985c107a2118431e86970f9651ec3bd890509322492009c013001a118431e803b11d2237434b861d007221c41aa82b3209d00ee009800d08c200f400b88f9007222048958fcb128500e6017806700d60b2414b879c802f54ec9444013805e00343e58461113e223c446888b0d2e18ec989886f052e0d7c1cd400d8f96003446f87cb005e0034447863d121618a42309289056a20bc3ef865f093a2402006c27f005e18ec230889f0d2e1254006886f28f6222a006c02f04fe125431d889f0c52103c033806d0f96)) (q (ReplayFast.packedGroup 6 0xadc1598a7e815b507c05649ef946a0acc53e48c78c62167e34d859e90fb231c43e49d78ff6489c93d49cd8e924f624c1cc5118c230943088c65065a0b740b1898b0a4226224c0c5ff0c1e114239dc45d28a21cec0a04979808a01046bd496992d225e410381f91de125e64b48eeb03fa3c224b4c1fb04120814776448d888218a21e4c4f927f212341e44307826a4f649f5830692b7478c0164955893a12645b64953944e26244ad8335131525460b181671a4d253e8988dbc800f0a1c003409d9afa35e46c38d7b013a360a41bc3e708b620da4a6c139255d244e23289129297252c4a68d69084e357a4a6c42908563e224a5cf871ace10b47cc4949874622ca37bc6f703161be24a2c0931165250e6ca845d1e452506444845f08b636a249fc07108c11cc6398888f9a92223a285c50b1a9d24f615a8a8691ab155428c88d4926f08a431e94df2ad124c61d8802c8c9318ac11184130c9224c42fd87d9105e416433491e8926319cc33393269253126431d861d0a7a4be482c838920fd249e81b91e8924b126431d84130a7a119c86295cc853f106414f47f592fe25e44bd897d0fea2602490ceb502e6350248fceb502ca373a45dc5c9264121de45d8876923b1064824491b829e03b43134919882618ec590400d80920032489c0d1106d243e12e890d8366073a485c3f302292426307860709110f1622e94510e760f12483c13b05be555a482c43f01d210040a4944f25924edc03d8025039a4df2480c0e9080250ca397c3e507321174a0383c50f2a1cba1ebc3511fa6209c1eb48ff85ae1bba46cc6e311f2236247ec56113c123ee2b08a9091f3155c2a98a4691ef038403d48f58b3a4bea288c525096e4d0ca0e90e10a2215a492948f3882e193424448f18096013417f48efa65e06a40d180df00f523b6026821100f514560da81d4848b091428a48d98ac22902463c5570ac22b6243ecaeb0aa62b8243dc5610ac6274a40bcd371d0205b46df47ff939212544ea424b8496164c146477b8932263a034c069160a126458145159da2091c6a9448f9ce2392c16f8dbe88ff507c00a815e87233f1c83081570a2a14c42fc88c6851b29244b48a370ef60e441b3848f14ae047441c8713051a1f6c43d8a43219217b446b8a54872328dc1c88a2b091e1ffc52b4391949221f451b83910cd21a344b4848f14ae14fc43d8a43211a22c47e782c704760554810847f0fb620fc46c439192d2123c52b8391146e0db40978a1114862364916883902aa205a46cc48f14ae21f40978a43146e414c1b68a3d14220f3c46c8a50872328dc1c8922d02aa25a42478a57025e290c35485610dd620e440bd061102e40821c8ca110722295240bc53f14910e461c88a5312d2123c52b8545125e48ac52186a72616162c5284391891e295c51b86a1143e0e44508922d02aa04bc52194bd102e2c645244391946e0e4450f83050662123c52b875b8d420db47d695948723123c52b8a370d423f04508836d2b2a210438b8a3712d20e4450f448f949228dc52a896906a2123c2b5875a91d714c4474c7db106217923adc75b14851ffe47487ff149123a6521896910f62922247c48f15611ffe1b586a90ab61bac41c90610ffd0c5e1678333062d21ee29f855710f620e48308fc7025e28ac1b58157066e54c428a487b823a0dac0978a2a8fff1bbc4b4448f8ffe28ac43d8a43214e284452a861d0a4a1a7429e86df105e123c3ef83672ad2159c24c8a3c905315f441486de90f7295430e84b525f228f432887ff210628aa3ffca55018e5464508477b8a7e25a2283c2ad0a0d138634584e1074a00023adca370eb628ac19b94c3147a29543bbc61d11851d6e98f8a49147a1c7e2a984990e3d1c1e2e1920089e31a9481987d123f616b427886b08db30b640ad83288ceb435479f86cc8c5301dc8e645d98c524bdc8bd45d587de0eaa2dfd30306fe185444a81ed298116e638286ca879f07c41e7431986d61ba47e483188b67086410a82708a7700c406b90b68a2b14fca5d44bd8c76126447443db825e0f6c35486a7168d0f6e35486a7025e0f6c5d844b19152415223fc28d0aae46b21edc6a90d4e04bc1ba82d1096211fc11889e3065e05541ed447f8d4e1aa4097847f0cca291425e922d21222a4a25ec12f0d4e1aa41ba84b102aa278c1edc3db0aae2e82258c331069e531c522448f90661c5c41787df056a51dcaa8838e88ff1b9435486a7025e2d1c5d8836d152648b47e081550662278c1edc6650cde151436c43d78dbe1b742f58665216504762ab828d0dd61bb43ed920a801318c4a53400783f24aa439a80b7000e002408e43d586fa1bea1e7c64d0b7e0f4c065837f055608e411a88b3005a04aca9a42938d361b32146c557107e58ca12ac28d018a09545e0428d8aa2530c06282552a320a342af8b8e851b2e8454c812f0c3a0f345a6877715c904a61b4812884ab1544975422d84520ce431e82b50c3a47843c7882f2bea07ae335867082530ce433a40c58aa203149758551018a15542a994c32a322e1c5458b3d025e0f345cc80c786d214f419c88e4818b155c0628b5f018e03142a98557176604bc1e6836904520ad45008157066e54541c940c5818e03142ab855522122d0415a812f162a0da40f58129226507ae5a0812f162a0cdc4ef41299f8e0c6c2aa855702ae) (q (ReplayFast.packedGroup 6 0x3f3c38486fd0bfa18340c6827514221b0c29385290d8e1a2425c84bb09860cbc04394f3034e00b414181e700f603a40538257092a083c26542579d4a2f8428f8ad4831b1c24361869d0daa095c26284d5031a084c2c7418d8e124cb40c686f50de2095c29485270842039c12d884700f60af4565935d16ed1086384818d0dea095c21082790e12095c21bc5291595108629486d5283a1a1c135cff7073d095e0c686f10dea1c242939351265a14a436386c30d3a1b5428b80110e5e09ac10982572942108493b927e884313a422784b90842008c0e9426b943e55b437886f526a21b54542801101ce096c135808b164e211c30b93e3086e14b451584e8950b05cc542472f8022149c9a8869d04d209641338617108e1cbc93f839d171b22641af472f8a5a13a422784b929020e7e780835e831b4cb438485290d8e149c361869d047e06341cf84d5171a4d0c9a886d50426303ca5088f7271a16341ec872e971b4d445c680e71596183c9c98c2e971b2b2c13cc5ff0c2209e2565c6d528390e7e1c1839e950b547c60587ff17ae2b744c68995131e2a144c8439f8e121bf4361869d0a4e287cab6818d0a521b1c1cf8acb01ce2c9c17f4acb8ca62fca1cfc6fd0c1a4cb4363839f003228440d2808718510e7e109927720320be20c6c7090a521b1c36a818d268632c4a0e418d87061c24361826904b20e7c1338261047e0632240cc0106bd063637e865325164a7c0088c13265a1b1c361869d0d5a581ca79835f1f9e415484684c3058e06340d68481171a1ffc5654b8d9a7a09542e1849517c22b56571855515a92dde08f934300422dae0669572892b2dac5c68b6b092a2dda619c5ff0c2209da617d45b015530b637981a49853040ca5f815e984b3a346e681711d65180e30191d4983f0054841815e983b17f4ad74173983a307c69381731b91308660e8c1f225a30d46e44c1f82e2543c69d4c1d9a6a543c6de4c1986fa069a60bce8d1b9a05b469f439fa3420e7a60ac6d529091ffe3ff849d093227124fbcdcd1a7e058471549f593ea27da609c3fd07bd303e0a69184981b4854a57852a97cf28440d2472f800257546068c6f18da1cbc5f345b5810e505a1cfc6d52a4255b41cf85b4981718cc2294c098cb2388a240ce991d6634fc75b8d871b9a3a9c213816f090128860b78d3e939b273439e4a1d85a61e4250dca1d14421efc50d423585420a9c0268615046a08e44704c07844e0d0c48c4bfb97f619646ce8ed31e92355c144824703c10cee564806906762d165a28c028677285c199833b1471300e7608f0505be3772600c377243d2ffe15b82b5141129ae5358a630f7e29925fecf0d1d9e27f25fdce0d27ae37725fbcaa909322ab25facddf27ae383a5f9c46105fe083410582709227180caa343eb9bce3d447ad8e151eb2365c6a983eb12252fbe21084b909d12fb67688f5b0b263d325f1cab909322af25abc61d0c362d5a5aad519070611825a2c65917c52cee5aa8b450f7e2cea470c8e100592276025812b05ea22743454bebaad6197a5f4c6c328812f96a1f943c95cb06d417c47898d861e22141d2bb00961bf4a6182f91166182c344914d15c90906120828303c116662cc8db71b760b6c6de4bd797ca2f5c6f382df1da12f865f08dc48f4b36e43d28e6097cb2f5c16e82db1ba92f8e05a8ed2979f187498c8bde97972f3ca848bca97c339d416f8e4c95bb2b5c57687bf15bd2b2e56e8e751c9a2b2c09d82df2c992f7e34b8670962b396c69c8e91162a36125ebcecb1bc60b847984bcd84c20b0a3c4c40b0f11163ea1e92770b1d2f1e1d280010daa09841098bb9a34a49fa04ec09d1a412ea6174868b0c222ea2565ce7504023932551caa31b6604dc6dd4ac9959612645644bb1a52653c2125ce731cde39f4723824b1a652da61ee942e94ff25a45b440d794fe036c06b8d38975f00cc01a80311a512ea6153906c85fb0f9c17e4b9f8ada4ed2296c67f0a592e6e1c181a6942303740428a109733037404280cd070a52e25c3cdff0cb238225c2d341268a40625adc6592a562d6a5c1ce671cea0e347424b7f8ca2122c243841d07b92d7e5af8dc494a3018c4594a4194a2036c5204969840e07fc10289691d992da64b48b6896db14540ea858f8b1e1a2a4b4c1f5268e25a25b4c20104123b125afcdb90cb237325adce610cb239f21cfc39f07b12d661c082fe80bb00d42c983f100b92d1e1068884967b08041048e54965b4f1c10995a3287901060218040964f0134106807a8b33166416e82df1c912c8611b837b05552b7656e8dc10732370a020c0411ae9198e331877e962b0a3c0f04ae587be0e8a56ecdc51a4e37046b7807f155f0fb495b4aa3827604d47004099847e0262550c3ed075523de02488f6951f013403d4a8d8d861c22545d3050e092a1e5438f9d07d63e3a543c3f507ce3e5253fcd3101b2399a52bcd7d01a234c252aca5501b203546904a559a7203446c24a538092037403d4a51a48e46d46c946638b922ee2056c4010159198633185eb0cc102b607480ac9493450434a925094170adc15a8a0a948b193caa44a4396a212f459f4a4181a636124fec9fd05190fe602783f900f528f6123828c946f034c06b8d208e671ccca154a0f8d8e1c224f7ca0f13dd28ae0de82c6943f468c1ec83a109d12846a8c80cc93fb) (ReplayFast.packedGroup 6 0x145c1229341234a0be2122c4a706762f5c50d8add048a202c787433da2fa2ee4a5342e186ca486216ec1631c5109760b28e26843f4c745ad8e6a819b300c17082dd1d7d028e02380431c0900660d88884802b29fc4b48ebf04063c22002c7090146133c26884c100324eec29386c70a52033400a821f010e10dc21186330872029c8a7825d0b1a162c303800108422bbc1ec8c1f154600140fa885318d9097636a825d0c1a194c37986511852562210fc015043e1bcc978425f86ae0d2419e8afe843f028c00c80150a9e029c8a793ff17cd005606685290d8e149c36180190146133426784d10daa1bd4378821f032205fc0438aa30a9e108c3198439014e0974343800110964ee49f09395000a470c0af801503ea214c85b8c312832311212ed00b2909087e06686c70146134400c8437014e453c10f825b8d0e260a10fc0a3003210dc053914f08721bd437884cf09821b54966868b23ea097412d8b9f0a521b1c29386c32ae6571c03d82f5043d03363d980a30032133c26086c7019a1bf4303851e819b097c36a86f50de20334343839e892b0d7c0dac19118010336966854e803f253c4a88d2f1b69006638480a30982133c00c91a1099a1b5436185292a42007c0668b27165a547c2a786332665033600f80a30982133c00c8ffb0d8654840dc84cd118e192c99e8270803f028c26780190b16130428f4019892a007c05184cd036a033426084cf0daa2cb400c92f0892b028c26681b5268a033426084cf0c0609c421b863308a21b542c794c32525007e00f81b58d864ad200fc01f0de2033405184cd0982133c21b86330daa32dc596868b2a3e4cdc22891f5266608cc00782c90746294203cc0792565007e36a80a30982133c0668c330d1609c42668789268a06d4301801f086e18cc228925b001e08cc4a440cd8146133406684950e12149c2a787b30dfa4ffc9a88456892b10dc0518633099a2a34507835f046209d45c2874485471bf49ff929308ad09665518b870086585a066c0cd0a4e1c22066c6f10dea028c26686d5019a153c20b863308a212941518259108e22b438486170a521a1c59382f885470334051854f099a1bd43788633151a283c1af823120e609d43438b8505f1033637880a3019a4a4c2539351086a0d7c4129048819b1bc437a80a3099a130426786d5086e18cc22886150c1e1a2c06688471719033626084cf0c1e1a2c20d86150c66133413a8789170a06d49a282a317ca007c038807526ae1064066852b0d72042c0cf44378a9e028a210c58d0c1e2da21ddc21b11ed028ea6180a2876b31cc632816b18a1054e0a993ab0a5506364258908814b26e44e085bd1365028e38486c30d8e0294463800923460734ab6818d076a1bd437880a3229e061406f91f708c10ed60c687090d860294463858909861a74051914f01ca147c60e92f0873b0cf41ab8afe857b377c0b18e328147063438486c3014a231c8ba8009039a162436a927f076a130c26a85290a4e0af49db807b014622ca15ec6c322ea129c3638517057a05cc3ff8b8303cd0af62c4869d0a3d063638486c3014a45d425388c709aa00243638517265a2f1ca5081730ffe079c0c686f5050739d474883871d0906361c1818c83cf26e44db89b51382262c4d985470ab21a5c57e418d8e121b0c0529175118e1354996800929422f1c0b987ff0a4e073429488f7094e072c11f86fd110a2c52052c7090a521b1c29386c30d3a1b540c681e70dea1bc4052914f030a01c406f84cb23ee287c137d56d08c1079615a8369066e3c32052c1e70de21bd40c687090a521b1c29386d5014a079426a84c483cb129c2938011057a0794219904906bd079634e84a70c6612bc02f92ab0a5a13a422a84bb122610640d882f8814b0634384869d0daa0e7405284d5092a10dc2ff860f089a4edca13935d268655ca052c39d03ce1bd42a8818d0e121b1c293869d0a2e10840f2826f00221bc436a82830de21b5494183bb014a18cc053904923ea30545b543bba84e0eecab9953700510a0e12e9507050509be38480110daa079493f85170d8e06340f385510dea0e7421086c30d3a149c50f956d0de214a4025819105a60bd4137821f00f6029c5be8a1113ee1ffa508d31d17ae1e465088b3a84df0044137825d0f220a0a508cadd157a2ae455d86951101079628b87090d8e06340f385510dea0e7421086c30d3a149c50f956d0de214a429684e9097212ec50891c30b6a571cab98b9f14a602145cc81e50059284628b819106520be480c92830e5e27dc3ff80a5014e516a4fbcc0918491cbe98e8bd716762b74553898b068a2fb2210c1730c06302c3ff931d136626e44da89c11376151c34a8afc873b063438485290d861b541ce87090d3a004421084c30a3f3f3c1af44218e12079c37a86c70a5a0e7e2408191073d079e38485290a4e1b540f384d5098a10848a784cba6b25072262c4a7255618cc22a860f283912566198c0e88431c2429481e7031a1b0c36a839da712507215ed293094e4aac01fc633007d0a0e008826f04ba185c045839d17dd079e1c181e684af1ffc711865913ed079e0c686fd03ce307494687090dfa06340f38c1d1422522c00886c72b7a183436a86b9185a52fca9741e783ce1c24363835f20321d120f3c6fd0c1a17f40c68275251a1c2434e801106be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16645ff8e62836b005401081b5099a115c97841b5a53e4bc2071c015000a0d94a7740d78b4625bc1a3899a816b05f4a4496250df902c6266929e811300540028089280a4a341c181a48113008400a83830dfa4aec60986070c161834294869d0daa022426084cd0d160a8c1d1845717aa003402f89448113181c305860d0bfa219422a871900be0ec44a2927e804b26f44da87bf136d005601086c70a4e1a7400286d50dea1bc40128191092a0054a32807100be0224058844b26f23052058c5b5111a13a42248c148113021c99d82c7011222dc96683250d1502264468a1f0216028a00ac6c3000a008436386f50de2009424a817f22ea1a74356801501122ec4885828301c62f5c5628abf02e6168c2668bec81131ab434e8527092a00540bf819122ea1b5428b8089014a02c42668029285255b43978441182a47146138b570f2102c636a869d22ea02940bf888d143e05cc0858c152ada01b49a480e325261182052c1d516da008ca0b408982fe4cec0ea8089111a287c0b9810b01c62f5402f815d0147106449888e0811315442608195011248c419340898a721a1c19282a701121104abd408985062f5c50c8ab9158a192452f401582fe06448ba80152216300404485990161022600a9175221606540bf819102e61334014942905fa2ebc2488a551546028c1258599167a4f0a028c9b9093226d200ac49102fe06448ba86d5036a022422784c116da00540284089899a130c0b980b480a32ebc24880d70b322f8c10f83f504b22d7a012c6f10dea008429486c70a4e1b0c0028365014a0094ae38051280a55cc90c80890a4e4aac8ba869d0daa145c0dd84c1099a2db4137858b0e5d06ee34e8a1f2ada079480885150a12075a028c025014a001436186c70dea0d940109175003e01445d8910b01c5014602884c1004a1b5400286c30d8e1bd41b2801f014a008437891750d3a2db40718441086a48640dd89830d1506ee00f895316da1a1c30b82210b32079a071c28317ae262a028c025000a1b0c36386f506ca007c01086f10aa245d4293869d143e014429684e9089e3c0425984bb17aa4a4c0eb895301c608d45fe85991326266c4c7892913150146361869d0a4e287cab6888d004a1b5400286c706ca02940109175098649fc1d886f52b8e02bc1d2801f0de2001436a851716da254c0f28bd5086610f407186172ae608840dd92d7005a2274060805103cf266c4c789191329014660189fd142627bc30d8a490a7a246477a8051147d07961418b57142102be99d86d912b5009605280210daa001436186c70dea0d94378855122ea149c34e914f01be5224996818500e2017c07280250a721304266889f015e079c5b68bd705fe06e4a22841908a218640f28bff1e1e0af45fa41e594322af4562880b1051029601086f10dea14a436385270d86001405295c703ca5014ab9825701134cfcad282c30112583a12bc36522ea149c34e82570982133412d826f889610e436a92cd25ae1a2c04581bb05ea0b8447042578d3a1b544fb9219016202d434482f9268216620f2c6f500420294ae38491000a1b0c36383650d3a007c13784c1099a02bc0f282c30dea1244ae3801f0de21b5459680b1184e1a2c12b92d703320bd4a6a82ab08321642170d52107bd02be057832884df029436a80050d8e1bd41b2801f09220084378869d111a113c96084c324fe554c0f282c304ae066417a82aa84af0b0cab9965716b10796361802122ea1b1c34e80050daa02d65b68953168a02c63bd8992814b124401086d5000a1b0c36386f506ca1bc48ba869d229e037c996818500e2017c07280a50982133444f91a5015e079c058895317f502c60588be317ee079405a41e781be0a9c9a4861523a502d65048a6314d2301c53640b1944e374c6018659016902be44c8591065502968a780e500e200840c2932d01be124436186c70dea1bc4293869d004b4b0450f82a704dd00862948005014a02bc010811f0706009400280a524525014a7181a4804b1b0c00280a5015e0094a14956d0112008c05880712a0648a4a7186c70dea1bc4aa98365018207cc25385171ea6469419d8e6717ae2e0cafb8a6a814b079c052869d07061b5437e8607181d02960f385291fee001434e86c703ce134437a8257094e145c170838505060294268869d0daa0cf21c2c69d03ce134400286c70dea095c17086d50ffe0cf61da8c0e85c31bd425386c70d861b5428b932d05c20cf4052820f1ede3d5c1c38f3c867b083c71e8f5702ce358a170c20f14b2303a12bc6d506c2303c30884952aa5079e36380050842079c170817d0a9e129c28b817304ad0b862a782e103ce108425386c70a2e0e7c95d914f02f201c45aa41e78706079a12bc7ff014a2e0c1c282c2814b26e40528553136d091615a82b312bd079e2a7800505c21bf432982c30842129c36386c30a2e091400f825703cd091600282e10dfa194c16184210c1a0cac30385fd25761b1c36186d50a2e453c038833d03ae0912210c00506c90b8625386c70a2e1bd4170817f0a9e12541cfc173073d0b862a782e0873f1ffc0f3c28303cd0b8600286c70dea0d942a884a70a2e0b8499681730ffe0a0c05242e1800a1b0c36383650aa2129c28b82e100e2453c0b9825717060292170c0050d861b1c37a82e10d3a0d942938a1f2ada) (ReplayFast.packedGroup 6 0xbfa3dfcf7b07163d023d9c049009e121a16bc53d05ad1e4e2a591de8187030c8fb42d7a96a0dac2ab811d05ae20e4297871321591e461b495f48f1741947dd86dc8f130e441b5883902391ae635c8a9c8ef717bc8cd40a1905e02843c54731882e0792309c61329091cbe26a894a8def187485a46f38c3a51e42f246cd8cfe0be2361cef9050a0a246c846bd8e9a1fea1e2c3e70789142e2858de080171fec005874e8d732f245918ae90f262f0235ac8b305f519d631c888a8c47188c52446638c3a57ea0fbc1f7248518661b68a608b4b04d4967418d831a1692105c1f729510066105801888d3190423440558d2601522eec2012c9916f631b88c089af135c63d8c0e89d337ec2748f40817b034c05e910d057516d60468e6c8b4b183c303848a8b231b5c8f845638ac615542ab89de8ac727cc2b189d48a5b4f5c70545159b1249b46a04485882e39a424245098a7a2702274c2df1dcd132e20b945a898b3e6c94a8f2e896315145e042b3949e0acc54f44959b6249b46b540b1816221c2226d2c103cd112646c88f9149d10f643d89e90abe277a21bc58d0b16183c303924e886b2dec2b08b70886722cc17c44218c3a518220fc9c30ac226da20dc2b5056e283216ec2c513e6154c4f442c58aae23f20b5c41b058a37240b58db4858b106c16282dc883736f41628e88876b3c4c7b386591eb10e8e20b880f08990cae479832a873f12c47e74385883e517219ec04d0372028a19dd04d0cbd038e071828c8657105c94f88e3089d0ca635a8eb4864f285c92a432581da2f5217ec941117a222204ec09d1b9d0b860e585a685b7035406d8d9485573acc5108dcc8507187430f89ce80a31874a3c8670801f28dc52b4005801e0014947400f801e4cd402840cd819a300a084c90d0c2d003e0078153000a01440cb90d50322003c03c8282813b05c4747400f800a0424203800f1ffa4aaa007c00f0d920aac34e8109080e014400286d50ada065c25384af25261be433a928507723f2c04e84c1234a1af2012d3d71bc1003e08480050d3a1b3415595b900a2101c24885510daa145c2b6819702fe200c25384af21aa1be48ba805f001e181c08582db05a60b8496880a302ba00940818a1313de223c43f828c804b0094398828d12ba25bcb17895885c30c841ae42db8c0e1a7493f868b09820272155c00500a2042420382ab0d921a7436a856d032e129c25793532526435437c867500be4a1460e800f1f96072c08580a302ba0d7a155c0050212101c02881910d3a1b342b68197094e4d4494986f922ea18cc306827500324b44180419da1aa24b4141410985b601440cb82ab000a021c37c86070daa1a74084810b033a16940af4109810e1be430386d50d3a49fc08581092992057a155c2db00a200140cb82aa85b7153c002821f02fe0142162c17102ca389215ec1350276384a066c0cd1bb60b6c6e842a3909213542274259923e38b212bce1b255e38e20f2c6331816133422841bb82c205940b18d54833f05840b18d58833b39a437c41058c6609da00ac01513e901461c180512546014400290d5256a200c9b98c0d03a102762fe95e080a3149c34e856d04ae1b5402884af020a1354268809d181d04160dd8051054614a4293869d0ada15441c184af000a200c28b90d52b8e1be490d803d00f604142e086c90bba085ca4582bd004a09645ab82c50a722d5c0f28a4317c60d6489f410591361b32028c69d0ada095c00286d500e2017c0ce819f0d924a14028819b020a435437c867518263f2c00c8ae5039e505405142c5947228d4518854b09790af674780a5814a254a12cc02504b2388c5f189ef144e14fc7b2419f8d3a095c00286d50d9a01440cd86f90bfa182c30392750982130c22680e908a9014612b80050546067a012c0510049067e0cf819d80e214a4006819d01ba0aaeb1286f88547001412b86f7229e02c630585fd01da0394058400781a6001a058c0b123a5096612c8ea284af095c154914f000a09762a7821e84af153c12b419f8706067a12bc00504ae1b24b158005043e200c8a78185031624fa12bc69d000a1b3412b82c521a9095e2a781bb000a1a74294852704ba1b3410c88f725623ff44018c13205a4a4412b83830545095e610825684bb153c0028ffd094e097207fc11f01fe09aa151d343033d0a0e401846084df0194030852a84af083c12b425d841e096e7cc8f2d0cb23e8a12cc25d1b89095e3ff8f988497085c8d242358b623ad210fc20f1d69079eaa9836083a33ffc73641bb800a48141af41b58a7a17620b9c41721450016a6180048207398c698816d1b71038e2e1896a800f04dc00340b58c0a1fb2049c41b0125029619b802186a20d3451640158cc6152c5e540058e121b5429385290042001426a84d1002a4aaca0e809d8bfe183c2264015800a134426a80210a521b5400a941c81130e2c73140158bfe183c22a4005800a022404e9499010e519c29392ab002a0d94361869d0daa53bc0af938902150276002869d0d861b1c2948021084645d400a808906ca02d407181b509224a4c0068173099a54641618029285255b436a8517014a2e6c081818f02be008c0f9809d0376009204ec2c3102e166404e8add14d60a242d18e6282e754641618029285255b436a8517111a05cc085802502be008c0e881bb92a6)) (q (ReplayFast.packedGroup 6 0x15145dd8b230c3612d40ad815d09fa0ef4051933b01fa0ab4b0c865f09220caa07ed03f0f3e2a72058c3b90bb5027604e8ba71792214c1a284b511d500f631c8ba5015200f204ec639013a02a435486e7107241843778816815315145d2409d8c72227c5d2803d8c3a1f4a00dc005003603f2014c36d10f1006e00880290e0a027412e85290a4e1a7440c9107221202c488281d106a23a3c0c383290152006c01e4187855a14e40c386f3092206820e8c639127600f20c3c41708864294161826703a102c607780e7065206842a7409d802200a440c87050a52149c34e80b1030e02744a3892b00790276008802901621c140c3809d043e4cd411a421f80221c1434e84c10a3e074644c8e8e8343105c39890a50585027629380b10e0a58640d0933501390686a5096190e0a1344a4887b3115a226489f887c82cf1c140ce940324de059a0c3c01101de039c75c81672c4a21c20b3c54f086a1cbc11a40b18e0a442475c408d96862d4c2b28b388053004438280b1002200a4382808d04b231e426b408d802200a440c9109220e1c140b386c91cda0ad404688fb019619540d082f704ca02620b3c4d10e0a149c0e892ad226d00a601480fd80221c14058c2dd1d71023e8848f6880531c140148885011e3c5404c8f68811f0d94014c029046240ac014823102ba1c1434e85270a52004418f8321266a53cc04784c1058e08d413681bd043e029c4488940811f0c7ca7988b71f9d00a6382801106be00a404e80fd02be023c0438277124218cc1e9402986be1c140088819220e4424423854f2b023c5466c8cd725aa00a204cd107056e1122014c2b511f50046951800500221b24363932d291200a40c580990052453c0c5932d2912004436486c7016100a68a7805f251a4cb4a4480110d921b1c12d817f0ade00a40b38731030d059e1b0888502cd0bf61638ba884b7453c996948900221b243638099016302c40c3c20f0a9e096a0b3cf5d1ed6196478a4099a2121312008c01106ea4cb495180110706453c0678071251a00440c1817d0316061c0a8837f26f2059c5f482fd0162026488388fb056a153c1078f2c85fb453c0a88be9019e4a3488480999a363cbc7208e211ad6032447e862d101e02646fd41678e0a44ba008d489002102f6345927f09821152014c9310c2224c4343832e8023453c06f807300220bf401492bb16fd00a6008914f05fa10dc154805f005224c40bc921e80530e1c008914f01be0bf46d594d71a0610dc154869d251a4cb405e802922ce1934309848a817b252405e81669293211c47d9107056a2e421c3ca8b05f90dbe57d8b5306de29f217ec005229e0aa406f805f265a0044382838702f20bf40ae88b712921a7499d894f858e3f3a17ed109005250a479782fd0f7e2ce21c3c705229e0aa402f8011070e442468c8930870f453c06f928d265a0e1c88480bd86620d847978db11e823dec7208d6b047e1efc1028289017a078415e81690f162d421c3d10902cf0e1c7978db11ef639047b48d6b0512059c0f0494986420bea4a2c36b134d245e8848f62833b153c1078fa08023054448b8be9030a06748a7891702a22fa4067801102fe06240c2856f08b2226479b8e391c3658046cf4917800a453c154856f151644ba2dbca9f16a60da4592444dabe22f0a1e9c20f1ec90046a448010870b24cc48b885d127640a44d54011802200140bf856f251a13342a7841703ca02d40f342bd82ae2c92008c005265a00442b78189207e19548fb835a802300440a880fe80234a34002817f031206140a882bd229e2fa4038805f055215bc00884610c9a16dc1e989310d6a0e141ad42bd800a15bc946817f031206142268459041e37e46d78d691c3e38fc15e835c889b1cc42264941a32623b489746b591e21ad21aec0d1255d02669ec874b06ba1ca404c49318d3a3f3c1688930927f00041d28980926322a4197492d9cf2372416f8e5089c319ec343868509c124a6599917b1691247e03b8baa8c4b34ac3128d428437086c368491996922be419f8aba921319ec36841dd83ba226a47ec081010634923e5cd7d071635fa316cd6b1bf63da47a087cb242e18b2468c23901250b4e16982fa870f3da46b582491e5d06be17f81af0da102261c38e81011239ba399c07f0e65072e0c98fa70396234247dc8fb153d23e654888c51539214e4298bc885c318c417048f38d4a2e9a471ce1f09f23e4204ec09d1d69238630e862112dd204e83e881315691ade35b868a91b303a4937488b83e20bfa256c639095a14da406c80d1115227644e87db107e29d2460ce071d3613e475548bd866a547244fc6392b810d065138341143121ee43d8e88913b45ec55b46798cf22c62446c88d1d692266abf8b5113720d5c55e488f8b46270451c835315890c9e052832691173aac75885751d452036445880c871301dc9354387911e0e241c38e60911f39c41c68e64911b3abc2bb8ea8901b2034756488b8ae215cc75048898e063d92442c96716a228d41ac89b890ff41944b9487b9d0e15dc74248658e0a3d92429c54513e5212e40b89b8908f4d2c59243338666562cae88afa86672c8c574833316a120962b595770262192c5aa48178a8a2d42407ce411ad605846fd480b8a862dea04bcb7b012e293a216cd73050e3762213c001085a109c5fc47ed86fe) (ReplayFast.packedGroup 6 0xaa4382957f0dae1aa40e580a70efe227c29c8639011a4b548848cd12b8620f43fb95d7216603f4258408d811a3ef490a929104ce09ac11a408d811a2a72053c1cb002a08c482a815506ea531c84688b105a21c14008869d218e3f3c36786cb220209ac163821d113e14e427183b7013e0ee42f180a703de53b42d841cb802a08c482a815505521c14abf8011041e153c0e5877f0ac209920e5cf9f06ea531c84688b105a208c434e90c71f9e1b3c365910104d612e416384e3270206f40e582f111c50aa600a823120aa05545a1884b113d0a8e19b88fe85034bccaa88a4a84df0f0423441bf837e3f2a12ec2cf0d2617da12dca911512076e0ab9094830f3ea49438a45079e0ffc86e83d8827f0dfc9438fa903e2291436282f9079e222c34491a3030d03f6574869306fe2f245d286a9126600441e78fa921be2e4ca6291a30c8a0e8491e92870b82564c35984e706064d0c445408d8a8a23e200ac015011a0dfc5e4861d164a0d9c54f94b115d5023600a8367011a2c5c59186390d52096c374408d802a0d9c0468ba50d52411441c90610dde2d42046c345002a0d9c30e829106fe2a4454086a92cc6209a00ac0150efe006c0468ba7126a24e45928bc90d1e18741a286db105e20b43fb87df0fa203f45e185c90c6e575caa0950b2a7e13c42d6865b0d622e540ec81f9055a04fc16783bf01b65674b109477153d03f60468bc9164a0d1400a877f04ba03f4046910912760f3a07ec08d179200543bf868f164a0d1430e86db104e3fac54f82bd06362d4a046c08d002a1dfc07e8b23079a17249728afa832f187434786390ce24c8c417882d0fee1f440cb40fd811a00543bf801b03b62e945e080fd0b92233c5c985612b8620f43fb87df2a821fc40ec83bd1fba2a7432a80cb2982567430a82ad0912124433041db811a00543bf801b0d1e18741a286db105e20b43fb87df0fa2076c12cc911122a2e842e4953f2a82542c3f895e70d6207ec09f83e90501076e1a2868f0c3a1b6c41687d1105e1fdc31c932323522d340cbc5c90fe213cc358408d802a1dfc0468b2301fa187431c884728c1023600a877f011a03f4499801b00222ba434985df153a4a1c7d483cf0b820ffc8d183d921be4b8c25c83032a5a222c0c3d34309cd023600a877f068a187431c94610522006c34791a9011a1934aa483cf11f5023630e8639011a518200ac187174e2c9400a8aeb17861aac2c18bc90c3a1a5c25a91dc830f09642a8826f032e09641518bc1174a061c2a886390dce20f43ef87f70fde00441998ae90d720b3c1548bbb0d36076c110c5c10b71076e2a886e710723f1c41e87f7119e16bc5c981d9298208840ed42a98b8658c430d87070cba2e4c52682ad0196576a151c1870aa20d14583419784b215440cb826f962e2c8c4d5825b90721c4c4398aac832f09642a88333032e2e944998ae90d52177c54e83cf0add065e31c861d0522096ca3781970cea4c8c1b586a91685096e5338a910d2e419a12cc70501fa0054008835f1ed23d8466a8259174e2c945e48aeb09de13d430e81a084b303f4008835f1e9633547b08f69030e211c1b58b510c3a0dac5a18abd09de068634b91dc802b03f438281a10b160044187835f1e96336400a941d250e3ea452283cf0d7e53148d183a109cd068638280110d9e0d7c7a5952d0029065e34b869515c5059e5e48777172900460028010816322c41cf40ab86be007a04cc55f172502162af8b1080f3157c59c401b8d4223ca00ac1a10b6d004600d877f002227cc4f886390c3a226416e94608023004419880b120be2212008c01100360aa437f80b100f200542b7809902ce0ca412c884909aa053445a80ab099602141d140aba11a02aa0b3c0990022006c3bf82a90dfe02c400a856f0aa201e429c854f09a2099420b9139089621dc1648e6d0f9a27ba04cc01100361dfc13782a90dfe02c400a856f0aa21b5c03c8155032e22dc1328539041e0264a3292d5102e054c16485b481330a8c11a40158022006c15486ff00f2005440c910901320ca412c884909aa053445a825b090d0266008801b05521bfc0588819221201e42a784170132429422088768133441c16484df11f50056008801b0dfe3ae4008801b0efe09bc15486ff0162059c45b8079220a1a3c338882f0fbe0acc00a8099059639b200ad1050c3a442488386d70dfe0aa403c907325aa193416488fb256a0ad4a809175002a3cb2159c01b04de22dc00884cf09821644747425d857a214c12e426584ba099444f8ba484cb1a843478fb684bb2e9c5e4921d096a4bd2058c01b0dfe0044058425b890a509a00dc0050035087e114836909d50746156903f056506861b7958514e5061e35486a7174102c6199809c8147150c46e401b91321c1400d80111d1e028c3e6836481470044382809d86be3a3a00dc09d13c2006c0cb818702b6057425a89f30c721aa442e81550aa2145c29486e72b8252f441d88390a72209c3e4906109fa14dc1de840d0822272405880a313d627c4b27933a830f02744d389f30c722784354815513720c644c940fdab362d441a28afa813b006c0aa8551013a2e9c5e488530c3a12d429887db1062466c575409d913218e400d855102aa00f435486e710761f2441e87df032e14a42b7809d032a145c1c2889f0a72083c40b84170162))) (q (q (ReplayFast.packedGroup 6 0x18741b0429d969229ec319863915760a2c30e829d21662be41ed86d70462402210fc21f00220e1c1ac4173a2ea4c440b943878e0a223c1b28b13070e05541e981572a9a2bfa1e9c2c314263c521c3c53f113d087e10f8331070e2b1482f839c870f0cc41ab834520be2a9a10fc0110e0a0d641d0838706be336466b92d50a7e2c4c10f8afe870f14fc1c3889e877f2a9c1a28ac4874300441ac83a107472d245988557208e452440043a180220d641cfc89d14ea20e4830871310e624a21c3c15503950d660088b4b06b20e1651d86210aa614fc563835306ca2d9438285e50d2e0af441380a9213a2c049c281552a990dbe1b287051ed10d661958358868314fc4098a79154a0d0453743618d2e02a21acc01114b62d945808ac71696152c1a0c2cf02ae154c9c28ff10fb60c74418877a85470a8c5b2432b802214fc1188b65158e2d2c4398827213a0ca682a831f82aa4e1218dc4b509590c66011809885f31d841ba82d11e02056c458903f0caa3f042df8365083a09a480542e797b22f4c5e8869910be186c40487ab2066165ca88905c857b0d941618a151e290aa62a281db125e231434b8ac285470d5c1a88ac685170d5c1a88aba83430554aad408d8c563f52042c545011a2d045638085169502360d08ab9011a2cda140c69d129d07b6a6a81ed04c23fa4150425ba6863fdc037958884b31584151422d8f6254fa115c3370681087e881821f16c904ae0d381a5025654ba10fd5dd169221e454141db8d5215142b084b507ad06fe52283ce816f1e3c3c8409791ce2d7459f83c10c821aac2c184b50abe104c04b87d90fae1f043fb87c908da119c24d881d09fa140432b84970b9652b47a284bf0e6a08ac05b41a18a8a1e2a061cb3f012f157c0ed40158c9e030a008c015298601e44f08015002227544f881a113da06fc3bf95d70d1e1fcc3898096837f27c42af841306fa26e425a885d116224c40aa89930a6e408c94441a186fa435400d8708812f2264338401b8d3a162c1688096802301e400889a700f227c430e89e113da1aac2c184b50342264a008c015070601e400a90d50c96269c4ea89e1002227c430e89b90e121a740df897f003622fc46641bf86d208b20c3d33b02cf0df445882d1211a3f3c88082c6812f025c7e740b18a8a56340534097a11a0df49fd8096814f055c2a280a90bda14ca042c4b50abe059c82c4079810a01e405880a717821dfc00a8ba506fa530c1688b932bae1fcc830818702aa3c02053c0b1010a1dfc00a80790d1e0df4a6182d1014e1514ae640a78d1e20bc41687f70fa2548c05340b1810a005403c837d2b4d02663178258812f02c40df82c6810b1a7403c8015263e0df436a82d1116242340e591010d16055416387c3037e025c0428bc1174a2a7404c8b93030e0f0420987d90f821fdc8f98467103a40bc14586572a65021600a807906fa0b44880908d0d3a1b54458868b058e1f0c00888a9297e0cc498f861d043e02142a282b50c3a1a742f2882f10661f7c38b95010b82427c36841bfa57607bc0c8830081531b6c413909d02ae151429985310bf219dc57340a78c3a1a3c5d082e7171d01e600a80790efe0ccc05480a6830f026415440a986660054a6195190aa202a45d28b23037e2ba2054c0152a32530c347861d0152061a053c77f2986029c5d28b2315d202640dfc6a5096a0b3c34981570bee0aa2053c68f0c3a087c0c380a7037d061e56c82e715a5029e3478671104e3fac167818680f3004400a83330d3a530c03c88032a3204fc0538ad915d21ddc56940a78aa202a45d28b2317822e4c1678157096a104c355863707820aa43ec80a70f82568423340a98c3a21cc34b8827213a02a40dfcb1705ce2c42054c551037e51b4054815726a906fe30e82e719a2055c9c140859686230c59c4079837e01e404280990c3a0a0412d409981322e92140c61d0502087a042c085162d087e54888c3151101e603c8b42837f087c30e81bf04b72b644618ad2843f2e945918a9d16a22e4c0ab84b50826087a0dfc61d10e6209c0df8b1711862c420dfcfeb213a0b3c12d818782ae56a204bc63d0c6e2a62033c36911c9006e29c8186802b00544f082dd13e2264c34b89f30d5218e430e88992645005600d809700ce2e9c00a8aeb037e556a0e8c2d11e0106fe4298bc9149e18ac8cd8827213a58345ca81550a6a17e45e48a4f0c56214c8cd882f0ef20d640e8916123ce06fc5de409780362bac0338015003600445d382310dae025a0b3c7db2b55025e5a98bc906ae18cc4a3861d2512059c41792d520121f7c54f8bc328ee0ad4a8585c1089a1dfc34d85b880cf006c00a880b16f62e9c2a782bd149e025c5a98705056e019a15ecbc9096a187c1188b5311ae209c84e82652a090ace34b85c685532e9484a8b9284cb055482a425987721a7ca724235882e21da0e5c37501fb0b4445891011261029e3ec87d70fee1c9c5dd917512ea1704ad9408d8a8a00f634b892e8037006c01e88db002900f600d88850e0a0d9416189ef1e29006e15487052afe0054118801106ea415416888b102aa02345d2803d15b202a42f2861d22121a5c417882d104e1fdc3ef87d1213a029c3bf801b04b248aca6d8a90814f1b5c34e8fcf0d9612cc2e0950528ee2dc496a8a90811b0054118905502aa0dd4a6388b105a2) (ReplayFast.packedGroup 6 0x18040518745274e006449640a38df60c0c3638395101a0ab40bc827500320c02047d4c30053006c01480a315e60d44053835f011e02c40518029014e2ad400d835f00222bcc2a58351128e1c1466c8e8f00ce29bc96a8a25056e54a41b040b18036004401480a315e60d442a58acf0bb22b82053c01b002200a40518ae115e60d442a5819d0bc9028e014801b00220d2429f80a3176e477c34b882f106220cc3ef87150e2e029c058857b0afa2c7428b80c516ea1c1424c8b8b02020d9415e836f1d1e05fcaa641018dae251c11892d50c66402454b8bb3002e0ad4a9c85c1072a232c5da40c5976e068415940a78036004401480a3176e14fc8ef88271fd60d244a39109018a0d7c58e8bc527fa089c54b8a470e0a040405340c58052006c00891090aa2028c5db853f23be20cc38b882f0fbe248c1a4870505f22a5c00b82b5018a17042e483950c862ed418182931759029e3828bb70a9e0c745ba40a38022154c05180110a7e029c8ef819d904e427418f955a814f028c00d80a706921c147478f6902fe556a053c02900360044051853f06ca067455280a7037507460bf81911181029e11889570dae14fc4a386330e3e2e748048bd90d56029c5ed908d05a21a7414082e707720b820cec029002214fc0ce81bb81862e020cec0290dae00444a392d50e3e2e72051c0110aa6028a080ccd925a9028e00d835f002200a429f83490146477c41887150af615f428d810108b206742a78f631d1206240bf81851b3638dc70b80d5255d067600d8011005206741af83490e0a0d047479291056a3c520cec01b002200a41af8349014614fc8ef88310e2a04042be857b082e124485280cb08b2146c1af87051d1e367c0bf818501aa095a080c349011f1c1404740a3965e055c3828e8f1ed200f60bf8e388053006c008803d033a00a40ed8acd0202028c323863f043d067601e801b002221f429f8adf06a240a43c590c3023a2b4456d836d037e2992014c01b03b61aa400d8011007a21f40ce853f096a3f4c3f0857d235e2bc40148331069a417c511402989221aa425a8fd30eae22e44588375211a0b4416081cb05020d940aa81ed005229b20cec53f017e06743c48aaa833b076c12c8ab282032b340e88ad6817f0cdc1a88ab2807b006c0088349033a0d9401e854f0a7e0d4c4448e8908b248a42ab83491aaa3a246658ccd1ec606240bf81851b3638dc70b81bb06ba37a409981370272047c79981011ebd00f60088557003606741b28349002200f405f854b23be20c438a87590afa1244160c8b1211240ac0aa86050c2a05dc04a845308a2131c26c8fce817f006c008819d06ca00f41a48fc10e0a0f4a01ec349017e152c8ef8697104e3eac7f590c305820f3401e88c914521e2c30c8317079e29c201ec54b007902fe1a487051ed23a3c04783d3031606240c2817f08b209f40df8f4b1b3e386c71c915706d6020c07c8a2d163602fc29f84b5056e1cd47e9874d0f32220c1ca419d8022155c0ce431d9d6a02a4158419d80220d5c18e82310a7e153c382819d1d6a05fc82a43578022155c00d8011069218cc211831d04621b5c38283850a7e0d5c11a9009070e477c4138fab2c66430c1b68a92870f1e7c54a438580220c7429f86390462472482a4357846215bc0478eb920aa08fc0ad817b02f24ce46d88e211bf64f643a587292b0e35ac136959909d10c7600d835f0692004418e854f0a7e21921a9c56f122d0c7600d834900360d7c00887051d1e336466b808f25aa4a4478a831d0a7e0ad453885570f110c76747855b1ed2062c7a5836d06d614fc46f8a76811f15bc04741d18a92074218bcb89161e477c1b588270be63fac18b42a980be33a2151c3050eb507463b290528187154c24e872a815318a487840a7963220848d7409797d615f2042c499093a2d9a00dc01b1576006c56280a90022025c2ac801b010a2b041e0864125da104c3ec87c117c6119a042c011012e152c00d808525da1f643ed87c11062104c2ac91bd157e029c561868f2b99029e2e9956d0c761264ae9409781522ae400dc01b169202a40088b370aaa0d5c2a581d080370d4c0548011014e021400d839d15fe0b3c00885590c76126406195dd012e104c15487dd0f7a201c8688467063a0ef42f7930f2ad9006e29f82a30fb21f0400d8b6106b3126446a401b8826156431d849908ce006c8a24353814e00443c98827213a4bb20e8c61d093220a2053c0a9167e0d5c34b80a9002202143c98827213a074457b8553014d07462a5837d270a05540e84085810a2aec0428ac5010a02a4008854b158e21fc55c432b8b82198a154c53f07210a8e29f960c853b1264145c4a70a9e083c7cb4085802214fc054829d05462d241458084854700f458f8b3e853b0a8c0428b648153530c054425d8d421a3c2e2421f94da06fc57640a98022087c12e8387015109761c28b4a843f09741a9821f00220aa42ab829c855318e4354855b0dce20fc38a855b0a7e46bc1548b6084bb087c008832b16962d8c5638b010d4a14fc25a81572c0a09749c2435380220d4c1cf83a286a7087c0088b631696093c59a421f843e0e841ac80110aae0a74054ca330c422aec1a985570a7e18e45a490290d2e1f4c08e80a902aa0d9c0e88af886c31c141b28f14853b2aec20b8633053a21dc5a48af91232)) (q (ReplayFast.packedGroup 6 0x129c2a78ac91d4501a603c80290de21bd436386c5061a0c3c01f8069200a06440aa86bb060614fc2a8801b0daa45d4282808706620d7c1b282d106463f3c3199049060212cc04b901904ea0ab41ca879b011f41842984087a00a00fc18686bb0d8e00a437a801b001e1b540c380bf1b7a3a1c09e808680d3108c007853f003600a436a95c72ab6025405f8c651c4a3a1c7448e8d283a0fdc00f8dbd259a111c48780f7027a3a0c72481190b261d0c3d383ae807f01e4014800f0a7e1b5400d817f21da556c07280bf06be00fc2a78ccb1aaa38dc05881611bd100fe014800f02fe006c87680e52ab602fc1af80eb0552062418686bb0d8a1bd437886d5018200fc05880c4807f1b548ba803f17fe23443e18100801f01a40078ab10051022e36a9377013901a6034801b00520d2404781910126022c2408e8e813b3004a424093803600a41a4800f00d2024c0478191032a15b49d693ab02a6401404590d507be46342578e9f232e2a1c7058dcf1b123aa48ce80d50015024e37a837d0139023e034801b00520d2404592050139022e007870880d300a40078185031601a2042c08f1c7101a69ab94cb05f60bfc0dc87091029003e34e808b00d2024c01495190036021400883490daa0e0ca61860125e24aec306860b0c0e029c12d810b00da0d7c1b28321211a059c01583e10026003c855801922863f2c24792970156099ca57906f017a1b42055c7a505121f2a007c6c5001d004e303860b276a521c38c914b08ad003e0d681a705e206f45e6826d001e0bb40559297056a004a055ceb71b963a7472e811327e901b697894c3070653bc7458e8100da587c94b812b1b020a3c1448e59168e040a053c02929860e0c0d281a3210e4ed49a180aa8127006c014808501160044034834900eb4d5ca8c86d50706530c30092f100ea4aec305817b02f22d5406080b10d3a4a4436386c521da01cc07280ed23a60f7c22984c722963f3c174835f07d60ed494b85751de636641478f4680eb0e0c95d92f10c02546436a80a70126037c0c081ab00ea1182049c60b0c1a030415481a9028606ac07280ed23a64a7c04983b11166452a053c60b018243b40a7830d00e6039407691d311de4a7c175914a811701a404580a7018317fc307800126f60e948e940a78d3a006c014808501160aa40c2818902fe1bd4378856d0aa2004403483490daa02c406082ff05a6407420c80a7252203ac10692b8814f1a7480e82fb01620aa404a80cd282a029a066c68905a60bfc34e93410132033407f8a1311160a9c11c833d182606ba07fc69d0a96477c41887150af6145c36884e7264a17041d286251ba6188c51e40c18d3a022c0bf801b00d200a404286f10dea0aa404a81890ada1b5436290ed061a45d407280eb007e03fc3e180c102030bf415040ff86920314509861d0836230c50540c59bba352c0b08e3081874bec10b862f021102c60a4941c814f0aa40539489251a180c0f240a78c661a7436880a7264a0b1c11780970c2d029e13b827103660b1ca2f84e6812b0d7c1b28f0104761a1c16c891c811700a404286f50de2006c03483490daa1a7404588f101460d7c6328089012a4d0ca0e8c0f05fe0bec03b8075242a506c36881f1201a2872051d55b0322487a045c69d0052021437a86f1003601a421183490daa1b1c362830d061e45d40518c651d1a50746de8113030e021cae3816b003e112c223808b259a4efc992890f1d060b1c72487c3036e080c8168b9f12f2290402e40878d8e3a1c3628e8d07ee3194b0f83a7032a06440e9815f1b02380c724808727b2080c1d48d3481470c3c04286c706061a7401486f50de2154400d806906921b541af836501fe22c4168955b02ce08c482480971f9e05540c8840d09660c040d88913055a0e543ea879a812f141421c950709c502562cc94a10426007cb0f948525be073a042c029251e00a4401801b06921b541c193610c0e02140bf9291240a0d7c7a58f151c720e2c79b90ed029e0394a0e808f833e37ba042c0290706006c034842306921b8c7478e9306be0d9418982d12ab608fc863826b032a06446e78d891c164f643a8874b0f021ca41b89587051235041338e6c80d3023c00884a700360d242a7853f00d2025c1af8f57010a126404a40978022006c047853f00d2028c2a8854f094e00a41be80a716e602145c4861f0c763e6475180970de2062415682b5207a2a52053c069002214fc2a7808f094e025424c8f990e120044047853f00d2028c2a7802906fa0b44aad90c71fee05fc0c88eb518021b1c0e891a309c5028e2a784a7014602145c485551f2d028e2a9829d012b030c5b74069802214fc2a7808f094e006c1a4802923be209c4188feb0e2a02541af8f571d1201a404293fd014615440bf8189030a15ec71b8d9b1c2e146c24c84a1255d028e7b19519252d0256008853f23be153c04784a7014602147cc80950e11028e008853f23be20b43e8854f011e129c00d8fb1014625543848f988147004429f91df0a9e023c253809580520df4419871710621d6400d801106920b44aad90c702aa3fdc0ba81770222044c04a80a725e253bc30680a306c9029e418875902aa05dc04a88330e2e1c542a8817f032a06442bd857d1d6a01046008e0707e60c0c3628121072a0aac3a782070a75028e168837d25e2) (q (ReplayFast.packedGroup 6 0x149463c80050e0900de00382dc800318442ff827500020e942c4808e803b141401b801d012500de34084e1003a00dc2829343196100de01b8c650c221a1c196800712a6007401b89090c2217fc9c38272806f007448486110bfe4e1c01b809101562de201bc67b003a1414484860f006e53dc045803e806f02bc05e8505003a24249c380970d5a162c2c6934318e230e4021803709da13e4a218c6c803b14140a58ff70d02138428280a32742321400e8c6504f2184434380b0803b32140a58687003a02fc13580ef04321c141c082c8803b052c08f801d0cf61b2c94286268147141480285052742001c00083a50c221a1c2c48c790d8a56b44f593b301460cb4a058c64818300041d286850d02162433d82150b1d02fe30885ff27422de205ecc6f01b6317a058c32d064d025e04b8c7d03fe31fa057c00107da0fbc67e409392124d6c7fb4037800200dc049920e8157110c54d40a382961a1c13586f50e09025e63e8c9a812704e461c408f9916533c146408580020e9430785ff08a2153a03cd2270b4901b629f884a807f153c319803e80d3307413886032076074a016cf651ec215dc7ae401f840a07fc764400f921a41040eb4007801e001c7ed8096802702bc0ae802c800f003c0978069003e001c0bf801306b63a3a003c00f025e02140348013000e0d6c03c4007801e01b403480070026052c129851106c6007c66c406d812601b2042c0072b3201b6007812f00d2004c0364069801e01a4097817f011d01a60078007002604bc05e809721da4d64072835f00d233640588084812f02f4049d4cb000d022626e918480f3007c04240759e8637f416f8ee880db0d6c05540078112003c03c80bd00da001c007807525224cb41bc954d2676057404b407580d2001c05e806d001e4cb403a406d801e01e40078569000e004c27680bd252203ac9e4817f0312062c13e81ab26a201b40a48def1c36367c7ae8e390ff60354060407580ea0312047c013017d001e047800f0126028c05e8013001e13b479b8f15040a03140bc817d2c2605ec70d8f4b1bde367c1c587fb060e034c00382890ea244fc77b876f268208fc15d40c58026335c66c800f096e04c4287928d02a2032404240a3817a4f24007856902fe06240c2818b038201e4009806d1c72386c6cf8f371e2a3d2c05180f90512220c060cfd727c902fe1af80691d1d02f6009800f011e024c747406d80d248bc03640a981523ca205dc6c31e363bbc1478d948157007c74740a99e46365478f873b1c6901d60be8074805312dc0144095812a473a053d34321c1028e06980db1b2d027636b957c804315d401040978a26013c45040958cfa143a049c12f00d1023e03c800e8117099c3f5821b2c210226098800e810f174c2cf4079825e0d7a00fca27003d01d6098923f207101b644785a321fd004e009870480d3097c05f83be80bb155449240418aaa1922014d34309a2143a010c3f30e41007e1158021154d006e9f7901b09c9004e00794c3070604c4a8b856b0036004cac4401b870652cca6181310ad601cc0389155104a1b1c8124013870652cca6181310ad64d5c41294cb0d8e53e4876400f802600a4947801b003e00a41af837d0026003c90280a30322056c8c58e0b0112373a00dc01f00360044009800f005247bc56f80410aa60f5405f8e8a8083003c00880290ada010200fc01300524a3c00f835f0052004c0bf9204803f004c014928f003600440078013005215b40bf818b243602fc02e81571c71004e00d8013066e0cc400f8079001e00a4a6194ef00b9004e03c800f0052006c034835f0a7e0df4009801f0dfa5464982863500822b24045828a80d300a403c801f002614fc2a78f631d1202a400280868027007c0148ab1003601a41af802906ca4c7c1be801f2a32003c03c806d2ab6096c0aa82d1211a1bf430386350c161ab4a798633046208fc36a869d0502004c2c881ad034e12cc03a8491011e1d1400c80950aea001473b8dc70126393a04ace7b1b96394c049c13b0bb9023e31982f1037a2f3413680f108a20edc0ee4075808214fc03a808ba52e0ad437940758a7e023c84d406d86be0df41b286330dfa54649489087064205e4118921f0602566400c827480d301d4034801f00522ac403c8c6500521b5434e810b003e54641c194c304b601b203ac01f00f200a403a8ab0811327342d24069803e00a4558801f0052546403480a6810f3d7c2ba8f5680d3007c014807500f10176555871f155100fe26d8450803f1c24014856d0aa2006c03c800f0a7e01041a8801f15921874414401f8036003c03c80290ada01041a8803f0dea007c051835e80832b7c38f8ad6803f006c03c806900521b54378803f0dea022429f8e8918ca021c69a869d1cde108c051801f032a0644045961f0082360470182ff0c5e18cc222918f01a204dc10682c30bc23a0c72482cb111650741008cf100ba305a00fc0290dea1b5401f801b00f201a4632853f1d121a7480e88f10de20224043801f2686507416982ff2ae6178414f9214810f039c05d92cc80d300a400280290dea061401f82d300360aa417d82d508321a2433f86d5018202c400780a3017e1bc40bf809526ae1b4499284e7073611141db83b90762185c2f186b5027e08cc9488bff018900fe03c8029001e14fc2b6803f00d2) (ReplayFast.packedGroup 6 0x3479781891b2a05fc71a820700423cac04781f30b520094203840307fa01e2012c151001613b407d8e1119660092047c0211e56054400584ed01f638440068f2f02fe38d407c81891b2a010c659802b035a06c4763803503de459c791808f004b14ac08880070049023e041840708063ca478f9451073245fa03ccf231e523c7c1cc83c480430034797817f1c6a03ec70880f9027209ec00584ed01f6384427c8f23001a3cbc0bf8e350312081c39b80792792062c01088150add01e66ca845908e6492416d8f28804300ac0f783dc80170034797817f1c6a03ec70880f900163cac035874f0e6e06246ca80211e520b6c041890b093202e2010c00d1e5e05fc71a800b02c23caa005c0fb1c220034797817f1c6a03e40c58f1b03123654103851702a2026c005849101da01ec5478eef05420a3c44b8893025a049c2bf873d11e2420409787510fca0c0c16685bb000e221c3b38783062a49ec43782e280170034797817f0312026c71a818b01f638441038f290016013c281944708fa353c0108f1f0852068c0f280b52aa6079c1938f148043140c0ee84d50e6a1af46f0400b801a3cbc0c48f2905b603ec708817f1b2a3c8c054821307ce002c04a400d81f6384410380211e56054403c8e3501f2023c6ca804901be003445a807b1e523c8c20184fb1e3e49f43ca8753024d023e04784ed0aa60042047c0b300f20084795808f0137101c20183fd0151023e07d8e1100f238d40108f2b02a2081c047807b288e52240678d4f1e52117c92486c10e6a3cb43a687fb0401023e03c80fb1c2238d407c804f00be3c8c232808f0e9e08648768f0a811f1cdc3d0942b28a205041028d4e80f300847958151040e05ec6ca80791e52117c04d8de109a23cb426a81d30ae63c7c00883ed09da148c04794011a9e3c8c027847a813705ec6ca80791e52117c16d80211e5603ec7088207026a03d441b8f23009e0ff4a238d4f248a50aa03cc17d1e3605ec6ca80211e5605442a880fb1c22081c0768407116a2a3c03d8f231dde0a8427d828f206a224a010c0fb1c2213dc0b28e3502f6365401081491bc21fec01d874b0e9e3ca43948737013601e46a7409b80fe0344a1584590712108c003809a80434f2415481651c6a03ec70884f70272010c10381b7024a06ac23d8c43019e353c79480310041059607d8e1109ee07fc794816181f6384407c806b0e961cfc0aa93c9188605940b041ff89ee15d4485412580b603ec70884f7027206dc09287530f6a310c94e851c836f05f478d817b1b2a03ec70884f70a2e15441038de101ea00ec79480ed03fe01ec54781b71dde0a841478892843303ec4418e1084273c8c4a1845b03123cba103d3571cd90816794936f1e3d08062688de082cb38d46f081650a164ab479641ff9bc20f8c203840107f63cac78f8f23027a0e6423284f307861ebc39f81ed800e045a07dc1811b2a050c0d580fb1bc205e471a81851e5e033c07280ed1a9e142c794845f29c250b49248f2d1e3e1cd426687411e5604f493840fb81f6050c08f41eb881223b20e9c4230856074a0eec4832346365416d947e83af05bc939945883a750dc6a74161a4f63782087c4732345025626a8de080f301dc9568f2d0a72053c78581431c22043c28b806f012a01e427c8f2308e62404271407982c201e40b2817105be38d478a8ff91d8d025629c85171e5e15c404a801083a303d494082df2919073e447834d068e168c4cd41bb837614844e041c1868a0ce442741bb86720cfc4c541b98ca61be203cc0790ff506de025915c835f15ac0084129816620d205bc339045204a4333866b2a9602da0d4c4ed0021069e34786a12b2106967e3871303d61e420d1c007138d068634e84b7020106764bb85f5031a261c4bf80971309065e25b85250ad23f620c6c97f0bea4b840c68551298625ec209856b12fa12d44bb89850a7a0ce48b8852e831b26144bf85f525c214f44bb83390dba209c84e94c3156225ecb06881f12f9061e30e888082ef18ec3fe417584ca02ba0b5c413015d02fe05f89e90d4a28120b3c6a3032d058609c80f524f1057e19c829082af1aac137400f825e268a000c001001d0226000808881870004061409d800202720a9c0010501032600080c88297000435b413f80022472095c00124e9046600092d4800700040014113800211c2088c0012839042e00091f4821300048a541038002185a080c0010d1503fe097801081e302cc23540db825e279a06bc6e721861aa44f140d38cca5732009d33b002503368ed882e818b08b435186372b89030606b888e817f1a84b2040bd80020bca058c0011f9d02be2b0831a811f10ac0474015857e0052055c0d10e65028e19c878c812f0ce416b40938a82411c4008665082219bcacf852e80cf0ce4033409187fe166a047c0d90945022e4788432810b0fa41e4403f8402241a00ed55d0601000601f8007003a0004384403f80024e2a00ed3af00030074000948901090006042801d007e0004946893f0a9e0074946893f0b1616342929167000e181c308914f265a4d5c06f9165031a0a943fa808b084e272c3ff95d8800300fc04286c701820074946932d0001021600e867b010a03b4481801d010a4d5c43a4085803a1a0433d803f0da21384acc8084811732ac64c8287183500fe984801d803a))))) (q (q (q (ReplayFast.packedGroup 6 0x27542a3854f13a6154c7cb41a78aa202942a081e513a9029621187fe81474a2481b8014811f277481789fe80af04bc21e404d8cb655a40db4015809a0054adf8128802b18e400a808f0dda015c2a88c9e811f0db40e0405780ae41dc2ab89ec802b005402b808f20ee58ec4ec408f86d61b94adb89a280af58cc86181c4802b01242d480572b8647f4b19819d06ce0dac10f895d135a175c00a81310146222a02bc6e30ac5013631c9135025e084a024c04910720132024c1d3009256fa026c1d300ae07fa024c04d0e2646cc334834f0eea234c8a092890092074c35480570b82029431082b70c7220f441d88410fee1f7c3e4871720860e4c1b6819d011e069c1ca84ff0ab600420d3c1a704120e520d3c3f5072a0c243c287870ee61d7485b854d04a2093411281c8811f588c9438860809b015c0088057040a0804026808f135d013611f86e3034e015c0088621056e1aa42ad804d093a126411f86e3040e032c1e8903f041a1784b0890170e0a1452103c0570022188415b86a90ab6013424c89dc8403015c3cc8fab03a607fe53a801083a7015c10341bf8c5e08d202bc1bf10821c5c052808f00ae3f6c09789ac80af06fc4208717011e015c2b4800e837f015c0df819d03a60dac0ff41d3837e067402b84ed056e074c1008227066a18e421241d382c227520dfc6e3047e09f40d3c70503a5015e02b823f0bd2074a02bc23f025e0dfc0d38131064e01242e08621056e1b8c02b923b0606086c1c781bf043e157424c86a70099086e31c879b0f321c4c86789af1f8a26220dfc12f128a0e3a02bc23f064e0adc31c805728d20dac1139265047e0c0c0e7838e834f0294310812f135a0cd4113841324c1012631082b70616201c4028fab034e06fc3898049025e262494489ae837f414c10341a7834e188415b830b100a3eac02481ff037e56fc4e941bf8c7206fc16280d6840308040ffc161001d069e31082b7061607fc4028fab033a0db4aca882303b21df431c8223052a47f43368b4f08c601240d39077025e0f320ffc8051f5607fc0ce4213840227820d3d075001d029605280490425029610d823f0dc61ab438081d30b921704052821f034e4a1c4ff421fa50e071210dc23f039e08fc37186ad0e02074c2e485c10c4218e494389ff28c204bc16e42138c420adc18586a110121f4459589890c420adc350830b100a3eacae1812f0ac2084a0b7c16f24f5086628c84ed04320cc410d882d0fa2087c17289fa843f146427682190662086c41687d10d1e409c2e0821f22ea274210fc51909da086419881b4843714f490e421993860864af9834f20be25c210cc6ad0e063d849518e8e83df187429e85552b9a4c9c41786731e8904a610389a513d227844f389b703de14f44f3861d043e233403387bb105e06343ef89e10252259415b8103043104a6a8c85510ca61b5408c810b13a6103431d8499020611ac156812883df279c0f788310e2a068c10d8067031a54642a8909913c1086e0d1821b13cd087e41381ee8437151c4f0400d8db20032109c213040e27a2109c2b70c42086c32589e30b92084ca85421ba40e1ab43844219a986274a109c8090fa22cac4c8420793c2081610088390e26279c0f789b684031b8c10082dd2c650806100819d06da26da100c639058a035c0df89e71f9a274a0ffc6e305ba47f20f9c61f093254644db818d2ad2201c4f3871303df4a244c840b9896e42849a180b882ef104c0bb41e9806e3ae20f3d517002107962be88a50fc5077624988111fca15e20e9c2b7015107161e6836b1379012631c8048834b0ce41b482b522660ce40d240f181e220d2062c61d0d1e575c1e087f32066031438988090ce20e34a8541c182c206720dbc5c1035b4a1c0ce41ab8c8e58f2009c4990af9003600680128327003448d4153801a054a09fc00d027d027e006809e82fb0034a234165801a210a0b0c00d03d1057e006847a82830034455412d801a22a2093c00d114d049600690b8818f003445140a3801a226a03dc00d11290196006841880c700341634061801a01ea02fc06d0a11013e28d857a801b001c006404d8c720cea025cfe70dcd0126867880504850036434804f109e01240ce87050019012602481550096213430e804f10da01341e88857222e2172025c84f0c3a013c436806100be018c032815f014607144224049809e21b431c861d00c2017c02680490096018c032884f2ab621340e0836b02be21141bf87ed038a0a841818506809f213c42e806100be06ac0938125033a0ad402780c71099013e02f806300c206ac09282c906fa018402f81ab10ba4fec431804f0092012c0329305183215ac42b84af10b612641e08f20824b0134024865316420492093c00d10062112006c05f00c609f415a800c824b018402f80490096018c032847f2ae50446331879d052d040e31d95e881f7155482c40b9a39e138c286869f032502d6122819c8167001c4cc40a98586002a04dc5250009025686686da811f0dac45e4079882202ba039c40900de11bc48f848d08ee040a012c38d00150036164800b9cda003479781890316365478d800b1dde0a841478021800e0672005c00b00420094795400b80f209f400580fb1c220034797817f1c6a03e40c48d9500e63cac09c84f91e460fec79482db289101ce039914e80f3) (ReplayFast.packedGroup 6 0x1da40c994230eba32d40488c80808b007c2c28581154100fe00f85850b0200fc66983f1075500fe00f85850b020eac205814d0b0e160402d83ed07ca33146618141193a318c01780ed0ed20184a11875d1902071c11f8247021a2fc200fc01f18c500e62c38583029a23b4052402f8b060fbc1f683f107ca331c6628cd31986054407681eb2846323c0fb8c80803f1e5c3a380031882007c615800724f5007e3d1874900063104029933901e60482001c02f191e00fc0a28047197e000c0fa81fd03f2334c64e812501d6318a001c003185600cc0238cbf007e00bc6478045003e331c02985870b06077c3b38063042a022c64e8039198a0fcc38e80d518c606046084039880203bc01c408b807e018c10a85870b0600bc64781df0e46000c6158033008e32fc022801f198e014c3888cc5080222bc63140638b0e160c0178c8f03be1da43ae8047197e00fc0a2801f198e1604640820b047e018c1f983f7198a334c0a0821d193a02b41238bf080c7161c2c1802f191e077c3b4875d0b023204105803f00061dc43e38767185600cc0238cbf028a0114029871d019e027c66985d10d5a0ae4aae8c9c8007011c65f803f05d62f740014047807e0bbc65e8145005e323c00f8cc70b0e16142c1858107de018c0fe81f919a632741d587a90f461d9c3d681e3051e30441dd83ff19860f1c2798199199d00fe0178c8f003e331c2c38583196a07ec0ef87690e4a011c01f8cbe808f32d40178c8f03f6161c2c181df0ed21cfc00f8cc70ee21f1c0238cd3268630ac3ae80911902517c015802300a6001c08b808b01ee063c62a40918b0e160416f81c880c7161c2c1802f191e077c3b48725003e331c01fc5850b021752017d34305ee32f41788cb505ea007c6638053185600bc3c287f9007e32fc0238cd304221014af18c8105be206c64e8c63028603ac03040478b061604357820907ee174201fc01f05e20bd401787af185600cc65a8cc717ba161c2c285830b020e941f783ab0f521e8c3cb87630e8e00fc64081b120322e1434f810122a6018c048807d1986011c1e3870b09e603dc667819118a900be6158cb5198e2f742c285810e7e1d74392803f1902406434f8101005e175465f402f8d3e32d466383b9098e16746648cd30da21abc017401f98c64d0c615805317ba161c2c080ff19a6059464e81050f2e02e465f84d3098603c409580bd1902007c65a8cbd05be0724b1c881a820b4d0c0838c2a81ff03fc9a18c2b020a32fc05c8797020f1d1c083817918a9041e02980f703d904165ee85870b06134c261812b196a08240ef8c8f05ea040207fd3431856014c3b4873f0e4a02e465f84cd199205e462a80f7293d03c6201816528be23d410b802b036605f40829380817316142c083ab075a2a841f1842329063312029cc6300a6331c09e813918564d0c620405380a6310409a8c2b02662f740644059ac263152029c05300b2161c2c181790306060462a8cbd1822020c05c8c8f03be1ce4a0940b982662f741788cb50276032461540a583be323a04ac00700a303fc4d38051033a264c16789f10d2e0ccc30e809506d226e2028c1e713e2264c4f980a31371013631d868f0c3a013402885a30ce220bc3e087df0cb6197c2e085c9016a02944b5947b137902de1bb812d1f7101464e1947b12e1013604d863b0d1e187402680510cb6201c3898671066206ec05b9289017102dea9b899e80a317042e78051136645d44dd40518b921704209863b0d1e02dc0c681ff25120d2c41780510f820ab412a80f0816f18ec347861d056a02dc0288331069602e6a9b8988814b104cab683bd2aca119a026c6ad0c3a270c4ce9289069620bc5e787df009a08f204dc61f014a02e431d809b0096041c8348a0513861a3c2a090bd0b7a20bc0e08a00820f18ec30f8a0714061a84adb883d0fbe196c2e489ff009a2702025c09b017218ec0528107035e145c2928111002215742a3804b0cca447a088c40f0c76187c4f9827f13d215640ee8111223e15e425e8a01077a199c3f385c1234e17ec3e087df038906be083809b017202940d781d28223103c31d861f08ce04443de87bb0b821edc3898805085e10c43b586df0cbe0e944fd8249118e25c20e9c27f03a620bc3e7899c83a71a7431d861f0fbe088432d41af835e041a069c82f107a034a0d7d0690171034e0698800820f026c21184a70172029408381af0e0a3e620d7c423041d041e50387050a7227c468482011381026e05c80a5035e026c21184a70a9e083c7cb81d30021026e08381af0846026a0e9c55903e506be05280b90846129c2a8854f041e33fc0d781d32421041e0838ab1014a280c2a884230efe083c0f241078846129c55880b9014a084c0d785510846151c8eb882f020e074a109cab1035e15ac12789e6840f545c0c64201802a15740e9883c83ff4a1c4cb41d3881e18ec30f87b90f821f7c2fd843122b2090408141c5905606720dbc0b50015069e2e1826e817327744da81a7036e277c05c863d2a32063205cc1c5136a029405c89db0d1e51ec4b1861f036e277c32d88070e263ecc19883392a6e268a0e2c9b5014a02e44ed861f0b9227644c79289105e07063ef804c836f028c4c740b98846153c21184a713aa02e438282b08173069c21181b70137153c04d80b8836f069c0528423094e)) (q (ReplayFast.packedGroup 6 0x1442ab8045132212d402185390d523f4c413864720c657042f68155133625cc36f868d0662049c058402d80362674028802d133501162b48044808f25d4000404580a2006c4ce8557008614e40988c9f132e430c41f87150fd215ea021c99b0036267402885570c721874049853d131a034c3ef80430d2a05cc4ca40438a7a006c4ce8557125e17144c886a70ad2327c4cb403d802a40dc466402d812e262a00dd4c3007a02cc4cd80510a7a006c4c8898f005a061cb0686950fb226543ef832b22e900f63568709007900fe0dd8010807b00f4a61898e807b014422c809b131a006c4c884990ab20e0c86a899708261aac0ab81a70b8245d44ca401b9746262ca61856b13361c2401e80a70c96006a01ec56b21062624a8b81a5033900ee04d89ce80730b0c0db4035826e0742019c23f039d00c6afc8a04805b012c4c640279c76058c6f840239ab605b46f8401f8d3a467a008c007002237bc00f93d71c350046747803300463a3c00f8e1b002238e401380cf01d6037c072800b1b3e35640168f6102720fcc018845908ba3d548d18f4f006a1d2c3a787290e6e046ca0382af27c900d60088e39005a3d8400f8e1b02724932018c01f129a386a016c0111c723a3c01380df01ca23f46ac8d9f0922008c26a84d11e9e252c7b292db02d2116422e8aaf1eaa0e5ca14402799063a3a008ce8f02fe009c7b28f690ae6008c00840279d1e008c2688f6102fe00442ba8f6880473a3cb098e390062007c70d80f900463d3c0138f6107de13b474793a5188600b2018ce8f0292336404440279d1e0524018402389aa136c0118f691ec23d942b880948047008c6ac8f6109da3a3c01e801f1c3603e4040806b0e9e1cdc74781490312062c6cf8f4b01a2219ca0982891dee3c54075820d151e0fe42008f5528223d72011cf610046009c2768e8f003e386c08a803c804f136c01685691201008e1f9936f1eb9007e747813102f238e4013801f1ed206046cf8035000e37bc07b8f61027a020c08b873d0eaa05641898022806b007c7b480271ec200442ba803398863d72013c131003e05e40a180271bde00c666c80c8804f4a3471c90891ed2067c011c0510aa604a200fc1851d1d00068ba80270d3e0ee4000868309ce102c304862f1c5e105c2f393ef0a5200cc030957901ba12241d99442800300040378077004e007c317869f077238bc8ba8fcb08b2108c48680990062008c2f38ff327de55e40398113000e01bc0118ff3006e1c1424a4001804e18bc34f83b91c5e45d47e58417006655e4a0283b301324d0400080230caa3fcca1a933f09564fbca218487000e067401a8fcb268245d41258f52806b001c362800b0d8610b40cd852c806710242528060804f007c317869f077238bc8ba8027081212942f38061029200cc36b8363064e319a019cfcb22ea1024317869f077238bc25280610062092c4868149099206840a5807303d100c620b86d50ca2030a013c62f0d3e0ee47178fcb2af2009c017c06f06323fca00fc62f0d3e0ee47179175082e115485d80e91fe61024011954f0bcd000e0018c41006a30ac07a8039198e00cc035874b003e32fc01784010b0600c422c8085198600ec9b68bf0806316142c38003188200d461580f50062010c386873f003e32fc017840112022fc40b7807f1992304421d84a8807300fc01c8c11003e32fc370802e807f00bc01c8c11007e330c0018c41006a30ac2c2858308b211e466784fb07961e543a987fa807316142c38003188200d461580f50062010c01c8bf100fe1c343a593d8807f00e45f8802f00760c94631403b8006310401a8c2b01ea00c4017804308b211d460880d100fe011201cc01f197e4dbc0174035803e32fc26a8cc718c600d45f88059006600c40018c410086161c2c280f901021c343a5806a806b007c65f8031005e10040018c410086161c2c28581087e236462a80f918c60524482815f289e48a464081f500fa08fc387403389da00bc00f8cbf000600e46204031805e007c65f8033006a00c46158c8117e22414631403989ee13e4667810f198500be631801f197e00bc6638403198a000c620804300a6161c2c28151007e315407c804717e200c4040870b0e7a00ec60880df00c200e49388c2a8077000c62080f9007500e62c285870006310401f8c5501f2011c5f88031008602043868769198a036400f8cbf005e331c201805300e207d438d803907ea334a023c02f251a331a01fc02f198e00fc9468bf0807f00bc663801f197e133466480031882135461580f5198a014c0eb817b182100be6318cc5003e32fc0178c2b09b6318c662802f1856000c620803f01f2016201fccc5199215dc1f98003188206a49d2403b81aa007c65f80031882010c02985870b0a1c34022874b08b211740918cc309da468a017c01f197e000c6208043006603d401d8ccf007e13b427c802f198630448d180d508b20114041817f18a901162c385852a1900fe01d8ccf0006310407a803307e6007c65f80430b0e16143fd874b0ea61c343da807d007e15dc664943b17e201fc0408c11032a315201fc0530a3900ee001803b188100be00f8cbf0006310427684f90906330a00fc5850b02007c01785d5198d00be00f85850b020eac0228cc5080e318c0a880ed00c207d401f8c2b07e20f940178cd31986) (ReplayFast.packedGroup 6 0x156424c8413007601144fc805313fe012c0d640538d56069a022d1750ba61704022404b8b02186c49b403d807e003200fc0510a7a014c025800d0e0a0ce4008861d003e00f42f28831034a1c54033801313bd019e0ce823f023219540658c2303c2301486b837f23ed014e025800d0c3a0ce4107803d13a2069404d81b500a60672025c04b0a7a019a039c71328c6006a033c01f001a0ce42f28827213a01cc033819c80e71b543299517021604a420690c88097003419c820f0bca20c438a94c30026017200fc07300960d8c006833900ee545c006833906c601cc02894c3000a026c0008081003e0adc7888bb10bc2405c43d4077833a02d4161952680e71c14027404b809e1c141b3800d07020ce40ce80b5269e47fc00d404582ae27fa006c051001a01cc025400d80e626c44d789a3001a18744408061008901ce4d7861d00ee26b40399117134501de4d7868f010901ce4d78087079a1a9c03b8a5d00e5021e04489a90c7226bc4ba85d31342480c14c812880ef26bc29e855704ba26b404489a90c5e0ee404383cd0d4e006c34b8076811326bc29e855704ba26b434a8973032e04a2042c6a100ee0142041c00713c900be2d9802e8103152c034407f86ca0304008406f80de014203ec4110a8223a429a4073934201f40398b0d161615145948b03032e068c5858073161a076c57a407d961601cc5868b090d421a3c58280778aae14f42e2407396162c1429e8af50c3a268446b88310e2a004ca618b0280e303ac953406f940e0864502406b942602a2034c53d00a1018e6d080d51ee9018629e95cd105e1f7c3e0861d0aaa1264993882b2469017604d89c4803f007c4b0405ba95e23da02ccfa90f76574a02ac6a5096a19e2027c35b064e0042026c007083d011e87286ea8087183400c93e704e90006000854e807f0d7c01f4041854202ec0ce40138aaa004a017d33b00d100b64e8816b138900a6003801a803f00b44b8802f00a201044b18043051a007c1d2896f051a14f434a859500ba1704b2980e2803f258c028802d000225bc29e869500522bf40c3896d0a2e007c4b240438082258c028802f00021a7c1dc91750b8225bc470853d0cc612f4403851720c2467cb068964808300b402c402f805a25c402885552ae100b6016855700a100b6000896f11c200b4017896d008e010c4b1402fa2ea17041dc86390d42570c347883d10761f7c3e8865b0d62579424885170976113c271802f023d00b64b7828d005a25b402a801a805b0a34028896f0d2a23844b9853d222e25942e28963096e1494353931512d5003634b801a8003000400683650b461c24008400180020d9401680338d3a02dc058402d86ca00342d18705002100a64b1849900990036000802914061a740168a0706ca25bc01989c100360144a61837d001a277499d83b303aa27e415b8499284a070c5d88ed0805300b4503800100a214e402780da800300b402885390002281c01481290082280c027d4c306b22772020c02d0002281c0148129135e25bc113853929862774b0687d90826238431d8bbf097e27e44ba89fe805300040168a070052530c4ee4029864e00040168a0700a2155427683630ad604c40148e1913ae37aa000c02d00a214e4000805b009e01045178971140a277c3158227243a4be4413867302ed0106027805b0002014429c80610c560d0c02081290aa6018c90e85192381018e09480510e5a276a020c227068618ac25b9517033a018c02089da80c7545c0ce856b0d1e4874417882d0fee49743e895770c6a192c45d89d880c3013c02d800100a225b44b1868f00c2018c4b240618d1e061a027c04f103e0182031c1ef040d018602d8001005a014429c8a2f12e2277c3158227082618ec91980cd25f1013e02d800100a214e421181290aa612d4030882f104e20c43bc87df213a1c5407d90c912c617e42f685f1082a0d0c428885512c626d40279647056e216497e904329d6080c24f926680c30c9c2f2405b800200b429c895d1362268c02d81292c1a1f6c41890db133d016e209895d13120d548f28363105e000c0468206808b081c0944001800200b402540018a7200b4022805900a20d0ca618a05243a086441789e90fde12dc2b4962700022e5c4fd920100350116016804500b3530c4b84045805a0114025d4c31361011629c802d008e011434a87c5298621ac050801a808b530c4fd402d805a1b8c3828038805b01440258049005a14e4022895d0c56445c4d1804713521a54497805382c204a2022c04b00a214e41b980448097012401680510a72012c02c819d0aae014c4d6922d02aa1bda029c62b222e155c350868f118a014c7db863f02aa48b44d1875f0251016602886470aae014c4d680590cca58d484240598c8e014c497812f13c9014e347892725cd012e4b6895d118a04bc4b2404992de01244e040458c723e4c07e91c9040900b6028802d12de14e4022811d10723f1c977801a808b00b41b589c0805b014404b8557005a0c4c29c83270626011409485e5104e3eac0d5819d02c226d2022c6a9096a3f4c41386df0bd617b4831402d8a720c4c193878a8037266c00d899d005a263c30e8043a22e0142016c04b033a266c0168989003626740288557008a264425a80430a721aa47e98827237a153c0df8994809700b44c4801b133a))) (q (q (ReplayFast.packedGroup 5 0x184028400f8e0a00fa002c68f0d2e02ca000c00500020082002c37b000a0d9400780010dae001c0ce86530216051c3e18064801f0014198800f2986001caba809500760174141809b0e5a068a007c0010ca60082002d4c900661c22000c001055a09f416182312986025400780048003000415a94c3012a001c01489c10d2e01844da401180da017c0284001800a0254a618029000e0004118800f8a7a00a4003861d06261f3c41788270fbe4274081800f0652274a000c069246e00041b28f10800b001400389c0800b001438494c3012a001c097803b13ba279c24c85550826072c0228155007a558c995400580220ddc0024011802208c482a837d04fa01540c8819502fe362474982890016485485f8c00802309f403585a300210016ac186f90ca206e486a8005001652bc161928b07be00949538071004e039c11f8d411b12467400380aa800b0064ac186f90ca206e40158005002500ae49e8b3680270064ac181b900562a54548861d0a7a012c009402b8032560c15a8b4316921874025869d100e0cac365402781c24a9a012d58300090066ac18005012a009c37c865103724354015869d28e21b2c10e830f004a002c9a994af00e2016c749888d20de362400c828f1dfa00bc78140198d3a17f436a801905d204242d3402f89f2382c1788e5e804b00ac34e86cb28e2009c37d8043004a0a2401a802e80870bc40cc86c2806b00d427c8d770312382a01acdad0312465a017c289050a06e437c86fb21aa3bf46d4802f2752013c0ca823a8057009cac186f90ca206e486a93f107c20f7c952802b0da653f4a5780ba805f19442fe828505123bf46d48b9f0085009e0dc8020804b460c7b640138fc6004a011c0230662000ca6380c080473a4c0118025005e05440a4814f02863ddc6f880271e7238740b8943702f6098c7bc844300c63b647ba83f3006900be80b80248047009401193c51d250096003800b00b2356c124802500a60cc40174059804a56647494025804a3ce202ac37d2b2d00be4b7802f000500461b2801080a70d2c1a8801a809714f48308713211e03ea00fc01f025100f630e861b13f1007e001801f1386270400695bf00e620e200fc003298626d4028801f001a18740dd872c803f2704001c35f001a06ec001801f0096280c00d8693059e014401e8055025100f6025803d156215ac01ec04b0dfe00f2025c03d0e0a0e0c006804b0252014c00f80510ace27742aa84992a2e15ac0ce8f71056a4a2c78c405386d2081a025c01f001a0144a61803b13ba156424c863b082601144fc861b0096067402989ff00ce170432d80591009019ea6189dd00a2) (ReplayFast.packedGroup 4 0x26fc4de89b7138208c4815833102cd003e0038375046240ac0068261025e0cc482a8155000a067481f805725a61c24005856f001e1efc75c81cd029e0c42002c007017e00a401b802500de191c01385ed00260014991401393820a8c501400d800e04bc05f823120aa055481583310052004c0068021003a009431e80190dce009c41c840d0e2640ec5ef85ab140500665028a07003245bc31989d0804f191c373883920c24caa012c9b701060a8c4f4401d8c6a17f405f80190dce20e43898bdf1382280c1b682b5060a011a00cc9c3140e005c2e085a100610036006801303b208c482a815b02aa40ac198800706ea04bc01494d503e2006400e80250c6a009c01580d7140a270c50389df018a2802015c83d10721fdc3898bdf011d009e04189e7084227a2012c231027e47dc0ca942704ea1c24318800e803b0a6c04d813f005a068a00cc15b207e195403d82690139004e0978036801b08c482a815b000e0dd4097902b00520b4436b81bd001a013421e83d100421c2415a800b04d2004c90a94af018e3fdc85f901f29d227d403a400d846241541688375001a001c3848019008205ec75c4019803a42aa009c01d0d99003e4fa9636801b08c41ba905503221a42001c0070006003400f800f0052001c4e086972a2e06744e094c3136a)) (q (ReplayFast.packedGroup 3 0x64009800f003a00840ce8039056a0014118800b065e006c130815d014600244fd81530b864dac5004021803a004c00783310032000c00f80010dae484c0aa802100362f7c051882713d24274012c07d13a20b7408c932b0826277a010c00d00fd007600189b7003e00044e186a90026003c198801900361a5c20f85cc8033000c00f82d10006007c0008a071382012411889e70dae003c197833102aa158405780790826273c4ee81190f3e0672009c00305a2007a007c003003e00348e191890071000e0978002801b000c0008704800b0004118905502aa40ac198800706ea04bc0068261000a0674969800f1386) (q (ReplayFast.packedGroup 2 0x277420981748017000c00f80010012281c02489c1002a210438b86d7001a04640ce82b506da008c1c940098006007c00d8697001226dc00089c3002224ba004c00d00fe000c00f805300362f7c413909d0146002411b82650006007c00089e90dae0092004c005033a005c00d40058006007c000800d0b82) (ReplayFast.packedGroup 1 0x38003003e0dd4001801f000200140048a07138218e400a883d0fbe003400582832a0219743b6819c801b000c00489e7003e000450380490462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31122 : (runProg 6 (evenMask 217) (s31122,get4 s31122 0) p31122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h45 h56 h64 h78 h79 h90 h91 h96 h106 h109 h112 h120 h123 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s31122 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R Z4897 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z6022,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),(R Z7191 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4182 u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1131,(R Z5244 u96 96),Z1131,Z1131⟩,⟨Z2020,Z6361,Z2020,Z2020⟩,⟨(R u121 Z2939 121),(R Z7444 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4526 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5520 u96 96),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2215,Z6658,Z2215,Z2215⟩,⟨(R (R (R Z3312 u96 96) u120 120) u126 126),(R Z7622 u64 64),(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4779 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u91 Z1597 91),(R Z5707 u126 126),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6936 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3550,Z7801,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5083 u90 90),Z1023,Z1023⟩,⟨(R Z1919 u109 109),(R Z6098 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7291 u64 64),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z254,Z4250,Z254,Z254⟩,⟨Z1176,(R Z5305 u126 126),Z1176,Z1176⟩,⟨(R u56 Z2050 56),Z6462,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z3000 57),(R Z7474 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4618,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1479,(R Z5569 u112 112),Z1479,Z1479⟩,⟨(R Z2268 u42 42),(R Z6716 u16 16),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3355,Z7667,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z753 79),(R Z4814 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u65 Z1700 65),(R Z5797 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,(R Z7008 u64 64),Z2608,Z2608⟩,⟨Z3620,(R Z7850 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1079,(R Z5158 u112 112),Z1079,Z1079⟩,⟨Z1964,Z6193,Z1964,Z1964⟩,⟨(R u53 Z2818 53),(R Z7396 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z310,Z4376,Z310,Z310⟩,⟨(R Z1229 u96 96),(R (R Z5347 u90 90) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2163 106),Z6538,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3094,Z7502,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z574 68),Z4682,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1508,(R Z5607 u96 96),Z1508,Z1508⟩,⟨(R u45 Z2356 45),(R (R Z6792 u16 16) u64 64),(R u45 Z2356 45),(R u45 Z2356 45)⟩,⟨Z3415,(R Z7731 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z877,(R (R (R Z4836 u78 78) u96 96) u126 126),Z877,Z877⟩,⟨Z1782,(R (R Z5845 u112 112) u126 126),Z1782,Z1782⟩,⟨Z2666,(R Z7074 u16 16),Z2666,Z2666⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4031 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R Z5196 u90 90),Z1113,Z1113⟩,⟨Z1990,(R Z6306 u16 16),Z1990,Z1990⟩,⟨(R (R u56 Z2884 56) u64 64),(R Z7423 u16 16),(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4434 u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,(R Z5389 u90 90),Z1305,Z1305⟩,⟨(R u106 Z2183 106),Z6590,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3183 u61 61),Z7554,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z657,(R Z4756 u78 78),Z657,Z657⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R Z5650 u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2413 45),Z6863,(R u45 Z2413 45),(R u45 Z2413 45)⟩,⟨Z3493,(R Z7762 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4869 u78 78) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1817,Z5958,Z1817,Z1817⟩,⟨(R Z2714 u120 120),(R Z7117 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R Z5057 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z6034,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),(R Z7200 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4200,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,(R Z5261 u112 112),Z1137,Z1137⟩,⟨Z2026,Z6390,Z2026,Z2026⟩,⟨(R u121 Z2944 121),(R Z7449 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4542,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1418 u27 27),Z5529,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2226,(R Z6669 u64 64),Z2226,Z2226⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),Z7641,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4785 u78 78) u90 90),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1608,(R Z5723 u126 126),Z1608,Z1608⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6945 u16 16) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3586,(R Z7814 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),Z5106,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,Z6126,Z1937,Z1937⟩,⟨(R u53 Z2761 53),(R Z7303 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4266 u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1180,(R Z5329 u90 90),Z1180,Z1180⟩,⟨(R Z2078 u112 112),Z6474,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3011 57),(R (R Z7478 u16 16) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4654 u112 112),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1496,Z5578,Z1496,Z1496⟩,⟨(R u106 Z2284 106),Z6734,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3373,(R Z7677 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z757 79),(R Z4820 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1735,Z5802,Z1735,Z1735⟩,⟨Z2613,(R Z7021 u64 64),Z2613,Z2613⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3987 u78 78) u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R Z5172 u112 112),Z1090,Z1090⟩,⟨Z1969,Z6214,Z1969,Z1969⟩,⟨(R u53 Z2822 53),(R Z7401 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4388,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5352 u90 90),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2169 106),Z6553,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3098,Z7512,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z583 68),Z4698,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1512,(R (R Z5623 u96 96) u126 126),Z1512,Z1512⟩,⟨Z2363,(R Z6805 u64 64),Z2363,Z2363⟩,⟨Z3422,Z7739,Z3422,Z3422⟩⟩,⟨⟨Z888,(R (R Z4842 u78 78) u112 112),Z888,Z888⟩,⟨Z1790,(R (R Z5852 u112 112) u126 126),Z1790,Z1790⟩,⟨(R u56 Z2671 56),(R Z7078 u16 16),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4044 u78 78) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R Z5202 u90 90),Z1117,Z1117⟩,⟨Z2000,(R Z6314 u16 16),Z2000,Z2000⟩,⟨(R u57 Z2917 57),(R Z7430 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4462 u96 96) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1369 91),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2187 106),Z6614,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7566 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z661,(R Z4762 u78 78),Z661,Z661⟩,⟨Z1555,(R Z5656 u112 112),Z1555,Z1555⟩,⟨(R u79 Z2445 79),(R Z6880 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3500,(R Z7767 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u91 Z948 91),(R Z4875 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1827 4),Z5974,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2718 u120 120),Z7133,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z5067,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6061,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2748 117),(R Z7237 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4218,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R Z5278 u112 112),Z1151,Z1151⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨(R u57 Z2948 57),(R Z7455 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z446,(R Z4593 u112 112),Z446,Z446⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5535 u112 112),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2239 u123 123),(R Z6686 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3327,Z7648,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4790 u78 78) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5735 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2560,(R Z6970 u64 64),Z2560,Z2560⟩,⟨Z3595,(R Z7829 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5116 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,Z6142,Z1948,Z1948⟩,⟨(R u117 Z2786 117),Z7333,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4290 u90 90),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1184,(R Z5335 u90 90),Z1184,Z1184⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6490 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z3073 u64 64),(R Z7483 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4666 u112 112) u126 126),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1500,(R Z5589 u96 96),Z1500,Z1500⟩,⟨(R (R u45 Z2318 45) u61 61),(R Z6781 u16 16),(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,⟨Z3382,Z7691,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),(R Z4825 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1743 106),(R Z5809 u126 126),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2639,(R Z7035 u64 64),Z2639,Z2639⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4005 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1100,Z5178,Z1100,Z1100⟩,⟨Z1973,(R Z6234 u16 16),Z1973,Z1973⟩,⟨(R u117 Z2846 117),(R Z7407 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4400,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5364 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2175 106),Z6558,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3102 u123 123),Z7525,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4722 u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1516,(R (R (R Z5636 u96 96) u112 112) u126 126),Z1516,Z1516⟩,⟨Z2401,Z6829,Z2401,Z2401⟩,⟨Z3428,Z7748,Z3428,Z3428⟩⟩,⟨⟨Z913,(R Z4848 u78 78),Z913,Z913⟩,⟨Z1802,Z5861,Z1802,Z1802⟩,⟨Z2690,Z7083,Z2690,Z2690⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4138 u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,Z5226,Z1123,Z1123⟩,⟨Z2007,(R Z6330 u16 16),Z2007,Z2007⟩,⟨(R u57 Z2922 57),(R Z7435 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z384,(R Z4486 u112 112),Z384,Z384⟩,⟨(R u91 Z1375 91),(R (R Z5415 u90 90) u126 126),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2191,(R Z6628 u64 64),Z2191,Z2191⟩,⟨Z3245,Z7586,Z3245,Z3245⟩⟩,⟨⟨Z671,(R Z4767 u78 78),Z671,Z671⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z5673 u112 112),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2455,Z6895,Z2455,Z2455⟩,⟨Z3506,Z7784,Z3506,Z3506⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1834 4),Z5989,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z7144 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z5075 u90 90) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z6078,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z7254,Z2753,Z2753⟩⟩,⟨⟨Z249,Z4230,Z249,Z249⟩,⟨Z1161,(R Z5293 u112 112),Z1161,Z1161⟩,⟨(R u56 Z2038 56),Z6434,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2955 57),(R Z7466 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4598,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1470 u61 61),Z5554,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2248,(R Z6706 u64 64),Z2248,Z2248⟩,⟨Z3341,Z7657,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4796 u78 78) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u1 Z1663 1),(R Z5745 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6996,Z2585,Z2585⟩,⟨Z3614,(R Z7839 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5125 u96 96) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1959,(R Z6174 u16 16),Z1959,Z1959⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z7361 u64 64),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4308 u90 90) u126 126),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u56 Z1198 56),(R (R Z5341 u90 90) u96 96),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6502,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3090,(R (R Z7487 u16 16) u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u4 Z555 4),(R Z4671 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1504,(R (R Z5601 u96 96) u112 112),Z1504,Z1504⟩,⟨Z2348,(R Z6787 u16 16),Z2348,Z2348⟩,⟨Z3388,(R Z7704 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1755 106),(R Z5838 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2661 u123 123),(R Z7070 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4014 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1104,Z5186,Z1104,Z1104⟩,⟨Z1977,(R Z6290 u64 64),Z1977,Z1977⟩,⟨(R u56 Z2878 56),(R Z7413 u16 16),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4416 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R (R Z5383 u90 90) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2179 106),(R Z6568 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7538 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4751 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1520,(R Z5642 u96 96),Z1520,Z1520⟩,⟨Z2406,(R Z6847 u64 64),Z2406,Z2406⟩,⟨Z3456,Z7756,Z3456,Z3456⟩⟩,⟨⟨Z917,(R Z4854 u78 78),Z917,Z917⟩,⟨Z1813,(R Z5868 u126 126),Z1813,Z1813⟩,⟨Z2701,(R Z7106 u64 64),Z2701,Z2701⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4162 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,Z5234,Z1127,Z1127⟩,⟨Z2012,(R (R Z6346 u16 16) u64 64),Z2012,Z2012⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7440 u16 16),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4506 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5512 u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2198,Z6642,Z2198,Z2198⟩,⟨(R Z3259 u123 123),(R Z7604 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4772 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u79 Z1593 79),(R (R Z5691 u112 112) u126 126),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2475 u64 64),(R Z6932 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3531,(R Z7793 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4892 u78 78) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z6006,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z7169 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),(R (R Z4901 u78 78) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R Z6026 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),(R Z7192 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4186,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1132,(R (R Z5245 u96 96) u126 126),Z1132,Z1132⟩,⟨Z2021,Z6362,Z2021,Z2021⟩,⟨(R u121 Z2940 121),(R Z7445 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4528 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,Z5521,Z1394,Z1394⟩,⟨Z2220,Z6661,Z2220,Z2220⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z7626 u64 64),(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4781 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5718 u112 112),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6938 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3566,Z7805,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R (R Z5086 u90 90) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R Z6100 u64 64),Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R Z7295 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z257,(R Z4258 u90 90),Z257,Z257⟩,⟨Z1177,Z5306,Z1177,Z1177⟩,⟨Z2052,Z6466,Z2052,Z2052⟩,⟨(R u57 Z3001 57),(R Z7475 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4620,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1481,(R (R Z5570 u112 112) u126 126),Z1481,Z1481⟩,⟨(R u106 Z2270 106),Z6725,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3357,(R Z7672 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),(R Z4815 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1706,(R Z5799 u112 112),Z1706,Z1706⟩,⟨Z2609,Z7009,Z2609,Z2609⟩,⟨Z3632,(R Z7851 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3967 u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1082,Z5159,Z1082,Z1082⟩,⟨Z1965,Z6202,Z1965,Z1965⟩,⟨(R u53 Z2819 53),(R Z7397 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4378,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5349 u90 90) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u106 Z2164 106),Z6541,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3095,Z7508,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z577 68),(R Z4686 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1509,(R (R Z5618 u96 96) u112 112),Z1509,Z1509⟩,⟨(R u45 Z2357 45),Z6796,(R u45 Z2357 45),(R u45 Z2357 45)⟩,⟨Z3417,(R Z7732 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z882,(R (R Z4837 u78 78) u96 96),Z882,Z882⟩,⟨Z1787,(R Z5846 u112 112),Z1787,Z1787⟩,⟨(R u56 Z2667 56),(R Z7075 u16 16),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4032 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R Z5197 u90 90),Z1114,Z1114⟩,⟨Z1992,(R Z6309 u16 16),Z1992,Z1992⟩,⟨(R (R u56 Z2885 56) u64 64),(R Z7424 u16 16),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4442 u96 96) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1309,(R (R Z5397 u90 90) u112 112),Z1309,Z1309⟩,⟨(R u106 Z2184 106),Z6602,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3211,(R Z7556 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z658,(R Z4757 u78 78),Z658,Z658⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5651 u96 96),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u45 Z2415 45),Z6870,(R u45 Z2415 45),(R u45 Z2415 45)⟩,⟨Z3495,Z7763,Z3495,Z3495⟩⟩,⟨⟨(R Z943 u27 27),(R Z4871 u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨(R Z2715 u120 120),Z7122,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z5062,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z6038,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R (R Z7201 u16 16) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4202 u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1141,Z5263,Z1141,Z1141⟩,⟨Z2027,(R Z6398 u64 64),Z2027,Z2027⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7450 u16 16),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4546 u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1419 u27 27),(R Z5530 u126 126),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2233,(R Z6670 u64 64),Z2233,Z2233⟩,⟨Z3317,(R Z7642 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z741 79),(R (R (R Z4786 u78 78) u90 90) u96 96),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1611,Z5724,Z1611,Z1611⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6953,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3589,(R Z7816 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),Z5109,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1939,Z6129,Z1939,Z1939⟩,⟨(R u53 Z2762 53),(R Z7305 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4270 u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1181,(R Z5331 u90 90),Z1181,Z1181⟩,⟨(R Z2079 u120 120),Z6478,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3013 57),(R Z7479 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4656 u112 112),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1497,(R Z5579 u126 126),Z1497,Z1497⟩,⟨(R Z2293 u112 112),Z6738,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3375,(R Z7681 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4821 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1736 u42 42),Z5804,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,(R Z7026 u64 64),Z2623,Z2623⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3988 u78 78) u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R Z5175 u112 112),Z1093,Z1093⟩,⟨Z1970,Z6218,Z1970,Z1970⟩,⟨(R u117 Z2843 117),(R Z7402 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4394 u112 112),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5356 u90 90) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2171 106),Z6554,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3099 u123 123),Z7516,(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4702 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1513,(R Z5624 u96 96),Z1513,Z1513⟩,⟨Z2364,Z6819,Z2364,Z2364⟩,⟨Z3424,(R Z7740 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z897,(R Z4844 u78 78),Z897,Z897⟩,⟨Z1791,(R Z5855 u126 126),Z1791,Z1791⟩,⟨(R u56 Z2673 56),(R Z7079 u16 16),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4047 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R Z5203 u90 90),Z1118,Z1118⟩,⟨Z2001,(R Z6318 u16 16),Z2001,Z2001⟩,⟨(R u57 Z2918 57),(R Z7432 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4466 u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1370 91),(R (R Z5402 u90 90) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2188 106),Z6618,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7567,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z662,(R Z4763 u78 78),Z662,Z662⟩,⟨Z1557,Z5657,Z1557,Z1557⟩,⟨(R u79 Z2446 79),(R Z6882 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3501,(R Z7768 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4883 u78 78) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1828 4),Z5978,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),Z7134,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z5071 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6070,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2749 117),(R Z7247 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z225,Z4220,Z225,Z225⟩,⟨Z1152,Z5280,Z1152,Z1152⟩,⟨Z2032,Z6422,Z2032,Z2032⟩,⟨(R u57 Z2950 57),(R (R Z7460 u16 16) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z452,(R Z4594 u112 112),Z452,Z452⟩,⟨Z1447,Z5537,Z1447,Z1447⟩,⟨(R Z2240 u123 123),Z6690,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3331,Z7649,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5736 u112 112) u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2576,Z6976,Z2576,Z2576⟩,⟨Z3596,(R Z7831 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5118 u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1951,Z6145,Z1951,Z1951⟩,⟨(R u117 Z2789 117),Z7337,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z281,(R Z4294 u90 90),Z281,Z281⟩,⟨(R u56 Z1186 56),(R (R Z5338 u90 90) u126 126),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2083,(R Z6492 u64 64),Z2083,Z2083⟩,⟨(R Z3074 u64 64),(R Z7484 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4668 u112 112) u126 126),Z546,Z546⟩,⟨Z1501,(R (R Z5596 u96 96) u126 126),Z1501,Z1501⟩,⟨(R (R u45 Z2319 45) u61 61),(R Z6782 u16 16),(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,⟨Z3384,Z7693,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4826 u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z5810,Z1744,Z1744⟩,⟨Z2649,(R Z7038 u16 16),Z2649,Z2649⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4006 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1101,Z5180,Z1101,Z1101⟩,⟨Z1974,Z6246,Z1974,Z1974⟩,⟨(R u117 Z2847 117),(R Z7408 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4410,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5366 u90 90) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2176 106),Z6561,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3103 u123 123),Z7529,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R u68 Z592 68),Z4726,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1517,(R (R Z5637 u96 96) u112 112),Z1517,Z1517⟩,⟨(R u45 Z2402 45),Z6842,(R u45 Z2402 45),(R u45 Z2402 45)⟩,⟨Z3430,Z7750,Z3430,Z3430⟩⟩,⟨⟨(R Z914 u90 90),(R Z4850 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1803,(R Z5862 u126 126),Z1803,Z1803⟩,⟨Z2694,Z7085,Z2694,Z2694⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4142,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,(R Z5228 u112 112),Z1124,Z1124⟩,⟨Z2008,(R Z6334 u16 16),Z2008,Z2008⟩,⟨(R u57 Z2926 57),(R Z7436 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,Z4490,Z387,Z387⟩,⟨(R u91 Z1379 91),(R (R Z5417 u90 90) u126 126),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2194,Z6630,Z2194,Z2194⟩,⟨Z3246,Z7592,Z3246,Z3246⟩⟩,⟨⟨Z672,(R (R Z4768 u78 78) u90 90),Z672,Z672⟩,⟨(R u91 Z1590 91),(R Z5678 u126 126),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2456,(R Z6900 u64 64),Z2456,Z2456⟩,⟨Z3527,Z7785,Z3527,Z3527⟩⟩,⟨⟨Z966,(R (R Z4888 u78 78) u112 112),Z966,Z966⟩,⟨(R u4 Z1836 4),Z5994,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),Z7146,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z5077 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),Z6086,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z7256 u64 64),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨Z250,Z4234,Z250,Z250⟩,⟨Z1162,(R Z5295 u112 112),Z1162,Z1162⟩,⟨(R u56 Z2040 56),Z6450,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u121 Z2974 121),(R Z7470 u16 16),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4602,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1471 u61 61),(R Z5557 u126 126),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2249,(R Z6708 u64 64),Z2249,Z2249⟩,⟨Z3351,(R Z7659 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4797 u78 78) u90 90) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u65 Z1689 65),Z5746,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2601,Z6997,Z2601,Z2601⟩,⟨Z3615,(R Z7841 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5126 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z6178,Z1961,Z1961⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z7369 u64 64),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z304,(R Z4310 u90 90),Z304,Z304⟩,⟨Z1203,(R (R Z5343 u90 90) u96 96),Z1203,Z1203⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6509,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3091,(R (R Z7488 u16 16) u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u4 Z560 4),(R Z4672 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1505,(R Z5602 u96 96),Z1505,Z1505⟩,⟨(R u45 Z2350 45),(R Z6789 u16 16),(R u45 Z2350 45),(R u45 Z2350 45)⟩,⟨Z3390,Z7706,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4832 u78 78) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R (R Z5841 u112 112) u126 126),Z1761,Z1761⟩,⟨Z2662,(R Z7071 u16 16),Z2662,Z2662⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4016 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,(R Z5192 u126 126),Z1105,Z1105⟩,⟨Z1982,(R Z6294 u16 16),Z1982,Z1982⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7417 u16 16),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4420,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,(R Z5385 u90 90),Z1299,Z1299⟩,⟨(R u106 Z2180 106),Z6570,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7540,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4752 u78 78) u90 90),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5644 u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2407,(R Z6855 u64 64),Z2407,Z2407⟩,⟨Z3488,Z7757,Z3488,Z3488⟩⟩,⟨⟨(R Z938 u27 27),(R Z4856 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1814,(R Z5872 u126 126),Z1814,Z1814⟩,⟨Z2706,Z7107,Z2706,Z2706⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4166,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R Z5238 u96 96),Z1128,Z1128⟩,⟨Z2013,(R (R Z6348 u16 16) u64 64),Z2013,Z2013⟩,⟨(R u121 Z2932 121),(R Z7441 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4510,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5514 u96 96) u112 112),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2207,Z6646,Z2207,Z2207⟩,⟨(R Z3260 u123 123),Z7606,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4773 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1594,(R Z5692 u112 112),Z1594,Z1594⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6933 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3534,(R Z7795 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z978 4),(R Z4893 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z6010,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7171 u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R Z4902 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R Z6028 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),(R Z7195 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4190 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,(R Z5246 u96 96),Z1134,Z1134⟩,⟨Z2024,Z6370,Z2024,Z2024⟩,⟨(R u121 Z2942 121),(R Z7447 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4530,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1407,(R Z5525 u112 112),Z1407,Z1407⟩,⟨Z2222,Z6662,Z2222,Z2222⟩,⟨(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),Z7633,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4782 u78 78) u126 126),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u79 Z1599 79),Z5719,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6940 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3582,Z7806,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1030 53),(R Z5087 u90 90),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1931,(R Z6110 u16 16),Z1931,Z1931⟩,⟨(R u53 Z2759 53),(R Z7297 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z264,(R Z4260 u90 90),Z264,Z264⟩,⟨Z1178,(R Z5312 u126 126),Z1178,Z1178⟩,⟨Z2060,Z6469,Z2060,Z2060⟩,⟨(R u57 Z3002 57),(R Z7476 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4650 u112 112),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1490,(R Z5571 u112 112),Z1490,Z1490⟩,⟨(R u106 Z2271 106),(R Z6730 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3359,Z7675,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z755 79),(R Z4817 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1712,(R (R Z5800 u112 112) u126 126),Z1712,Z1712⟩,⟨Z2610,Z7010,Z2610,Z2610⟩,⟨Z3633,(R Z7852 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z5160,Z1087,Z1087⟩,⟨Z1967,Z6206,Z1967,Z1967⟩,⟨(R u53 Z2820 53),(R Z7399 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z316 79),Z4380,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1231 u120 120),(R (R (R Z5350 u90 90) u96 96) u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2166 106),Z6545,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3096,Z7510,Z3096,Z3096⟩⟩,⟨⟨(R u68 Z580 68),Z4690,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1510,(R Z5619 u96 96),Z1510,Z1510⟩,⟨(R u45 Z2358 45),Z6800,(R u45 Z2358 45),(R u45 Z2358 45)⟩,⟨Z3418,Z7733,Z3418,Z3418⟩⟩,⟨⟨Z885,(R Z4838 u78 78),Z885,Z885⟩,⟨Z1788,(R (R Z5850 u112 112) u126 126),Z1788,Z1788⟩,⟨Z2668,(R Z7076 u16 16),Z2668,Z2668⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4038 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R Z5199 u90 90),Z1115,Z1115⟩,⟨Z1995,(R Z6310 u16 16),Z1995,Z1995⟩,⟨(R u57 Z2914 57),(R Z7425 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4446 u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1310,(R (R Z5398 u90 90) u112 112),Z1310,Z1310⟩,⟨(R u106 Z2185 106),Z6606,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3230,Z7561,Z3230,Z3230⟩⟩,⟨⟨Z659,(R Z4759 u78 78),Z659,Z659⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R Z5652 u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨Z2418,Z6871,Z2418,Z2418⟩,⟨Z3496,(R Z7765 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z944,(R Z4873 u78 78),Z944,Z944⟩,⟨(R u4 Z1822 4),Z5966,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,Z7126,Z2716,Z2716⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z5064,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R Z6042 u16 16),Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z7228,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4206,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1143,(R Z5266 u126 126),Z1143,Z1143⟩,⟨Z2028,(R Z6400 u64 64),Z2028,Z2028⟩,⟨Z2946,(R Z7451 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z436,Z4550,Z436,Z436⟩,⟨(R u91 Z1429 91),Z5531,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2236 u123 123),Z6674,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3319,Z7643,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4787 u78 78) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1617,(R Z5732 u112 112),Z1617,Z1617⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6956,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3591,(R Z7817 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),(R Z5113 u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1942,Z6130,Z1942,Z1942⟩,⟨(R u53 Z2763 53),(R (R Z7306 u16 16) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z277,(R Z4278 u90 90),Z277,Z277⟩,⟨Z1182,(R (R Z5333 u90 90) u112 112),Z1182,Z1182⟩,⟨(R (R Z2080 u112 112) u120 120),Z6482,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3052,(R Z7480 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z532 79),(R Z4662 u112 112),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1498,Z5580,Z1498,Z1498⟩,⟨(R u45 Z2299 45),Z6742,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3376,(R Z7684 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z811,(R Z4823 u78 78),Z811,Z811⟩,⟨(R Z1737 u42 42),Z5806,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2634,(R Z7030 u64 64),Z2634,Z2634⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3996 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1097,(R (R Z5176 u112 112) u126 126),Z1097,Z1097⟩,⟨Z1971,Z6222,Z1971,Z1971⟩,⟨(R u117 Z2844 117),(R Z7405 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z330,(R Z4396 u112 112),Z330,Z330⟩,⟨Z1235,(R (R Z5361 u90 90) u126 126),Z1235,Z1235⟩,⟨(R u106 Z2173 106),Z6556,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3100 u123 123),Z7520,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R u68 Z587 68),Z4706,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1514,(R (R Z5633 u96 96) u112 112),Z1514,Z1514⟩,⟨Z2368,Z6825,Z2368,Z2368⟩,⟨Z3425,Z7742,Z3425,Z3425⟩⟩,⟨⟨Z903,(R Z4846 u78 78),Z903,Z903⟩,⟨Z1796,Z5856,Z1796,Z1796⟩,⟨Z2675,(R Z7080 u16 16),Z2675,Z2675⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4048 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R (R Z5206 u90 90) u126 126),Z1119,Z1119⟩,⟨Z2003,(R Z6322 u16 16),Z2003,Z2003⟩,⟨(R u57 Z2920 57),(R (R Z7433 u16 16) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4470,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1372 91),(R (R Z5410 u90 90) u126 126),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2189,Z6622,Z2189,Z2189⟩,⟨(R (R Z3235 u61 61) u64 64),Z7576,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z669,(R Z4765 u78 78),Z669,Z669⟩,⟨Z1562,Z5660,Z1562,Z1562⟩,⟨(R u79 Z2447 79),(R Z6883 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3503,(R Z7781 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4884 u78 78) u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1831 4),Z5982,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z7135,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z5072,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z6074,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u117 Z2751 117),Z7251,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,(R Z4226 u112 112),Z228,Z228⟩,⟨Z1153,(R Z5283 u126 126),Z1153,Z1153⟩,⟨(R u56 Z2033 56),Z6425,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2951 57),(R Z7462 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z461,(R Z4595 u112 112),Z461,Z461⟩,⟨Z1450,Z5541,Z1450,Z1450⟩,⟨(R Z2241 u123 123),Z6694,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3337,(R Z7651 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4793 u78 78) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5737 u112 112),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2581,(R Z6981 u64 64),Z2581,Z2581⟩,⟨Z3611,(R Z7832 u64 64),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5120 u96 96) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1952,Z6154,Z1952,Z1952⟩,⟨Z2806,(R Z7342 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z291,(R Z4302 u90 90),Z291,Z291⟩,⟨(R u56 Z1191 56),(R Z5339 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6493,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R Z3075 u64 64),(R (R Z7485 u16 16) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4669 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1502,(R Z5597 u96 96),Z1502,Z1502⟩,⟨(R (R u45 Z2320 45) u61 61),(R Z6783 u16 16),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨Z3385,Z7695,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4827 u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),Z5815,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2658,(R Z7053 u16 16),Z2658,Z2658⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4007 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1102,(R Z5181 u126 126),Z1102,Z1102⟩,⟨Z1975,Z6253,Z1975,Z1975⟩,⟨(R u117 Z2848 117),(R Z7409 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4412,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5367 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2177 106),(R Z6565 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7530 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z599,(R Z4730 u126 126),Z599,Z599⟩,⟨Z1518,(R Z5638 u96 96),Z1518,Z1518⟩,⟨(R u45 Z2403 45),Z6844,(R u45 Z2403 45),(R u45 Z2403 45)⟩,⟨Z3441,(R Z7753 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4852 u78 78) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1805,(R Z5866 u126 126),Z1805,Z1805⟩,⟨Z2696,Z7089,Z2696,Z2696⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4146,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,Z5230,Z1125,Z1125⟩,⟨Z2010,(R Z6338 u16 16),Z2010,Z2010⟩,⟨(R u57 Z2927 57),(R Z7438 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4494,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1381 91),(R Z5509 u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2195,Z6634,Z2195,Z2195⟩,⟨Z3247,Z7593,Z3247,Z3247⟩⟩,⟨⟨(R Z675 u16 16),(R Z4770 u78 78),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5679,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2459,(R Z6902 u16 16),Z2459,Z2459⟩,⟨Z3528,(R Z7786 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z970,(R Z4889 u78 78),Z970,Z970⟩,⟨(R u4 Z1837 4),Z5998,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),Z7152,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R Z5079 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z6090,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z7264 u64 64),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨Z251,Z4242,Z251,Z251⟩,⟨Z1163,(R (R Z5296 u112 112) u126 126),Z1163,Z1163⟩,⟨(R u56 Z2044 56),Z6453,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7471 u16 16),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4610,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1472 u61 61),Z5558,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2264 u42 42),(R Z6710 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3352,Z7661,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4798 u78 78) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u65 Z1692 65),(R Z5752 u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6999,Z2602,Z2602⟩,⟨Z3617,(R Z7842 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z5142,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1962,Z6182,Z1962,Z1962⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7384,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4372 u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1209,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1209,Z1209⟩,⟨(R u121 Z2123 121),Z6533,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3092,Z7495,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z561 4),Z4674,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1506,(R Z5603 u96 96),Z1506,Z1506⟩,⟨(R u45 Z2351 45),(R Z6790 u16 16),(R u45 Z2351 45),(R u45 Z2351 45)⟩,⟨Z3412,Z7719,Z3412,Z3412⟩⟩,⟨⟨Z859,(R (R Z4833 u78 78) u96 96),Z859,Z859⟩,⟨Z1765,(R Z5842 u112 112),Z1765,Z1765⟩,⟨(R Z2663 u123 123),(R Z7072 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4024 u78 78) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R Z5194 u90 90),Z1108,Z1108⟩,⟨Z1984,(R Z6298 u16 16),Z1984,Z1984⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7420 u16 16),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4422 u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,(R Z5387 u90 90),Z1300,Z1300⟩,⟨(R u106 Z2181 106),Z6577,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7543,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4754 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R Z5645 u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨Z2409,Z6860,Z2409,Z2409⟩,⟨Z3489,(R Z7758 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z940,(R (R Z4857 u78 78) u126 126),Z940,Z940⟩,⟨Z1815,Z5914,Z1815,Z1815⟩,⟨Z2707,Z7108,Z2707,Z2707⟩,Z3741⟩⟩,⟨⟨⟨Z175,Z4168,Z175,Z175⟩,⟨Z1129,(R (R Z5240 u96 96) u112 112),Z1129,Z1129⟩,⟨Z2014,Z6354,Z2014,Z2014⟩,⟨(R u121 Z2933 121),(R Z7442 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4518,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5516 u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2210,Z6654,Z2210,Z2210⟩,⟨(R Z3263 u123 123),(R Z7617 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4775 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u79 Z1595 79),(R Z5696 u126 126),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6934 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3536,Z7797,Z3536,Z3536⟩⟩,⟨⟨(R u4 Z980 4),(R Z4895 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z6014,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R Z7172 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R (R Z4903 u78 78) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),Z6030,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),(R Z7198 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4192 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,Z5259,Z1135,Z1135⟩,⟨Z2025,Z6377,Z2025,Z2025⟩,⟨(R u121 Z2943 121),(R Z7448 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4534,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1415 u27 27),Z5527,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2224,Z6666,Z2224,Z2224⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7637,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4783 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1607,Z5720,Z1607,Z1607⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6944 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3585,(R Z7807 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z5102 u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1935,Z6114,Z1935,Z1935⟩,⟨(R u53 Z2760 53),(R Z7301 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z270,(R (R Z4262 u90 90) u96 96),Z270,Z270⟩,⟨Z1179,(R (R Z5327 u90 90) u96 96),Z1179,Z1179⟩,⟨(R (R Z2077 u112 112) u120 120),Z6470,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3010 57),(R Z7477 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4652 u112 112),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1495,Z5572,Z1495,Z1495⟩,⟨(R u106 Z2282 106),(R Z6733 u16 16),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3372,Z7676,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4819 u78 78) u112 112),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R Z1734 u42 42),(R Z5801 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2611,Z7013,Z2611,Z2611⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3986 u78 78) u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z5164,Z1088,Z1088⟩,⟨Z1968,Z6210,Z1968,Z1968⟩,⟨(R u53 Z2821 53),(R Z7400 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4386,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5351 u90 90) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2167 106),Z6549,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3097,(R Z7511 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z581 68),Z4692,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1511,(R Z5620 u96 96),Z1511,Z1511⟩,⟨Z2362,Z6803,Z2362,Z2362⟩,⟨Z3420,Z7736,Z3420,Z3420⟩⟩,⟨⟨Z887,(R Z4840 u78 78),Z887,Z887⟩,⟨Z1789,(R Z5851 u112 112),Z1789,Z1789⟩,⟨Z2670,(R Z7077 u16 16),Z2670,Z2670⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4042 u78 78) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R (R Z5201 u90 90) u112 112),Z1116,Z1116⟩,⟨Z1998,(R Z6312 u16 16),Z1998,Z1998⟩,⟨(R u57 Z2916 57),(R Z7428 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4461 u96 96) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,(R (R Z5400 u90 90) u112 112),Z1313,Z1313⟩,⟨(R u106 Z2186 106),Z6610,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7565 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z660,(R (R Z4761 u78 78) u112 112),Z660,Z660⟩,⟨Z1553,Z5654,Z1553,Z1553⟩,⟨Z2444,(R Z6873 u64 64),Z2444,Z2444⟩,⟨Z3498,Z7766,Z3498,Z3498⟩⟩,⟨⟨(R u91 Z945 91),(R (R Z4874 u78 78) u126 126),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1825 4),(R Z5970 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2717 u120 120),Z7131,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3831,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z5066 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),Z6054,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),Z7232,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4210,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,Z5267,Z1146,Z1146⟩,⟨Z2029,Z6409,Z2029,Z2029⟩,⟨(R u57 Z2947 57),(R (R Z7452 u16 16) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4552,Z440,Z440⟩,⟨(R u91 Z1430 91),Z5533,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2238 u123 123),Z6678,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3325,Z7646,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4788 u78 78) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1628 u64 64),(R Z5733 u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6965,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,(R Z7822 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨(R u117 Z1056 117),Z5114,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,Z6138,Z1945,Z1945⟩,⟨(R u117 Z2785 117),Z7310,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4286 u90 90) u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1183,(R Z5334 u90 90),Z1183,Z1183⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6489 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3072,(R (R Z7482 u16 16) u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u91 Z535 91),(R Z4664 u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1499,(R Z5586 u126 126),Z1499,Z1499⟩,⟨(R (R u45 Z2316 45) u61 61),(R Z6764 u16 16),(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,⟨Z3380,(R Z7686 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4824 u78 78) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u42 42),Z5808,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2635,(R Z7033 u64 64),Z2635,Z2635⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4000 u78 78) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R Z5177 u112 112),Z1098,Z1098⟩,⟨Z1972,Z6226,Z1972,Z1972⟩,⟨(R u117 Z2845 117),(R Z7406 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,Z4398,Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5362 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2174 106),Z6557,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3101 u123 123),Z7522,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R u68 Z589 68),Z4708,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1515,(R (R Z5635 u96 96) u112 112),Z1515,Z1515⟩,⟨(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R Z6828 u64 64),(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126)⟩,⟨Z3427,(R Z7747 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4847 u78 78) u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1797,(R Z5860 u126 126),Z1797,Z1797⟩,⟨(R u56 Z2677 56),(R (R Z7081 u16 16) u64 64),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4122,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,(R Z5207 u90 90),Z1121,Z1121⟩,⟨Z2005,(R Z6326 u16 16),Z2005,Z2005⟩,⟨(R u57 Z2921 57),(R Z7434 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4478,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1373 91),(R Z5411 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2190,(R Z6626 u64 64),Z2190,Z2190⟩,⟨(R Z3237 u61 61),(R Z7577 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z670,(R (R Z4766 u78 78) u126 126),Z670,Z670⟩,⟨Z1568,(R Z5661 u126 126),Z1568,Z1568⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6886 u16 16),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3505,Z7783,Z3505,Z3505⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4886 u78 78) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),Z5986,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R Z7136 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z5074 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),Z6077,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),Z7253,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z248,(R Z4228 u112 112),Z248,Z248⟩,⟨Z1160,Z5284,Z1160,Z1160⟩,⟨(R u56 Z2036 56),Z6426,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2953 57),(R Z7464 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4596 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1469 u61 61),(R Z5552 u112 112),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2242,(R Z6698 u64 64),Z2242,Z2242⟩,⟨Z3339,Z7654,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4794 u78 78) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1659,Z5744,Z1659,Z1659⟩,⟨Z2582,Z6995,Z2582,Z2582⟩,⟨Z3613,Z7837,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5121 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,Z6158,Z1957,Z1957⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7358,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4306 u90 90) u126 126),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u56 Z1197 56),(R (R Z5340 u90 90) u96 96),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6494,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3089,(R Z7486 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R u4 Z554 4),(R Z4670 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1503,(R Z5599 u96 96),Z1503,Z1503⟩,⟨(R (R u45 Z2321 45) u61 61),(R Z6784 u16 16),(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3386,(R Z7696 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4829 u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1749 106),(R Z5816 u126 126),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2660 u123 123),(R Z7068 u16 16),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4008 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,Z5182,Z1103,Z1103⟩,⟨Z1976,Z6262,Z1976,Z1976⟩,⟨(R u56 Z2871 56),(R Z7411 u16 16),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4414 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R (R Z5371 u90 90) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2178 106),(R Z6566 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7533,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4732 u126 126),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1519,(R (R Z5641 u96 96) u126 126),Z1519,Z1519⟩,⟨(R u45 Z2404 45),Z6846,(R u45 Z2404 45),(R u45 Z2404 45)⟩,⟨Z3451,Z7755,Z3451,Z3451⟩⟩,⟨⟨(R Z916 u90 90),(R Z4853 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1808,Z5867,Z1808,Z1808⟩,⟨Z2700,Z7092,Z2700,Z2700⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4154,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R Z5233 u126 126),Z1126,Z1126⟩,⟨Z2011,(R Z6342 u16 16),Z2011,Z2011⟩,⟨(R u57 Z2928 57),(R Z7439 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4502,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1384 91),(R Z5510 u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2196,Z6638,Z2196,Z2196⟩,⟨(R Z3258 u123 123),(R Z7596 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4771 u78 78) u96 96),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u91 Z1592 91),(R Z5687 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2465,(R Z6916 u64 64),Z2465,Z2465⟩,⟨Z3530,(R Z7790 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z973 4),(R Z4891 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z6002,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z7160,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R Z5082 u90 90),Z1018,Z1018⟩,⟨(R u117 Z1913 117),Z6094,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z7289 u64 64),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z253,(R Z4246 u126 126),Z253,Z253⟩,⟨Z1174,(R Z5297 u112 112),Z1174,Z1174⟩,⟨(R u56 Z2047 56),Z6457,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7473 u16 16) u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4614 u126 126),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1476,(R Z5567 u112 112),Z1476,Z1476⟩,⟨(R Z2266 u42 42),(R Z6712 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3353,(R Z7666 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4813 u78 78) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1698 65),(R Z5796 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,(R Z7000 u64 64),Z2607,Z2607⟩,⟨Z3619,(R Z7845 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z5143,Z1076,Z1076⟩,⟨Z1963,Z6186,Z1963,Z1963⟩,⟨(R u53 Z2817 53),(R Z7394 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z307 u15 15),Z4374,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1211,(R (R Z5346 u90 90) u96 96),Z1211,Z1211⟩,⟨(R u121 Z2125 121),Z6537,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3093,Z7501,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z566 4),Z4676,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1507,(R (R Z5606 u96 96) u126 126),Z1507,Z1507⟩,⟨(R u45 Z2352 45),(R Z6791 u16 16),(R u45 Z2352 45),(R u45 Z2352 45)⟩,⟨Z3413,Z7721,Z3413,Z3413⟩⟩,⟨⟨Z864,(R (R Z4835 u78 78) u96 96),Z864,Z864⟩,⟨Z1773,(R Z5844 u112 112),Z1773,Z1773⟩,⟨(R Z2665 u123 123),(R Z7073 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4026 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,(R (R Z5195 u90 90) u96 96),Z1110,Z1110⟩,⟨Z1986,(R Z6302 u16 16),Z1986,Z1986⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R Z7422 u16 16) u64 64),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4426 u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R (R Z5388 u90 90) u126 126),Z1302,Z1302⟩,⟨(R u106 Z2182 106),Z6586,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7546,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4755 u78 78) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R Z5646 u96 96),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u45 Z2412 45),(R Z6862 u64 64),(R u45 Z2412 45),(R u45 Z2412 45)⟩,⟨Z3491,Z7759,Z3491,Z3491⟩⟩,⟨⟨(R Z941 u27 27),(R Z4858 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1816,Z5954,Z1816,Z1816⟩,⟨(R Z2713 u120 120),Z7112,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4178,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1130,(R Z5241 u96 96),Z1130,Z1130⟩,⟨Z2016,Z6358,Z2016,Z2016⟩,⟨(R u121 Z2934 121),(R (R Z7443 u16 16) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4520,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5519 u96 96) u126 126),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2212,Z6657,Z2212,Z2212⟩,⟨(R (R (R Z3311 u112 112) u120 120) u126 126),Z7620,(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R (R Z3311 u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4777 u78 78) u112 112),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5705 u126 126),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6935 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3540,Z7800,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4896 u78 78) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z6018,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),(R Z7190 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31122 ok31122)
