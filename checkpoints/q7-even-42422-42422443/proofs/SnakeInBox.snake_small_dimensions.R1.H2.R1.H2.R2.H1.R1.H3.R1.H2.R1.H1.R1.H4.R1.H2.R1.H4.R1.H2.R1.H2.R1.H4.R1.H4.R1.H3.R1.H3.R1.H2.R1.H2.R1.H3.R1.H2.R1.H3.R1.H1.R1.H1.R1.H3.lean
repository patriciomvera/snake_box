import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s33155 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 927828393717252126) (lf 6789194542823244169252) (lf 90119)) (node (lf 270367) (lf 117653515976748) (lf 270367) (lf 270367)) (node (lf 14027399367) (lf 1022405085738827788) (lf 14027399367) (lf 14027399367)) (node (lf 7584210991) (lf 6493947546356924235790) (lf 7584210991) (lf 7584210991))) (node (node (lf 1646761) (lf 1144013270459334708) (lf 7969885249331675054128) (lf 1646761)) (node (lf 11879653541) (lf 7527109347266800336942) (lf 11879653541) (lf 11879653541)) (node (lf 8781587041621250719886) (lf 1022425977399590938) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140753059381432) (lf 7231844334202947633172) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 7674638256168252850316) (lf 1026940570734198874) (lf 127557308317788) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 1144013269855240244) (lf 12550840499) (lf 12550840499)) (node (lf 1777865) (lf 138002669436984) (lf 1777865) (lf 1777865)) (node (lf 3227927) (lf 999887088273063958) (lf 3227927) (lf 3227927))) (node (node (lf 14564139161) (lf 1026907583170396190) (lf 14564139161) (lf 14564139161)) (node (lf 3959873583) (lf 9298185936127558189114) (lf 3959873583) (lf 3959873583)) (node (lf 65427854647335) (lf 6789077436038792790028) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539291) (lf 6125057710773940551712) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204363) (lf 95666571690028) (lf 936856485638996004) (lf 1204363)) (node (lf 55528894341157) (lf 927853678659469356) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 1022399588314824718) (lf 14698520779) (lf 14698520779)) (node (lf 974965) (lf 936838891976294414) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 918836583665713157) (lf 882808893406216248) (lf 1155085)) (node (lf 12550758563) (lf 8412643134799017001006) (lf 12550758563) (lf 12550758563)) (node (lf 1794259) (lf 1022435873407041568) (lf 1794259) (lf 1794259)) (node (lf 140754468946156) (lf 7231916391796985692180) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10182836929063844724740) (lf 1144039658738401380) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 1026933971449659446) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605901) (lf 15235530940) (lf 68725718605901) (lf 68725718605901)) (node (lf 3309863) (lf 936845489583030294) (lf 3309863) (lf 3309863))) (node (node (lf 102815008776331) (lf 918821192918990878) (lf 102815008776331) (lf 102815008776331)) (node (lf 13356277955) (lf 9298185946023162839116) (lf 13356277955) (lf 13356277955)) (node (lf 13282128667113555558440) (lf 999887087601975308) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506535) (lf 8560036935707285307424) (lf 3506535) (lf 3506535)))) (node (node (node (lf 122887) (lf 139646903238700) (lf 1153018272770555942) (lf 122887)) (node (lf 56628003282983) (lf 1135024762163740716) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082885) (lf 140747018821646) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 1153018271159943182) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723237347941498886) (lf 927853682484691020) (lf 140750643232836) (lf 81605370723237347941498886)) (node (lf 25841409253391) (lf 837768490630168628) (lf 25841409253391) (lf 25841409253391)) (node (lf 14497120404) (lf 140752723410980) (lf 14497120404) (lf 14497120404)) (node (lf 3227907) (lf 1153029266679037972) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 927828389891768350) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 1144039658134208566) (lf 1515577) (lf 1515577)) (node (lf 1144036915261587614) (lf 13959454812) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3178821) (lf 936857584211116054) (lf 3178821) (lf 3178821))) (node (node (lf 103364831690892) (lf 981871587702292510) (lf 103364831690892) (lf 103364831690892)) (node (lf 13758963909) (lf 8412697199984778100822) (lf 13758963909) (lf 13758963909)) (node (lf 1958125) (lf 999895883695128588) (lf 1958125) (lf 1958125)) (node (lf 3539313) (lf 1153022670414479392) (lf 3539313) (lf 3539313)))) (node (node (node (lf 598057) (lf 1026916381612605486) (lf 828759094633889840) (lf 598057)) (node (lf 1035923583015338118) (lf 7600869301964008489006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1504262753983479822) (lf 1130531059751780372) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 17114783959) (lf 122055320895502) (lf 17114783959) (lf 17114783959))) (node (node (lf 1140973581) (lf 1135020364721520718) (lf 140751448604740) (lf 1140973581)) (node (lf 62125695688749) (lf 8412634130898297126964) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976533143) (lf 124807187660848) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260685) (lf 6789095455934860443670) (lf 3260685) (lf 3260685))) (node (node (lf 5972893719) (lf 783713204097630238) (lf 5972893719) (lf 5972893719)) (node (lf 1126002723126591642) (lf 8486430117691059191866) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731139018789) (lf 5903597691702104670220) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408207) (lf 1153009475872096282) (lf 3408207) (lf 3408207))) (node (node (lf 122606352326811) (lf 927837185984806956) (lf 122606352326811) (lf 122606352326811)) (node (lf 127007486173379) (lf 1144034160576168026) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389533805) (lf 140746884349964) (lf 8389533805) (lf 8389533805)) (node (lf 3383707) (lf 8560181050895361425440) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 981871589111578654) (lf 792723700545093668) (lf 548875)) (node (lf 10805829777) (lf 7516635180) (lf 10805829777) (lf 10805829777)) (node (lf 14564270277) (lf 1022413881831981068) (lf 14564270277) (lf 14564270277)) (node (lf 8523735087) (lf 1153006176531857422) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812045835) (lf 113258757996598) (lf 114361021202480) (lf 1812045835)) (node (lf 15637815465) (lf 8412553062806469427246) (lf 15637815465) (lf 15637815465)) (node (lf 114912858316945) (lf 140752723329050) (lf 114912858316945) (lf 114912858316945)) (node (lf 1007675) (lf 8560009907512451268628) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 119855693824090) (lf 140753059315816) (lf 1812127763)) (node (lf 12550824083) (lf 981886979388424246) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191374922) (lf 1044959920468590648) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3162395) (lf 999889287296352278) (lf 3162395) (lf 3162395))) (node (node (lf 10404224882845061103626) (lf 7527109338470707314718) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8523309087) (lf 9371981919621785370682) (lf 8523309087) (lf 8523309087)) (node (lf 135805324288167) (lf 1153003977374351372) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440993) (lf 7231862355198526914592) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 102263641554988) (lf 972891879727890468) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 112157702848556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893197963) (lf 1022413881966198798) (lf 13893197963) (lf 13893197963)) (node (lf 974899) (lf 6494001589552452780046) (lf 974899) (lf 974899))) (node (node (lf 9887797121270128132100) (lf 963872583899070522) (lf 936856486981173304) (lf 9887797121270128132100)) (node (lf 24741897609229) (lf 963865985285799982) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 140752723378208) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884832141422) (lf 792714904452071444) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1243022086067363844) (lf 1144040758250029158) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 103916265447573) (lf 1144027563506122806) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245099679) (lf 17181728956) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457325) (lf 8560081966206000955414) (lf 3457325) (lf 3457325))) (node (node (lf 10805797005) (lf 8043708244528061857822) (lf 10805797005) (lf 10805797005)) (node (lf 14161633475) (lf 1144026463994773580) (lf 14161633475) (lf 14161633475)) (node (lf 15638257833) (lf 936838891842076684) (lf 15638257833) (lf 15638257833)) (node (lf 3260777) (lf 936845490254118944) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1171591) (lf 810743599498428462) (lf 8560118003799113007142) (lf 1171591)) (node (lf 56628540203047) (lf 1135026961187029036) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 1022405086275698708) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 8560117990604973473806) (lf 7852564533) (lf 7852564533))) (node (node (lf 113810124972175) (lf 1035940073541779532) (lf 13960183900) (lf 113810124972175)) (node (lf 97318524510351) (lf 1026919677798301748) (lf 97318524510351) (lf 97318524510351)) (node (lf 65426780905495) (lf 103365233893414) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 972891878654148628) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879251) (lf 1035914782559272990) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 138546787516470) (lf 12416622761) (lf 12416622761)) (node (lf 23623073824) (lf 127558584238184) (lf 23623073824) (lf 23623073824)) (node (lf 3293509) (lf 122059750555670) (lf 3293509) (lf 3293509))) (node (node (lf 18144022454295) (lf 1026907583976079390) (lf 18144022454295) (lf 18144022454295)) (node (lf 8412634141899923931268) (lf 9371972927815693402198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941675) (lf 936849886958518284) (lf 1941675) (lf 1941675)) (node (lf 3252619) (lf 972880884343177248) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1253511) (lf 1135002772535476270) (lf 891816092124102704) (lf 1253511)) (node (lf 3825541159) (lf 8486313017503677579310) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967751) (lf 1022407285433204758) (lf 131405666967751) (lf 131405666967751)) (node (lf 17249001657) (lf 6493929535256949604372) (lf 17249001657) (lf 17249001657))) (node (node (lf 3288473613) (lf 981902375437156438) (lf 122059750948934) (lf 3288473613)) (node (lf 7583703081) (lf 9371873829932193398836) (lf 7583703081) (lf 7583703081)) (node (lf 8191327264458147414166) (lf 114361021456432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 8559982887014198624278) (lf 3211535) (lf 3211535))) (node (node (lf 3825475609) (lf 6862999530218191224862) (lf 3825475609) (lf 3825475609)) (node (lf 16980091061) (lf 8043744288718243676218) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076771388835266596) (lf 936826797213990924) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424599) (lf 7231916395095520575514) (lf 3424599) (lf 3424599))) (node (node (lf 87421577519247) (lf 1035923578652311596) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486430125394151096454) (lf 1135032458745348196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 1153002877996924942) (lf 7315693613) (lf 7315693613)) (node (lf 3506559) (lf 122059750637600) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 1035914784774340638) (lf 846777896021721124) (lf 1138821)) (node (lf 11208532131) (lf 927843783054671916) (lf 11208532131) (lf 11208532131)) (node (lf 15638143177) (lf 124808529543180) (lf 15638143177) (lf 15638143177)) (node (lf 16040911023) (lf 846764700405596174) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 119855827861558) (lf 999917876343930928) (lf 11476770955)) (node (lf 3154485291) (lf 9371783754641110941742) (lf 3154485291) (lf 3154485291)) (node (lf 114912791199888) (lf 1022413883174158368) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056379) (lf 936838892378947604) (lf 2056379) (lf 2056379))) (node (node (lf 14161191059) (lf 1144034161046044762) (lf 1153049062452035672) (lf 14161191059)) (node (lf 31339638464533) (lf 1135009369000722486) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245066907) (lf 108864268427334) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 7305658333195195957270) (lf 3195173) (lf 3195173))) (node (node (lf 12550660251) (lf 8412553054010376405022) (lf 12550660251) (lf 12550660251)) (node (lf 8523210783) (lf 7896134317226884448332) (lf 8523210783) (lf 8523210783)) (node (lf 9076870068535266394278) (lf 6789095450437302304780) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 738678305993293856) (lf 3391845) (lf 3391845)))) (node (node (node (lf 172037) (lf 119855827861548) (lf 1153040262869221412) (lf 172037)) (node (lf 125906229469349) (lf 981897974504865836) (lf 125906229469349) (lf 125906229469349)) (node (lf 51132458688525) (lf 114358739558414) (lf 51132458688525) (lf 51132458688525)) (node (lf 2023651) (lf 6789194530728616263694) (lf 2023651) (lf 2023651))) (node (node (lf 13758505101) (lf 102262098051077) (lf 122059750834232) (lf 13758505101)) (node (lf 11068532859376786292748) (lf 9298140893534214635566) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14564352197) (lf 103365099675684) (lf 14564352197) (lf 14564352197)) (node (lf 1153061709118619886) (lf 7231952420594004721684) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1253525) (lf 139647037456496) (lf 1253525) (lf 1253525)) (node (lf 846777897163571348) (lf 1144031961552699446) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 140202699579599) (lf 140752723673156) (lf 140202699579599) (lf 140202699579599)) (node (lf 3473717) (lf 936849887629606934) (lf 3473717) (lf 3473717))) (node (node (lf 12684845197) (lf 8043744273325080887326) (lf 12684845197) (lf 12684845197)) (node (lf 11953832472922519257092) (lf 981897975981359182) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909421) (lf 8560036924712169029644) (lf 909421) (lf 909421)) (node (lf 3457387) (lf 8560081971703559094304) (lf 3457387) (lf 3457387)))) (node (node (node (lf 139271) (lf 837765197262700590) (lf 114360350113830) (lf 139271)) (node (lf 88859811120685952419553286) (lf 1144039658134208556) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 936861435992506508) (lf 1022418280415428628) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800631) (lf 1153029266276384782) (lf 8523800631) (lf 8523800631))) (node (node (lf 113811198697611) (lf 1135019265344110668) (lf 118759873019992) (lf 113811198697611)) (node (lf 792729753094504590) (lf 7527109350565335220276) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122610110881991) (lf 124808529756198) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211529) (lf 140751448211476) (lf 3211529) (lf 3211529))) (node (node (lf 7895918115861830975622) (lf 6641611579735509680158) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104749883086422042) (lf 7896125300132025040954) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 843875) (lf 140752723837016) (lf 843875) (lf 843875)) (node (lf 3227975) (lf 122055857766422) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 9371981904228622581790) (lf 2214846487) (lf 2214846487)) (node (lf 56630687883331) (lf 8486529214475047567450) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958059) (lf 140750105968652) (lf 1958059) (lf 1958059)) (node (lf 3375485) (lf 140750106132512) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1253509) (lf 98964972421172) (lf 122058408591408) (lf 1253509)) (node (lf 7046766629) (lf 918829986595913774) (lf 7046766629) (lf 7046766629)) (node (lf 131405666967695) (lf 103364160151574) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248887001) (lf 8559964871516177481748) (lf 17248887001) (lf 17248887001))) (node (node (lf 11879456911) (lf 1035945571099918422) (lf 122059078991942) (lf 11879456911)) (node (lf 97318457376912) (lf 981883682330198068) (lf 97318457376912) (lf 97318457376912)) (node (lf 9076798001593970114710) (lf 1044959919931719728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178773) (lf 6493974572352735019030) (lf 3178773) (lf 3178773))) (node (node (lf 10805780631) (lf 810734801861902366) (lf 10805780631) (lf 10805780631)) (node (lf 483359) (lf 9298122885732774887482) (lf 483359) (lf 483359)) (node (lf 1062977070778040516) (lf 6051198665889813790732) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227993) (lf 936849887898042394) (lf 3227993) (lf 3227993))) (node (node (lf 720663361889681550) (lf 981883680853491756) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1646665) (lf 1144040757645934694) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 6789077437138304417806) (lf 16980484325) (lf 16980484325)) (node (lf 86864371630087) (lf 8560262115688654241824) (lf 86864371630087) (lf 86864371630087))))) (node (node (node (node (lf 1138823) (lf 1134993976576671774) (lf 114361827098660) (lf 1138823)) (node (lf 12013887651) (lf 1035930175722176556) (lf 12013887651) (lf 12013887651)) (node (lf 6107553867) (lf 1044959917515800588) (lf 6107553867) (lf 6107553867)) (node (lf 1657386792662171752) (lf 720654011879129102) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624270987) (lf 9060614198) (lf 1044931877553274928) (lf 13624270987)) (node (lf 3154468875) (lf 9298077843139431333934) (lf 3154468875) (lf 3154468875)) (node (lf 6107619411) (lf 138001327063072) (lf 6107619411) (lf 6107619411)) (node (lf 1711436586065756268) (lf 936839991890591764) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013756563) (lf 125353251962980) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751741530132) (lf 1026932871938015286) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1126020317460381850) (lf 118759873077336) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162407) (lf 6789194535126662774806) (lf 3162407) (lf 3162407))) (node (node (lf 12550627467) (lf 9371783745845017919518) (lf 12550627467) (lf 12550627467)) (node (lf 3825606689) (lf 9371909871923351961676) (lf 3825606689) (lf 3825606689)) (node (lf 1908841) (lf 846764700271378444) (lf 1908841) (lf 1908841)) (node (lf 3359079) (lf 846768000148488224) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1220741) (lf 9060614188) (lf 846773498109362214) (lf 1220741)) (node (lf 1026919682161262724) (lf 1144027563506122796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249052438445024641036) (lf 124809469083662) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2056403) (lf 7969786151448175050766) (lf 2056403) (lf 2056403))) (node (node (lf 25840603750411) (lf 1135009369739460666) (lf 140749837140024) (lf 25840603750411)) (node (lf 26941189349391) (lf 9298194936729743179822) (lf 26941189349391) (lf 26941189349391)) (node (lf 14497235140) (lf 124808529739812) (lf 14497235140) (lf 14497235140)) (node (lf 17249067261) (lf 114361826967572) (lf 17249067261) (lf 17249067261))) (node (node (lf 47830836387863) (lf 810734797835304990) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655847) (lf 1144034160575987766) (lf 3825655847) (lf 3825655847)) (node (lf 1144036915530088654) (lf 124809469542470) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3359035) (lf 114361826983958) (lf 3359035) (lf 3359035))) (node (node (lf 12684796045) (lf 9298122870339612098590) (lf 12684796045) (lf 12684796045)) (node (lf 13490495683) (lf 9371981930616901648462) (lf 13490495683) (lf 13490495683)) (node (lf 909355) (lf 7305703363693911605260) (lf 909355) (lf 909355)) (node (lf 3441009) (lf 7305739403486046912544) (lf 3441009) (lf 3441009)))) (node (node (node (lf 335889) (lf 963865986829303854) (lf 140752387883046) (lf 335889)) (node (lf 783718705347707014) (lf 139646433361964) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1695823) (lf 1022425976996937748) (lf 1695823) (lf 1695823)) (node (lf 2089207) (lf 114358739501070) (lf 2089207) (lf 2089207))) (node (node (lf 7600842263877932630150) (lf 981897977390645326) (lf 17181409372) (lf 7600842263877932630150)) (node (lf 1071953480082833550) (lf 9297996781644673400884) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609976631495) (lf 140752723427366) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326217) (lf 140752387735572) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 7600842271570151194654) (lf 1253401) (lf 1253401)) (node (lf 1126003273486450858) (lf 9298077849736501100602) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1892579) (lf 127558584352872) (lf 1892579) (lf 1892579)) (node (lf 3375437) (lf 1153049058022850582) (lf 3375437) (lf 3375437))) (node (node (lf 2080595983) (lf 810743593928343596) (lf 2080595983) (lf 2080595983)) (node (lf 98531217821732469624815622) (lf 1035947768579670106) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 114358605283340) (lf 1663147) (lf 1663147)) (node (lf 3473789) (lf 8560172043696106668064) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1384593) (lf 981883683873701940) (lf 936856486444302384) (lf 1384593)) (node (lf 11342766245) (lf 1026916379263418414) (lf 11342766245) (lf 11342766245)) (node (lf 122609439662223) (lf 124809469149206) (lf 122609439662223) (lf 122609439662223)) (node (lf 140753999036632) (lf 6125039689778361270292) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 14026940557) (lf 1135024762768031830) (lf 118761215197272) (lf 14026940557)) (node (lf 1466419) (lf 9371972909123995729972) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 124807187726392) (lf 14564384969) (lf 14564384969)) (node (lf 3293461) (lf 7305631311597431685142) (lf 3293461) (lf 3293461))) (node (node (lf 12416393365) (lf 918821190502891550) (lf 12416393365) (lf 12416393365)) (node (lf 1040439) (lf 9298140900131284402234) (lf 1040439) (lf 1040439)) (node (lf 1062975421309026468) (lf 1153002877862707212) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391835) (lf 140750106083354) (lf 3391835) (lf 3391835))) (node (node (lf 999886538786652302) (lf 1144013269854748716) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5973286981) (lf 1022395190134030348) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 675618015605342222) (lf 1957999) (lf 1957999)) (node (lf 810734803405406238) (lf 1044957170078908448) (lf 810734803405406238) (lf 810734803405406238)))))) (node (node (node (node (node (lf 548871) (lf 963857190602063902) (lf 846773497975144484) (lf 548871)) (node (lf 270361) (lf 119852807667756) (lf 270361) (lf 270361)) (node (lf 14564270279) (lf 1022407284762116108) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 6789095451536813932558) (lf 8523735143) (lf 8523735143))) (node (node (lf 7379454317793767374980) (lf 102263507337270) (lf 8560181059691454447664) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 7600896323561772761134) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092566125297806) (lf 124808529657882) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1024123) (lf 7305631310497920057364) (lf 1024123) (lf 1024123))) (node (node (lf 1204243) (lf 1026940570868416602) (lf 17181573212) (lf 1204243)) (node (lf 12148170915) (lf 918836583665713206) (lf 12148170915) (lf 12148170915)) (node (lf 1777817) (lf 1022435875017654328) (lf 1777817) (lf 1777817)) (node (lf 3277079) (lf 8560009908611962896406) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 86868935229470) (lf 1269787) (lf 1269787)) (node (lf 8523309111) (lf 9371972912422530613306) (lf 8523309111) (lf 8523309111)) (node (lf 108203214782563847118798918) (lf 7305586270103599759372) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 6493992592248802672672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 98959536521223) (lf 999906880422182948) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 963882476215304236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 1022405085873045518) (lf 13758980235) (lf 13758980235)) (node (lf 958563) (lf 999889286759481358) (lf 958563) (lf 958563))) (node (node (lf 42334217674763) (lf 918836583665713159) (lf 114361827262520) (lf 42334217674763)) (node (lf 12550758539) (lf 8486430111093989425198) (lf 12550758539) (lf 12550758539)) (node (lf 1728707) (lf 124805307924512) (lf 1728707) (lf 1728707)) (node (lf 140754468946108) (lf 7305703368091958116372) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1243006692703223812) (lf 126452897808486) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101716973740181) (lf 1035941170838618166) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369933) (lf 127555966140515) (lf 8389369933) (lf 8389369933)) (node (lf 3326247) (lf 7969786155846221561878) (lf 3326247) (lf 3326247))) (node (node (lf 120409073901723) (lf 9298077834343338311710) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 9371972922318135263308) (lf 13624713411) (lf 13624713411)) (node (lf 13282160193960214593576) (lf 8560009903114404757516) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178857) (lf 6789194540624220913696) (lf 3178857) (lf 3178857)))) (node (node (node (lf 188423) (lf 139646432804871) (lf 846777896155938854) (lf 188423)) (node (lf 56628540153895) (lf 1144031961552699436) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082829) (lf 140754333843470) (lf 114912724082829) (lf 114912724082829)) (node (lf 1126035161941164210) (lf 7231952417295469838350) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 81605370723245044590043142) (lf 963882479369502796) (lf 108864268369990) (lf 81605370723245044590043142)) (node (lf 3154468879) (lf 927840484519755828) (lf 3154468879) (lf 3154468879)) (node (lf 1761367) (lf 140754334023716) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 7969885233938512265236) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546404981246148614) (lf 963857187447603230) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 126451354222646) (lf 3825655861) (lf 3825655861)) (node (lf 6241853473) (lf 15235416156) (lf 6241853473) (lf 6241853473)) (node (lf 3195205) (lf 1153030366324899862) (lf 3195205) (lf 3195205))) (node (node (lf 103364428988556) (lf 9298140884738121613342) (lf 103364428988556) (lf 103364428988556)) (node (lf 125907840344261) (lf 981902374027870294) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941731) (lf 8560081960708442816524) (lf 1941731) (lf 1941731)) (node (lf 3359091) (lf 882808891795603488) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760605869320014184452) (lf 1035923580867362862) (lf 8560118009296671146032) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 7896017207143898185774) (lf 1384489) (lf 1384489)) (node (lf 12322920480632667160590) (lf 140754333892628) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16577781975) (lf 140747018567694) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731791) (lf 1135020364855738446) (lf 140752388128836) (lf 2214731791)) (node (lf 7583703087) (lf 9298077846437966217268) (lf 7583703087) (lf 7583703087)) (node (lf 135804653068439) (lf 138001327194160) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293453) (lf 7305604289999667413014) (lf 3293453) (lf 3293453))) (node (node (lf 2214797333) (lf 9297942726354516951070) (lf 2214797333) (lf 2214797333)) (node (lf 12685107381) (lf 927843785336537146) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280644) (lf 6493893502061884063756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440975) (lf 8560027925209495666714) (lf 3440975) (lf 3440975))) (node (node (lf 88521357582479) (lf 963865983540641836) (lf 88521357582479) (lf 88521357582479)) (node (lf 127008023044291) (lf 9372081016405773746266) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194637) (lf 1153049057351761932) (lf 7584194637) (lf 7584194637)) (node (lf 3408255) (lf 1153030366995988512) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286739) (lf 981871586225405959) (lf 999895885305741348) (lf 286739)) (node (lf 88521290481808) (lf 138546787041324) (lf 88521290481808) (lf 88521290481808)) (node (lf 15638012101) (lf 1022418279878557708) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 6051252710184853962766) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812062219) (lf 117656670355510) (lf 122059750768688) (lf 1812062219)) (node (lf 15637881001) (lf 8486340039101441851438) (lf 15637881001) (lf 15637881001)) (node (lf 114912791199944) (lf 140754333941786) (lf 114912791199944) (lf 114912791199944)) (node (lf 2072827) (lf 1153009475469443092) (lf 2072827) (lf 2072827))) (node (node (lf 10134659219) (lf 119855828041818) (lf 122060286951512) (lf 10134659219)) (node (lf 837768498751226002) (lf 1026922976333217846) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12765696388745191374874) (lf 140752723574840) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3244315) (lf 8560027923010472411158) (lf 3244315) (lf 3244315))) (node (node (lf 10404368998033136959498) (lf 7600896314765679738910) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 3691372575) (lf 1135009369001164858) (lf 3691372575) (lf 3691372575)) (node (lf 128108608413863) (lf 5903651734897633214476) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473761) (lf 7305649331493499338784) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597603) (lf 113258757996588) (lf 114360215896100) (lf 1597603)) (node (lf 88255274414894044227608580) (lf 1135019264605519916) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698504387) (lf 1022418280012775438) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 936839991487938574) (lf 811091) (lf 811091))) (node (node (lf 9887797121270329483268) (lf 981886982274367546) (lf 1153029269094957112) (lf 9887797121270329483268)) (node (lf 26941055082509) (lf 9298122879135705120814) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1022408385884373028) (lf 14430134419) (lf 14430134419)) (node (lf 141304358953183) (lf 999895884231999508) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12147925139) (lf 138547391594608) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 1026938369496236086) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699612367) (lf 17181925564) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522861) (lf 1153018271696814102) (lf 3522861) (lf 3522861))) (node (node (lf 12684894363) (lf 927828392173748254) (lf 12684894363) (lf 12684894363)) (node (lf 8338874188302428700867) (lf 9372081008709192351820) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638241481) (lf 999889286625263628) (lf 15638241481) (lf 15638241481)) (node (lf 3309929) (lf 7969786161343779700768) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1237127) (lf 95666437537838) (lf 114361827115046) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 1144034160575987756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323533) (lf 1022407285298987028) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 1153022669206519822) (lf 2023543) (lf 2023543))) (node (node (lf 113811198713999) (lf 112159112429644) (lf 14899871932) (lf 113811198713999)) (node (lf 97318524477583) (lf 1035926877187260468) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788998) (lf 124807187578918) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3547567) (lf 114359142154260) (lf 3547567) (lf 3547567))) (node (node (lf 118208171548823) (lf 86868935147550) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 139646433361974) (lf 12416622745) (lf 12416622745)) (node (lf 23623041056) (lf 17181728976) (lf 23623041056) (lf 23623041056)) (node (lf 3342661) (lf 140751448227862) (lf 3342661) (lf 3342661))) (node (node (lf 18144022454287) (lf 9298185920734395400222) (lf 18144022454287) (lf 18144022454287)) (node (lf 1630279) (lf 1035945569556414550) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 8560117989505461846028) (lf 1958115) (lf 1958115)) (node (lf 3449251) (lf 103364831182880) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384583) (lf 1135002772669693998) (lf 114361827196976) (lf 1384583)) (node (lf 7046766631) (lf 810743597954924590) (lf 7046766631) (lf 7046766631)) (node (lf 114912858267791) (lf 1022408384944848918) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577798361) (lf 6789077440436839301140) (lf 16577798361) (lf 16577798361))) (node (node (lf 3288604689) (lf 981902375571374166) (lf 1044949476047650886) (lf 3288604689)) (node (lf 7583703057) (lf 963869283820683316) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061571222) (lf 1022435874480783408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 1153006177068728342) (lf 3244303) (lf 3244303))) (node (node (lf 5972959257) (lf 7600869293167915466782) (lf 5972959257) (lf 5972959257)) (node (lf 138551150198964) (lf 8412679170193105797178) (lf 138551150198964) (lf 138551150198964)) (node (lf 130307766132933) (lf 8559928838321111941132) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490135) (lf 936845489851465754) (lf 3490135) (lf 3490135))) (node (node (lf 122606218076311) (lf 1135002771930857516) (lf 122606218076311) (lf 122606218076311)) (node (lf 8486466154191170060422) (lf 1144039658134306916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 5682272792713718054926) (lf 8389501005) (lf 8389501005)) (node (lf 139647037456389) (lf 1044949473497514016) (lf 139647037456389) (lf 139647037456389))))) (node (node (node (node (lf 1204357) (lf 86870344990750) (lf 936849888569131044) (lf 1204357)) (node (lf 11476967587) (lf 963872580610506796) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1022435872064864268) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 7231844330904412749838) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624254603) (lf 125353251864630) (lf 8560262124484747264048) (lf 13624254603)) (node (lf 3959791659) (lf 7896125293534955274286) (lf 3959791659) (lf 3959791659)) (node (lf 114912791167120) (lf 1022418281220735008) (lf 114912791167120) (lf 114912791167120)) (node (lf 2072701) (lf 999889287162134548) (lf 2072701) (lf 2072701))) (node (node (lf 10403111059) (lf 1144034161180262490) (lf 17181687900) (lf 10403111059)) (node (lf 64325255864357) (lf 1144016568389681206) (lf 64325255864357) (lf 64325255864357)) (node (lf 1126021967331868874) (lf 124807858847814) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227941) (lf 936839992024809494) (lf 3227941) (lf 3227941))) (node (node (lf 14698143899) (lf 8486340030305348829214) (lf 14698143899) (lf 14698143899)) (node (lf 466993) (lf 9298086866831360507980) (lf 466993) (lf 466993)) (node (lf 8781695141208057757862) (lf 6051252709085342334988) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424613) (lf 8560027928508030550048) (lf 3424613) (lf 3424613)))) (node (node (node (lf 303109) (lf 125353251864620) (lf 122056797290532) (lf 303109)) (node (lf 810740302977712260) (lf 1026933971449659436) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 51132458639373) (lf 124808529559566) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023635) (lf 846773496498749454) (lf 2023635) (lf 2023635))) (node (node (lf 918813498284261508) (lf 102263507779642) (lf 1044949475108126776) (lf 918813498284261508)) (node (lf 11068532857727317475340) (lf 9371927869829187059758) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564352149) (lf 124807187562532) (lf 14564352149) (lf 14564352149)) (node (lf 1153061709118619870) (lf 936849887495389204) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12147957909) (lf 1144052852743716988) (lf 12147957909) (lf 12147957909)) (node (lf 828761849185206420) (lf 1026940568519524406) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976598687) (lf 124808530018374) (lf 122609976598687) (lf 122609976598687)) (node (lf 3522869) (lf 828744800982728726) (lf 3522869) (lf 3522869))) (node (node (lf 10805747853) (lf 8412679154799943008286) (lf 10805747853) (lf 10805747853)) (node (lf 97926681079912863791333380) (lf 9298140911126400680014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893003) (lf 6789194529629104635916) (lf 893003) (lf 893003)) (node (lf 3285391) (lf 1153018272367902752) (lf 3285391) (lf 3285391)))) (node (node (node (lf 204807) (lf 918829990421299246) (lf 122059750686758) (lf 204807)) (node (lf 96218610196643) (lf 126451354222636) (lf 96218610196643) (lf 96218610196643)) (node (lf 1062963875027697804) (lf 103364025933844) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798679) (lf 936857583674245134) (lf 7986798679) (lf 7986798679))) (node (node (lf 113811198828687) (lf 1144026464464650316) (lf 122060287737944) (lf 113811198828687)) (node (lf 1071953480082866342) (lf 7896044232040197341236) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 135804653084887) (lf 1022435873809694758) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227913) (lf 8560262109091584475156) (lf 3227913) (lf 3227913))) (node (node (lf 963853893275631750) (lf 783713200205316126) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399648939) (lf 8043699252721969889338) (lf 103916399648939) (lf 103916399648939)) (node (lf 811075) (lf 127558583386204) (lf 811075) (lf 811075)) (node (lf 3260743) (lf 140747555438614) (lf 3260743) (lf 3260743))) (node (node (lf 2214846479) (lf 1134993975838375966) (lf 2214846479) (lf 2214846479)) (node (lf 56630687948871) (lf 1026940569324912730) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 8560181039900245147660) (lf 1859787) (lf 1859787)) (node (lf 3391869) (lf 7305793446681575456800) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1384581) (lf 98965106638900) (lf 1044938479454978096) (lf 1384581)) (node (lf 3825606697) (lf 927837185984872494) (lf 3825606697) (lf 3825606697)) (node (lf 122609439695047) (lf 1022425977131155478) (lf 122609439695047) (lf 122609439695047)) (node (lf 17248886969) (lf 1153003977911222292) (lf 17248886969) (lf 17248886969))) (node (node (lf 14026940559) (lf 117655261069317) (lf 140750776664134) (lf 14026940559)) (node (lf 11879694480) (lf 9298140896832749518900) (lf 11879694480) (lf 11879694480)) (node (lf 1777753) (lf 140752723509296) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 6789122477532624715798) (lf 3195157) (lf 3195157))) (node (node (lf 12416393367) (lf 9297969747952281223198) (lf 12416393367) (lf 12416393367)) (node (lf 1040443) (lf 9371909862027747311674) (lf 1040443) (lf 1040443)) (node (lf 1062977070778040484) (lf 6493920523659648335884) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277145) (lf 8560117997202043240474) (lf 3277145) (lf 3277145))) (node (node (lf 8191075032088930599054) (lf 1026919677798285356) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4899528773) (lf 9372081023002843512934) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 846759202847375374) (lf 15906676941) (lf 15906676941)) (node (lf 86870478651422) (lf 1153040262600785952) (lf 86870478651422) (lf 86870478651422))))) (node (node (node (node (lf 1204359) (lf 1144001175697211422) (lf 103365099618340) (lf 1204359)) (node (lf 8338730055520019054755) (lf 102262098051116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107521035) (lf 140752723214348) (lf 6107521035) (lf 6107521035)) (node (lf 13577312605488510992432) (lf 999887087736193038) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476885643) (lf 138547391594550) (lf 140749300269104) (lf 11476885643)) (node (lf 11745452195) (lf 9371864819434403758126) (lf 11745452195) (lf 11745452195)) (node (lf 6107586627) (lf 1022424878290599968) (lf 6107586627) (lf 6107586627)) (node (lf 1711436586065756252) (lf 8560036929110215540756) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14161240211) (lf 1135032459349426276) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 112157702848566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956382669815962) (lf 12617277532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211559) (lf 846773497035620374) (lf 3211559) (lf 3211559))) (node (node (lf 14698111115) (lf 7600977379558972555294) (lf 14698111115) (lf 14698111115)) (node (lf 175925618933792) (lf 981896876469731404) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454243941) (lf 7231844329804901122060) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408231) (lf 7231871362397781671968) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1351813) (lf 138547391594540) (lf 936845490656772134) (lf 1351813)) (node (lf 1026919682362613892) (lf 981902372551442476) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12249124504285601153036) (lf 1044959917650018318) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056371) (lf 792711605917188110) (lf 2056371) (lf 2056371))) (node (node (lf 43433863667727) (lf 1144016568860000314) (lf 1044957171689521208) (lf 43433863667727)) (node (lf 3288719399) (lf 1135002771931398190) (lf 3288719399) (lf 3288719399)) (node (lf 14497235092) (lf 124805576359972) (lf 14497235092) (lf 14497235092)) (node (lf 17249059068) (lf 972880883537870868) (lf 17249059068) (lf 17249059068))) (node (node (lf 47830836371475) (lf 86865042833438) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655831) (lf 1035953265466703926) (lf 3825655831) (lf 3825655831)) (node (lf 1004422578034032798) (lf 1044959921408114758) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3350935) (lf 103364160094230) (lf 3350935) (lf 3350935))) (node (node (lf 846764701211852940) (lf 9371909846634584522782) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13758931139) (lf 1135020364117442638) (lf 13758931139) (lf 13758931139)) (node (lf 811083) (lf 936845488911941644) (lf 811083) (lf 811083)) (node (lf 3457393) (lf 936849888300695584) (lf 3457393) (lf 3457393)))) (node (node (node (lf 598033) (lf 981880385204600878) (lf 846777896827027504) (lf 598033)) (node (lf 8486285992611741450374) (lf 1144052852273938476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 43435743043599) (lf 124808529608724) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023655) (lf 122059750490126) (lf 2023655) (lf 2023655))) (node (node (lf 7600842271574581174406) (lf 981897977524863054) (lf 17181687996) (lf 7600842271574581174406)) (node (lf 1071952929991475342) (lf 9371783757939645825076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122609976631447) (lf 140754334040102) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178765) (lf 5903651740395191353366) (lf 3178765) (lf 3178765))) (node (node (lf 1677910037) (lf 7895990176750040891422) (lf 1677910037) (lf 1677910037)) (node (lf 1126003273486450842) (lf 9371864826031473524794) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1859779) (lf 17181728990) (lf 1859779) (lf 1859779)) (node (lf 3457357) (lf 6493974574551758274586) (lf 3457357) (lf 3457357))) (node (node (lf 2080563215) (lf 95661135872044) (lf 2080563215) (lf 2080563215)) (node (lf 98531217821735768226848774) (lf 9298194960918998990938) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023323630321834) (lf 1044949472155336716) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506557) (lf 936857584882204704) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1646737) (lf 1026919680147488820) (lf 8560172052492199690288) (lf 1646737)) (node (lf 11879653543) (lf 95665028251694) (lf 11879653543) (lf 11879653543)) (node (lf 131406606491791) (lf 1044959918186889238) (lf 131406606491791) (lf 131406606491791)) (node (lf 140753999036600) (lf 6493974571253223391252) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 11879587985) (lf 1135024762902249558) (lf 122060287901784) (lf 11879587985)) (node (lf 3691421747) (lf 1035926877858742324) (lf 3691421747) (lf 3691421747)) (node (lf 1777879) (lf 1022424879901212728) (lf 1777879) (lf 1777879)) (node (lf 3326229) (lf 936836693489877014) (lf 3326229) (lf 3326229))) (node (node (lf 14563877013) (lf 927828389891850270) (lf 14563877013) (lf 14563877013)) (node (lf 385055) (lf 9371927876426256826426) (lf 385055) (lf 385055)) (node (lf 1892455) (lf 5682272791614206427148) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 122059750588442) (lf 3440987) (lf 3440987))) (node (node (lf 1318945) (lf 102258474139692) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 1022398488668962828) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 1153003977508569102) (lf 7584211047) (lf 7584211047)) (node (lf 86870478733342) (lf 140752387833888) (lf 86870478733342) (lf 86870478733342)))))) (node (node (node (node (node (lf 155659) (lf 963857187447488519) (lf 936845490522554404) (lf 155659)) (node (lf 270353) (lf 125351036895276) (lf 270353) (lf 270353)) (node (lf 15638012103) (lf 1022408384273760268) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 936833394418073614) (lf 7449927759) (lf 7449927759))) (node (node (lf 1138699) (lf 102263641554998) (lf 1153030368069730352) (lf 1138699)) (node (lf 15637749925) (lf 7896044228741662457902) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125265038) (lf 124809469181978) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1040507) (lf 936836693355659284) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 1035947769988956250) (lf 127558248693864) (lf 1543675923)) (node (lf 12148170899) (lf 927843783054671926) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 124806918537272) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 1153009475603660822) (lf 3293463) (lf 3293463))) (node (node (lf 50031738740763) (lf 1134993975837900830) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959808031) (lf 1035930176393625658) (lf 3959808031) (lf 3959808031)) (node (lf 108203214782563297027211302) (lf 936831195260567564) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375457) (lf 6789140497428692369440) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597579) (lf 98965106622508) (lf 936857585150640164) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 981896874993221676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198019) (lf 1022407284896333838) (lf 13893198019) (lf 13893198019)) (node (lf 958547) (lf 8560027918612425900046) (lf 958547) (lf 958547))) (node (node (lf 9887652990688889487364) (lf 918836587625283642) (lf 1044938479991849016) (lf 9887652990688889487364)) (node (lf 837765199679471754) (lf 927837188266770478) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728659) (lf 124809469231136) (lf 1728659) (lf 1728659)) (node (lf 139105000063164) (lf 936845489448812564) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10182836929063844724740) (lf 1135033558861054054) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 113257214492726) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245099727) (lf 127558584074344) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375405) (lf 792716003963699222) (lf 3375405) (lf 3375405))) (node (node (lf 8043618172539877081226) (lf 9371864810638310735902) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 1035940071998275660) (lf 13624729795) (lf 13624729795)) (node (lf 15638257893) (lf 1153009474932572172) (lf 15638257893) (lf 15638257893)) (node (lf 3211625) (lf 846773497706709024) (lf 3211625) (lf 3211625)))) (node (node (node (lf 319495) (lf 139647037456428) (lf 936849888703348774) (lf 319495)) (node (lf 30239724199971) (lf 1026940568519524396) (lf 30239724199971) (lf 30239724199971)) (node (lf 112713566560397) (lf 1022399588717477908) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566565) (lf 936849887092736014) (lf 8389566565) (lf 8389566565))) (node (node (lf 81605370723245044522893318) (lf 981896877879017548) (lf 140750777450566) (lf 81605370723245044522893318)) (node (lf 3154436111) (lf 963869282075590708) (lf 3154436111) (lf 3154436111)) (node (lf 48934106488855) (lf 1022413883576811558) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 8560181044298291658772) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279781031942) (lf 981871586225520670) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3825639449) (lf 1135033558256894006) (lf 3825639449) (lf 3825639449)) (node (lf 23623073880) (lf 14899871843) (lf 23623073880) (lf 23623073880)) (node (lf 3227973) (lf 972891878788366358) (lf 3227973) (lf 3227973))) (node (node (lf 103364831641740) (lf 9371927861033094037534) (lf 103364831641740) (lf 103364831641740)) (node (lf 15369576645) (lf 9371927891819419615318) (lf 15369576645) (lf 15369576645)) (node (lf 2056429) (lf 1153018271025725452) (lf 2056429) (lf 2056429)) (node (lf 3424627) (lf 891816091050360864) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1106053) (lf 95666438012974) (lf 1153022671488221232) (lf 1106053)) (node (lf 2751782949) (lf 8043591159733843034158) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 1022401787874983958) (lf 114912858300559) (lf 114912858300559)) (node (lf 17249001705) (lf 1153049057485979662) (lf 17249001705) (lf 17249001705))) (node (node (lf 3288473615) (lf 1144027563976278094) (lf 972891882009591878) (lf 3288473615)) (node (lf 3288703017) (lf 9371864822732938641460) (lf 3288703017) (lf 3288703017)) (node (lf 135804116066455) (lf 114361021259824) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326221) (lf 936833394954944534) (lf 3326221) (lf 3326221))) (node (node (lf 3825410069) (lf 9371729702649489375262) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021045) (lf 9298086856935755857978) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 6789041407241773760524) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457359) (lf 1153011674895384602) (lf 3457359) (lf 3457359))) (node (node (lf 122606352326807) (lf 981880382318559276) (lf 122606352326807) (lf 122606352326807)) (node (lf 127008023109831) (lf 1035953266137808996) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194605) (lf 5903624714399380570126) (lf 7584194605) (lf 7584194605)) (node (lf 3441023) (lf 972891879459455008) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548883) (lf 981871589245796382) (lf 8560081973902582349860) (lf 548883)) (node (lf 1335331) (lf 139646432886828) (lf 1335331) (lf 1335331)) (node (lf 14564335817) (lf 103363489062924) (lf 14564335817) (lf 14564335817)) (node (lf 17114718439) (lf 6493974567954688507918) (lf 17114718439) (lf 17114718439))) (node (node (lf 9597722763) (lf 117656804573238) (lf 1044949474571255856) (lf 9597722763)) (node (lf 8560118009301034123428) (lf 837765195719196718) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 941365585509941392) (lf 1022407286104293408) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2089211) (lf 6493992585651732906004) (lf 2089211) (lf 2089211))) (node (node (lf 10403094675) (lf 1135026961791287386) (lf 140751984623704) (lf 10403094675)) (node (lf 1482805) (lf 1035930175722176566) (lf 1482805) (lf 1482805)) (node (lf 12765696388745191309338) (lf 107764756799556) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3277083) (lf 1153011674626949142) (lf 3277083) (lf 3277083))) (node (node (lf 10671579283) (lf 7896044219945569435678) (lf 10671579283) (lf 10671579283)) (node (lf 8523276335) (lf 1144016568390123578) (lf 8523276335) (lf 8523276335)) (node (lf 135805189808295) (lf 6125012663782550487052) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 936838893184253984) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 117653515894791) (lf 1044949473765949476) (lf 7158066364012550996100)) (node (lf 99517145063587) (lf 1144026463994478636) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698504331) (lf 103363623280654) (lf 14698504331) (lf 14698504331)) (node (lf 679987) (lf 999890386271125518) (lf 679987) (lf 679987))) (node (node (lf 9731940491) (lf 981886982408585274) (lf 8560181064089500958776) (lf 9731940491)) (node (lf 11068532859376786292772) (lf 8486484154289517969454) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 1022413883442593828) (lf 14698569923) (lf 14698569923)) (node (lf 141304358887647) (lf 8560081965106489327636) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1220755) (lf 138547525812336) (lf 1220755) (lf 1220755)) (node (lf 103915996881045) (lf 117655261069366) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245034143) (lf 1022435875822960708) (lf 122610245034143) (lf 122610245034143)) (node (lf 3375413) (lf 846777895082197014) (lf 3375413) (lf 3375413))) (node (node (lf 10403094669) (lf 9298086841542593069086) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 963883577471844430) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 6494001588452941152268) (lf 15638241449) (lf 15638241449)) (node (lf 3359083) (lf 792721501521838112) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 95666571755566) (lf 140750106181670) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 125351842578476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 1022408384810631188) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800679) (lf 114361826918414) (lf 8523800679) (lf 8523800679))) (node (node (lf 96217938911371) (lf 112159246647372) (lf 127557309005928) (lf 96217938911371)) (node (lf 131403519221903) (lf 1135006070465806388) (lf 131403519221903) (lf 131403519221903)) (node (lf 12617969311018801217558) (lf 1022425978204897318) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3383707) (lf 122059750539284) (lf 3383707) (lf 3383707))) (node (node (lf 118208171532435) (lf 1134993975837818910) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716906541208) (lf 1144052852273938486) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859683) (lf 124809469689944) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 8560262110191096102934) (lf 3162439) (lf 3162439))) (node (node (lf 2214846491) (lf 9371972897029367824414) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 1135024762163953750) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056431) (lf 1153022669072302092) (lf 2056431) (lf 2056431)) (node (lf 3187075) (lf 122058408460320) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646727) (lf 1144009971790233646) (lf 972880885416919088) (lf 1646727)) (node (lf 3288670245) (lf 9297969756748374245422) (lf 3288670245) (lf 3288670245)) (node (lf 131406606508239) (lf 1022413882503069718) (lf 131406606508239) (lf 131406606508239)) (node (lf 16577798329) (lf 936831195797438484) (lf 16577798329) (lf 16577798329))) (node (node (lf 9731956877) (lf 1026938371710943318) (lf 140751448621126) (lf 9731956877)) (node (lf 97318457376912) (lf 9371909858729212428340) (lf 97318457376912) (lf 97318457376912)) (node (lf 9076770979996205891734) (lf 124806381666352) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 6051252714582900473878) (lf 3260687) (lf 3260687))) (node (node (lf 5973155865) (lf 7896017198347805163550) (lf 5973155865) (lf 5973155865)) (node (lf 483383) (lf 8486466146488078221370) (lf 483383) (lf 483383)) (node (lf 130307766132901) (lf 1152999579327774732) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178841) (lf 8560081968405024210970) (lf 3178841) (lf 3178841))) (node (node (lf 122606218076303) (lf 1144009971319816236) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466157489772093574) (lf 9372081021903331885156) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389500973) (lf 5903633721598635327502) (lf 8389500973) (lf 8389500973)) (node (lf 86864371630085) (lf 140751448309792) (lf 86864371630085) (lf 86864371630085))))) (node (node (node (node (lf 1335429) (lf 86870479208478) (lf 828752497564123172) (lf 1335429)) (node (lf 12013838499) (lf 981886979388424236) (lf 12013838499) (lf 12013838499)) (node (lf 5302231115) (lf 124803965747212) (lf 5302231115) (lf 5302231115)) (node (lf 17114718383) (lf 7305631307199385174030) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403045515) (lf 125353386082358) (lf 1153040263674527792) (lf 10403045515)) (node (lf 3154468899) (lf 8043699246124900122670) (lf 3154468899) (lf 3154468899)) (node (lf 114912656949392) (lf 103364831240224) (lf 114912656949392) (lf 114912656949392)) (node (lf 68727329366109) (lf 8560027921910960783380) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 1035953267547095140) (lf 140753059430504) (lf 12013723795)) (node (lf 64324987297813) (lf 927853678659469366) (lf 64324987297813) (lf 64324987297813)) (node (lf 1126021967331868826) (lf 13960183907) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260709) (lf 747680007689912342) (lf 3260709) (lf 3260709))) (node (node (lf 12550627475) (lf 837756399626174494) (lf 12550627475) (lf 12550627475)) (node (lf 466977) (lf 963882477960216652) (lf 466977) (lf 466977)) (node (lf 9076843046387410583718) (lf 6493974566855176880140) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457381) (lf 1153011675298037792) (lf 3457381) (lf 3457381)))) (node (node (node (lf 565253) (lf 125353386082348) (lf 140748494962724) (lf 565253)) (node (lf 1026913085091496068) (lf 113257214492716) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59929625468941) (lf 1022435872199081998) (lf 59929625468941) (lf 59929625468941)) (node (lf 2023603) (lf 7231916388498450808846) (lf 2023603) (lf 2023603))) (node (node (lf 1171471) (lf 102262098051079) (lf 140751448506424) (lf 1171471)) (node (lf 1433647) (lf 9371972905825460846638) (lf 1433647) (lf 1433647)) (node (lf 14161584277) (lf 1022425978070679588) (lf 14161584277) (lf 14161584277)) (node (lf 1153061709118554334) (lf 8560117993903508357140) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1482901) (lf 1144052852877934716) (lf 1482901) (lf 1482901)) (node (lf 846776247694688404) (lf 119854284357686) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 140202699579551) (lf 1022435875957178438) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211577) (lf 8560117995003019984918) (lf 3211577) (lf 3211577))) (node (node (lf 12684894357) (lf 8486466131094915432478) (lf 12684894357) (lf 12684894357)) (node (lf 11953940559313576148996) (lf 1035941171509903438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 892971) (lf 846773496364531724) (lf 892971) (lf 892971)) (node (lf 3375473) (lf 846777895753285664) (lf 3375473) (lf 3375473)))) (node (node (node (lf 204805) (lf 927837189676056622) (lf 140751448358950) (lf 204805)) (node (lf 127005338443943) (lf 1144040757645852716) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062962225558880396) (lf 124807187431444) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798647) (lf 1153030365788028942) (lf 7986798647) (lf 7986798647))) (node (node (lf 6420178585566483398790) (lf 1144026464598868044) (lf 140751985410136) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 8412553066105004310580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110881943) (lf 124809469280294) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 1153040261795479572) (lf 3260681) (lf 3260681))) (node (node (lf 963857191877664902) (lf 6862972508620426952734) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916399648923) (lf 8486421110491804434490) (lf 103916399648923) (lf 103916399648923)) (node (lf 811043) (lf 17180680284) (lf 811043) (lf 811043)) (node (lf 3293511) (lf 1044957169407819798) (lf 3293511) (lf 3293511))) (node (node (lf 17044242358287) (lf 1144001175227334686) (lf 17044242358287) (lf 17044242358287)) (node (lf 98530627489893313900199942) (lf 9298185953719744233562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 1153030365653811212) (lf 1859755) (lf 1859755)) (node (lf 3416479) (lf 936856485370560544) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646725) (lf 918833289090400308) (lf 140750106263600) (lf 1646725)) (node (lf 7046832169) (lf 963865983540707374) (lf 7046832169) (lf 7046832169)) (node (lf 122609439694991) (lf 124808529625110) (lf 122609439694991) (lf 122609439694991)) (node (lf 17248755897) (lf 936833394820726804) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805715085) (lf 117655261069319) (lf 140752388145222) (lf 10805715085)) (node (lf 97318457376912) (lf 9371927873127721943092) (lf 97318457376912) (lf 97318457376912)) (node (lf 5973401625) (lf 140754334122032) (lf 5973401625) (lf 5973401625)) (node (lf 3227925) (lf 846764700942467094) (lf 3227925) (lf 3227925))) (node (node (lf 14563877015) (lf 9371756724247253647390) (lf 14563877015) (lf 14563877015)) (node (lf 450607) (lf 8486484160886587736122) (lf 450607) (lf 450607)) (node (lf 8707908163813707907236) (lf 936830095748923404) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3342681) (lf 1153022670011826202) (lf 3342681) (lf 3342681))) (node (node (lf 999887088878043278) (lf 98963563118636) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 5973286983) (lf 1144052852273938544) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 7231799294908138962958) (lf 16980484301) (lf 16980484301)) (node (lf 783713205506916382) (lf 122056528855072) (lf 783713205506916382) (lf 783713205506916382))))) (node (node (node (node (lf 1335431) (lf 1144001175831429150) (lf 122058408493092) (lf 1335431)) (node (lf 1351717) (lf 1135009369000722476) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 140754333827084) (lf 13893214411) (lf 13893214411)) (node (lf 1657386792662171696) (lf 1153009475066789902) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 13624369291) (lf 139646903238710) (lf 140752387964976) (lf 13624369291)) (node (lf 12550791339) (lf 7896134300734210031662) (lf 12550791339) (lf 12550791339)) (node (lf 6107586579) (lf 1022425977802244128) (lf 6107586579) (lf 6107586579)) (node (lf 1711436586065690716) (lf 6789194534027151147028) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 7748434236364146507923) (lf 1135032459483644004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741415444) (lf 1135019264605519926) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6241869901) (lf 15235252316) (lf 6241869901) (lf 6241869901)) (node (lf 3227943) (lf 7231916392896497319958) (lf 3227943) (lf 3227943))) (node (node (lf 14698373275) (lf 7896125284738862252062) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 9371927886321861476428) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 936836692818788364) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424615) (lf 7305658338692754096160) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1613957) (lf 138547525812268) (lf 999895885439959078) (lf 1613957)) (node (lf 1368103) (lf 1026938369496236076) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 140747018625038) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859795) (lf 999895883829346318) (lf 1859795) (lf 1859795))) (node (node (lf 81604190059559036492267526) (lf 1144016568994218042) (lf 140752388030520) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 1144009971320356910) (lf 26941189316623) (lf 26941189316623)) (node (lf 118761350267028) (lf 124809469263908) (lf 118761350267028) (lf 118761350267028)) (node (lf 3162371) (lf 140750106034196) (lf 3162371) (lf 3162371))) (node (node (lf 47832447049751) (lf 837756396002181150) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 125351842578486) (lf 31339772698647) (lf 31339772698647)) (node (lf 1144036915530088606) (lf 140752723689542) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3522881) (lf 140750106050582) (lf 3522881) (lf 3522881))) (node (node (lf 87971266199692) (lf 8412697169198452523038) (lf 87971266199692) (lf 87971266199692)) (node (lf 125907840311491) (lf 1144027563506401358) (lf 125907840311491) (lf 125907840311491)) (node (lf 614443) (lf 7969786150348663422988) (lf 614443) (lf 614443)) (node (lf 3482023) (lf 828750298540867616) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335897) (lf 981880385338818606) (lf 7231952435987167510576) (lf 335897)) (node (lf 1035920284480454790) (lf 6862999539014284247086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1504262753983479878) (lf 124809469132820) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 2023639) (lf 140751448162318) (lf 2023639) (lf 2023639))) (node (node (lf 7600842271574514024582) (lf 113258624057422) (lf 140753059151976) (lf 7600842271574514024582)) (node (lf 1450033) (lf 7896125296833490157620) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1022418282294476848) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 6051225692985136201750) (lf 3195149) (lf 3195149))) (node (node (lf 2214797335) (lf 8043564129339985739806) (lf 2214797335) (lf 2214797335)) (node (lf 1126003273486385306) (lf 7896134307331279798330) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1859747) (lf 17181925598) (lf 1859747) (lf 1859747)) (node (lf 3490125) (lf 936836693758312474) (lf 3490125) (lf 3490125))) (node (node (lf 88521357615255) (lf 837765192095219756) (lf 88521357615255) (lf 88521357615255)) (node (lf 98531217821735768159698950) (lf 9371981937213971415130) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 140751448145932) (lf 1941613) (lf 1941613)) (node (lf 3539325) (lf 7969885240535582031904) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1384601) (lf 98965107114036) (lf 1153029268558086192) (lf 1384601)) (node (lf 12416524455) (lf 1135002771930923054) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125297862) (lf 140752723296278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753998905528) (lf 6789122476433113088020) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14027071633) (lf 1144031962022789206) (lf 1044953874765250648) (lf 14027071633)) (node (lf 3959857203) (lf 9371981916323250487348) (lf 3959857203) (lf 3959857203)) (node (lf 14564384969) (lf 1022425979412856888) (lf 14564384969) (lf 14564384969)) (node (lf 3162391) (lf 7969714098252183502870) (lf 3162391) (lf 3162391))) (node (node (lf 12416458905) (lf 963857187447685150) (lf 12416458905) (lf 12416458905)) (node (lf 1040431) (lf 8486529196882861523002) (lf 1040431) (lf 1040431)) (node (lf 57731273252903) (lf 5903633720499123699724) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473755) (lf 1044949473094860826) (lf 3473755) (lf 3473755))) (node (node (lf 2214846489) (lf 112155286749228) (lf 2214846489) (lf 2214846489)) (node (lf 7047159881) (lf 1022399588180606988) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 5903651735997144842254) (lf 8523751535) (lf 8523751535)) (node (lf 837756401169678366) (lf 1153049058693939232) (lf 837756401169678366) (lf 837756401169678366)))))) (node (node (node (node (node (lf 286731) (lf 963857190736281630) (lf 7969786163542802956324) (lf 286731)) (node (lf 10805829785) (lf 126450682740780) (lf 10805829785) (lf 10805829785)) (node (lf 14027399365) (lf 792710506875322380) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 693632414114856974) (lf 8523735119) (lf 8523735119))) (node (node (lf 1006739467) (lf 112159112134710) (lf 972891880533196848) (lf 1006739467)) (node (lf 12416589993) (lf 8043618181331607306286) (lf 12416589993) (lf 12416589993)) (node (lf 8781650092016033906830) (lf 1044959918455324698) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007707) (lf 7969714097152671875092) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 1035947770123173978) (lf 17181688016) (lf 1812111379)) (node (lf 12550824099) (lf 963872580610506806) (lf 12550824099) (lf 12550824099)) (node (lf 51133398212635) (lf 124809469427768) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326231) (lf 936838892513165334) (lf 3326231) (lf 3326231))) (node (node (lf 50031738707979) (lf 1144001175226859550) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523309103) (lf 9298194943326812946490) (lf 8523309103) (lf 8523309103)) (node (lf 135805324288199) (lf 8559964867118130970636) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408225) (lf 846766900636844064) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 9060139052) (lf 1153030367264423972) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 1026932871938015276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698537163) (lf 1022408384407977998) (lf 14698537163) (lf 14698537163)) (node (lf 974931) (lf 1153011674090078222) (lf 974931) (lf 974931))) (node (node (lf 9887797105876965343236) (lf 927843786880041018) (lf 140750106329144) (lf 9887797105876965343236)) (node (lf 26941055131661) (lf 9298086850338686091310) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 1044959918857977888) (lf 14698602707) (lf 14698602707)) (node (lf 2089087) (lf 7969786154746709934100) (lf 2089087) (lf 2089087))) (node (node (lf 1243022085866012676) (lf 1135033558995271782) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 103916265447589) (lf 1135020364117164086) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699612375) (lf 17181409379) (lf 140202699612375) (lf 140202699612375)) (node (lf 3440941) (lf 999895884366217238) (lf 3440941) (lf 3440941))) (node (node (lf 10805797013) (lf 7896134291938117009438) (lf 10805797013) (lf 10805797013)) (node (lf 14161600707) (lf 1135019264605814860) (lf 14161600707) (lf 14161600707)) (node (lf 15638257865) (lf 7231862344203410636812) (lf 15638257865) (lf 15638257865)) (node (lf 3228009) (lf 7231916398394055458848) (lf 3228009) (lf 3228009)))) (node (node (node (lf 581639) (lf 810743599364210734) (lf 828753597075750950) (lf 581639)) (node (lf 56628003266595) (lf 119854284357676) (lf 56628003266595) (lf 56628003266595)) (node (lf 130306155323589) (lf 1022401787740766228) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566517) (lf 828740402936217614) (lf 8389566517) (lf 8389566517))) (node (node (lf 96216999387275) (lf 981896878013235276) (lf 118761215983704) (lf 96216999387275)) (node (lf 97318524510375) (lf 981883680853508148) (lf 97318524510375) (lf 97318524510375)) (node (lf 47834326425623) (lf 1022418281623388198) (lf 47834326425623) (lf 47834326425623)) (node (lf 3416479) (lf 1153030366190682132) (lf 3416479) (lf 3416479))) (node (node (lf 87421443301523) (lf 1026907583170314270) (lf 87421443301523) (lf 87421443301523)) (node (lf 11511025036863824265240) (lf 1144040757645852726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 193520221224992) (lf 15235530960) (lf 193520221224992) (lf 193520221224992)) (node (lf 3260741) (lf 114359276371990) (lf 3260741) (lf 3260741))) (node (node (lf 1302559) (lf 8486529181489698734110) (lf 1302559) (lf 1302559)) (node (lf 15369609413) (lf 1026938370301657174) (lf 15369609413) (lf 15369609413)) (node (lf 1941707) (lf 7231952416195958210572) (lf 1941707) (lf 1941707)) (node (lf 3539315) (lf 114361827065888) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1187975) (lf 95666572230702) (lf 882808892869345328) (lf 1187975)) (node (lf 3288670247) (lf 8412526041208705155118) (lf 3288670247) (lf 3288670247)) (node (lf 122609573945543) (lf 1022405086409916438) (lf 122609573945543) (lf 122609573945543)) (node (lf 17249001689) (lf 5903633724897170210836) (lf 17249001689) (lf 17249001689))) (node (node (lf 2214731789) (lf 1144027564110495822) (lf 114362497597510) (lf 2214731789)) (node (lf 7583703085) (lf 927840486801653812) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061571270) (lf 124808529838128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 693636812161368086) (lf 3162383) (lf 3162383))) (node (node (lf 5972893717) (lf 810734797969588254) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 9371873833230728282170) (lf 16980091067) (lf 16980091067)) (node (lf 107598382910851810972958756) (lf 846754804666581004) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3490127) (lf 846773497304055834) (lf 3490127) (lf 3490127))) (node (node (lf 122606352326799) (lf 1026916379263352876) (lf 122606352326799) (lf 122606352326799)) (node (lf 7896134315035445444742) (lf 9371981942711529554020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 6493920524759159963662) (lf 8389501029) (lf 8389501029)) (node (lf 3473791) (lf 114359947460640) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026907585519583262) (lf 1153018272636338212) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 918836583665713196) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 1022425976460066828) (lf 15638077641) (lf 15638077641)) (node (lf 16040911055) (lf 6789122473134578204686) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 119855693643830) (lf 140751448440880) (lf 10403029131)) (node (lf 1400875) (lf 9297996778346138517550) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 1022408385615937568) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056411) (lf 6789140490831622602772) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 1135026961925505114) (lf 140752388292696) (lf 12013707411)) (node (lf 31339638579237) (lf 102262098051126) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696388194831515674) (lf 124807724630084) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178789) (lf 846767999477399574) (lf 3178789) (lf 3178789))) (node (node (lf 10671579275) (lf 8043618172535514284062) (lf 10671579275) (lf 10671579275)) (node (lf 8523276319) (lf 9372080998813587701818) (lf 8523276319) (lf 8523276319)) (node (lf 9076870068535266394310) (lf 6493947545257412608012) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 7969732118148251156512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 119855693643820) (lf 140751448342564) (lf 106501)) (node (lf 125906229436579) (lf 963883575726948396) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 1022425976594284558) (lf 1679437) (lf 1679437)) (node (lf 111830139851395718072385586) (lf 1153012773601722382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13758472331) (lf 1026922978682372154) (lf 114361558073400) (lf 13758472331)) (node (lf 90673421184014633310388236) (lf 981880383795314734) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698569875) (lf 1022418281489170468) (lf 14698569875) (lf 14698569875)) (node (lf 9445881521099734106334) (lf 1153018271562596372) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12147925139) (lf 139646903238768) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163571364) (lf 1135024762163740726) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 140202699612319) (lf 124807723843652) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424565) (lf 7231952421693516349462) (lf 3424565) (lf 3424565))) (node (node (lf 12684845205) (lf 9371873817837565493278) (lf 12684845205) (lf 12684845205)) (node (lf 55530505183301) (lf 9298122896727891165262) (lf 55530505183301) (lf 55530505183301)) (node (lf 1049465172316979368) (lf 936839991353720844) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391851) (lf 999895885037305888) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 837765197128482862) (lf 1153030367398641702) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 1135032458745249836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062963875027697860) (lf 1022413882368851988) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523800663) (lf 140750105985038) (lf 8523800663) (lf 8523800663))) (node (node (lf 113810124955787) (lf 1135019265209892940) (lf 17181573308) (lf 113810124955787)) (node (lf 96218744414351) (lf 1144013269854765108) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419007622332438) (lf 114360350171174) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178761) (lf 1044949472692207636) (lf 3178761) (lf 3178761))) (node (node (lf 711652314142883974) (lf 1144001175226777630) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1531963) (lf 7600977394952135344186) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 1044959922616074328) (lf 827491) (lf 827491)) (node (lf 3211591) (lf 1153040261929697302) (lf 3211591) (lf 3211591))) (node (node (lf 18144022421519) (lf 1035914783230836766) (lf 18144022421519) (lf 18144022421519)) (node (lf 56630687899719) (lf 1144031961552912470) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958091) (lf 114361826902028) (lf 1958091) (lf 1958091)) (node (lf 3219847) (lf 1044938478381236256) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1187973) (lf 1144009971924451374) (lf 103365904924720) (lf 1187973)) (node (lf 3825541157) (lf 837765192095285294) (lf 3825541157) (lf 3825541157)) (node (lf 122609573945487) (lf 1022418280549646358) (lf 122609573945487) (lf 122609573945487)) (node (lf 16577667257) (lf 7969669061156398088212) (lf 16577667257) (lf 16577667257))) (node (node (lf 10805715087) (lf 1035945570965700694) (lf 1153040265150922822) (lf 10805715087)) (node (lf 11879694504) (lf 8412697181293080428596) (lf 11879694504) (lf 11879694504)) (node (lf 9076798002144061472918) (lf 124809469362224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293455) (lf 6125039690877872898070) (lf 3293455) (lf 3293455))) (node (node (lf 10268893333) (lf 8043591150937750011934) (lf 10268893333) (lf 10268893333)) (node (lf 483375) (lf 963872582355566650) (lf 483375) (lf 483375)) (node (lf 128108474179749) (lf 5903624713299868942348) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211609) (lf 1153018271965249562) (lf 3211609) (lf 3211609))) (node (node (lf 122606218043535) (lf 98959670804524) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486466157489704943750) (lf 1135033558256975974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315497005) (lf 6493929531958414721038) (lf 7315497005) (lf 7315497005)) (node (lf 86870344433694) (lf 972865486616985632) (lf 86870344433694) (lf 86870344433694))))) (node (node (node (node (lf 1597573) (lf 1134993976442454046) (lf 8560118002699601379364) (lf 1597573)) (node (lf 12013854883) (lf 1026922976333217836) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 124809469067276) (lf 6107537483) (lf 6107537483)) (node (lf 16040714415) (lf 936836692953006094) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 8926396470) (lf 122057602596912) (lf 11476787339)) (node (lf 3959808043) (lf 918829989012013102) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 124807187529760) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347548) (lf 1153011674492731412) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14161207443) (lf 1035953267681312868) (lf 14161207443) (lf 14161207443)) (node (lf 11363716797751741530148) (lf 963882476215304246) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1126021967331803290) (lf 15235416252) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309861) (lf 1153012774138593302) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 9297996769550045495326) (lf 14698111123) (lf 14698111123)) (node (lf 401441) (lf 9298122895628379537484) (lf 401441) (lf 401441)) (node (lf 9076870067985174806694) (lf 6789122472035066576908) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539301) (lf 6789149504627947126816) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155205) (lf 8926396460) (lf 6789194543922755797030) (lf 1155205)) (node (lf 8412526037914533249156) (lf 1135020364117164076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124504285601153092) (lf 124804099964942) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056419) (lf 936845489046159374) (lf 2056419) (lf 2056419))) (node (node (lf 25840603766799) (lf 102263641997370) (lf 1153040264211398712) (lf 25840603766799)) (node (lf 26941189349415) (lf 1035923579323858990) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564237461) (lf 114360215953444) (lf 14564237461) (lf 14564237461)) (node (lf 1148555360443678942) (lf 1153022669609173012) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1237015) (lf 783713199668428830) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 1135026961187029046) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 140202699514015) (lf 124807858061382) (lf 140202699514015) (lf 140202699514015)) (node (lf 3309881) (lf 1153022669743390742) (lf 3309881) (lf 3309881))) (node (node (lf 12684894349) (lf 963857189192777758) (lf 12684894349) (lf 12684894349)) (node (lf 11953940561512800755716) (lf 9298194954321929224270) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909387) (lf 7231916387398939181068) (lf 909387) (lf 909387)) (node (lf 3408241) (lf 7231952427191074488352) (lf 3408241) (lf 3408241)))) (node (node (node (lf 204817) (lf 927837189810274350) (lf 1153040263003439142) (lf 204817)) (node (lf 127005338427555) (lf 138546787516460) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062963875027648652) (lf 1022424877485293588) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986667575) (lf 972891878251495438) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600770206283894702214) (lf 963883579015348302) (lf 14899707996) (lf 7600770206283894702214)) (node (lf 1071953480082866318) (lf 837768494254080052) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 119311441649815) (lf 1044959919260631078) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 140747421220884) (lf 3293449) (lf 3293449))) (node (node (lf 963857191810515078) (lf 7527055295275178770462) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399583387) (lf 918836586081779770) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876195) (lf 17181728860) (lf 1876195) (lf 1876195)) (node (lf 3342663) (lf 140752387751958) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 9372080983420424912926) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 9371972930014716657754) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056395) (lf 972891878117277708) (lf 2056395) (lf 2056395)) (node (lf 3441021) (lf 999906880153747488) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1253521) (lf 981883683739484212) (lf 7305793455477668479024) (lf 1253521)) (node (lf 7046897705) (lf 981880382318624814) (lf 7046897705) (lf 7046897705)) (node (lf 131406606491847) (lf 1022435872735952918) (lf 131406606491847) (lf 131406606491847)) (node (lf 15638143161) (lf 6051252713483388846100) (lf 15638143161) (lf 15638143161))) (node (node (lf 11879456909) (lf 117656804786262) (lf 1153049061244076102) (lf 11879456909)) (node (lf 11879645328) (lf 8486529193584326639668) (lf 11879645328) (lf 11879645328)) (node (lf 1549287205854838808) (lf 103366441852984) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3277077) (lf 7231844335302459260950) (lf 3277077) (lf 3277077))) (node (node (lf 10805780629) (lf 837756396002263070) (lf 10805780629) (lf 10805780629)) (node (lf 450591) (lf 981886980865081402) (lf 450591) (lf 450591)) (node (lf 1044961022799544484) (lf 8559955859918876213260) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359067) (lf 114361827016730) (lf 3359067) (lf 3359067))) (node (node (lf 999887088878010510) (lf 1135006070465789996) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 7047028807) (lf 16845865059) (lf 7047028807) (lf 7047028807)) (node (lf 138554371768524) (lf 936831195394785294) (lf 138554371768524) (lf 138554371768524)) (node (lf 783713205641134110) (lf 140748226527264) (lf 783713205641134110) (lf 783713205641134110))))) (node (node (node (node (lf 1597575) (lf 95666437472300) (lf 140750106165284) (lf 1597575)) (node (lf 29140078338083) (lf 1144016568389681196) (lf 29140078338083) (lf 29140078338083)) (node (lf 13758980291) (lf 1022398488803180558) (lf 13758980291) (lf 13758980291)) (node (lf 1657386792527921200) (lf 6493992582353198022670) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 7453250302387237781643) (lf 139647037456438) (lf 1153049059767681072) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 8043708253324154880046) (lf 11745452171) (lf 11745452171)) (node (lf 1761491) (lf 124808529707040) (lf 1761491) (lf 1761491)) (node (lf 14020088513050675347548) (lf 846773496901402644) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1220629) (lf 1144039658604183652) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 1144026463994478646) (lf 103916265447603) (lf 103916265447603)) (node (lf 8389369947) (lf 14899708003) (lf 8389369947) (lf 8389369947)) (node (lf 3260711) (lf 7305703369191469744150) (lf 3260711) (lf 3260711))) (node (node (lf 102815008776339) (lf 8043699237328807100446) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 8486529206778466173004) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 7969714092754625363980) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457383) (lf 936839992695898144) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 139646432804869) (lf 8560081975002093977638) (lf 1105927)) (node (lf 30239724216359) (lf 117655261069356) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285601103884) (lf 140752723230734) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1859763) (lf 8560081961807954444302) (lf 1859763) (lf 1859763))) (node (node (lf 81605370651179753903570950) (lf 927853682350473292) (lf 114362364166212) (lf 81605370651179753903570950)) (node (lf 3288719375) (lf 9372080992216517935150) (lf 3288719375) (lf 3288719375)) (node (lf 14094467220) (lf 1044959919126413348) (lf 14094467220) (lf 14094467220)) (node (lf 3195139) (lf 8560172037099036901396) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 918821190502809630) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691307031) (lf 1135032458745249846) (lf 3691307031) (lf 3691307031)) (node (lf 1144036915530023070) (lf 124809066971224) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3547567) (lf 936856484699471894) (lf 3547567) (lf 3547567))) (node (node (lf 103364831690900) (lf 8486484145493424947230) (lf 103364831690900) (lf 103364831690900)) (node (lf 15369543875) (lf 9372081009808703979598) (lf 15369543875) (lf 15369543875)) (node (lf 109412288176133264657432618) (lf 792710506405560332) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3506545) (lf 8560118000500578123808) (lf 3506545) (lf 3506545)))) (node (node (node (lf 598041) (lf 1026916381478387758) (lf 936849889374437424) (lf 598041)) (node (lf 1035923583082487942) (lf 7527082325669036064814) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920480632667160590) (lf 1044959918052671508) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114783975) (lf 1153040261392826382) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187857) (lf 113258758275150) (lf 122059750932548) (lf 1187857)) (node (lf 3288719405) (lf 8043699249423435006004) (lf 3288719405) (lf 3288719405)) (node (lf 135804653068487) (lf 103365904982064) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244301) (lf 6493947550754970746902) (lf 3244301) (lf 3244301))) (node (node (lf 3825410071) (lf 8412499010814847860766) (lf 3825410071) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 8043708259921224646714) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 140753059471464) (lf 1876069) (lf 1876069)) (node (lf 3359055) (lf 999887088541499418) (lf 3359055) (lf 3359055))) (node (node (lf 88521357615247) (lf 918829986595848236) (lf 88521357615247) (lf 88521357615247)) (node (lf 118211393151171) (lf 1135026961187209306) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194661) (lf 8560262104693537964044) (lf 7584194661) (lf 7584194661)) (node (lf 3359103) (lf 891800693324169248) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1646745) (lf 1144013270325116980) (lf 936857585955946544) (lf 1646745)) (node (lf 15637749927) (lf 1144009971319881774) (lf 15637749927) (lf 15637749927)) (node (lf 8191291231262545068174) (lf 103364428587034) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 135255501242552) (lf 846764700808249364) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14027202705) (lf 1144031962157006934) (lf 14899871836) (lf 14027202705)) (node (lf 3959873587) (lf 1135006070466281524) (lf 3959873587) (lf 3959873587)) (node (lf 14564384921) (lf 124808529903672) (lf 14564384921) (lf 14564384921)) (node (lf 3211543) (lf 720658409925640214) (lf 3211543) (lf 3211543))) (node (node (lf 14563942553) (lf 981871586225602590) (lf 14563942553) (lf 14563942553)) (node (lf 1040415) (lf 1026922977138868282) (lf 1040415) (lf 1040415)) (node (lf 61029808136231) (lf 6493929530858903093260) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 140751448260634) (lf 3490139) (lf 3490139))) (node (node (lf 2214846489) (lf 113254932594732) (lf 2214846489) (lf 2214846489)) (node (lf 13490512069) (lf 1022401787203895308) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 6125012664882062114830) (lf 7584211023) (lf 7584211023)) (node (lf 918821194462494750) (lf 8560036937906308562980) (lf 918821194462494750) (lf 918821194462494750)))))))
set_option maxRecDepth 524288 in
private def p33155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c3e587d70d31487e0828140a43b05d40a7521b8c921f163e587c50c5d1dc63e487708dcf1f3437346dd8f9e1b7290cc17f242f03ec0415215881a19e2909c0fd01054846281867c9207240c4808082a41f1c44368520d8f3e1cc236ac6d502461ecc37b520b80920b6a389c7c90e25482648f89210105481e0798082a40b0604041520384da088a900c68f0c26109c35b86330a2547fe1d383a1097147f607e820b00fe124a8fdc309060e107a8fcc68d0c2a1ac28fbc68d0cbe1834358512f8a9244bc3bb46a18d1e1a828fac68b0d4147ce07d820a8ed31f2c3b447af8942144a2dfc5ff0b7e1ebc22e47678f1e1d9a8f8c0ff01051e7e3de879ea3df126428451eda19241bc8f5c0ff092a020417b51e98faa1e1a8f3c7d10ebf1f843af45858aa216128f2c64d0c061aa28f1c0f101ad47862e9863d0a31477e1e98582a3bb0c1c25c91db877600b28ecc41d089d475e2058082a3ab1a4488e835f22420c1c18491aea2830d9c34891408e131f34384517fa2fe018a88ec6910bb20a84151911c8f5f1ebc3ea87608e6f1e0c39b46cd8d9a1c928e9c5fd0d511ec63d885bea3a3198435751ad8d2219041838309235a146a8e7c6910a2a19041b046c78d8e1f4a8ccc687082e17ac8cc51cd853a176a8e5c691053a185435b863506c147260698482a38f0f1c22751c58fc21dda8e1c2010a912f963488be48f1b44bc3af46c98d921e328e0c11302ad19462fe86510d5146d62f691b50d5146fe25184a500590bce34886b685df0bcc03c82eea37b1ddc36691bb8f6a1872277c25305b513a6277863309d146e62148425005946de2ac860f07ca198c2cb51b5a3061a728d9c27f04f215ca8d8c5590aba096a3d6c6cd0f5a16fa3bfc6c90efd1a9634886a48d2f1a1424886970fbf1f4436687770fbe4522248c4190c0e1a1431086250d52124428447798faa1de28d7c42d235b10ac016441f8846107c016449189221de21d4c09d0752046c01651ab85ce186a8d4d18d0fc9469e2ad855d0059469632786a88eb71ef43ad51a3833e068401651a18c36467e3e987d50f6d467689487b4a337127c27646a586ce1a928ccc7e30d8e1de43ef86cd0fa2148434b86250a11465e173861ca32b155c2f88572a30f1a448c35193842e09828c8c0d3231f0a7416b5183a3061f7a8c6c7cb0f3944b689685be8b0b0f4c2c2518b830a3d7a8c4c0f705e91d662df877d0f7a1ec2354c6850d5110ee284843b0eee1f843ac518783220d828c2c77723071f843e8518184b2184412e517f8f661b528bec3a107d104462538514821f04440878642a2f70c041ac51798c6a19042735177a2ee3e8c13b8fb0a2ef09cc13a8fbea2eb3f941fe8feaa2e700e40bc8082a2e3162c20284dea2df084411a43a5809e0e9420e83e6a2db155c2ad83c8a2cb45947f5516b8be616ba8b4d1691fc20fcc7ec516987ee0fec7e9516788e60e941f3516587f63f528b1c3ff0802113a8b0c181082245727c0cf811f4209947c94f8184d609c47c044df809a137a8afc27504e23e0a8aec04d04fa020a26fc25d00560faa26cc4df09b2190a8adc40122b3119c2495157809e101404151558ab21a3432f8642a2a7069c0d583348e231f3c3885147809a451a8a7c279229d45460be820aa29f0134108825ca29b03dc07c8fa8a2973fac3398feca28f097400a80828e9b1f343a65145881e020a89fc617090d13f632e84fd09cd44de3f08738a26744f42a2512f8fc21e12248c6c70fc5122e245807b0921448e20a843aa237446c28d4d5d8a9e19242f49132974b0c0419a49cf8d161a922b8c5570ae118265f88a530c122fbc8a3868b226e273c5d28b8503222f961ae85c90d492f2e38087c90dd52e961b98bf08c13182436687d1226e273c5f8868517961de436387e3224e147c2918bd9174a1a3c0c991450842145a5e5c5ed17e2182436687d1226e273c34286990d3a189428f852317ca2f645d28b4389421cf634784210a3118263bb87df0e7a2fc489b89cf17de2f2c3428609176a181c354862717ca1aec1b9837d1aba2e1455b9123225d18265a1860897cb060c0c98bd90a3e142a304cbcb0c122f643478193084e145a304c51f0c122f925e5c685228a2f6428f9149176a14cc5e5864f093244fa8a4c6850c0e106435486270a11451634285290a5a2f2c5da864f22891cf65f8873d228f0d9c5f2c37317091cf65f8868b0f5a44dc4e7873d17b2064c3529143174a17bc34586850b8e17242f8851722422f942968b850a9e2ed41498607082a16fa8a2c6070d51450e34591408e7b1a2c89b89cf17e21cf45d291418bea1a9289fc6a90b6e142239ec7df0eee1a1428e84170a12189c24c8bcb0d52181c5da853321ad1b2e365873ca27b44a43c2511f8d1e447a89ac68f226944ee2ab83c70af144e632385ed0d3144de1bf8bf0968719445a1511f894e109c88f5135894e109c28c5133844215a2898c6850eee1de436686c70fa21f8c34b85b10d51182634886850d52448c2db86090a1a2adc0c1912f853a0d82896c7d50f5d44ae183825ca2531f843ef51278bda1a72892c1350661448e5a18651060e248c354838f071a17e430389cf156e2ed414e80d305b60b5c13d825ca2431464320835ea23f1494289511d8a32446e25684af0059446620a83d308b9445e03b807d05ed) (ReplayFast.packedGroup 6 0x184c35852c98b5e19e206ec09501b94b1e38c83b0a58b148c961c5eb0d394b0625092bf878e12e295ec6bf0dd14aee37e86c2a57317cc8e352b7812a035a95ac6150d694ace2798680a563108428952af8be247d2956c4270f5d4aae24c92938a3a4a4a954c523254f17ac34f521f8be6487a952c5f30842471a951d1850d354a868c2869ea53f1d943be51d18c26474294ec1cb0a914a6e3648544a533196435852978bea47d294ac4990a424a4e20b8508a51f17d422952659c3a07446fd5241850208ea91fc2890b5d48be20c8508a443044c0a7521f878e15c290bc6592407184c35747638ec61da426540b7816e46d223fc5cf08fd47be82b857d21dd477e1d083eaa3bb44b43cd51b58d7a1b0a893c5c123e9448618491dca23700bc91f51198d0648822dfc4150b7d10ee343843a8fc3012494747d58d0646d23e7c68f22351f3632991de8f971a4489047c98c0a44623e3c68f24c91f0e34892408f7b010c90f47bb8aa248ba3d9c287242d1ec634391ee8f5700cc90147a98d06449a277c29b09dd1e9e07b82f68ac7153c2b145838aa2160a114c033045108960198224844f00cc11342238066088a1d9c03507650ec601a83b0876b00d41da40a9805e02a2052c02f0149029e01780a6815700bc05541438086050a0a0c043028105160218144827f010c09f41258062049205ec0410179030602080c0817f010405f40c580820312061c04101850936022824c849f0114127424b808a092a094c03102510ede01a83b6845700cc1154251808a0942093c031024d048e018812287af011c1eb43d9808e0f621eac04707a90f7602383dc87b7011c1ed47918faa1e4236bc7e10dad1e663f08798801f1ecc00747478f661d1a38fc7b30e3d1c563d987148dc31ecc370478f8f661ea2376c7b30dd91d4e3d987528d831f2436047518f921e9a3a2c7c90e891c763e4871c8e031f2438046f58f921bd239fc7c90ea11cce39f87328e571cfc395476b8f1e1daa3aec78f0eb91e4e3de87b08f071ef43dd472f8f961cba3a5c7cb0f251cee39d874a8eeb1cec3ba47578e761d5a3a1c7830f551c863c187208e2f1e0c38b46bf8f9e1afa38cc7cf0e851af63e686bc8db31f3438c462f8f8e18ba36bc7c30c5d018e36c80628da31b5c03146cf8da2018a361c6cf00c5003e361800e8d8b1b1400746c18d82003a35fc6bf001d0d4634483508d3f1a0c34f469d8d061a72286c6870a19143e343850e8a131a1c284450b8d0e142a2b2c54f0ac9159e2a785668ad3153c2b4521d809648728f1c04923c548062959200a3a31a348e85193809a464a8c0c04d230146ce2ab91b2a2fb013c8be51918c2e46428e0c04b23814a4630391a482231a3c088517b8d2245ea8b3c04f22cd45be13c916ea2e309fc8b8514d81ea453212cc04d04b1096e026825a84bb013412e4261809a09821f5c04f07d50fbe02783ee87d3013c1f443e7809e0f9a1f6c04f07d91ace34686b28d631a3435846b58d1a1ad2357c68d0d5d1ade34686b684bf013412f4235807608d2895c04d2255145e34785168a2b1a3c28a43618d220d8228dc68f0a35144e34785128a331a3c28c47af8d1e1eba351c68b0d45086e2ae821a8757156c1d540d98092036206ec04901b9165e2ac859682a3012c0a841538096054a0abc04b02ad0556025815481b7012406d40d58092035206bc04901ad02ce01b80b2829f012c0a745738aae15ca2bbc5570aed16562ac85948b2715642c945918ab216422c7c5590b1d08ce01d8232847700ec11d4237807608da11cc03b04710f2601e83c886b31a441ac435b8d220d6a1aec69106b90d7e348835ea2731a0c89c45758aae15d22bcc5570af149e63419278a3d300ec8f451e18d1e47828d8c04d236145b601e916c8d7b1af4007528f81aa025c04cc0990bb5048603181210de61b42946d28d05c60b9c4f5528d95760b7c52b528b87d6156c1d38642a513190c08e9284a50f12a4255802ca50b17542e9809f234d4a0e81c905b067a3c6a940cfd1214e0e6483a527f838a06fc04780b2a4fb18c433c527b8092013416a52798d0e1a245bc52778bd208841565275809e13a2939c41508c149c632e84fb0cf949be27d84e8a4db10a4067809ea4d718d4934c6790cf6499e0c0834ca4cb128432151e980d6007411b47d38a0219e239cd1e90fa51b363668738a4c719142f386998d061a62930c65923f1497e39887298f7a1ca292ed01f1d7a0c44853525b840232a262acc5519660c4467c52598442210292bc03900762e9292ac7090311494e01c803703791a6e341869a8ecb1ef43b2524984424922928c30b0c85493e32084bea49b00e401d830106c60cd2925c3170f2b1e543de8730a49319242a785e905be0a442b282ad248f1e4c3e58726a48b0884659524384ca335a911d22300c549061648360a47f018c91180aaa47b18cc91dc039007a12fa91cc4a1097d1dde3bb87e10f0a15123cec79d0f961d8a91bc06f00e60bb291ac4fb09cd48ce3de8794a46333d466182ab183946d628f91b4a45f180c2c146d38f921b4c031520f80c6483c11152218c8a179c2a78333043a48842b2522d8f261f2c3eb522b82e6020a3b6c76d0dfb1f3437e52298f3e1df290bc17d242d489e28f86968dab1b5403146f38f9e1bca912c063014a488e36e86d0a443)) (q (ReplayFast.packedGroup 6 0xd82a3ec51f230b1a7c8c2922ea8f7184c29b82f2a8f34c5c8cf91aa8daf0bec32b86d6a53b10642ff85e10a3e1a7c3ec87d10fb61d948e286c908c24a7428654778a4e1adaa3ac6b9252d51ce7d483931f7551c609e8f00a8df05cc0aa47998f321f42a36c7d928d71e0c30c51ad8a3610b48d6546987ca198c2735467882a1172a32d12923c9518e2cd85fb2355518617382aca8bf198c2c751ab8bca46aaa2ec7ad0e4918be9c682fb0c5d516e142823aa8b318cc251867908160f22a2bc5a50cfd51561e992910fce514e3b2845ca8a3147c917877f0fb61a72a27c599243d51361088258a897108421583c8a8930f1c2f98579065a12faa23c32d098151162b784bca8871e443db5441881e124aa1fc17f287b03f4105543b8e561f02a1cc5f3089e11542b880f90b5a16ac041543789424ce2a1ac59b0ac550ce319867ea8634674354542f833a2d0aa16c5230a8950ae1e384bea853129c39e5427822a045ca12c66b0c854dfe0ea93988293009c010814926fd505602f8061068e50540925373858a092a1d2c3eb07ce0e949b9542382e619bca10c153283f045c08a8642a83b009c0f19328a83704140924457a69e16ba228c4570b8e1142a0cc3030699505e18382a106bd505639b86f8a8270fcc1cf812327ca0ec2a08c57d0499503e01180b2a81b039c017816302521bdc370917f281700040535409867e15f412747238afa09341ed87570e45501e2b5844707915016073802f0086041436a54038b921764229540182fa03bc8eb44858eae1c1a23fc47f09094ffe30686b6a7fb0df41b7837516254f1e9e3870e8dcb0ec439d86e4a7f7196433c53f985de423a9fbc0ff092947be8f79110a7eb03e4249536b80fa4daa9f9c13f0016092a9f8d3e502454fbe144867aa7db12840c98514a7d710141f653e98c6612ea9f3c5c10b9e114a9f2c73b0df54f8e0b393aea7c3173c2e08454a7bf020403c8492a42b103c90a53dd822648729edc3f70da54f6607f849327af020417a53d58bc2191c34c53d38886112c2ed53d184de00cc021815f22fd4f3e02b8059279b1cdc1a353cb8cb6190a9e4c4b10c854f1e36c824ca78b03b49c453c38dea1baa08cc1190c854f062358492a77f041409153bd842a08da371c05f00b6018411187170df21b8c9ddc125000a02929d9c05f00b6001c00593b2a773135c0a953b780f216ba9dac7170dc54ece052936d02454ec61098234a75f041c09153ad8f7a4eae37f93a98de6048a9d3c7170df14e9619e820f049d4e660439398a7471b7437453a1824a4dd40a0539f810e03029ccc0bf27321ba29cec109031605049cdc7010e154e6636e80a6a72f1c2436d5395811a03b406b5393850208da9c8c13506620cd49c7c28304694e3617d8343062d4e2e0e7815d2702042437587010281475e01e91d6a71302340595387a45a158a9c2c109027d4e0e07280e31f514e0604580bea6ff4a1c27551df87fe477a9bec20f04454dee0b88154a6f303bc06d5377824a4dd637986fea6e7183c2ed53718e5e0c629acc29d26b14dbe138917ea6db1b8437b536b80ee0bd29b4c29d06c11dce8bf87728edb1db427b47738ee613da9b3c11302a14d962db8508a6c713cc9885361844219242b25347a68e0d429afc0e701554d761108316a69717ac9a54a4d8bce17b4526535b8c2a1ada9acc36322f54d261b19348a6af0d5432145bb8b7614229aac64726a14d4e32c86b2a6a317b434f534f8cb6165a9a6c5eb25414d2e2f68a28a6930c041ad53478b7a14329a2c2a306b94d0e0ab91c1022a0d6a9a0c17502a918be399862ea67f107429d533d84fa097a99dc07b07914ce609a84baa66f127c25d53359ea24cce26290f0a6630eec25c532f8a4643fa996c07709294cae1808330a5a74b4c35b532982e2053a991c607265249ca986c6f30d9d47560ce91d49637067439e47a18f424c324c1c6170bb51e864c18b490d721e824c1d3231636260a994c1d30a914c86180864296374c842918b1b168606741b88b0ea64308049905323a6464c3296ec13125b94c369868b4aa64f179c322869ea6471e8499186b916914c9615082a3237d4c8e4c18201166a147c990ca090f521f6c3648548a63f05f404151b38cb646ca98ec4210f5d4c6e2d2921ea6331ebc2e386a0a62f17b434c5131a26214242d985b70d3e460c35453158b4a19ea167c2cf0bb54c4e89485090b6e1aa2988c5990cf14c0e2cc83cb0b1d46ce2d2858f0b2a170430891b326060962987c4a109714c361bf8982a617460c34c5309842a08ca983c19d0a314c162fb85daa60708442b9530187420f9a97fc52325524a6e94d87daa5fb2c6c24592fb8a46440a8edc1350606476c25f52f9836a130297bc60d0cbe100c208858ea5eb127c25c43b38e9e1c641d952f3893e190a978c27f04b14bbe0bc834ca5db1d141db52eb8ef21422974c3b125cf1cec03152e58806101433c4fe39fe63f8c2628f04878717cc1e18570a5c70a7416d52e18be215c296fc09501a94b76085814ea5b705cc0a752d9851616ba3d0c9830f420dfc5a552d78cb24b2a3d0c7a113054b561b1835ea5a717441ae47a1a4c20dec53d476ba22e1d9e143834c899f106424c879b0f421de43b3876b0a1e118c0ea84cea5a30b5c16c829b04b94b3e26587690ef54b3614e8358a597) (ReplayFast.packedGroup 6 0x1740818ce119c60c34182812f064252248aa8e9f0b1a049483486f1022e090e385906c822f1bf408b8f1b00c20174081824326fa11640e3854120e14ea600d8013004e00848df826319c2338c0968e9f275241a4ab4903904ca400ca22866d0641511633b9445046d4ea608b8f1b0cee41b4262867720da018402e81030edf13dc9d4876eaadf131427b45898b120972ab6c3d92a020ed2ab4c58b04b9559e200846707cd045e131956720b605cc08b834caacf098c0138ce119c609a413b903920e655bc12e4117aace045c6708ce32ada40e41329569200555b6ab690732ace3384671956f8b12507aab6d567022e3384671827104ee400c82d95698cb60c82ab3c263004e55a4839826b2acd55a66708ce32ad2507aab5c0d71c6555a608581150cda0cc2121c2630dfa1d340818027098a050c1ed857b0486559e12e9038aacb073c0e58f1b02263d9a122c2451e3613543854245848a3a7cab2870a848b1c2c0d98db5034e3d9c044810920ce10cc01a84c309a241a41f9839f048a38ccab1c17f2ac5091602180e1017a029c15a86df0e7e1c0436083d9028a0834122857b04c240e2ab2c10502b6130c9d6556381de55860f3820aaabf07740a7555d8112029aaadc6610a6253faaabc4a10a3154ee077820a8e1754ec38580fd20d51c2e385953b2aa305fc10555378e6e1c12385d5571e3655447b3953b038e082483881e71c66022ca9b85010676416c19f903904fa04240bf836d031219dc337867522ba1c2c01c92690dea3a7c1868126aa6f55447b3953b20e2079c719808b038e555c78d810929be3a7c0d984b71b6a41bc83380e1086654ac9cc86df08b21c043a2953700be04faa6fc15b2756537aaabd53b02fe555c096955b02a1555ea9d817f2aae36d407a820b2ab70794838555984fa0d32aabd5510142070aaa8d5512a7555560ee9366aaa355448355553aa4a41c2aa8c0fd02fe41c4aa7c1e10415553622c846f1c66552e04380e1017d55260bf80fd2a8f071c105554588de550e0798492aa83507c0a8553f8cce507aa9ec18122b954ee7d290750cea0e5482d55398cee19c4940553787620e741cf906908060f9aa9ac28522ad54c636e87192a6154ce2508514aa6310cc1d88009014d4f6e02393daaa5f004c00d8082aa5b085418555098022006404143218642190a9ddc1eb2a111b9636e93ba801b003400284330dca029aa95c433014d54a620680fd0919549e1d183c8aa4b103423384d107cd548e32e865b07d55486023951f873e4ba2a8ec06105564ecc11287130e2a1b7c37b80a5000a048aa8dc321046d54661d091df07ce545e3078590a75f058c9d740938122024c2ed550989aa5422a8ac56f0791544e16280bcaa2309e4a4d550f83aa0af405e550d83aa4e0236ac0310da9542e1cf857d07ad54260ba9366aa0f127c2785505806e03d4041538988964e22232c46508e2176aa81c40d0929540638c874ea9ff184c35b54fd8a624d6a8e8c53123a153ee2968512859b0b2416685daa76b041ca09537d898a0502054c0a9276a4df2368c10706220492111c20f008a1b3c36887110e42088c16f824aa9f300cc0b0804307fa4dbaa7bc3ed07de01ec01280d8a9eb09941078226a9e711e495b44bd893e13ec25e54f187fe11e4980514581fe4512a77c03507f245faa76c08b017933e6670839919f153ae04a91a6a9d31314071938aa9cf539c1008998a9cf0db41008986a9cb012c08991a7031e053aa71c0e3186553860ad94df820a04faa6ac7830ef9490ea6a9243197d002e0058222a9bb1bdc09154db81da023406a54d9811202929c9c5570aba4e4aa6bc1e705b55356138826b1955483e107920ea9a7039c60854d18da61b3c36f93bb8de64eeaa51c32b2945533e04680d8a99b5334678826719ad533613a826b198952ce20194b2a99703848bf54a38aae1574a5154c9a26e1cb2a63c46b07d153162b08c9aa98705740a054c18e8e1c0aa5fc047008631caa5ec173297718c431e85590ab613b4275846707d134fe6a185431a7d52e62ab855d050a08daa5bc46f272952d624c850aa2db4a5c8b654b38ab2156c26883eaa94300e4a5054b1997e317c1888d08a95f018c39d83b6a95b120429c54ab880e03e42248494a953155c2ac806d00d616baa53cd09073233c2682ccaf0ac233ea651cca31a0a0e6467654a581f21232972c63125c9528e14182369a9b34e46a684c518f15286086808f234d527e2ab8559284701fc03e85aea567103c07f84929887066c0cb802c89bb010c6fd8c43187e011c0228e551c5e13742c5858d0cf219ec26b942289bf085c18544dd808a38bc0238e55188630fc959825d004e085c26e84df02a54ee60ba93b8a567011c72a808100fa4acc72f84d707d600a40a952b3808a38bc13e827f2565139624f84a502a5137626e84e50c85137e03f807d09bd527613e825ca937084411954998c8e19145335497860e0a841ac54958b2e4bc42c754938af20a142b8549181ea114a96fc0ef25bd46b6025804903f11f3e0d191ad03461f3c1b051ad8c8246b23e7c5d905420a8c3e7548f8932143aa46c13d1ea1522e141823aa913156433192f2a90f1bb438654858c9e1264a41530ba6161aa2317c2210c5d51f624c947ca907147c89847cd8aa21f32a40c17102a151fe3208511223a))) (q (q (ReplayFast.packedGroup 6 0x1202ac2c2772b0705b43695581806a1d14369800307614ece9d986e2aaff0c44094557d88664e62abdc1cb29d9547602f805b2a3955e60bf80fd23ad499e07c9266a28b0a248a2409b813a026c2ed557781fa1252abac303005955ce0158234aae317ac20b8521086d484e0b89212a6431a44990556b86060c148dc4195833206548d35569882a10daaa6c2e7262e54e68cf861caa6f0b8c30d55178c6619f2a77c55b0ab218f431884e705b310041f442d185b2174416854df8aa217ec3d654c78be2273aa44c5c9139d50268fb85aea757469c1d08643060e00b289ed1d3227a152a9d4c4a70a4e144a9c5c51903c2144a89dc78522524a42671c22120050ebe29786b2828b0414a6f411782b64efa013cce119c6051478d802729de41b2013c02707ea0ebc8344027a276051478d810b1d3e009c03e8079022e040c9c59069008e41c436a95792aed4e2e014814529123c6a81cc6dd2ab90ebe0a28f1b022a009c040802919c2338c1d7907307fa0fec83690672a464f221d7c029028a3c6c835805b2276042c74f81131ece009c03c8103004209fc142828b2072400c82d8311271641b409286f70dc21c54a7a83af2aba0fe46da926720cd4e2e0a29570a50701f403c820aa4cf1124059513b828a3c6c0858e9f19c2338c0b3816520da4ea482d472381ae035422c82b50e45162637594ec84870d1ca9b813e828b051426185890485046e1f3951707d5046608d81188b1305142618027010200a426290690b1241c20fcc087281105160fc814520b51c2e0708db4848b17cc89d41f983f241b40b0906b27163e9401380790102040c01082451d3e04340d98f671b6a022438581410dfe1c0c36e86ed20e25534246842f281238cc0f380d68e170754a9c95691c6509160fc906d02c2040c09186f10dfa0d040fc906d02c204dc013810302864a0c13f926720e507e60a2905b02be4e2c7d2906b026e009c03e80790206082c0c6870b038e050437f87030dba1bb49d58f67038e38cc0fc808b0a6654a421794091b6a1124122906ea81303840534145804e09f481c82832006083c145907320d6020408b8029067e05143828721049e50249b9857b20d2531c71941458206050c0a2815b03ae3a7c0868f66aa73009c03c8021038e0754ab553ab83ce41c29c5d06b27163d9c0868e9f02ba040ca9c93ab29854e2e08181c929861c14390938b1c6641acab4802700f2045c01080d9056a0e5482d827d050640e4801833f284f083c125538b81c64e2c22c81030392530c37f87190dba009c040802920e2509c83483e709a241b4a97c54320dd509e0458079010241ac246842f014e36d4224906703770e7c1f983b08293006c009817b081a020a013c12d004d051e2018082804f045c081801b00263a7c0a49073284e009c83683fd2a5e55d40a3817120d603f404184012ae641a20a3d06b2a5e044c0dd8e9f2a5e55d40a49073004e41b41fe9427022e040c010801b002603e436a8047008241a4719840108d6020c0a380d6aaf3038c073906b1c6652dc6da557581be54bc00d80132aea020c0b88fa501c6039c8358e331b6a52dc8385575a0d601fc010952f2aea36d406f9071296e38cc07195779f4a079410554b783de52daabac0df01ce03847d28e3303c6035cab4c46f20e15596200955388d60f9aa44d07109c25222a97c14920e6009c83694271d3e040c0148f1b24ce130c262907120d252262c4840120d5511623c81e72729499e1fe876e8eaf1d5c031458987ce119c8354027a0d6009c83480292aa5009ea13814920e63a7c08b8103008e0fdc835840d004e3c6c0ba94452a5d009e74f94891f4a41ac20694270206006c00980272a72499c06f8589010604fc0c086ff20b61bcc092830d062208cc8015267a9123e9483595391d3e052483983f7008e509c018811724cd54e60e380212aca41c4719846f01e6035aa77d53f20e9499e36186fd020604fc0238117029241cc1fb94271d3e00c48bf86f702060494186834324ce416aa44d48920d5509e74f815b02ce059478d906d284e416aa44c40d2911509e6708ce3275319bca0f45878cde4f220a4ce9f003605242c3816302ce3e94aba906c8b0f052400d858720da55d4a9c45878b0e419c0a494ab20d5161e74f810302461bec3ba86f72ad2045c1fc94ef09ee037c6708ce320ea41c48358665283e456c78d84c520d1052674f8ce119c605240ad8167284e3c6a0a4cdb51d3e040c00d80130052048c9d480df00b6039c0708fa520d638cc2079489010641b40b8957720d211ac2c38148aaef3c6c37d87752add0526010801b002600a423583e701ae079c0a453a98042006c00980272aee13cc9d455779d3e55a408181170daa0fc4836906b291207121d7c42f07e2157c1d783c920cd161e2c383e8aaeb10442c65427a84e41b2ab4c0272ad155ce02386d4aad3011c02290692ad240e2ab8cf1b19c2338ca13548982fe03f4a97544581be1b529d4d1bf0975162600d801301be020c0c083218676416a08bc11720b609dc83982692072098c0138ce119c60c842c4810e8b1b05fca824321822e0c8418283308643009c08b905b04de400c134903904c608dc12e811720b609dc2d29072822f4ea483982712006009c131823304c6009c9d4907304d640e412e82712006006c0098021237e) (ReplayFast.packedGroup 6 0x5b0e26084a307915b0608286d4ad7f4654a888590ad7b0da435153c784ca4f1aaf7c6872bdd0ef62f983bcaa1f0394a87528f8ba64a3ab1ec6612c794d862f49360a8030124a00551b842a546a3e5c367033a5a9c3e553ab809e4eaa391c26b0e45088e0198222a49717a49b0822124955aee096830aac5b197cb1656b98be25882b5bc0d3227d5ad63c196b0ad671e1c2a256b18bfe1862b57c5fb0c315a8e04596a2ad5b0eb42cc92e0a74304149d056ab8bc6576ab54c4e9080212a2b53c5c7139d48b6916869ead4b0e841e456a383aa4e72b50c62b25255a7e2f1861cad3b17f430c569b8bc628aab4cc51f0a462892b05c5eb2c155a5e2999468ad2b13cc25c5693881212fab46c6172d195a461fe86d2ad1f176416a53c7841e4f1c113568d81a60b52b1fc0af0846114a0b7c16f02a5575629584272baa58fab45c11502ad5a263978316ad0f0e84ac343e387c6165ab41c5c12d055a162f0869ead074f9c22a840709255a06025804903e14dc69b887d6acff0674b28835cacfb1054981c619260611722ddc7d70fa21f148e285baacf7507c0ab5679a54e460c948567785a209fc96856758326145ab39c17302a559c614e966f86ce56daaefc4152bbd59b60c99652acd709fc12f47cf8a5e1f3a8d2c5fd2349491e9239276acd30bf418d56678f2a0c6aa64c2fd052608841a894c90635599606986172392176416b53a9a8ee173c9d456638c1610543d6560988325822b30c6b10d66184c29d565f81de035ab2ec2150c8504460c98110acb7068c08856598cc2190a28bc4270a5a145a088c5290221595e1928642acab082c9295653894e149c28d56518bb21462b27c61528ed593629594fea8ef1984a3b553782de54daa4ac3e50cc6183ca4a564b86c218d435b564981a60b42b23c5e5232d5916066809e895313ac27484a907d1590e13d82ecabdf154420c95eea39b1a3430a91ccac8310849d453d780f64f5ab1fc52b240558f629a86b2ac77064429d5639833a4472aebc52f0346575ab1bc6610a6a0bcab1ac52f03265672ae9c5ff2ba557ee082815b2bf558beb178a00ac6714dca7f563183f606f2b17c93b2c56276ab16c60d0b1d58ae33086152c4958a63c1878a8af317c42bc56278a6e4ffab11c2e32c45589629a86b6ac47180430e5621807a00ec2bc561f8cc2139a3f0c0ef0fc146f61718601237958763ad8436ac371a6cb0cc7330fb94d260c89348a35f46bcb0bc5d30c8546be18191aeac2b55d432155f5abea418296ac30125a9195632a8582ac2729442cd8a54ac2318d433f560f8b3258362f98572ac1710543c956098c161e4a18cc34306312c8e2ff8b22ac0f01340278596ac0b092c38fc71f0e05580e4a582df12c1580653582df13e957fe52382df155d57f61809368abf74ddc09f45758be615d2afcc2e720dd57a62a895e88ad315a49c65251805200ac92855f7a9be1ed2afac3951f5957ce3cf87ccabe317a42b145698f2a15a2af7c6050f590ef601583bd2b6157b62fa95a6abd70e647e755e98ca61f12af3c60d0cbe1642267c3d3099e1f32af2c29b04ae086aaf1c41d08a5578608c81a4abbf17bc3c955dd96920b8c53e55db8bfe1872aecc29d06b9575e1b085d10bb21adcaeac6330a351116222844d0bb5574e3c1861caba317042e7844eab9f52241af55cd8c02186aae5c5a52b73196c2c84abd957a56e452c43e3809e0f8c01655c984fa096aae3c5cf0a3557168b782d305b6570e14095b2a8c7166c5f954438bbe166ca31944326c14ade16982d10c2e4adaae0c28905ed2af617382df157956fe30882570436516c2c8409d813a023c22955bd809601240fb55bb81fe0bda8e7d1cf0bb2145aadcc2e313d9478e16991e305b556de0c8835c92c756dc1ba837712c556de4c2837b14f956d61ca8e7aab6703c417b55b18af2524c11951c98c2e4722975d1a509324bac3f155af8f5a1ed2a9bc10b02a115962f386450ac946be3208305235e146a257c6012a6d12b62568c430a2a145c257842d005912b6256842b0a2556b616f829124ed5176110829328c1101620283e685630b84148945d0561448632091208edf059c3b7552187e65482121c15f048502a613280a8a79715649e5545989625162945c04f251516fe2f185be8877105c21d558587fa5612abec0e12af955362f0954caa6f1784a9b553181ce54c2a87c08b2a1d4dfe070937ea80b0574a0254558c0e5152ac8c1612b2155fe0b2957ea427012c90946d182ca1b42a85c3fb2a1554661ff9518a6fb05849be55ab82c6048a9ccc0e1273150061459400a82309aca08559b8cbe566aad4c0f72b2d501e2079406ab4f0da44e7538981da4e22a8dc2832a3554562059514a9f7109ca7d54fd8cc253f2a79c1ed29e51f3630287cca73f03849cf55a5850208d29a5c5e1269529362f08a4c8f7b056c3de47bb8c9a1eeaad1c2870f4d513613c944c89bb010426e54cf81da533a9ffc65f27fd4c061ff9300a2fb0ffc8be516f807645baad0c61701a60b6aabac3052ae9567e1048207010556762108516ab3714d49ff5205850e4812accc3c9004a02caacbc28105ed56561408232ab27100423383ec896b12d43215591898a04240a1558fa81e08d2ac6c6630b29562e02181610da508961358561041e0892ac4c0f308de07b495b55878c2e)) (q (ReplayFast.packedGroup 6 0x147c3c896b280cb13cc26588a70a5222e429288ad0a3e164c452929d00ca184c82a88bc80cb13cc26588a70a5222e429288ad0b262294026801b0032019400e9199238e1f448e29295115214c426983e3117a479435951c78bd6147c34e47918ef21b1c94986252e25164e28f88b70bc21e442a2878b0f0e1e0c3bc86c70d3e18949b285928f23107428f85c10c26183c23688bd0d6647943f186c7264e471c45745258a5222e426588a709e61494213852b115222f43279455116e17848e985fd0fce1f8c3c185930b82183c236844f0d660f1c457859b0f21164e45b804f009a18642cc921f0b265c84457545580ce013c024806d114a148c82a8495090144cea3286b2a0ab17e489986a88a53132c4538067009e007c024806d0a5251544568525084e415425083c9092a12fc28c8481035e17044e7545589e613ec4549055114a1474876c777255541564548529115e22dc2ef804f009a4a5c33386b90ce222f42ca85fd234a1acc3f3859b28d514a62f891f50cce19c48ca92e1139e155c345801d00d641549e444cb8a521164279945511725634312862109f622a4b5a85450f121e143b4912909964a441e990ecad6b148cb5a88a4a8ab14a4027804d0be213ec45491f50ce2199c35c921f0b2a22f445286b3082a5152ac6c52908b213cc97f88a52b1a5ad62f9806700da147c4568421078e124c227558d89e64a6c34d50ed917a5c7c3595055864a08ca294c45900ce01b424985288f23179c32287910d8e158c99383ad0a3e113c21088ac8a5322bc29488b90bce1a0c2a7804f009a012445b85ff2b1a22f4b5a86b30cb616542cb85990ce21844b588e5d21da415442887b708b60b0489656b58bce47942cd96b50fcd563645b8529117222bc2f3971f0d66166cb5891098f6e1b1c9314529915e01ac0368529117a5c7c35986b9116e16bc2cd91088a5322bcb9196e90a521ff40348067009e0134338958d116e082c35982010b363faa294d6e908b214a4b9256e9809e013445492910ce2199c3f38595116e1e0c35985df2dd15c9635384fb0a715c8e3538459009e0134035806d09f64a5c4548539114a1a8420a85c108ae164ca2a86b2ae43166c359571f8c1a197cb03571d839e3f9ab78c5ed2de154d601d9534ae3736bc6e4827d04b1575e025804f09e1571e46f88dd00594af695e80be8347068caeb86350c82571ab8cc4c51ead5c5e0bd810b09aa054ab8ac33d049d051e0278146ac131a1ca28862b2c115c4e29092a688c71064b63929f08c5594e3098486ac2f10041f545858ca61612b0ac68f0ba610b4b0a451b8d1e585c28d51af8d1e129c2938661235e594ab88c6330a221abab87c429019e121a366c6cd06a15c360578454887f1d2c3eb9262887310fc2d98438ae1748cc9b057098bc21a62b83c28504695c1618382a106c15c0e79e81cf1c9d16163028584a26312643279130ae03023c01656ff807600e419956fd83224b52b7dc2e7126d5be62f1962284cb011413256f78a46470aae3d5c70d6d467e8cf96b0adeb0bac36756f3a0fa1584807564381e20b2cb2142b3856603a41565313a38a4c4ab28c19d2ca24b52154c5bd05515bc6148912caddf14bc9ad56ed80f601fc1055377820a056c9bb47bb8b361eea267c653099d5bae5b692a6ad5f166cb5755f3abe61df2b74c59b2d61495692a86f0adc7181c35456dd8fb21e0c257443d80fe01f42d7868085530aa421e569588060faab36c4270a56144a3d7d5330f5e06bcb5355e188da176a950d6950a894a762f5851d0c4e18849509292a407191c94e4b0d89f614ea4c9c09b2bc11ace359899306ee2c325c4c0fb05ed2e160da84ba96eb4db408b4b6da33e588a5b0c09503492d5609884c0943317f497546b3970a28645b086b32cea2dd2359cb5514322d84359966d16da4aac3bf87e9234a2e2429b86590d72480ab6bc537242d28665aa86b32cda2db450c8b75255614743be877f238a1e0c3f48785252215145c484f30cb21ae433c8599170a178cb584a1996aa59b45b693ed0a5e2e2494887e70f0628645c28b8785ce5aaa5aad66d16da2d545c39129170a46945c494750d652e1e3598b55252e2e1c35c8b88970f2e142fe87b52c8e2862359cb872dae1acc5c4966d16da193cb718b84adaf148c28f8b5516ea2a2e0c98b428d672e1c5c285e12dd2178432c86b30d6e185454596232dba1edc5aa86c70a465b5ab74d66d16da14dc2978b6116ea5b9e24c9450acdb59b45c4837916195b968be84b8adc7474c3f186c72dad5b8628f9326adbf086418556d58d8e1a72b36c6610a6a53fc5b08b852dbe2d5424585e3082a14d433094ff16c21adc2e7962b15165b54b1187b52dc259b45ba56e18ebe1a1c6a2846105861eb2b6fd6df0bca2862b6fc5352c562a2c33086b32dbb1ae45c396230f6e1b1cb6b851f263a2dd2275c49f09f613aab6dc6250d3d5b6635c9352adaf1ea450c56d5970a17f43008b892c562a2ab69c47d0902034c29e520f8cb21ada132c265241d4fce380871d27e55b4604380bcad9f05540a7865d283d5b36204803d009203c49025645853a5912b65c19126d15b2613d82daac7358e43e55689801e1c340c455b7853a56da9aad35504425a243eb532b86c604d49954983853a260ab63c499245d511e12283c7288d5b161d6811f097d) (q (ReplayFast.packedGroup 6 0x2b6c1a1889e995f175431f91868ad30dd40ca412b832a0dd409591a32e75158e27d867e8257172c2ea85590256453c2b1412b8ad218fc19996ff032a172c2ea8caf009a482c16b810d06c204aa657c5690c7e0cccb7f81950b96175416982db009204343e1812b8256469c0668a7f86ee0db44cc489f943e155c5c185690aba08e46578ada8acb175431f8361032a15a41bb8565242a21144a788412bad15962ab891f198a27322b1d65305a50cbe684833919ad06566a985650b961754678920b24b629fc16d8559168e227444f8557168215a43188a0d2ca619fc2b1832f032a0e541008cfd1a0a261cad0917c865f155c5a085690c7e0cba0cad6530baa18fc922833303294916b29863f021a12dc3e197332989158e6a985650ac62d326a9c557168215949228b4c8acb33c4b908d5319e2594c5068557168232fc11085651a49354e2ac8b470aae354c5a04cf18ab22d1c2ab8b410ad2584c6a98d09072633c2b09c5cb0baa584c169925b14fd5caeb09867aa4b7227444f85d50c7e4ff41bd83612bae261a922c5990c8a15645a38a0d2e262d2a197c32f2489354e2cd8b4a8acb0da456745638aae2d042f386451a4a498c3ec92330aca158c10e8d530aae2d042b4863f296244645674d53875a174c2e181b91aa6306422a8433163d49169228acea41715642ae827b04b9331692d804d0b961754905925a98db31b4662525b8c7e496a986c129008e0fdc986410d807215742ad8095021a00b2636c33d18d95c86b9095c0ac2715642ae94e784fe09729c7c5570aba5694197528f98d631ec2be8c72a42b0d0c657c221195d33ce03f808106992fb66528c5d182e501463c4569a71e33cc90a863d0aae156c5f6856907fe45b41e4928f22865ce4ba18675191a329c25d8b0109a6584c1738287192115a65f685692e564a3e5f68cf3007a18f42ab855b22da0f248a186750976134c035807906ce06e409696b5251e469c24980cf29cd15a65f68cf325ca48542ab855b2e8245b41e491430ad2357cba1c63d0cea2e122b4ccf30aae0eb42ac8b4717ce29542f4974315fa19241108568ae8733cc2ab855b0792450c8b6863d065219d425d574197da5cae03f80812e720d325f6d2152e562fb2b9fd7431a65357eba08c9c97db2fd435d8bed1abd5cae679974708125cfc01e92e5242a18c431f86370ab21aec6ab84fb25165ba469e972aae8f485435d927c9a9f0fdc1fa8d4eae8b03a4155911aae8735242be8cd0ae83323c2be8ca6ae7f4b9490a8559009e24a435d8d3d9a7a357a9c7c2830aba155c11a44d382f2134a972c5590aba527269eccd90afa34f292dd5d726d1472631e84b899e715742ab938f19e52fb62ab855917d933ce8e48cf2a4130a1cadd51c98c7a19d425c4cc19abe34c42b08cc099e733cc2ac855d050e097490a85d30aae156c6af8d31198233642b0927d17ce2d040c082490afa496c55a8d3d139a4b9490483e929664722b9ed4c5194d33ce90a85571abe34c46608cf30ac22fac1738a50abaf067c0d091a696032facaeb8b00a42b19cc2ac86310aae4b6490a8d4aae7729fc1bb8964a347175431f855d0ab621b453f886f06da2a448d18360ae7318fc2ab855d06d24e42b9bcc0119220aac646573584f646c2b99c63f06d606d4199573199760aac60a572f99ba32bc1558c0a99fb331c2be8cfc889311241e4572d8c7a12faa5ec5590ab6135c1f5419586d606541b0525b838e47cc92d52098aae248448f80ff050e18c431f86370ab210049049205297a4a2aa62d4c51919518e0d981a725092fb6a318bec844703a4111570d8ba6170cb86572b8a3e2f72b74c55d0ab65ba2916d22d0ac52ee62fd85ff17715ca617e8316ae4f170c0db89ceae4b330467982ab18355c8e13f91b0ae43155c2ac93b780f64edab89c5fb28f15ba662191e0ac27155c2ac9612a94f529c65356b5835e04b40dc9284ad671aec33d4cf999f2325ab29c5570aba5692aebc22114b1497e17e86490526088493b925f062d563631e94eb881212eaa32c0052b55515608994eaa6cb18c42ab855904fe4c9e33e84110b5d4c6661d82c519ad4a762068492a40f103490346978bc21a5a94acf951b4a0aac7d9526f81be029a89dd08f205e0aac6ee477785be0b9c432452589f619e2269c329069901960328067009e012403684f309a622e43bb88bd252a22b4292852909261ae4883452580ce013c024806d114a125428e847f0a4a229a3bbc4d311720194279913b115249bc45287770cce4a723bbc04f00963d5c87a9319098e22b4949851d0eed4a760328067009e0134024806d0ce212542ca847f0d6643a41e988a6a4df44ec45484d31172013c02692970cce19c445b921f0b2a17f48d288af0d661f9c2cd85df28d544ee032804f009649ba269c065009e012c26988ad2276129c32e84f0a277134c4569295117a019427988a90c9e4c7445285232276229c2139454a27744ec2a2529580ca019c027804900da5c7c3598593114e124c82a88a922670f4c87450558cc2129caeb4593884e594a294c613083a121a269c4d3114a147c032804f009213cc29488a7083a121c2a286130c1e1e1489988bc8a53147c03284f30a4b151420c804f00961e1c3c28779225248bc3d89149092e22a445e866109e1134e27983e28997198424f95d687c7) (ReplayFast.packedGroup 6 0x2342a6419598ae00f431885d30c7a175431f855910fa12dc204817f22da065411180fd089213ec33d91df04164e2c4128083031a0d240e1836106d51b8e235917c84470654111454d805a11f631e863f03c6077c08e42238b8612dca7585d308a603d40bf85cb0ab213ec111854c832b12dca75817f0b96174c2e18559032a1dc422984fb01ea088e8ef84812ac211f20cac677096e1024647844901fa05fc31f85570ab216bc0ca8263050a0ccc3719563234631f466c8d0b067a057c62e8c1719de32f41888105282a088a43ecc5724fa21f4a008c3e90fb18c433e487b881613de2e9863d0aae170c2ad83c909ee12ea430c1e32a6d1b8e60f8bf9185630a461281652afe0c44074936d0dc52126902867a904b1564024804d185e30ec61b8c270afa33ea2a6c5c3096e53ac2e984530c6219ec61f817f01ea102401e915d0b961754b66854c8ee3170c25b94eb0ba6114c20485cb0baa155c2ac8677247e4d9461f854d85a6533a27bc1b308a5030662b80c109ee315c05a877105da18f425d8d47007a174c2ab85c30ab610241e48453035218f431f84590ba61464550811d0b86114c07a80a102fe02d42ea85570aba156cb1f81b72e4e00b49c8835f24f255442ae806b0aae08dc02685cb0baa1534a6b890308320d3462a8849104a21f443d860b0bd20ac2426c15b274121262ab882110c2212490a884c831b06341054c0b88b2124a550c1e519e11dc662b8459080e1cfe07e849289ef156422c917d193a327c65285570ab6101c1e4842f089230040fc86df0dea18f427b8c49097606f408b93bb18cd13de3b88449007a12dc65083f50e7e319c262816109ed1cfe0968131016a012ca7292848183315c2ac80c10e7e32748be8c9f08ce329239fcc570aae156c39f840708920f242178aa1181e4e640e380fd181631cc0b8820a981707e436f86f526fe045c64081a718b12a86203844901fa02d401e8aa11547013c318863d0c7e18dc942812d097652f49444aa1809e527c0c6c18d1a091cfe62b80b505da02d41ed958d036e344a241c6e101490f6e2e585d30c7a15648be8483296612ea060cc5701820f6a176c1b32631030617680c10ba60f2c2e580b5090217542ac873f24165cfc66882db058a2a8a39fcd49016a172c2ea85570ab2339c16b82bf15422a8c2cd8aa483bb18c433f40c18c7a155c2ad840701fa0f2421780c12732071c0ee95510975077606085570ab6101c1e4842f2732071c07e817704150306224804118320fdc39f8c0901ca09d40608c0b02e20774a1e4c0b88922ff40d38bfb0ddf056cb6040c181ca101c224803d17fe03045fe81d52a1a1bac37a8701194d03065ff808b04ea03941fb80fd008202d4025921302e24a14081810b17f61b540b28c0b22ba0a0c6028c03057a083c06094110e421bba39fc449080e02d401e873f17fe022c0ec8c8d00ae02fc37586f50e02329c5fe804b250a1ecc0858c0b02ca2fea646c449191a0ad4b9a82c518091cfe224873f03c2305a646c449016a00f45ff81d90116031437586f50e02329c5fe804b250a040c085812317f51cfe07e949e85db102c17680e101ca1cfc2248c8f18110bb62ab855b08160f2421782ed0dbe1bac0fc873f01fa11246478c09191a0304061808b038e2ffca4fc63d0416069c908c17f0975323615a82bd2e463012176c5570ab6102c1e4842f00820bb40e393991919329e08b810917f64df465342ed8dea155c31e855d05da0014043808b0e7e11245ff81a7035612ec5fd8677024e5c1c62a42ed85da155c2ad840b079210bc02080c10dd21b740538c8d8e7e11246464d5fa2a248441054c8d8dea155c20585590b5e4b6413182851816300c019957f191a2fec653c4b718251cfe60881b71a2d0bb62ab855b08160f2415a97230e7e334415e8ce70512174c2e1845301ea0bb2647c5570ab248fa646c3f52b051cfe07e949f04150f6e2ab85590ab6327c203844907923004217802f010e038405393990dbe1b6c0e386e701820ad41ed9723191e0af491f8c9087b71bd439f8041194e0fdc6468ca1096e312408b8c6707b6324c0b282770da50f6e9728ca707ee0f2c6af83db098651ba646c3f7008218f427995850976324ca518c8d04e2562c96e8c66abaf0974921558d816a4c62a75c63d0aae156ca7583c8a633174c2ab85c30ab6114c1e4806d2b1a15a6096856899e3135429d490399e252a4026806b0aae1564485885d1206241c2cd9318aaab180c98544498aae156c2038448a45b19142f3922ca48b05c4aaa51b18096044c8d84d318c7a12ea697d3a3014934b608481409a1f5a645154cfb920e147c4934c9b867e213262bd24518ae326c0da8d0e9937326c69785431a5a34c433a839519f5531608591a6821b012408654638ab2156cb0b51b18aba156c01b9700904709ec16591b08dcb022407480a48dc700c415580a50dca208c00386e30d9d4f6e3798116a4b709d49ed5245823e5cb28d1c1e30415461e00380a4824304140904d538ba6170c22793c4849709a419e824a9a0b063c8d34cfd86f229ba657c6490c8e293a44fc0e301d630a22b4c03928c5159601c96b4832b18c4b95412b825606542b4889f2e7632bc1bb8a7f0aca25d2678c5cb0baa3316024804d05b532be2e585d50ab2453c9c982d2913f0654657812b06da))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc0c68bcb29d607fc0b18031085e011c1e586cf07ee2a845518bed0dbe1bd408b8bfb0ce2321c6ac93bb03292fee6ad8c7d277632225f6c0c118ae088c25b94eb085e07fc2e185d308a62a8455183db0aae15740fc935f17da19c4b83972497db321c61d95891ab12a8660d86711831063606081ff07b6315c111840908922a84a5e91b11a66320c02393af0dee339c0c68d4a9543315c2248bed0dee03041ed822319ce31d46a38d4b008652cc699818d831a03040ff8163006219cc6a48aa110f52fb60ff811718e92f2e62b822303fe030437993af096e53ac21784e7022e2f2c2248c83236231d25e5c22317fe2ff49dd8c1697830fdca0644e78dba1bcc2734aa187b615642ae826304ba5332481c3db018203ac67341ff98ae088c0ff84b7296631720ffcc57044612dc62c8c5b01820f6c62b8223096e313c0ff8c5f0cee0e6462841ff98ae088c25b844917f600bc060804707b6313c07594eb085e09d41fb8aa118a24b944818c4d01e6307c0fc82bd0dbe1b6c36986e703fe5b42550c3db18ae088c25b8c4f07320302481c3f707b6315c11184b7189e09d42248bfb0182011c07594eb085e07ec01e81811206307c02492070506312c155911b037a0574a2a8c449207315c11184b70812060401e915d189a15f45fd83db189e53ac21785cb0baa156405a81f9057a0b5436f88630e3a020ca088283041e312a430c1cf27311b8e1118c570ab2240c37188611901240e61794b3187121862ac86e32b1234e21edcc57044610242e184b729d6174c1ed8453191e03040fd803d0ab2218402486e31046594c9218aa12b1251546ac8d3907ee2fb2430c86112062a82551c0e7275e4db4aae4aa198ae088c25b83db2c620302430c8610b86315c11184b729d6174c1ed845301fe10bc20485cb1872305c0fc84930dbe121c37a94bd022e31e2481c86118ae088c20485c3096e53ac2e983db08a6323c07f80c1007a52cc9dd890317f230ec6178c2107ee501413b826b185654f4613490390c2315c11184090b8612dca7585d307b6114c64780ff085e030407189031542302c9cc4aa1a97e30646078bfd07ee1bbc1358a3ba4163012481c1d3018121862e18c57044612dca7585d307b6114c07f842f081203045fd8c5d092611642378c1f2732073c0e58c452776311a1edcc57044612dc2248c5b0182315c22483db29c6058c48181b10aba155cad28223081232e46198c830082351ca598c8f1a66352413883f708f90f6e0608163120606c407b8c570892088c20484b7007a18f431f8049011a208c8d38103023a05d4a5e808307b634cc131828910c21b541fb8d489207315c2248d1690f70fdc8bf4861840a0302412c5570aba08d4656454d9796538227bd0390d9d139ea3280a688fb041c36a443f8516475a176c04b2989088e0608c570446112469f42238446315c20580c1191e0bb4675854319d90bb61118c570816170c2ab855b0792174c229863d097604b4098803d087e315c111840b0aae156c1e4863d267252e42e185d308a613dc17680c1191e18dc2178559297611f48ef84e70a9a0e64681454d8ce6354227bc5570ab2098c2d744e789ce0aac2a18cba89cf52fc88d83f50a8634da176c4f70181088e62b803d0c7a0bb422484bb026204b4111843f8ab61574025802d29ca053c0a99285019e07bca77422385da18f499c85570aba10fc11c80c10ab2315c20394bb23be139c23e94bf089213dc62b84490446030407185570ab6101c1e4842f0ab215740fc86df0da6098caeb443f85da18f425d812d0262030462b8449080e1564a5d91df09ce13dc21f80c101ce00bc2ac8c57080e52ec8ef94bf0aae156c1e4842f089200f42ae804901e600b4041808504c6153231bc0eb01ce30222a6c47d0d9e1b7405384f79826150c60a44e79a9e34d41fe8d3a88fb05ac0ae8c76887f30d42a18c3687b7011c0228ccc85db34fc0604223806600bc601418d873233fa060cc57120603040c681b502ee03bc10581e71a41063669880ef02fe0634105419598f60fdc639418d809200f40778409096e53ac2e985d50b8615742ad81df044611f4229802d24da124a060c1951206030462b82ed0a9a139c21f803d09ee013c1ff83db031a1124551454d8c7a484227bc43f183e082c0e384f700d6012c02688251842309cb9c8145067a0d3461544f7887e082c01e86310c7a18fc31b818d0a9a06dc27b92888a9b53ac01e863d0c7e070c05791a7023a13de0f28c3889cf10fc01e85d30c7a15742ad91e12716310c034820a887f155c2ad807b0a990bb601e85c305da06d40d391e10366101c4e78569154620920cac903087e0654a548568832b2a840ca443f98ae102c2ab855b0792240c01e85d30b8603bc21f84e709ee05fc2298223041513de62b8903087e21ea273c40b096e13da21fc90301de065462b840b191e155c2ad83c90ce6166431885d30c7a156422486e3092616bc237827f050a19c428984e7097621846a68c2314765cbc21f8bcd165e0b9c636443fae5e155c21f8bc11656147cb988c6c887f191421f95f0947728ec51e8a410a3e48b2611c1b52285240e62b80c11206308a550c63d0ce212ea481cc9f080e03cc249846f194921f61b986b2832b03040ca8ca88ee30a2c8b9454d8792174c2e180fd2921088e2ae855b0092) (ReplayFast.packedGroup 6 0x19142f3918506da239445d82f7232120be3f789110fde21dc43f851d113a01c401d8073069a20bc1a189332d72247c92c901490ef1fbc01c803d105e24ccb5e84c10cea2452417c7ef007a00e425e88fd0eff4aac3bf87db238d206e2a7921a90071fbc01e8039097a23f440d801300e20544037820b0402227c29e947111391fbe30a8659113e1fbc8fc963326b61ae44014823a25e4aaa401c06f00ea124c01e8039097a200c47c890d11c224ac41188cf25561df43c18b871075208e01b803d08a1200e40188d9121220bc43b8823111e0db4455482f8bfe191caa6882e900700f401c84bd100522fe2ee85e70bc2588448c4823853a01bc039830126d20bdc0f682d6900701bc03a8493006e00f44018451117e230c4658817893220262f09450900717ac29084170d3a1f448e28509092e48ea3f7c89f1046202401e8039097a200c038806f04161fbc40b8aa38d7249823f7c8230a3e2a8c3d487ee9547147c24c87d1238a142c0c192529543178434e4a3b83aa3c024e3c36b0389245601c803d249e5bfa481c633097d208e038806f038e196441191f904164d6c14e803d0072185401b807300ea13040de867105ee4adc16b914729e658b244fc03d007248e2411c03d007248e4411487d84e20feca024823802600440e381a500e201bcb2a4743aa9a1fba371c41d09251b4644996b9113518de2f385ed1065146e04380e11a5e5b42224c54f0f5a1c9493b44098356450c35d43dba48e4d821eac04d009217642e782da865f0ffcb5242d981e60b62176c19f06124da216cc401278108de0178041299507769d386d0831b0764a76418786fe0dc4548410d8966190a02dc12500b604ac0d981b9192d016e06083ad0c7a12e4086805b01c230cc0928c9f02fe037c10581e71a8d043606f80c1075a174c2e1810c829303041d691c880b7016c60780c1075a18f425c94b3182d016e02d812b81820eb4b96405b97fa037c06083ad0ba6170c02d84c518263044086c40d08aa125202dcc11024a3004060839f17fa015c02d810d17f2039460482231832069c5ff810903b20504381875307b215f451d410d824a3004060839f17fa037c0868bff021204ac0c3845901820eb42e9863d0b861154a9484b8825705dcaa3412580b6037c06080e701c6063409294d317f2088c4118c19180a04ac607839f0afa05245fe81dd17fe04240e4823707b21214a6142378256303c2628c17182611bc94e41ddab12305a0a4c0e7024a0634a6982231832038c5fc8823180a04ac607857d03ba0124a2a814883bb03042ab8559007624542b08c028293039c0928bff031a594c09280e7031a038c5fc8823180a300c06094d3044630642b0812b181e15f42ab8559039a271c0f78c16824b0494a7180c1075a354a092c125031a088c90481dc824b038c0928149185e03040c68223187615742ab95a5184a158401b80df0ab2103411b8c212416309c2be8917240a30ac19e8b3a846f103406080e3024a0524617839f031a088c61d855d0aae56946128561006e016c06f804b02ea020c13d8c270afa06543a483b4832b016c02c87430b41061e02b805b03290526071812505b2119c61c412b88d60b62092c12501820eb402494a12e5904960248037011a469c0c68823044615742ab95a500a2037c318863f0ab2052411b80d9056a1f0c09282d9030e52dc176935b195632d4095857d10f9061e08180c10ba618f42ac8c6518d231ac639928f041e0e7ca0886b30a32061c38d42d98ab2156c16c42ed824a023401b82ed296e31740608561009200dc04691a70206015c02d80df016610bc9f883b7018104960c6808d01be08dc06c82b50292012401b91a70206208c111855d0aae569402b805918f6335c65f82ed18be0f5409286f10db2509c904832e846f012401b808d234e040c0c682230aba155cad2845908de11ac11b43d58aba155cad295a32961061e06080350aae156410785610d7e061c5e842378c7e18c431e851b031a208c02880c1006a17542ab855919aa32f46428d391ab2083c1cf85610afa542c5e8874f0d7e0d840c38b7c8447103c64741498292071c0e4939508de32120a4c18d011a012401b91a71046037c11180d908b211bc235814919a906560ca8140829318f431f8137023a040c0c6805701be08dca61813f1a9a0cf40a482871a0d08de0c6805b0e061d4c69c813701820e7c1ea950b1a9a35642068c8e844702340248037234e18f431f8137023a088c081818d1046015c06f94c3027e130ca31833f0206333419d937d198e334c14381488447063415a81b9104615742ab95a500b21c14111833f1995088e3908ccb284e32ca0ffd605027d0656381875307a9063631b889f009200dc04691a701820eb431e812d097d030662b80c107b6063431b8449120506360608c57044612dc0c694eb03fe058c1ed842f0aae1574204819504c61b8c551882517da1b7c37a8129022e0c345fd82370ce2490c97294b0904b098c13a827110491b8e11183db181209d45504409831a07fc62b8223096e53ac21780c108122a8c60b94b3181d10260608c57044612dc0c68bcb0dfe170ca7585d308a607fc21785590dc610240828117039e1bdca6186e1098607e48ef8c0e8813315c1118409182a34e4a5e8c78982b52cc63993bb190106560608c570446)) (q (ReplayFast.packedGroup 6 0x1b2e23580d68cc7127c32e92348b07160c3ce845c8c6f004431986792a2e0a2c98f45258022445c8a244f181a6185c97143e58022185c33183e50b2e5adcb87825723724a1c0a684f0891f10349fb444981ce557221ac031005e35ba218c5ff0f061d94b3e42c3894253ec30b82c30a461122161c5cf0942144c236847b29f6185c55e86bb0b9e555c2e08693139e0bbc0d881ab1c6e36ec7d4843503a627542e79557033a17e430e87b505862e3c1c08b4c858717e42e089cf05de06c46728ce91c6e36ec16184310f591126008886f157e2594b1c818687d7197429242b385260bf411086490bd21f643eb87d124661ca439791371aba0ab4159972906360d441fd827302ca11f21edc64905260f6c1c9924a87c70e5c1c98fc0862b0fe41d842b782e65b3a0a8c03326dd02ee0b880758226557a039c161028101c614f80d1013d01be14e82d2807b0044041920527dd00ee00880ff228a212201cc1b5035e07c201bc011009648aa00bc4d7277200a41f5401586765382008c0110da20054427836d10950056008836f06ea220a008d24d0dde1b4400a807302a200dc01c8599002224ac46783e31236166c42d8924802300dc00888cb0da2214c2f08017108d004601c85990da2211c1f18637002220dc40f801796da4f52008c8470c8e1b44038801110ca2154009c5ff2a99004634180390b320f8c31b884700221804323954c80230a4401c859907c61b44037807305ea0544008807101b2211c0098015002e00ecae389190c161ddc11084491c3e106405d89092c6a204a01cc037108e00ec01c803d119620dc9248245123100f601c8037108e1bbc01d803d119e20ec9248245123500f6b6e93d480731b4403888470dde21a443288550bc2467c9ea403780e21b4401b885511ba180437788e10bd6211c9ea82e32a7100de01b86d110ca17fc42386ef10d2191caa6881e806f0adc03786d100e60bc403a8071085e123c00880d9108e00dc01c82e1007a0aac3658d68807317bc148806f0da201cc178860b082a01d4038842f091e211c3778039007633a4752900519ca0c5489695df0f6e1f6430e869912550ade3778837056e20ea365c6d1007200dc00a803b1aea36a46dd8311057a5c6a01ec6ef1256211c32386830c1601bc03a8071085e123c00886d101b200dc01d803d196e40847108da908664a9c3ec82c32c15117e2f182bf05865aacb3187b4856f178c42386830c8e1a642f1860b082a01bc03a8071085e123c0a880110da2036400a80730fb21f443b287830c3a18642cc86cb08be30c41e596632c5a0adc12d8e2a8d97178c368801500e60ae415e966304b2333a257c6472d0901c6038815182a224bc37789330da221b442393d50fb21e0c2578599007600f43658577123d1b2e0a886d110da1bbc49993d50fb21ca4ad6884080e31b2c41980708d9701c43688777106d0e6e0e981db1de101c637786d100e221a41ba889a80e3211c42f93d50fba1b2c32c86d100de01cc17a8071007200ecb19820b0e8639ec7c1831107351d0e42386470da208043fa86010e85217e32c86d110ca0dbc459837b28f6204a423c6d1108e0dd4438485b84b2579a3eac08724491bbe368806f00e60bd4368885b0eee1bbc3ea907490b720dc3ea86d1103e1bbc17190748ddf1ae437747d586d21f52419c6d10eee0b8c40f4803a24e1ac23f7c64926b91f5637786590d725ae40398075281249a2377c1512d72247c368886d10821f54377822110fe495c9fe47d582a21b44436836706de22ea377c1510da221b442082df246e00ec801459f849216122c7c561200115d62f4844882a30df40a843659d52150c75341518aea1b440a888690b3e0d942c7459f8da215d401c803b174a163e4258383109d15d636888650da2211c0a888692d72217c2ba8221103d15d6368806f00e60bd4368815110d2207c368889f10b600ec17388032012147442943e3807600f42ba415182a200e401e84c109e6222c25e84bf0942163c8d283e311d1163e3f486c92859054644585e1007200f40a884bd097e230c25091a5118a1f8c28f96d482a300f401d82451116178401c84bf097a12842c7969d0b3205422c7c88b0f6e1ed43639129234a1fbcb7088e882a300f401c84bf094212f4037888b0da201cc01b807508a2124c20e845505e2170422c803b048a48f403880130faa20cc322859d0b36167c455858f22b611ac6d5903320163a4c8118e2301d20104abe86ef038e0544784483380de1b4403982f10076240442f88330a3e0b8480447d591161a4c353806f0faa19142cd85611156163c8ad8896915723bca428904912f00f435d90e28fab222c2fe88ed120220cc32787d49127193c985488b8da20df4432481b85f6206a443d1832d091cb6894872c90ef17f48d547ef9232469447646d1910e21dc01e8039097a1fbc01d88930da2222c2bb8599112e22fc2fe91a528d61f9a44ec0430ddd223e2fe91ab233a1942443c7ef007200f425e88771116193c25f84970942223c44b91a50fc61de494988871006226c322948290ef0de43f7482f8c4e474a3f7c039007a48e43f7480380de00dc01e807510ed1fbe3f7891100de00dc01e8075113a20bc4698803126621de2fa84510dc71b8c22a48038fde00ec122891f007a00e425e88fd0932200c03780730a3e) (ReplayFast.packedGroup 6 0x16fe2a883d30b7d303e0ec851a981304240ea818a952f0b9c16f8a9683ff155c32140bd835e02e2002c26727e61bac05e8005000e07fa602c4d503ca54da601c65b2629300609a80b897ff024c0594bfd872a0e5c92f4bfba3be12025fcc2e12b990f0e07f92b30786124a5f6cfdb0a86439a5e8c5f30d22176c15183bd005910e62f5869d0fb21d6c21c4a7f8c8e29fa5e5c5b30a1110e6017803508712e9632c867c96fb0a0c1a64b6d8f9a46a49484b4dad1e561a55fc3cb0cc529fe01980312cd11a8e35c86a29307599c6ae49658c4a0c6a499c02b042611141e4492f8212075c0c4492b867a57ea492d2230dc9247e12f8261010200ac1f447638ca60f4c302841909321d8c22e40118022481a48dc0112dd1246600891ae922b0044b0a49118022567a0a3c011028d243600896388f9f00443e744ad802212b2484c01124252416008956a92030044aba48fd8022481247cc011275523c600891d491df004462148ed80224512474c01128fd2396008932491c30044a1c48dd8022476a46cc01124fd234e0089288875300441d448cf802248623d9c0110f65232e00891fa9193004488e48c580224482461c0112371107e008841e917f00448df48bb8022469a45cc01122b922ce0089160915f00448ab402d802200b2041c011010522ae6dd9089086641e2452c15f055d227e6e882ab203d226e3469658912f097c99e827f0d01222e008840d23e1220e93281db03a63c1243fc15f027d21d62f596ea8563180415844e781ce139a2dac6832de109960198264855316d415448718c8e4d522f4c5e928b9204e023881287cb14cc1f248698d22260a432c37914fd217e0d09644899f181426746cb82b6506a214c0f30d9501c62148070802f100c00b485381c655ea2c9c52b0b2520f607096d0903b077c96f47fb8a4e4152158c5e505611c8e1fb87228fd7173cb4145bb8d0e16ea1e8c29b2b7d0f3e32494c887231794a3042c3881e4562157c0352a41091e008841105124862120cfd1072a429a05bc049009e1fec23f80b7107614f421395870482091c1c88866848f012402787fb101e02dc23f883b0a7a109c12082af048e47943f392330fc61b1c1619557094206741c488b900ca273c0d784ba85874aa41619557033a0dcc45242c38bc2113c1d69435254a2d0c0ce82c2848f02dc15787fb1076013c024847f0a7a090421384810c1e23c48d287e30d8e091c49392a911922d0c0ce83890d65091e05b87fb009e012423f883b0a7a109c240860f11e246943f387832b0e218cb7c824711910abe3fd80b71076013c024847f0a7a090421384810c1e1744ac38621055e218c8e987e90d920f3c49383870f961aca1e7c64507a2245c95288c8855f013c02487fb08fe02dc41d853d0482109c24085d12b0e0abc31091d30fd21b241e7864707a221d42509651071222921e8c52310a50f3e1be886b0f960e2442842af8c42013c02487fb08fe02dc8e987e70f061ca441d853d0482109c24085f92b0e203c22980a1048e0f3c435883d0bca0a4417082af0c3608742cc859b0ae624721e7c6452aae067495c82c3871222ba123c7fb009e012423f883b0a7a02dc120914110c909060278049084e561c1be87f682773d4c73181cf1fed04e61b394c68173127c27d84ba816f20ec42f8049009e1fec05b88d50c2e21bc40e847f0a7a50bc1c288bc816f1fec42f860f1252185c43787eb103a0124027880f10d2447c47f80b70a4624d416186a0816f013c026803f0092012c7a3905121ce396409c813b048e09041e783d1017202da434c7fb10be24c42f1860f1252185c43785f90092013c02689130d0e147420b905121ce39642be82c12bee186242fc049009e1fec23f8481084e215629e883b809e012c32e84fb2335203e2e085c709011fee3fd886910391fee3fd883b10d2217c2508871101e215487f480f901e1ffc036801f0792019c00c801d00d610cc11a80b30fe612fc6d48221026a1fe2438c83b0ff6217c036801f0792128442a90de90db074c0ed8efa90bf20ec25092b110ab21542a048538092012c7a38e59039e15223fdc85f10760134025886d0a4621c497d90ff1e8e41442a087fb067a42bc33a885290e3217c436852300d2019c024804b1e8e3964105971c90db20ec43492a50ffd21961c783891109212603480671091217e41d806900ce013c026885f10d22064957820b10ca150440390ff1fd243a42a183d321f6204433886670b29214e027804b10a521a641d806900ce082c1008fe90a822196253885490a7129c429485f86fe2002424c84904163fa242dc5f12b4d2156027804b09f6214e32e84ec909f4abc33892e09083131487d483b8a7e210441d484b80d2019c105484180d2019c420820b21fe3fa442388498092012c72d81cf1e91211e406851f1031210603480670416211c420880c908f012402590ff0a3a3fa472d8f49039e1ffc2fa89cf06ce21041b987fc908308047f4483b8a7e01a4033801b0032207448990ff0a3a147c46a893522860d9c10581a5117a08048c5447ba5564a7c3e4447588f611d42ed483789aa4d02419c173029e0554271941e903f101caa1481387ee054227bc02f09ed1fd60e481408f3b177c2f08b3e8eef09b415d94268e870e7c1f983b48ddf09f40bc832306991b4601780e10d85))) (q (q (ReplayFast.packedGroup 6 0x4d407e817d2672130432084071a4231d269fc2e705c620822c6c0fd02fa04d469f840d092a52ac90f84bf0c820cd49c88283003a163269fc135267213043208407066a0a0c69cd50924cd102607e813522a234e420394ab18ea124c0e1840903c211f269cc675098134061148135038a03e4680840d0302335424a86411a43487c19a9391050600740414d01826a07140df808f24ce1302669c68d19a508a61c98135061a04ac11490af216a34047598d031a7234fc1b481b703561aec6e48f710cb203a40838089024e1bdc37080a52a560aac8548d21202534fe1148393214534e61c982291a630e5c7dd487b808e21ea114c393026a0c3411480fd1a623adc85c8cfb036e06ac6e68f7501d2041c04481270dee1b84053952b085e31d48554d31845203f4681840d02fe540c24995ed041633c635d8ceb8a6e11f632c94fe84530e4c23e8275026a0c3467582291f823adc85c80eb02c604a437b86e10a8642dc20682e719e237349af80a5085e021c24a80f31c9533c6a5580f9036242ac24a8f7507f610bc001422999d60da409a839308fa09d41868d030d76103428180b918b206f469882e71a720e5c6cb8cf1064a33fc7c282291de534e61cb8e7c845322742ce822899e304ac35d868d0cb204646784d37826a04ac3468659023212843e3819b2cda122c249806711b933c69e48cf11a6b3edc6858ef298b31a3409a812b295612fc3208cef0665120e0b383fd0252316437b8001090534c607580e91b2d34bea9f8cce9a4312c4b2b4d03826a340a689cd7d1b36342e1fd889c9a0f03cc63a4d058b3a08aa681d3e90cfd33fe089815299f74494320933902fe04d460b863501fa082c24a8493228658ccb594cf18d7619646674cef81f21254249921f015e184c6538213117e01ac11a4ced860a04d425f812b088e026c46e4ceba24a190466a4ce782561aec32c867f0a0602e4346954099b318d46674cd5826a0714a5584be88fb11f41c983971f7d334ea9f815299a303e424a4ccf8cfe140c27d8152999b13840ab4ccb81fa31d2662c135182e163499c4cbf867a0d1a23ec13508fa0e4c75a447d861a0e4c17382eb214a06dc0d58dcb1ee6536408386df0dea049a001c163275e11f437b80030e8e0ec265ec7bd26ea045a65dc03525d132e60da80b8996f1a3434586ba995f2dec656c36d167105be085816e84cf32b4657827504ce4122657ccad206e09ac8314cad84d209dc139903e995709ac13b8f9699533e841348fbe994f4f4c0594ca582524f943a14ca1833e078464ed3450059325e0ec81cd03ae37b251dcf5f1476386a647c15d02b639ea002c2bf067e0012586d55716192dd65ba80a48dab059436a4c8d80f20d32644d0e11bba10cc8814a05a2762812643c6b9190b19644014a05a11e377472e8a051efd320e1378273201d320644f907498fb1a2414b86012b5e588a315c3ad2ad1188e1dd802c8c1717b414886830832182c31187930efa1f64917862526a1188e3158623230931ee2ff84190a3e11748f3968498f31ee4b584c77877e15da63ac407092916ae31a867b0b5616b40414c7389324b3cb634c6d8bc61e0c3ad84372d5a1862635c51d03f131a634384170c3a1edc3bc96a122593196024801098bf19bca8d93c884531b2c37b86e10e2a08ac1148059230d3176109823298b7190425c4c598062534262bc56f2ae6545262ad41f29013136262876f820a1dba31bc637097528ee0e58a3a989738047ad81cf1dbd30ce30b96d2949f185c527438d804630ca1c3c3870719310e10b825c987f05940b48e6698770bf417f8ace8d431a842e3955684870cf4121438d871a287a61cc0f1010530de6ba80e91d4930d67868e271f2a3d9481394e9206130ce010830a983f183c4f94a51809a09fc0414a4f81a64b42522c215047128f62e385c10092013c24347958fde1e546ae44eb8cba13aa519d0190556373a513ce5d107a37724a3c5c90b8233121c6c9dd071a27ea1c3c387128d285e01a8033005e369a502c2bf181d27ce32d85a52d7d00a6014802b0615279e58982fb15b5251e506838113d90e1e1c3838313b51a562d986250d2a142241ac301106a4b52486c42b085a00b23e7ca51186e1ae43e7483586c60a849c847cf928e279c61d87cf148a293c4868c35142e4d244f98caf0d361f448e28c390a6a14dc51e96c714651f3e61a8a17106a1f3a486cc35142e289c522890d149e148c619490d986a285c41a8a27121a29124a3cc35142e20d44a38a450f9f1f3c61f4947986a285c5138c39140a307c51e853506ee251a513c51f0a3a293c8a08a26983f281461b86b90cae126461a8a17149e4d644f982fb195e307a61acc39188629142978c349887310c51e8c370d72293c5268c390932514451985371869310e61c8535186930de61b926113cd29466218a509893171c623c1932aad311629793ec98870de45024c3f928e0ddc50247398a921ce434e4c3b86f6251a61cc65926b6279c61bc375140930d61b88946986750bc5134c31a8a61df2617c6592ddd30ae03b834c87b70bf41ed419f8612067c1ad4c29a1460ce4825461f8bc6187a613c65923ee4c9c33d4c2580fe4cb2610c28505160cca60fc5bb0d35306e2f7919698330fe41da4887910e469260bd6930975305623385389827010cac883f52575) (ReplayFast.packedGroup 6 0x330c3c7803102b6045c37b8d2121ca0bac43d4d2184ea0ff444e80e522a2313472981e721d11e3e0db878e99b757b4a63958e998708a4054817d01ea04d426081b72672190419a828317da09d4204800b1cda3b947a28f410062059c1fe93e3008e1bccb7a4c8b8bee2ffa631c675267130760be84e497db013c1ff8082890f19d424347ab8812002c1148135061a3df47678107024e1bdc37087ab1bb603a4a6c90cd05560c9c81647ab801602a40db90cc890f05f42729338881302a400581ab219e08a433a87ab081202a424381ab00160bac5f644839e8a120c6c24bed84ea3ce444e83fd218d1eae05481ab00161e3e09a8eb88813002c20480a8890f04d405c9244881306ac86640a9801602a41cb8fec800f001c3d540c985060cd2054c0a90cea08a2054c409045202a409a81c5064e0d8c99c849f094a06f4260943700160b7418683490696032424391751fb63bec7428c4d1fc9121e0758265183a058c24381290dee3d0487294f92049032602783ff2602020c080809501920692204c0a9026a4ce424f81bd1a9e08a2054cbed04ea02a40058229026a4ce426084a3094a127c1a5815318be102477d91751fca227462680e51fb6385ca788fe8881306fc193834b18be0d2413a830d02c6121c09486f70f1e1c54204804f07fe477c041857b016202b4197802d0abe08342d0822707fa40a262fce85183b3b2c2a18ec897db002c174c2651fd502a609a81b1011e4ce425184a501520ba413a9339093e04d49f484c12a32002c114830d1a9e3ae420483f7090e3bec5b0c2eb1139121e018827501d6058c986440997da4392174c00b21990996880854321f908ae0f68b608153013462f400b84520b741868409064e002c0be80fd036e06ac115840d0cea22e424a842f015219bc13240a99916330c9188c1d19b602240544265801603f4115840d0926125420e8229081245440be88b9026a04ac0db831f05ba4f2422a83490b922444b468d3e8457102400581ab036e03f4114817d064e0da409a830d26724fa426084a3094a127c2038153117254648a88c75092610bc11596330d7609942c386f70dc20bac13a82e9015655747b2426584ea121c7398ed51d2e35e402181612e8908ae07e817d080e22e4186826518c61bc437e8d21045603940748d6a9a4303f48a881c7092611bca7f86bb1ba5161e09486cb02ce3d3a174cd891b063752115cc630dee1c5437886e70b0e10bc17483c904da157c11594f5055636c2631c1290d96059c7a645878de21bdc37386e105d202ac1368d5281570aac05542e99c4a3c2c7b1950f1ffd09967388ed31aee3a5474d8ec502c203a415583f504c9002e6318135045210241748675072e3a2c19382dd061a161c7fe82751c3a3e546d2929501ca021c05286df0dea1c4c005812698c704d4114840905d206042068675072e3a2c19380f9295611a445c84bf1f0218cc251849f02360d246328e1d01ca35323eac2e70f9d161e0c0834918c911a60258181081a03e421ac34901050ba6174822908120c9c09a830d18c211a406f80f30912318c1cb84351a9228f409486f71a4213042c3855f065d10d621a8e671cee3a1c6b78e891bca010c13882ab07fa05843ea4c6388d201dc09a8c61026a36ac0de446988d204d420384c088d308a41748135081231846319437064e0d8c1b4830d092a12ec09593e9098206f431c84471b3e37342348a3d02521bdc6a48ff31e0a3e546d280e929f135266d180e91b4d11a624a86391b3e487c217830d08d211ac6a84469861a058c09486f701d600c46ef8d4922b611a40fb89929bbf4454186816302521bc437e846d08ce264c0e38dd39eb21ef488884c521ed37361cb8e8a9b3f1aec30996331325318e0b98135097606f424f8cfe98c352ac2604587947a04a437b87151b4e09d42c3889d07fa367ca8e8f8e8b0f35f477682ab04550ba61148409063e0c9c16e813509164f7c21782e9081a0604632849301be03e40de867518c6161c1cb8f05252a36945ba8e1c828704140a145878cea31842c38e8a98c706046d54c618172356a2c3c0df0256161c13a86750cde39cc7638c63279205741578ec08b0f39c46308ec51d2a057413682af0b0e3afa6d5c0b919fd0ba6245921f085e08a42048327026a0c3499c84c1094a127c20394ab2602124c03b80df02a60ba409a82292672129424f807702a6037c19383971cee399c7438d6f1d1209c4155804307fa058488d4da79f263c0c6d1826d05564ecc44e4d21947a00c413a887b1fba348477c4d87857e146a6c1c3f71139354607581631aa204a417386f71bc61b849af4d5ba6020f9c6acc3a7097d0ba601882e904ea354451e81290dee21ec7ee8ef929f23e2a6a8c2750062058c09482e70dee1f3c370887b0b3a4d7c44e8d8285d30ba47c98f031fc23fc41368d5085d3058c09482e705d21bdc370935f1aa7377c6e98d871aa30fd444e4d4f82e633fa6a6d169113a3c126a4c27509ba21ec8bf83fd21dd34861fe889c96eb021c5ba4d01839e3d5262fc901005a084419a4a3d82ce056c77e489f82ba05ac737448787fa0fdc7614409845204d40958d0101fa10242c68d21081a125490f80fd081a124c0e182dd092a45440f0921702fa22e4b2481df032210741a48083028e28f424384550b9a317c44f83869a43)) (q (ReplayFast.packedGroup 6 0x17dc22b85db058e41947578f2b090f0cecafd44538ce250941998cf52b5256ec22940c7874a19ac33881350172002c2d285ad018e0bbc2af841102560c3467a90651d5e059409486f70e2a1d1c24384bf20fa19043a1928b2109121e67a855f061a15bc9e4900f1886120ea7a9040818f16b42d2855f074a19ac2818671082204d405c800b061a031c25f86390c82128c25284a125160ccc11791f9089a14f485e8ed921ea438c0b28ca4889b071c241802d089a020a241c04b009a019c17b90651d5e41044958f2a818f16b41d285030ce204d405c812b00160efc2b583c70ade0ccc31d80c70c2a330c0de809b090e2402063c56f066616942d68c430606121c48085ab090602b406381bd05a223bc2928a04890f019c17b8c75211d120e48085ab089b02b46a743a584520da4995813501721664095800b267213049f4867d0c72190425183ad08163084199821d0ade5454b83916f0b5e0074109844d12221aec3068597074a1774ae286370906121c2b387970e961cac3dc861b0b72180415689ea8c6f35dc3e7863705260ab439587c117f20dc44af463795120dec4c8448786da2cfa241c99706ee2c42226c1352672190419984c10ade5c1c1098023081630842d7916f09465454252863927d219f4a1b822906d24cac05c812b0d7618342cb8445260206f4b1381a4845304d419b91250c820c0c25f856f2e0d032e7d980a9a136150c84a4099a0ca0e547d9400b819602640058677286e0d2c14580a92d7a04d41869339098202e4252840b2802054c114928d1a7e18dca8280fd25f60b4c28f8de11cc63b5c0fc936d0b0d0b4e17382e313c908a604c800b0cee4ce41a581350172032c2609401081650dc336828b01520b7411494590b4a47e48ef82d31abe14f407e847f1a410b4e1048c75228e59246904229826a13042059339094a19041e385af0c221e3c31b950501fa500c16a916f04ae454c20f809f117d032e04c800b0cee04d426083ad286e02a4b5e85990452032c94685e105a5032e05480cb0016026433691f8845302640058677026a1304492863d0c8218e41a5828b126608a469f843e819702a4b5e8099001619dc09a89250982102c1d68641286e0d2c145859901964a3469f85e1010608a4169cd770faa511c2434229838a0cd40588c56819702a404c800b0cee04d449284c108160d2c24f863d0c8218e4a1b866d05160b744998327045211348ef85af288e120c690861701965b4c169843e89070b7463a848b01e6185cb3b444d8816128c320878f2bca120c04188bf280e031c08042298c72190431e8677026a13044998327056a12941a5849f02a650dcb5e830d03623184226945904524f142af85a523be348422c847f0c2e30d429e8bff012609b40e3806701be22fc10682270e1e1c5437386f70186161c6f44d218a72441a226c40b078e113424192d89267102c09a81c5066a15bc96c93910c2224ca644c0f91a71249604c800b0cee4ce23d5c40b07420cbc2d283e88b9b282c1bc8a5a8b8b4a34243c4870a4635d2241c6412bca173204cc0a9001604d424184110b8a18e432086330c7a128c252849f094212c419991251842140c6a481b7013234fc04180fd191211446a9409985ba24946af806701fa03bc50286150f560b5404c93b0940b14f4883492585ba08244888a511a41245628f87388dc71b8c24a45cd8c7a18cc31c86110f1e22fc049809b0379171624180a92d7a002c2cc8135124a352425f83ad0b8a4a3469f85e11aee1f542d694492af235aa2e2c483001619ac0548135124a352425f81ab036e17346af807901fa03bc22983250b89175e586853b074624522e2c2dd1409114e1998d4d18ae17142eb84528b9b120c005866b015249c409a8d49097e0eb40bf81fb09e65af42cc820923f217341738d7914b62904327913c9af317846bb87cf0b56209c1bc88449aef498c32293868b9b10445288333184235342b795350b9a115a4f0c2e705c627826baca972d3135ae97d8d53952e354617189de9a9f063c0de40cb819604026a6c66b082230849e581ff0b5d352605483e29a4301241684cc397fe024c60ec06712012dd620493c496c33acc6e48e4516ea3cc2492d1250906002c09a8337050a0c0c20889250b5e15bc25f4925850a169411a478f8c22581a241c0a9026a545c25d40a9801619cc005867101510b4e2ec927a845315ac2fb40a981520da40058599026a1e3c19282d3045215bc26042d38f1e120c005813505a515b6a6a92aa813315b411780990059025e0248097042622fa3d5d16f0b4a453a169c615050a0b74260856f22de08d410982d28f1f04d41998641267116760b18a3c890f4a342f0869d0fb21d6c17382e313be55c44f24099853e026416a448381520da435d4409860a190405788dc84534a3488c87d48153002c89286410ce24ce2005c2dd026a0c34114800b0812120c7bf80a91da2377408380e9024e1bdc37090cf29b20c9c89d40a98906002c05481b7219d120e24387ab015208a4204800b026a0c340e1832718c6307433a827509061e3c5b083fd0b3a375ca8e90288f1f010c13a82dd186e39d46ba8ec91d2200bc1fe816105562492241c2751cda361478380e90556120a243c2290cea04d40548229090e03d40db87ab04ea05f400593390982190419a828317da) (q (ReplayFast.packedGroup 6 0x4d405681bd0196002c33682ef056a04d40de93bb1ff64eec1868ed90e36071c9ee471b82c604a437886e7144d02fe1d280ad019656ec09a800b037a19b438d8fb300160c340b181290de21bdc37386e11c82371479580e3010e07e40e7842f017e1164245471b826a002c757466da77642721d2c135015a06f4065800b0cea02e42818cff074a19b418684530b0e3ea2336c3a5026a02b40de80cb0cea02e42818cff05de0ad4186861b0cda084e70b886d042519b618686378c6e074c0e88df68c6f058c09486f10dfa1b9c31b866b9c8a00546fb4637907a0e546e4461b9d0a0e5475943a5826a031c05681bd038a0da406586750172140c09586bb0d1a199c08c8cff0a020d8c005830d2b7634dc22983a501be161c77891771f46041444e833b2829161e100816302521bc437e86e70ace53841ca8e311b660dd441e4567872a3c621d2d509092658cc0d2436588b2356a115ce5d039e3d2a109cd9d1df620f49e186ca81db05a40ae8e6a815b032c063800b0f4e02b411580ed0302319484740ed818e08ac9e2921f04ca002c06580ad0f4e04d419982350426423c076812b295610349c48493097e18e4232422b8016031c06580ad0f4e04d4186822b03020d94193908f01f2051c7d98eaf213e3904807908502c6038c2564365819608ac0c0800b018e02b43d3908f19aa03e42068641074a020a115c00b018e032c05687a7045606c484780038196031c0058135295603e420684bf092a1904217921f066645bc7d98eaf213e41f47b78e4104ce0fec0718002815b1e9c2c383690cea1aec2808c592116140c2808567036204d409580b90c3607c4346866706d21ab4226863700ce02c405683650c820c9448084bf18ee0e8c19784810bad0d9675283650a0202e4095830d0f8e0ccc32193c90a76128c45f84590422099c08d866b1de2459444e466b82c604a4378874d211a41fc83c950b207518dea8480b301062d0c42395f48c37140c66945878cea08aa2b3c04901da020a115c135037e023c1154365a70638da132c04916e908ae09a8337224a190418184bf046a487c1df8c1d11b1032e063800b026a0c34a1b933927d21904252849f0cfe19e41a4834b02a6032c1b48363064e1aec2b381bd04ca012404a822b117e4d6c90793ff04be174410d4265826a0c3400580c7267212949f4867f0cf20d241a5849f02a6032c1b1832706d2159c0de8639098250dc09582650b0e17342c3830d06ca186c06f816302521bc437386f70c6e424c7918dbd200e38e425681cf2a96420422c93008c6f150c792900929f2426230dc40718ea124c2238d9e8b0f3eac7068d951cf63bc47d8915f07fa038444e4265861a04d400580c7267212949f4867f06920d2c24f815301960c9c2b382ef2b760bdc15a80df18be099451e81290dee3f948a58efb29f23e32132c16304ca04a437886f70dce161c72b8f45039e395c41e8dd68b0f150c7a394f92055159e26085672b46161c1b280311e42010c64786cb0dee17348ba8e0d1f62457c9c1917e8b9b421c2a1908886cb0d9473d45ab87fa31322c3c04901da4f141e080828adf076c9cc44838906403a2b5c281050e0cca064c13501924492065d3390c8204d426081c5037e0cd41d2808f0195159e2038c88895b04a440986f688af039c0718d6288a756d474e444d992e312a065c0cb00f60f0446c43a5826a00740339391243e2362065c4a3010622fc058822f0791031e09a800b018e19cc145834b0cda19dc26080cb28022e2409a80b9267212940a984c108161904a1b830d1c8242547578f2b0b0e041437886f70dfa1b841d28f6f03aa4df4842909d009e4c0448892cb0a790e960d491531b8a315c114c42f03f1032e06386770ce6002c06582ef018e002c3398677019619b48fc8228868f150c84d4229826a031c339828b0cee50dc05c95bb140a04d406386772672190431c84c1025624ccad181bd05160bdc03395bb001619cca1b840b06c60c9cb5e8599031e22fcaf2923f288e08a42e685e5068e0a4c1b98bab17e62f8c2fd8c68868f2e3c1bc8b1084534bec1148373058f0db458f422996b62c0c4478a0e818f04d405c800b061a08a41d286710a0619ac06382c7060a0c940a9834700f209fc1448d5f208241947578f2b038e24aa1a3cb8920ca3abc8078f2b19060594abf86f90e6e0cec1a342c78452031c0d581b7074a19ac2818671026a04ac005830d18422e2467a90651d5e426c6e28f6f27920594044907d025210cc9da86f7210a1b849378146818f0e942818671026a02e4005830d018e098c13f8c2105120c148328fb31d5e41040a9816902523cac37c833d2799031e06383a50a0619c420881350172002c18685af0af60b1c25f8641094a0cccb83916f041a113417790651f663abc8208169025209a437886d9049e0cf40a98f2a889b0e9420880c7026a0b1c25f864106665c1c10985af0c225712163c3a50822031c2d7857b0a0619c41148135017204ac005830d0962114c1828303064a054c163825905de41048328fb31d5e403c7958269274a05a409486f30e350b1e09a80b9001604ac1d285030962114c182815304520c0c31d8411018e16bc335867106d20c343c78083058e47dc04c95bb01e203dc0de8a05289612b447796870a810b1e2d78611038e11341dd83a10746) (ReplayFast.packedGroup 6 0x1aec05c80cb2a32099c05f40c9800601445c480ad001604d406493390982129424f82b1040e08245f68dbb02a604d40058ea5018e002c1868d03064e38dc0708041025208c437b805d00c242340a890048563000c05680511712032499c849f0c7204d49f480c70256002c1868c551a060c9c8a880df1d4a0ac4094c1170252059c79142b18dee3c84846908729f24012064c00b02fe03240e382091b760b3c15885010096020a167c00b211d0ac60a380c7001604d418686750a02020c0268267059e3a92064c17f03560da4063800b026a082c03d80671b760324847867519cd03261b480c7001604d4847830d0cea1aec65b80c9096222ac71b818b83f21b7c37a822d1d49032633388d31c6e3a9418184bf0cce02e4186822d0de21b9c06582672a32032435685d7120a1202065c25904ba0ad4b168365273d03267b580c903aa3c9a064c6f10dce08c4065951880a302b40018135010201ac03c807d00a2062c0e180c90c820c141058495031e23720c5c00303560d8c1b480ad00a20e8c03c8081001604d424a93df085e2d0c93c845900fa01e410581c7061a062c9cc8e011bce041c09386f10dfa38f40f285371bde1aec1a4801520c9062e22c81c7061a363c6b18d731b7e301c083808b024e1bc43738709018a062c15a85070562370429b8386874701e40358081026a0bbc2b583c50c820c140d593df092a01c446e405180fa02b400180c7026a002c02881c30192190403a83a3097d0f161408287066d0e8e0e1826300fa01e4035830d0416071c0f0818f12020e841a48337050209e46dd8eab059f08b41188e291bde090e4958e3084631bdc01780e1017d08b608b812902ca3c62028c051018e0d2468140bf9e42056c38d405180160144847807d00f201ac04081350459014603e80790006082c0e381ab06d202b4063800b026a1aec33a80b90cce0144752868d010204ac1868f6b020e049c37886f70dce1b846dd80bf115612c49e4965706060a3471b80cb81c253b4aa582b508b209846ad962c817f07e471b405180fa01e4001820b038e098c0358081015a031c09a830d05de0a0413d856b056a4d6cb19861503ca535c6ad829f12020e740288e751cda042475982431d31014602880bf020e049c37886e70dfa53b433540bf817e032c7748ee11dba3b8c0b284ac81971b2c37886e7107a37fc4958e0280a300c402b805102521bc437e80cb020e19ac04580e10d7a36a41078dae8197032c05fc0bf1af5032e0708e04817f36344958d90815b000c0db80c7015a163467d40ad800603d40db8135012a02b4af68cdb01660cd400c8641198902b600180951712031c005908f01ea06dc09a86bb0cb202b499c84c10cfe19040be80bf078a0f04a079390817f020ca84801d0166487c9c840ad81ea05fc33a85012a0a0cdca84801d0166487c11a4095800603d40d481b7001604d4186808100d603243208409097e56642af8231066e09f41438c631efe3abc08381270dee1c542414003818e04d40568003038a06f41b480bf012a044c0658135037a56240e2826300f20204063800b061a12549ef842f08e211ac16790851b8a3ecc7578bc1213d0b3e1b4920f0d75084e7d480e71b75032e06380ad026a000c0e28369017e06f404a81130196002c847809186d2044c035813502561aec33a8cb7012219041828303064a237448084bf051a31dc1d183a10bee58b41308615059d044e035813502560bbc140856b0c76190418288dd120212fc63b83a30bee0b3205fc003019602fc0568113026a07140de800b0f8219b2089c003026a06f405f8113015a031c1438cd90ad502fe00180ad0196002c05f8457042601e4040849527be10bc7208dc51f663cac22c8860842702b400180bf026a06f4177856b0c7601e40358081092a4f7c30b821288af04d40e28369037a01e4035800b061a540c35d867527be10bc34684590c26084c2b584570b0e114a22bce0d1b2a15bc778426588ae38340708d948427190467640bf826a02b4065800b04260992046c08d017d099603e807900d60204847822d8ad618d401e42138196002c33a8213074a3ea2109c135019619d417782b50c36000c1868637042504764368e16817f36740708e16811b039c0718d68800702b403e81350006023408e80bf24ce139425f40bf823a04d4056800304ca15ac065800b211e1f0405f411d826a02b40018265278a023405f81b100d6047411683490665047645f84bf023a188a048c13500d619d465b86670666190c11688be8007031c06580ad010202fc1b481b10122159c409879708d2000a409c00b211e1f061b4807d026a04ac35d80b919a5159e00580ad017e06c40488567211e0d240014567815a02fc1b480810196031c2b387978d7619d462c45678016024405680bf0362032c09a86751d4a3ea42268567028a0cec82f40f19ec238740ea8f04812302b413d807900d604d42b584090166024417780c70502020432084bf2b3215cc2e082da817f01e403581350192102446c40ad819604d400580ad037a02fc07887972b66423a3cbd5bb2b124272078c049001619d4281850118ca020c0788fa9001614042818c650092020c07883a48e37423443d907e874b0e5482f40bf826a02b400583a5017e1e5c84782ef1fda3b4415a830d04561c6a3cbc0bf074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae428186670cea1404338800300ea090c1b2808f046a12dc0468337214502360d7824b01fe0b3c046424b9e6242cc85490131b9242bc7b8804302ba0fec13880e7086613da11ac08f0ce2140433385030d72090c33a868d046a092c0de84bf0256046432084a305620712125cf311d6642cc854901310fa372211ac68d075a02b606081c5049606f2047c5010cce140c35c82430cea0f1404784b3025a06e41a490a2811f02b407b82cf097e06fc320808f0f4e01ac11a43c5896e52ac05690a286cb0e5403a433781fe124c37182cf0c26172417783c526b5023607f808c860b54c43674303806615841fd94ae856303fc37182cf0b92086cadd836b00d60664016402980520f2211ac8bf04360a6c17740ad856208d203ac6b90a06199c33a85010ce21a3400180ad066e12cc25b830306ca0c1403a43659f7603fc1678fb5011b06bc204407580060cdc05685030a0201d477d80ff059e111477a4075896e000c34686710cce12cc1818a170aee1ae428185010086057c04695e7088a070403a8f8d1b263e4c7c480ff09260fec22c861305de0ad41d183651c150e8e36886e7273d01d61d1848f085e0bbc15a8fc31f9e15841fd83b70e921c8403a8f98888b000c34686710cce12cc25b83030aee1ae428081af08ae11147c6408d809a09ec04b888b011a385c7f38fd522ca367422fc6d3010e1b7ca954457abce0e8c222c0ff08110e8e1d18fea8813124c37186130b920bbc1b591cb078b11bc16d43a39fce3f548b28d9d08a23e7c2b08433076e2b845cf8ba10e920c4c2fd87172a9a089219bc003015a140c28081c5037a0cdc121c281012e090a19bc501074619c41828336874719d46cb8fbb1de639f424780ff0926045c21786130dee1b840fc8e0f06cb5624907433782561ae428186670a0213ec3388365097e15dc2518337009a09ec167888b01be3a141c3d165113a3bea19bd5e702360cda1b2c68d049502b628186670a0219c434680f72b520b3caf380ad096604b40dc8fc7069303dc2478493088602bc225861305de1e9c03588bb06671a3432191cd2dbe176a056c5010a0603dc16786710cea02b433384fb066612fc2bb864125160cdc7dd8ef31cfa3edc7dc848f017e04141b24337866e3c0c7338eed1dee3bbc77c8561062215f457b433782be0cdc1a48e771f1a3e2c082848f06cb10bca09434986923a2473c8e830ac20cf42be8b3a8693057c18881170dee1be43a38737197e3e847ce85610e850cde7408fd91f123e6c7e98311067a15f45654333aa3252ac7ed8efb1d0a3eec7f58f8d1f3e0fdc08b889d06220cf49e786f8864f011c0228f10864b0dbc0c4430584de09dc7c94303a7260a04b2e82328227010c08942cf809a09ec04142c986223e1a158c12b0d1a06c417793c506d618541649369088a493a125d3c906aa0daa121c28104660bbca88829b0c2a0b6a056c263012a02b211ac2ef0f4e0dac30a827b25c508c67208f6f03aa3caa116d2ed0dbd081eaa593811b1d062e1038dba825315cca934113808237b2067c6350cf9032e0eb80148193074473640c7858a146a05fc16502c6056c77940ad995632a2048cea5211a41e482f80911e41025e0248c38811b037c0468049010502560268082812309dc6854075841e092a028c6350cf5008e64b81d303a237aa008c33f0289002e1008a3a800704d400880c700060144077802300ea4ce426084070c8218e4095800b18ea124c223846f08ca025c1999209213901d609a84c1080e31d406484928023008c001805101de0124063800b02fe1034008820b092a124c0f395ed019e044c678909c8047008c03a800300a203bc063800b1a0645440f3908a8047000c02880ef009205fc01185010105008e04a800302fe01d402880ef018e002c09a820b03be079c0f181c3211e0da40e38263010204d4095830d012232dc33a86bb004a008c06680cf0cce4ffc1f48261051a0c949e488ab015a39a461b8e9d1d46229475040ada0be3c84495903a80eb000c02880ef018e04d4177911705ee0f141b48113019a47ca028c0ad000604d40288b8900ea02fc4848407081a130205fc00b026a02fc06581350982101c07e80c700160c3424a8493085e03247208eaf03f24db409440cb826a130420380fd018e002c24a84931b8a0326af6813527d2340c35d963322a102fe07e830d02fe103424a84930416020c2178459038e013405f93991bce39046f78e290cea090a05fcd731b8a35fc6d68675125636ca03ac00300a22e24056800b026a03240e180752672190489283351b763a94005908f001605f499c849f248a0c3409486f10dee1b9c3708e3703f202fc10581c72a9620f46748ce508bd02fe03d830d001604a437b86e10de21b9c99c849f094604d49f484c1018e07e421783c910b608bc35d80cb2a32423479090870b5641fa03ac00302fe04d405680c9038601d4005800300a22e2409a80c7015a03240e18dbb02fe0c3405f81c7041207840a38eab031619d4847420781c238da0c5c22d03161bc46f78e310dfa00520c5c22d0462423413b905e817f002c00180511712423c001817f0416037c03d8135001602b40288b891b7619d475280c9000601445c480ad001638dc017813500062e24063800b061a0cdc892822d031618d418186f10dee22ac11a86e710b6) (ReplayFast.packedGroup 6 0xac108811a8187030c1cc8f2e818703b4a8180f30732371c72180bf839e0b9c171851a814b02fc06181132a06122c079845902a20e646f88041014a3ccc0fe957c82a30e646c0411387323cc2061c035008605740899503091603cc22c80c3001202941cc8e468187057402186d30dd607441cc82e301863592089c15d0086044c0048399215d044e1cc8dc8817f02fc0898f2f02d23cfca81848b01e611646fa80410149044e021815d01da540c24580f308b202941cc8e4281db0e6485440bf8732371a053c501019602b4000808f00ea19d43389177014e02fc8b2916907f6122c2338ff8817f000c3388675019602b40008501011e01d48bb80a70cce1a3405f80ed18ce3bcc7818efb2a06122c03c80f308b2044c6f68087014a30fc25986431dfe10cca9586df0e8a0edc2af8561277a3bb2076d17701da057c7dd950309163ef407984591c1e076cabe40ed808600247f39503091603cc22c80a51c31002601a86d30dbe10cca95800925d102fe05380351b2e368c6be8d130086057c6ce8d6f0da6540c24586eb01e611646b0950d1b1606bc6cc40a79b363bdc7db804302be3f54a81848b01e6116470980a522d2119c7eb40a5810e00bc36983a30dbe0b84052408f81be03ac07280e91ac23674249846f1b41000605680cb00ea199c33a850109f619c400180bf096608d40a8826508a2487c21786b90d1a000c076824b000206241fd8f29014e06bc04740a79b8607047b680a706d506266db8f1d20ce06bc1b58f69014f0d3c0448109039211249cb818880031a341258169048600d4ac082af0dbe00049748009040e029c0d78db48003010c00080a71afd081e1ce8009014e36e4aa9820707cd090e78e8043048606bc833424b9f4e3bc47d88c910086057c1818643148a3e0a11ac0ad019601d433a85010ce2000c11a824b04cb36cc7d1905d1e32418c830802f008605741fd953104e21b3a125c50100ea032c11a80bf015a19d4338800301da0994245950308b203cc1648169040e06bc175824b08ce419c1fd8dc3213238fc680957c85d705a41758d7f1e4a3c746f7802f2a62010436742eb82d2010c83380350d861b3c3738db52a6238ec0e7954a840f184c22c844d05d6081c1258467241d0bae6bf8f251e3a55f46f7420780860bac01a86c30d9e1b9c1038e3b2a62358a175c0431b6e3da471a950d0dce1b42164cd951f4e3bc47d88fad02263834017815f07f6117a132c3951f51090e6db84f71ed102fe05680cb00ea19d428084fb0ce2000c05f842f08a205441218e9d1e32418c132827184e20baa121c0ed048605a41648ead1cd23aa46b98ea1008600bc1fd8304859300c41328d7f1e523c7427383fb2b021b3c36f940a84cb22741258d5b08ce11f20a8c45101be0994249847108de483a05fc0ad019601d433a85010ce2000c11a82c91d3a417478c9063017e045c1fd80430dee22740a882eb84ce4002164c50100ea032c11a80ad0d72199c33a8671000603b40de824302d20244245950300f203cc1648e9f1e36227404783fb20cd0b26309809106d60d5ca7f82d708ce58b412f84530062092c44e8d7f1e4a3c7478f83270866547a125c24b20f60fcc841424b87f60fdc83b42439cf63e9c7788d0b1f6108d606f8495042503b61338242815b032c35c86670d1a000c1d684b70159032e03a86670cea1404338868d0006032c25984b7025a06e407682350496428c668921f214233e417386430f9e429452285612021092e0018f1920ba418c66e804302ba190c82f8cd1085e487c522900104e2092a11ac6710a0219d43338075019612cc25b812d037203b41cc82348563291411c855d0c8508d633885010cea199c03a80cb096612dc09681b901da000c11a868d19c241ac3218cd1243e2912133c2632936099a11ac08f2006090c0b49067040a08d42178cd120d5090e1378277201908d618180431e3503b68bb8fb50d1a000c7d28fc701f21254217921f015e03b48f48a451176190a076cfcf1f860bac7c383fb006a158477a83b70086057c97340cb80ea1ae433a85010ce21a340658235048603b41588eb31d3a3ad47358c511d6203e40758275008612fc24a842f060633bc74742b187321a347528ead1cd23a8462780f904ee010c25f8495085e33bc746824b840a0c0a121c0bf072a090c07582b101f2124c3098495015e10bc34684bf025633bc653824b21420b2413a826d202d0b2607582af059242b48ad90ba859303ac1fd889d1e590ac68548f3121660fec13a889c84871a3478c905d20be418c66e811707f603e437b84bf092a1d1c21783b719de163a11ac0cb00ea19d43389177046a3e8c73e8fbf05d634d211ac0cb00ea1ae433a85010ce21a3425f812b046a39ec74280f9092a124c0578613194e092c73f4235848645dc34684bf02560bac11a8cef070d08d6250868d000608d407c8495092602bc3098ca704960b2417389f713e2147c7e5424b8c82000c0d8836b26d234fc47242438d1a3ea47788fb1229a32447d38495022e0fec21784bf0dee33bc3a38f830ac20eda065c0750cea52ac0658d3120bd032ea5583951df63a1408b86f10dfa3f1c0d880cb1eb908d67d491771df63a147f58f8d062255fc37b82eb05ce1c5468293d0811f57ac839408d8ae60dac2e085c70b92203c586964a80eb)) (q (ReplayFast.packedGroup 6 0xb262e185d308a90a6e20f8623064d0a36a4b819f1939070e0e281c304f305fcaa740978512025a138c203055d098619b8fc684b309ec621423b88060fb2094d44b097d032e14495b2814f21944bb8373130d01ee2fe8bb8800319d427d8000802b0b4416b804d0bb20a6c14f8326800300040bf8671014e579c00a820b00f201ec34680cb0966069c9e58217025208d6aec8258825319c405395e70d1a032c25993cb042e000cb5d40cb800600040bf8671014e579ca88962d0c1a005410580f501fa019c64386670a0201ec3468d5b2402032c22885770bee0982065c0a7000205fc338962d0a02356c1f086670ab21a3403d8015041603d40e181190006579c03393c9042e00b40cc838c814f00040bf8015041603d407780fd00f247cc33385010ce201ec0018129046a032c11d80a684c312fc0e1812b249e264c4728358846b05fc10580ef00ce1a3411a84b30ad2190c001817f041601e498480fd01ea47cc053423582fe082c07e84bf09420982094c00102fe005410580ef01fa01e433385010ce21a3400183ad0962477c0608643261208d43098481101e10740944235802a00040bf84b10416000c1ab807b01ea12dc0e180fd046a59fc130c53b219508d60bf868d0cce0eb4060820b023203bc07e84b1075a030432184b7046a049e79c8e4d03b60e8a046cae30a3e2b7a03dc00102fe00541058c870cce023430980ef01fa06d409581ab036e1a34001836b00f61074a0184510902027c25893c9061223e203dc17f0416199c643836b0ce2184c077806700f201ec095868d024e493c25f818b91ca0d82093d3c906120c1c1a993091186027c0fe8c7700590236338808c81230b9c17189d8811b13ec000817f002a082c07780fd01be01e403d81b5025647cc0d581b706ae000c3338c87024e0dacb168261012258b41b59309011a09c2048c68d09e64f243e3936901220b8c0c54271a49e44ac06183ad0f3a0d92130d62d06d604ac3468261243e099c04693090c864f243e39369092e024416989e128a24a32130c23b059209c417387cf16c2166c1a18a06831729a45328a610ec6298a00ac00102fe1a3400182090316078435586ad0a6e14d433880150ab24bdcb8f95e72c5a124c48882cf04f2459c98083e7190e15dc1d380ab024e0d742e481891916029a093c1b51ab50056000817f031619c429785370d5a1aac0f381e10412071c1ab868d0a02321c24982f306660a340619147002a0d6cadb9192802b453c026800304c20b5c277829f117e02ac0168103025a3ae417581270de21bf479c8015214509868a782610aba085c32193c9096615dc1c3906a851b14d429b850107da079c0e3868d051a0b4496882d709de0e8c02685d9053e12dc0968326851b14040f081c700060eac1ad970506ba464c2e4828d2612291403595b1077e3282146c003051a12dc0d980a68757000c1d184b3096e04b40d980a7074b0ac4a9681fe87473ae40a28f3886430c8478d433380020d5c0c586ad0a6e14bc29a817f0ce2321c17985010412124c35581e709e6000c16782ef05ee0b6c035828109de17242ea85d9053e22fc199812d01860bac5658ac3158e1d8c56243999e5a0cfc8214365959a2b241b28aca85e714040f381e1041205fc00181b506d65c141cc829d05e60b5a1ccc2090926071c0fd800305de0984061828d0472487c13383a305a62454946428d85de0a344888d3f04e221ca179c2cf29ad062e33394ff0cce140427d86710d1a000c0c5860d2c5a0bcc1f383a70155062e000850107320e92048c18b01210e96104849321950e1e17582e3070e299a1ccc0010a02082424983990cce4d6c64381c706ae000c0db81ab036a54cc1b5970505e609842e893e706c2493c1d685c50747030c79081451d490e66333935b05dd0e1e80c90cd0ac242fa103c4b1040d0d962cd8d76814f373c8669019217e432483580e9014d0d5e1ab800109f64dea1abc671000207943468667241e172c6974349a1460e4c83540018cea0002193c02d117e0eaa121d6290c390006000824309aa05bc1934337872a428a193c00104861aac19384d502ea054c25284be864f1a341d680c1283e19c46674305a8e60e5c1d242b982ea33fa153c2a70572146a175d0a31d720c4480c42c9a16640b41888ece8497092c74242719d4a417c188900484cf17842f2969a84cb1784a3693d484973eec1888f8c848700040ba868d09f6199c90785cb2841062622a844f0162124a0a8c18902a108d626f80c2845b07340e88ede8427011c0218f4084234f7cadd420781560f22053c433014d07f61d680c12a4e4c120c4c0eb0425054610980e91b39046e0188033005e35c2089d5e709be4552076d73d2e6e1f3a065c5710aee03b440740c381863cc419c8f1281870cec19f9044817f0cec19f904680eb536c29b94ce8047008c03a40ad8a3a148c4e140ab8ab64942052c2e32df5023e4368df680eb325c6fe81db1db5000600186710a0219d43338075019602b400080bf014a0e5c90f842f011e1a341c98fb71926365c7df8d351cfa12cc32180a7148a3e12053c3fb0ac208b405540a5800619c433a8075015a000405f85010196023c05280a6817f09d4136827304ce405a052c6750ce2029406183fb0226540c07983991b963cd405f8e4882270e6485940ed8466) (ReplayFast.packedGroup 6 0x4cc401643538dc60d4a452c4472bc1227e18d8699ac321a62447d10d1ea61314879486da122150c7d74861aa223174ad04445ad32111468747f58c6612e23f2d6a72aad1f062a18d9c8b9b17347d444278842109c24543c38786122a332c6650c851cde25084ba871f1e841c1838e85ab317416a46cd8b9256c21e7c3f721c90e3e1c7899486bf1b342f440a18e6e02841e7835f0fe91d8e3e090fe86bf273c2e485c70b82450ca63819106be06fc0e08c5b02de119419794ab295a07ca1e7c8f101410ab677f8fdf098a3fba050c737079e2184a6389cf22861774050876316f62dcc5c18b5b143e2e34955851d082e0b9c3be875b0e521e0c21b969f0c3e15842dc82ac8ec721b43b187e514262dbc5a88b6b15a60b9c28e822120de490480d47e58ec61f9443ec51d082e4bac2fe8379161d1f961bc8b028ec72ddc5b48b53142a17f48d2919d1835028639b89cf0bba450c1e78861298e0dcc436887d0fca028428e8bc914862bb45fe8fca81430dcc43e84990fca14743b190d1087643240508c152186131479d81eb03811f965d18a2d17521f94572487d94962f845eb8af50fcb0b9c5fe82210fc921b699c81350946130499d88d890c331244e74813832614623e9c7d321910f3e1e787f58a7a1d8a3efc37116251d8e3b190d6879f1cdc1e787df16e60dc44dd47df86fe0dcc4c6451585563e1a1e7d4c7094214540c1930f0976047ca1b87df0fea26644e68975079e253a3fac20106e22e0c56d8a1f171a088417387e59f0e49047d247df875a193c1bf87df23a60dcc4ca47df8fce48cc1b989691322357449e47378d7610d639b90d886970d2c21a47d39f8e150c8634515894211f428a47c19fd2150c87d4797a6d61d9a248c49129091d8e7e6854321a51d1e1bc8b088e6f43542a18fd08607030418182af19691c6e060843318211c5e3f2872f0fce48cc11087159aba5b1418d46f99e863d642be8f16824f07640ed8ee681ef049c07b46e383a2074c6fc46d181820fec1f98d3a8d870124027847e8d2b0dc41b789608a23064c288466d86e60df44aa466b8d3a1a5434d463b8a3e12443ef869a85671f64159970a8c7334f448b463783f24e8c41e46238bf62c8a30ec615053a096416d461b8bc2468455045d79fea3d440e78e608b971784a9c8aa08b8b4a6c34e45ab8bfa17ec4e8458f85760afc717458d81e6540a2c3c39f07e60f622c1c6e7107915c636e84488ad704242b543279b3a0c9c7d4456f9876279a2b5c15d0fe915a62f096b08acf0104368414382b6050a28dc163113d14463fd8918834714bc0d1403b881a00ea283c6050b050e6e1cd8def03a2383227bc37506de25da0c3c37b030d13be330962487c73cac19d906481330f8c04c44e58b16247a089c11307d112fe299847e89631a449ab44ad81163022241c33b06723c5223ec53d0a8211c6213955688d7548c1d0890288d30b8c17389e288cb450c9e2445f921a555a22bd4310c39100e20e93e717f611421e2c1b925010eee07e929c807b00f4000935285e72edc20c8bda80eb1784a9c9708807b01d401e81ad000200f432c845705e50c7eb818fd085e700f432c807500021ac430981af080508ae195948a840f31742ed4101897e305c103403d8202000401e840d25ae4fd20c4c0e301ce35b2093c5230a3a2ac2080c127007a103432c8001020206220e1c4331b8906268fb96610d6214ac245849327c20f1c9db4101824e19dc01e840d0cb2000429b848b27be47dc3588c2722d60402008cf2b20820044757412788ca00f400086590cf6140c03a840d0d1a598435885110a56172c321848b09264f7c9f0941900ce0eec47741018b9e0f1c0c4403d80ea00f4000822a807b040401e86770cb20004b3086b10b8218548fa800100ea14ac8fb812705e6117a093c52b01ba4eec13c80790356097c06181268203196400080750d6217048fa81e103da47e40c882ef0202000c1b581c2807b01d4000803d045706c486741cb84563fb201ec3c5038a000432c867b00ea00f4b3086b10b961f1c2e091f506aa0c7c1b5403d807a000432c91f90a5e4a5c17791030666423a01ec465000219648fc852f0fa6140c01e81cb22051196000865900ea1ac42e083c523ea064422fc003138d0f1603a80010cb2000c13c807924d10e1e210933e86af117c84f407580ea0e1c5a183c480eb140429b8387000201d41ab8493219d117e820857d21090d5e0588209038101d628185010cb214dc22f849300ea12dc0dc845080eb04ac8fc868d0d624f9c0db807506ad117e32c80b1041206f422bc4b727c21ac2229c4531dca076c702445383b2075c6fb444d91a2147448744458a3a292207bca990a3e2a5201ec0f7231201ac01e442382a607c2204c06b05e9100e24590ce87c3173caab438780020e1c1d1c65923f20bba194c3290cf50e1e00083872baa0e8c1e2c659000259821c3c3a30cb200041c343a380025b5c245852f2206196400096d7091647e40e5c3a3211d03c607881cb1c12073c77543b7a73239021d5d6f3213d0e9e14293088397072c0e48dfa815b02b44d1851f133d0e8e169851d1aa50e1e58685cf0d610d962d4808286af50840f84235a82e08d21a9ceff03b6386219bc1d71eb50cce946851f05a50c9e1558f8c85e70674b1d42eb8846027a16bc3931f49))) (q (q (ReplayFast.packedGroup 6 0x2466173836d13f9231e173893f06ee27f245dc2e706f227f21d1c48b0746423c17182e724c2277a452c5450f161e1c3c187791796588a3e5c8c70f95226e1bc837306fa0dfc44d8b0290c32184a8882812c91226e1b389792b6e29c2198c157022a0cc2009c89b15ba24645cb864714b22e6448d88bb133a06445118013114a2a4a009d1cb0a6e2e440098b94923324645cc8a5986f22c5a48cc8a5152629645a8891906e2267252cc3672b6e22ec4ce49198d722462258c497096122966438b97114a2e5430082e3142f191c03a491b962e0db45a84919adae19648fc8a93172a122c17193f891fb59bc463c367291122ee1bb8b16914b2b7444dc0031729158632e856090d3147c95185089067196435c9660904b191c9b8913890470dfc1bc893a8f5b17fc3d64447948e00f45254441888e11042ab47e182c204149d647c787a631ca198d2dd28de0cc23a3c3730e8d0b8630082e08eb30b4caff4743952e354450b471b8bc617bc52c4719893e587a368c6530a0d00fe01f87e0840f00fc1034665807e1d62321c03f2cf518fe01f88a48c7b00fc33244b1807e12c231cc03f284118c601f8bfe8bb700fc5e842b7807e0ada2eac03f106511d601f84748ba700fc43445c3807e226a086c03f021916a601f96ce813700fc04d458d807e473225ac03f0969161601f9320812700fc04942cd807e0b3208cc03f0231159601f953e8ac300fc979455d807e507a2adc03f27a5156601f87c6821f00fc08744d9807e13622abc03f0bb5148601f8642892302d4230448f8bfa186a226c39f07b10cd63109684865b57ccb6343298f9a2ab2146d49705190c0e323864515c109c62c28bd884d7147441142239232473a0b4c51f0921025e0af8096829318442d4412b8a4246648e98621082e189c9a6850881db178c63440c182c2304a04bc269197d016e07f840d11f900fe06083ad0ba618f42e1803f01da016c4e7809708aa212c9c58d1d024b113428f8523118d025e04b803e81db052401f80ed01fa10342ea812b034e06cc249943f24da0ca2076c05b1a2d025e0d9812a80b700fc0da812a807f18fc04b812504e24e3c04b812504e20524076867106060134135804b02d24e4c111842f091e013c36880c1006a00fc025805b0d9e1c646998743018232cc2b08d2486070524095812501820eb4181848f2e1a0ca609688ba8607025c68b426b860609dc1358cc6860734241348cd684e304940a486310cea060433b828704e2528c18180ff25ca00ec0a380c1075a155c2ac8cc10c710c0e0a486751a9509c60928097066a04940a481810ecd088e02d80c10ab2156c27d82af2d2a34eca5f8302824b052407680970cea33e2076cd29012f03041d6812b04e204ac2ac855b029213ecb4a80ed0ba6025c247812504461ae41778c330a72351a111c14901da04ac04b84fb0372123c6a1871b1235025e076812b029205ec318809704460ca204bc0ed025605240bd8631012e0ca633d83290ecd025e0a485c323ea03b409581b902f6104404b8d570e3606bc2b291e1089a147c46342c98ca65552076c14901da03041d6812b04e21634565856484e306e41644125835e4782076caef024a03041d685590ab6052427d96950aae15746a586751946529c0958af70e36209413880ed065a08e2138c0c104e234ca48dc6bb007a2e9c466851f12362e6a57bc1b902552bbe0a486711a952bb62708154824b049464f4ad38c2e2d32565c06d00ce1252561c3fd2b1505a60b48c9302be319a0b4c15d02d231ba54cc0a52c0529be237848a94d3138c0b74a67917e12ea19bc53f28521502116c22d066e3bc24c9c0fd22b521ee1c384808b3b13ec01e428d851a0684016458f84d621ea002c0e50009158e2c79041058a39021ccc4ed065e12e219dc39906760ce478744838cba158a05fc0bf09063cca28dc51b0b3913f6a1984fc8b4f052c1a64289ab460a243d3459d8b3a264c0b08e6686cb169c1b24a6394c639fc0b38fc894c705ac0b18eba8a2b366428a8fa4948b09f48c040918122580225ec4bd22fa198a51ec0791855081ea2d82850be6081a51dc3751669090e17385e504861522514d18d0b6631e2513d0e7098a3d1a38bc6490e2d0b8617085ca93ef08ec4fb45bb893216ea50bca971451281616f8a3e9037195c40d49f7a3fe0fba4ecc9e315dd0a3e3438605051d16a612a85a92b711d660b9942088c70df467e428f87a6154424c922f08c61d643be80b5051e1e7c4ec82da93cf10c43be49e38be6278a3acc4190eb25b1a251c4a32661278e1e395b08863178c218450787a6141a4ecc23d0b091b361df86cc938f196ca2b42ff8cae0bfc3e248e1878e2382150c2a1060e086a0c5c641031526ee15f82c52079267eb4a91df1ab1264e28d859d1d0d24ce14395b2925713dc4aa836d12a5249609881350699160e0a2811706ea160c378491f86f60dc41bb8a6e813f0a8c04f491991d2146248bcc2528792436b6184ba920b24f41b6893a920333cc6128c8d092923e61418232866b18fcb29833491df01fc03b849291bb56ec9048289851219fa093c1271c0e075c6fc42eb8112022c6b6429f853e0baa16ad51105a921b643690968817102c52848d988520094ab242d785ae3ed2469c39720e9230e25694872a1921fe19d887e915707447ab46e3917e) (ReplayFast.packedGroup 6 0x30600b8fb301fa138c79584c522b6421204ac0171f6605fc008943d211d005e8478347212a103404a8dc5002e3dbc100909d277655147958e410182160c75740c1802e3dbc0d79074812b005c7b781b120e9005e00b80e3211e02547204017868e425400b8183096e41f484d82010022423c062909d081a11f4060803d252e33440e189a081830d1c84a8017030612dc83e84b321360304720808b04020044847909d018a54dc23e8f2b007a031c46184ad08b21c3429d86e10e7a54aca528dc4818f147c4e940c5a13642741a39095002e12dc83e80c11c82022c0088a2b0402130c26a84d11e5642140848141273a0e7c1f986ff0a3a4b1a060d08f012b0d1c84a840d2a8a427200bceaf020e4ebc37886e70e120d1c84a8201211e103484e95451c82022c19288528023004484a8017068e3eca008d08f002e0254720801118ca060404c4095812a3dbc0608f2b03d64272060c0951ede005c7d980b5026e07dc46981af1d5e293c8474095818202540c180b5002e33d40f882c52082026408586ef0ac259ca060c0950116071c757810701821bc43848324812b005c04a8183016a07c204ac0c5012a005c0c180b503ea0264534810b19ea1bbcb3984db0a41031600b8fb310a63abc37586f5275d01e619e8078812b025482080c506724192062c0171f66214c062813502f200441a640c58dd61bd4060c017041e3eca054c17916f9025600b8fb310a6071c375870100f23cac37a8183016a07d410780171f665c5c054407982ba4e1200bc1c709c63cac03c9041067e005c375870129c23abc02cc1b520e9005e0e384e31e5642740f381e11ede005c03c904100b2425472082c5011653b406280df08b24a748474059867e390416284c302c2131451090850e0a1c0c39086ed29da0164128908f0af6564a03cc04d0022244400b84e31e56030484a84c5210a10048474017a11e42740f38e41002e02540268078812b02540088910812b071c2718f2b213a07847b78109012a425403987030ea6079c720808b008600441f8840f080e100483e9085006a0e7c226800f0af60d5c106825c802f071c2718f2b213a07847b78109012a425403987030ea61bb437f86f303ce390404580430022005c1f8840f080e100483e9085006a0e7c226800f0af60d5c106825b056a20f41f18dc4802f427429980fd038e138c79581e11ede042404a909500e61bfc246842f002d02562718f2b213a079c720801102fe030484780fd01290306206908e812b0254041904105a20b1464d4079a0820b441628858802300441d58f6e8023030400880790102071c063842f078a0ecc7d983650366371425b845109260b6422c83b686cb0d0403e807900d6020427d846b133e0d9433d43c580220d041e28f2b09c602621e2c011212a031c2178341155a3ecc43f86dd0de611246e293e3078a3aba43fc0110212071c43f4aad8212071c00b887f8dfe21fa00bc6dd0de60f8c6e281f9002d0f8e0d993e31d5d031e063909c841f4ebc75740c7818201e404080c708ce423a00bc0171c81031e246908e81830ecc7d980c7213a00bc008908507663ecc1d58f6f09c63cac0848aad0e061bb4107834104c6079c72083e301c254340608459211e54a484a4aad89c63cac0e3887e876700440fd83b287570eac556420f841e138c556420f841e2ab600883b386820262107c20f1ede0eae0f0909c841f005c7208f2b085e00440e3810910fe1bfc36e81f9018f2ab46e2401783ce4272008d08f002202049fa906505060a2c00894ab075641f400b909f00f2020403e88b92082116424a842f018e42141cf83b32a15031e03c915b2139005e84f83fb211e52ac83e4011a0ca031c7d98dc50506403c0198079010201f445c9041041e0a2c13181c7002e39040088ae11e5500460e3826300f2020403e88b905160a0c8079041041e00cc0638fb31b8a005c72080e7213e0574008909529f21c0c5108f6f03da4272008c15d026e3714073828b213e01e4040807d1172410414182630022403c0198045096e41f41fd917f0d9e1c0c3888a21044a3dbc0d78c8095c307bc84e401781ce4104022909f010e0b14a8986eb0e3a4dcc126833f0af60d5c7958017212a05acb4840c780f2020403e88b920820a0c0e38ae103be06a40d58e411b8a32040634ae180f2020403e88b920823dbc83a81b5036e3abc6e28089213a138c79581e71c8203842a64a9389c63cac084810515263dba271cae102e233d40a7937b213a138c2ae4ae183ca427256ec40f14a10f9e040826307ce0e7465d4aad836e41d254bc4592a192a4e0d38eae94b3119c9804a4f8402562472088d30362160c6e24a2b82ba058c79592dd1d5d22be14588ae944b067422f4a23a9ce527433f4a2182120cfc09f454d83b60cfc2a69512941f3d24858833d20a5277e717833d1bf5267630995d52e2259b248dc04b24e9246696d9610866f0cdcace48c78c8a5c2245dc3c725e90e8e344829305ce15d2069c91903060b9c17189df117628b446382dd074614dc06996652c4e293c0fa80812aed0e8e17382e313be22ec51688c72c56004c51083a31456099cb738c2f1449246617382e313be22ec51688c72c56004c30a82dd1232283c0d1918f2322289405a8a21093217fc20c850f0efa1d9423043a385ce22ec51686b90745)) (q (ReplayFast.packedGroup 6 0x1ae401c40658f6a5a7a01cc03904d206dc0324269801600e41b28049009e116409b89130bf60b0425f88ff073215b413442c186ca2152134c5e3009e0134024969f2c460b74569886e80cb00e4033804f009a012403585fd05ee2b4c69f8e372076226cb4f87b5225246948f282c510c646dc42c403980ca00e447388c1105617f460d87b522521944444403980ca02dc13483731136019c00c806b05ee02cc2ff804d009200e441483670f9656dc4188d3f104203b471b82c1207500e6026804900960b9c7908e37207636ec07080870a9a41ac01c8ea484d3019c03588d505ee211413482e7117a0d9c83542698d1210542f185ff00ce01ac17b8845170e0a4c173826880cb02dc033804f009201ac2fa91430d4a0bdc1d985ff00ca1a241b9884505ce1794149907f19ca38dcaed845b2b5d0196033806b05ee071c027804b00ca20a417385cd20fe421c79081b5098a32f475243b391ce0dcc4534399836e226c46a41b78092013c4079143016e578c0db81b12d010bd6005892d0d765c7c4938399121e0eac40c8ceb0a6a238c47d841908f6194c28382f511a10eae03480670092012c0e3820b011d0e6603480670092012c297820b011e20621b2c52d016d0d5e0258efa85eb166ca27891c8467510c4904137809e013447389290c1e4d3a005c2f5026e0124027847f009608cc47183571002212c0058365114e067446d851f0bad0d960258049009e11fc400800b003600641a781a50ff6235c444813d1e910d5e024804f08fe08cc09b88e305ea132c46b8357009e012c28f91ad030652d48e287852b7a07ec99a854686af311446d423385ea08cc1ab83650b3a013c87480491cb6012c7a484e921f6058426288eb2d46064c7bd4365988a242a1abd71f009e212440688110ff644cc403423385ea04dc1b2823321f60004027804b06ae23da119c13705ea0d940278137009613cc274823311f50d96027804b1e92130c1b2803d108243a21b2d0ff0a3e24b21abc6612a0d0bd609b86ba8467147c87f4137826e0124027847f04661ae44734233809e013435c823305ea24a482990e907a615f447f91050ce2246a17ac65b0f1d08ce498806700d621bc17a82e3211507ce47b87fb121504de09b835700d20134025806b03e60d345074137803a007c036836910b604d409b924f272107ce41d8233009243fc35380b7038e012c44692910fc63d243bc81451d9a04d43d788790832523c28e81831136308c0f9423386ca0dcc00e806b061a08cc413888506ce04e480e822111290d96186806900d60d0c1a690b086af0124027847f1056019c03588df05ee0b9c845405980ce01ac15a82e300b10d1e0ce9532865f149c98e86610d1e13ec2ac84eb0cc6157448c87ab261d0c9687c8737261e54dc9808a2686272374436430f8b3a196435c867c85d7196435c867885b30bbc55e8010853f2814554426999ca56ba103c41d0006081a12ec049009e1b0c2948aca84a3178c20b8c7c840f487c10382448487147c2dd42318942000490084bb0916069c3b1420f8eca10c43e486b283ef080439b9537026207dc77d820b034e03bc22941f796e204f458841e1834e1cda0c0c5ff048505062fd95ef237504763be87e7105e1422047c11d03a2023a09bd143298e0f22049d2dd266d01c6049807081bf037c2f885f509f64cdc098812d0cba053c0a040df893e06040f080df0a7e07dc27d933710761a2c32e810f036a15840dc813708ee119c1ef84e108f211cc2ab8219004600b403882ef0cda2af42e641f789f6037c0f0853f25ea07dc8a181c11996037c0f0853f25ea07dc0e093370262450ca63832f139e171c2e0953b090107de8a194c7065e273c23294ab101d078633081c38d72200a0c4c37706da26520c0c18106ce573a0c0c63506ce450ca63814381724b7427d8141893e0e6206fc49f0a321a2c2e780de826f4b7427640df968644d424f865d0ac213ec41d80b925ea4b7408784ed08be45f43d582172b71031e3be87e722910316994937b0cc21572060c615241d025e0688095815e0a7a002c1db0009002603580091c96393c04b80c11c3a08040608e1d040a0252060c0091c960134717804b1bf6019c8a881c7067e393c0258dfb036a05146f4409789a637a204ac04b1bf6057401880091c96013c72a804d1c5e012c6fd806900d60d3418686cb109a1bdc262858f1cbe19dc7324017a51a0042004c04d009637ec4ef8009012a025c00b8de8812f04d404a804d0096277c4394095803a01ac18680970012012c6fd815f062237a472781b5037206bc70e8d6d1c1203c473182eb0ad64e7437f851d0ae10026026804b1c5e09a46fd815f009e395461e8c4109ba131426484c71cbe025418680c11bd212dc7288e6307e60314713830f06261f147278789037235b400481890a95031600e806b0465030604a830d003a01ac18880978466389a04ac04d0096277c4398dfb1c5e025c39a86f30d9604d46f4405985ea004200bd3770285004600b8fb309c6016404a909d046203bc008820b00fe55148474095a13a025400b8fb309c63cac00881a703523abc6e2815b02461bdc37080c11c8207e4847842f122d0306ac4908e812b005c5498fb280b3025484a909d00b20304847405980b23abc00b8fb3012a425427187e11e55016600b80591f65) (q (ReplayFast.packedGroup 6 0xf161db8a850cba0ecc0888a870a3e14745478a810d1657b48a1849f0172158427d89dd05de29740da82f918b60b9c95f83ad15120ac41108795072a3e0a1dbc1c315222a348d287e70f06070c5488a8d0bfa591c4ee43ab85ce0d5a0e1c1c3123e31144aa41c3950e2a3432c81c31506556cb198833151e147c001836b05de57e44ee41c3951a19641d58a85093220240e143ab875614d41d9c91f12a9070e0e18a8e87572a3432c94ff2db22a0c54788090c4a126463d8abf15090ea6218878a8737226c5d4439982e250f21b2c1cb26b50d5e1778010869b0ff4875434b82ea097219ec21d07210bd6b44850c85e30b8c00842e182d61dca004c00914490a36004828c80b7002402d42d18012299a162c00911c1062e004818a8447002411142c180121b8a153c0090695028600480a08537002414d42a5801210fa134c0090bb50976004888a848f00241f242438012091a01dc009007508ce0048524841700243b84207801223c20f9c00911d9072e00488e8836f0024472413b80120ea209bc009119d049600487b28187002446540b780122322059c0091189020e004841e80db002445f402d801200b2035c009010501a62a18e1680cf1f046eb4059a96a143420b8012809f195c059404d8092321c4c240498d26184c907852b12fe14c44be8985009224ec17387a90fa247143d885b70b95012e27a82030a8d012628f80490a5625fa024c5230a3e25e498e897e803f0dbc1b68a72803b17f422b401b9e2e413c26290568033177cb57400b81be11f2004c0190012002c033806d0d4a17d424a400980121a9c005804d009201ac35d95bb00220b4469f883905be219a00cc00906f20dcc442400980162b2c00f80190012002c00d801d263a244a00ec01d0a3e24d4af68931110221144f18232803f002c5658009003e244c05b8019009e0124025841d126244fc437883b11fe12647a890f1098a229200fc0b7255a006600580090036019c00c801d00da1254249841d08da016449a868b0bea155c352801f0549016600489310af6178402c921f12424424b574059801224c400e806b00da16bc00189e28037019c0368c0b026d0026004800b00d2019c027801b00320124025806d092609742c98537034a007c10580230fee0dbc3fe4009801201ac0e58067001601b424982f104ba14dc02780490b2601a4025820b0d7201641cd8819108e1fdc40a82e10fe50166034806704164a3469f82430eb100e6826833d214d007e026804900d656ec1684009803e5c7c346800b00ce01ac0368009016e184c8e88495252e249c49688fb007a081c48e85af0b36030a004c83b0012002c033806d00b2123400992170a6e148c01c880680b31964004971f0d1a002c033806b00da124c47b8613040e00f496440098016019c027804900da04940048593092500260258f53009e43cc26285450f0e1de402c859d00920024033806d092633ac485881503aa52d2092c00b00ce01b428f81250b3a124c90b852b1215049628f800b00d2013c02581251e863d3c2a197191e0a04ecb8f800b00d2019c036848d03e658d4a1e41258a3e1a4c005806700da06dc262910f024a124a0f9c90707a6236a092d71f0d1a013c026806b00da184c2958125120e47bc48582070b5d06de0058069009e012c877854321ea3f8c05b813b8a6e50f205bc00b00ce01b42494059809e012c44740398092002c034804b287a04ea00fc0391261002e0058059003e0124033804d00d60bdc00882d11a7d00e6033806b05ee21141738010803f007c4968039016e242c94b88cd0a3a440a05bc1930d41007e498801b0032007400f80b72b8e00e431d890b25f62a2c466403980d2019c01c8814816f1b0c0db8533016d06de361893111ee193c05b852d1216147c24c93130fa21ea441c405980160162061c04f009a012c87b91ef098a1be202cc1b700b20dd444c405980b2072c0618d3f002106de02c81cb0cb21ac42e883ab0fee030c0db966f002d072e1ea89470b19016602c81cb03e609a40db83710fed06de32c86b10c26215cb8f88632c7a0ebc42c81b710b909a60e5805906de07ceb8f88510d6619649a986b10c26229c1bd87fd0a5e58f445681b7115101660e581f310a2016445b41f3839632141b7886a8397019c026804900d60bdc16840c380ce102201cc20b0092012c0e5400b80721a4c35d800b009e0124b8f80c30a0a14bc2c9852703e600f403480670416013c1d588111002201c1e990e51fb6150c19241f380d2019c105971f009e006c00c801d003e012449195c7102a07cc10083d306ae076c70a40c380161ab401c806900ce030c10582691216090e28f824284d301a4033820b0d26013c024804b1076000c29d8269090204941ea83530ff21ffc3fb864710e909a6027804910f614ea121c04900960d4c40a40c380165c7c01c806900d614d467580c3069a090c0018923121606dc47b42438006237a0dbc3d30c0a106428f8c312d8d030e67580c31132223444488171121030e026804b018502ce9ea864705f6090a01cc2f50d7200e449882c11262007c00e8019003609a4ae380b7038e019c024806b119a0bdc41c80b3054e242c3e581b6854f181c342851d018e350472c90891bb20a9caef42698092013c407826912610b062fa82698d4a06de1b988b68073) (ReplayFast.packedGroup 6 0x71c68f965f288a01e622c83dd1a21011e2aa8553257901160238d190a9e154c0228c1880bb4df424280ee80ab00dc02a8c70808f01142a9854f008e348c1fd83b480ab07240e78c7f185a562468f40478ce2349a022c035006e31c43a487410e761c8437386fb008a325402383f100c20fe41fd83f31a3234546918d1100aa337c02e8c5300f203cc07c8c2d181a073c41e954b056a0af422c84e51991017637e803718e2010c2aa8553020a017435e81c7039e02142148c2c80f300dc63885550aa205ec1058a5119ee5c54664405d806e31c4a7086cb068619dc67b4055808e0fec6918d1507f2346439d86fb006e31c402981f302f64efc6294047808a32543a086fd006e31c40238d1901ea04dc629817b028e03ac02e805519be34546648c7f00b601e467b4147806a1cec0238d19006e31c4021805300c6051c0818cde828f00dc638804300a61cec01a806304c6011c68c813718a605ec12e8d14826f1cec37d803718e2014c9df410384e609d467b86771a4503d601b81d118e103be262858680ab039c0d68c0c808f01140a38c94808b1cec37d803718e2011408b8c52808b1d0401a803718e2010c2aa85530366069c6068c7f0112042435e40379a3e01140b880371a1a15440f28aed26f620dc68884c31a320fd4226950101dd011601b8d0d006a15542a98c95008a071c0238c531a3e07bc0f58c2d18fe0104071808b020e5a2435f86e906de53b2023c0371a1a154c2a8854f02de130c68f84d509c2346468883f92ad9011664a92dd18a600dc6868551008a34641fc80ef1a3e1d0439d874d0df64ebcad58c7f0206470466684c3089a344201bc0371a29011641b8d1e806f00dc68c817517ee059401b81371a3100de01b8cdf008a0e5c64a4045880e00dc66f80530aaa154c0b88909017603f41318c7f008e4dec99492dd098600840818c530062015467b82a51172348c66483fd008a03d461680e5011646d207ac55508521c8c688405598a600842a8854f00aa348c1428add1962332418893c7056a0af406a8c2c80ab314c63f80f50f4a1bcc9f14047817631fc1318171006e337c2aa855103c630b407282bf031a1bac38e8751049a332413e840b19ee03d469140378aaa154468a840701fe00dc67b8055192a05c448481f3059e098c6918cc9008e346407a87a30db20ce4127404782e22fdc023816582a6159469340559a2a00dc67b816502de314c0a38d1906960ae4131828118fe015465841659a2a011c0b1cd19028f150c68d404782ea0d2c0f982630502348c0238cb0806f0a1c01b413789aa347a02ac1dd026d011e01985510a9e015402381950ea900de20380ff006d04de2aa854f0622089a07ac5510a9e09dc1fe85a081df154c2a783b480bf09ec09b404789ae3444023805300aa0fdc3ab405d81d6345466f827b04b901562a985510986135c68883f707b1014e0298c9502ba31c40b18c53021605ac68c805f0aa615442a7816f2772130c25b8d112ada3432029c053017631c40ad81a718a5014e0298cf702da05940af8d1918a631c46028d1e80a731fc1918c5302b631c40b38d19020e0154029805d02b215542a98453181a03d422d87a30db21af40458c2d03c603bc0a38cc888b719dc691805f00ba15442a785a088a731fc1918c5302ce346433b8d23020e0154029805f00ba15542a985510a9e022435f87a50b410c8e02b805500a605642aa85530366346c60680890646114c63881610212116c68c44538366303496e81c703c630b43b38b7d19be32c41558d86864706cc606808900ae0154029805d0aaa154c19184530e1e1c4c35e86df0212117c638865d02dd114e2aa854f061a0cac229445f97ee06cc68d8c0d011254ac25a8d0c88b71af436d952b096e343222bc1a718fd114e1138cb0828f15542a8824d056a0354010921c81df078c077827d283a22cc0a3937b293a2914a2f44498f324c5a21fc419093221a220fc36d162910261e3884e866b1f643f3833523a50ea61d491c287cb4bd48be919a87c7166c28343df85de2e2413d94d6851b17cc118419f833e0a321e4d5db07921ed21eac9750442253a1e4c68708321eb216cc6bb05b1003e00794dc878b190c9a092dd27d101a60348e56876f1294184852087670eac3e74231883a174a0fbc41d22d6155a080c0c124c207dc08086b91715040608092610d7207dc5bc851d04622dc4b158531132e2d941008181143908c60fb851d0bc64984355861504d64aac100877d132e33ac5b28431051e1aca0fbc42f0462122c997823103ee0ecc5b7962b076e26521d9c3b32c56149c1db898b131e17fc3c887b72c8e24f21d9c1f716ba17fc1db898d185e2da43c887b72c8e284a118c52303ee33ac060852b0a6226345b4820fa3861e443c341f783ee148c2f581010efe0ecc4c741f78c2a33ac32c8c2f03ee1dfc5af41f78a461dfc9618b77041e1f62080c4a10d1a10bc32c81f70d721a8cb5e86a1255e06bc080873683ef10bc1e282310a4e31144cb920109162e2c01e81f684631854a9986b50d7208c45c543c5a40231141e2898b06ee2c121e2c5230bd61a742e287d909e61d6c315930e876f148c2f583b384021ce20e1c51f0cd5031e54683b3076e2a140638111150d031e0e18a91078a0edc54283b313ba0bbc17385e5212e14cc54195d3018d))))) (q (q (q (ReplayFast.packedGroup 6 0xd92030c691076d017e27d946880bb197427f807f029612a202dc08304d1015e280850300d501560cc802c807705fc21e4035817600d201cc0cf0c6a090c33d4037822a137a01ac35b06124ca2019c14f02aa12ac08a85c2800b433c86d800521aa021c0198993218900ce00290d501023cf426283f500661dbc75e4005a19e00d401981bf287e071c20680fd02fe01ac0408f3d00663af40ad803700b622e41538b7d0022413480f800500aa393a01bc0811e7a00cc75e90a7090e49741408078806b00dc01a84c301023cf40198ebd2a9232f201bc035098600cc75e80811e7a32f4040831f2b12436a01ad0db006a03f413c403581023cf40198ebd1fa2090402d80110cee437401b83fb21820fdc01c4033807603d401d90cf01fa05dcaa380811e7a042401a80570066430202bd0cf00c6020479e84b721aa4df486d803994b24312019c03b03663744044802f21b200d40408f3d0212433c07e806302ee010c21980390dbe436c02b90d5081a01ac030803304c60abc09f80e70da5015e867803b0366374486c843301fa018c0bb80811e7a010c0b0937d07f24314200846700d601841f340398866433c031803b01023cf4a9581f900ae03a4727813f20ea00e486a90db26fa079c46c90c48073433c01d80811e7a103402d805f007100d6867803b0dfe1b7401a90d5081a12dc86090d903663744044808b2a5500d60408f3d02c20174727807321820fe43838775219e00d4200956f218900d60408f3d02c20174727807321820fe401a87030076433c07e8177008601ac06b826322fd035e01d80d70117018486d4073a19e101caa290da80bb00ec02e80e101ad017604580811e7a058438186ed0dfe042401d90cf01fa05dc02194ed056a01cc83a81f321ba53e480f828100d6101c20090c1218a00d41cf805d0b1e1afc2bd904d041a096a039c0811e7a0584376803b219e03f40bb950f209a2b7486e83fd04ea08dc06b40638076069c86d80811e7a3de408480ef00c64304261803b02ee03ac86281b31ba2022403981c701c501ce86c90d501023cf403986ff219e1b7420080612a5503ae7bc808101de018c860839f1e7a042486a84c3007606cc86c8dd101d610cc03994c1062903be03190c1007613e486c90db09a243140d381b31ef23744044843300c203bca954063896e436c0318dd121aa130c01d8103219e03d420380811e7a058408480730dfe1b74aa290d91c9e31acb514103807603ac07ac1a71ef103ae0e3803b02ee020479e80e383aa54ec7274063836600ee01d90db010e435425b90c1219e03e403183fb07e6437416190c480c7021c86a817b00763f4486780f9081a01ac13184b7218200d486d80e301023cf40ae80430da6018c375873b01d610bc0dd83b1218a0e74a9240eb810e43547e890cf081a436c071803b01023cf49e281ad294a393c54b8f7881cf03ac86240e381c6433c727846f01cd00ee7e890d90076150c86a403ba1b605ec25b90c121b2433c6e8843303823f44ac48e4f03f21b7c3a281bb218a1344ac9865b0076234a075c0811e7a12dc86083fb21ba45c433b803881cf34ac07580e701c641d46e88e4f278a533c221844b0599020604090da81af06cc6e840818102433c0f2839881033f4406b808121a9035e06b8d2b048219bc33240ef8dbe1d140dd40d789aa10d2043cfd10103150c86c407987260042019c15902be056c03590a71d7a0a0c019406181c2433caa28e4e80ab071c0ef8f79067e288438f87768067407c13e904d051643740408125002200cc131807d034e06cc7bc8dd1190203a437286df0e26089486080551e7a12dc56190d480ab042c15d814f181e078c727405386564bba023c40f091201aa022c5f3078e524c90f841d08aa476407c840f00d6140c5aa403784ea03ac44e400f9a2a051c62980451a3203d40238055192a003c60681a901de31fa007c0451a32051c6298d15008e015464a80fd00c203d401b8c71020a04dc02180530aaa154c2a88117001e1bc404280870e9a30b4214807901ad01860e38047806e31c40a38c53020a011468c80f500e61bfc01b8c71028e4f6c629404580c2011c61680451a1a207c68a40619a2a011c616846f1a3d011e0b38d1102c6303401b8c71028e314c08281371a2a011468680430aaa154c2a880e1010e1b1435f87210e9e040c22c804707ba05941eb8055027a348c0308c95049e05fc07e840b1991040e2a98555006e31c40a38c53020a04dc0218163181a021c35f86ff0dd21af40b38d111a2a014c0b5816d0f7a538441e83cd056a159c11f8cc9289a32c4081826f19be016c67b416d9a2a00dc6388137028e314c0828163181a010c2a98555010e1b0436f8055192a08a4a94416b806e31c40a38c53020a04dc0218163181a021c0708d15008e01541dd8c9482cf34540228d0d0742549468f41658aa615441fb83d682c7345402294ab1a19051e0228d0d096e346468d81470a8632520a3c147181a115c07a8137008a343468a8407006e31c402185550aa6042404486bf0dfe01cc0ea8d1f2a8a30b20a3cd1b0a8606cc64a40f5898634540228d0d006e03d46384137808a3434018802f18a630340d98c95096e058a07ac4c51a3e296468840ef806e31c402180530aaa04240188553001e022c61681230de21d340428551197a) (ReplayFast.packedGroup 6 0x64c3e5864f23a61f9c3b2818911361f24359865b07c210c2005c16d0f96002c1b98379160906ce0b680a71516226a0c7c111014d062654580a682db002c0c487cb02da2d9c1b68b2882db05b405381930fca0da4250881302221f2c0c4818f03532d2c0cbc36d1719063e2b785cf031e2b6c50f8b7316260d0c5c387b90f6a1cbc3af87ef0f922e0c4f986b2831f173c209836d0d1217fc5988acf141a0e8c14981090b7e27cc5a3416d814e2a2c3e58189058e05b20c4cc45014d05f6984855882eb1ae4b5e40a782ea321c053417586ce1f2c35180a682b706243d040a790ca029c1bf87de801748040ad96750f96002c0ba896906fe2b6a0bac15b2cea1f2c001817482b74804b3a87cb001605f4001815a82fb59d41b889d507061e82005c00b2cea1f2c0be818f071e27520c7c17d0f9659d4005837102eb2e340b5c3790f41002e900967502d6063c1b9894f05260bf43e5830d001605d40c1835f1399063e1b8816a830f0db4506417d8d7226720b5c7cb2cea05ac23187cb018e0b8c17780110d72061c4cc416b82d61f2c0be8a1f0d7214ac95a417dacea1f2c0be8865162505ae88f967502d6179417387cb06fe063c4c6416bacea1f2c0b5893c82b7056c4ba837115b5007e00f80c706ea2c120cac747195d063693883eb051624920b7c36706e6031c1bc837306fe059417385e5031a0da45608649032a2c1c1238b052bb600743dc862902dd06562f2818f8c9e00720c6c6a7014d05fe03d9141170501ee1b68c8702120a4c122931b008a487c10e807b0b320e44a1d91aa80cb17eca6f806482fb1ae418682e70022445c3b3830e82f70424a6384fb093e02e497a8b85035e0f1c3b18d0703e905de32e868b0b4a05dc8ca84d909a2085447c89c682ef16942ca95112329050e32e9141028505d62f889cf23ea1a2c00584a1032e06bc39b86670ce20e948ca416f893e05ba070c245077a03820b8c3ad254105be110874b0e5e1c520b6c89b16b505ae1bb89fa81ff03fc11995972329059e069801082cb0de4084416385de1d64008415f85de0bc20adc37302b504a61bc812917c905760c78095819a02520adc37f12d1056632987c6829f147c07240fd91563fea035c40f01fa01aa0a5c5ff2c8d051e00189ee827f0404063413d954a2adc20c83d31862523a09bc615231d04a60c887a0824b0b5c1cb905a8243074c0e68e00823b1d64946877f0101045eaed925b2d61037e29980de8217038c023c047257101c630b807082132cf401dc1091682321c0848b41022e0484599852b1642042c4c0803b0cbe183459f811d1632148c1d4411d82422ccc0858981285e0472090c10b130208040908b3f0f3a2452090c11702122d040908b210a622cac0858981040209aca3a8b1882431164282810b130204245a0803b0c1a045c29d8c87024a2cfa085c1091682042c59f86b915460eca085c11702122d0429a8b2b19d62c842978817166500ee08b810916822cec2fd803b19d614bc29a8b2116662cac01e83d30832117436887610b321de4175810b2d8d00ee4c0810916821964090803b040204a4a1193b7026e4744595803d02aa3f8c457867c826f51047f6412987d604245a08659007a19e201dc121007647cc3ea80108243260408b810916821ab435c8b3f0f3a0804092803d02421ce428f852316662c640f08b42824326040848b410d722cfc10081170d5a0494595803d1676048428f852316662c642958b430e6e2c844fb81af07a63f12092c1091682556ca3b8b2116660dec1b8920314f22c2c9ac8ac8824326040848b4104021ae43ce8739167d045e0848b4126a6045c35c8b3e822f04245a0811716420484024411782122d0432c81171666147c9ad8a790c161f3a090c6590241045e0848b410cb2045c4c0812186f64d6c53c411d86e22c2a08bc109168230bc0d18a7906de2c2a085c51f167d04260848373161504262fe8109167e1f3c08582e70f6a5a7c8a08b18821717f4894837f13020dcc585810b1666596c354864f1655042e89485fd06fe26041b98b0b06fa29e414e91c5234a2cac0858b2108325b8c31386210c9619342878b3b030605249b4864109f659bc3e78b3f28f2166433f8115924a12ea085d129234a2cac1bf898106e62c2c1be8a79048e13c48c882592d9504261b98b0b0212042c599819d08e1042e08583731616064428f810926925c143e78ac922721f4406b91291656479459d82472929042e1bf898082132c840848b33149a489a084cb2106e62c2c353819d0212042c58c8a8b066d042e29192a92cf21f643ed8b2b0eca1b24991965b130104263238ac9286e128409a95570a0204a2082c36103620d62018c15b0061040e4dd8e2d057638f2018c04300620482054c32b015103d6299866281cb178420c85ff0ad2576cb63846108ba15142a4827501ca0fdc17040ef8b3217ec32a40eb882e1474b0e811c8017002ca9940e786da2c92071d21f078e17cc95c8455081e4fd2034c0691cb10386a88809a81af193c24c93130fa21a742d885b325d5033e21082c50a064b0200bc2ef002d03161b580048137165c20285908117022c072870a811738cc0748d66807705f401d40878d120bfa040c469053d0126675804880ff107431f4071813601c2026cceb009901e634680c480e70fd41a640638c66)) (q (ReplayFast.packedGroup 6 0x1ee504800b141a282c8d287e30d8e03ac291851f13fa280c1c4942f13f501260058a0b14022824050804900f6280c32c84990a3e33ac01e868d01d61f448e294b52526060c0c289fd13f6190c01d9369024e034405940eb8016282c257814680f728240508ceb00f503160c980c50a2e27fa062c00b14164a443f387e90eb61b242508a8b13fa148c2f581712ad102864ff80c50141037e001801c818b000c0058a0b018a148c28f89fd1516280a062c00b141627bc32381c70bc21a7c3ec87832bb60b8c01d962f185e5b9c50140a1801627fc505893b01421f6c364800313de480c501807b0a4e129c95896f713f902860a3800b1276282c32392032552280c4fe964100f724ec01e920100f650bc1b889fa80f7002c5008a0b091627f429183248077002c4ed860114160b8c0018a1713dd007600580c4803307b416d401780161aec00b400b990e00641b9800b1046002c1be837913b659c44fd40198016006452180a1030e287a005c019003a321c005800318022f3a005c019003a321c0948135032a0b9c2f284fb25ea0eb432e80b9093e0a4c344800b06e200ec57a897500f617d48a183c7170a06bc0dc8af90a9e0f2457480df0626578a03dc2e70bca2b9420b851d00ca10dc57e875d2d2e1efc5c38ae880771a2c2b082f906e20b9c2f284fb25ea0eb405c811f05261a2407f836d00f600eca6384fb093e002c5c28143167202e40d780eb02f6037c31180ed163d03ae4d280eb13a104d6094836d166104a60058129178a2dcc1b39141179e004c173851d23d904a60058c01093e1a2c27d80b90ac24bd408f82f9075a028456d8b7b171a179417380ff1706531c95f8b8516b6050c20b851d0d6610dc2fd875d0f7e5a7a050c139014103ae20b8064803b007400c80eb026a02e4083c379165903ae00e80190d4e002c0758bc3020e2dbc1b388fd228214f41cd851d21ad041e1c18b2c81d71a9c005868b0172158427d811f05f24bd41d680eb06ce06d408383c7028618241b98b7715ae2d5c8f2872d0251050e60f817709161d8a094c51d0bde105c34285510c0647943f387e30eb61e4c3bc82a912ca4a4a083c36709f64bd41d6868b0ac20be405c811f06e62b5c0b280ff844219244c140eb8d16197424f94c722860ac4050837300162ddc56b816516ae088428e901a814323f40a1401d803a00641b9837f06f225dc09c814312f9007600c8003003a0dcc47e8379158100761b988fd06f22c1c1bc85e500161a2c2b084fb18b60eb458480eb1606450c1e3837d0312059200cc0a1061a00740948c8701fe006495584170a3a1c6c3be91c50eb61e0c3c281070f9e2fac17396470a8a588c21b861f0bf613cc55a83ad0b322f9c3fa84c10cfe05249774107803a04a400c92ab0ef6321c05084990d0e206c50681290d0e4aac3bd849910361df45a582e70375006600e80a1190e03fc09484990d0e00645d18a2d024a2c7a00cc01d0142321c07f812909321a1c8a081a9020e192400c8a1f162604962a78124820f05fc3e74019803a321c0c3801d0252028464380ff093245040d480190cb60bf40bf82e704420a4c1b885e907b6497c1b687270e4a16641a083450e961cbc3b491370cfe357418d835109e6051408394130999006617e84990d0e00641b68b46803357a43dc8019288605fa00cc0190f9d03fe18684c302ea450c0058409008a487c1e382450a72038c2d692f90ec6173c07f944101e621b416a8abc82eb05d4163813916b505d609484170a3a1c6c955877d02ea04e40d4419586da2d2a0bac7290eb60c3463684370b7217e42fd83ad13e6295419e857882df0a4c1e440a1832a007426181b309e605bc1b4813502ea216c050890d032e071cb76416f8252130c64381bf03f602841b3816e836706cc10081c70252130c0058c870a7a06fc1b48003175214745a58331291906fe1358ae4836704a40d9851d190e06fa0d9c12921da130c0d981bf832e2b920d9c1750d7206cc4b88ceb1546122c04882ef211106ce01e910c832f000cad389d50b922d2cb7e8196832b57b400e9475228205be56d836d159d04a6094800b22824a5c35c8194825304a4005816f03661ae45f08a4b173a2f5c11082e70c9206ec398938d167106ee394878324ee16e4b4f41b382de002c35c818f97c2000c57a416f801605bc551816282df04a400596bd15ea002c5eb8a4b061a08845f082e7002247ac920902e825317c409491f50d72002c6564129825204e40058b7b16a61ae408081628253002c94b81390d722dea00ec01d06e604e4094818f113504a609c931b243e0114359859923ca2db43f38a110f0621dc5b1411788c2117408b8588803b0dcc0b7818f06ce273c2ee801d082e147450c8128803b002c00e81b306fa2aba0d9c3672b6e05aa00ec3670c9e002c00e875905ce56dc50183771289063e327800b10fa28542f78b7705ce00720b7c89b0bea45044e7816506f22c3c1bc91a50fce1e0c00c86b306fa05bc4fd4123820e49540914189a88605bc35941258cae04920b6d06d072e3f22092c6490c5d029e16b83950249002e0b6800b031e1f2c0538379160d029e1b9816c801705b41b981b302da002c0c492910fce1d943e58a1b0c0e029c0c994670f920f2c359865b09421f942ac91b306d20be45bf871715ad06260b6800b014e) (q (ReplayFast.packedGroup 6 0x21b42d787191232098c3ac80810a3e0a9a039d31d241e185432c94ff01ba17e4346811927fe060c25e809d23fa4f6447793df020a00f412f87a1020604f40394105897a4d9c06e931d058621b204ec5cf0b82113c98e85d10b8245f49f3809d034a0a6c1838104840f0dd41bc89ec83871e043ee81c2836b067402f4023a22e1dac01984830196008a077d2dd0975017e077893f00be250c0da92630f9e487c98d80450b3225244a087cd2452081a0dac94b0fa24714103894101de24fc02287cf0c8a153c0da894f031a017c4a184990d06000c49c86d7007508161028548840f017c4a181b5129e063428f96c681df017c4a181b5129e1dfc0c6405f80be17844a5405f929606d44a7818d0fe21fb428f869d0fb21f443ed87650f3e1e0c8e286c900be03944a0405f893e252c0da894f0d1a14c4275805f09f6198c2b082b700762524b0883cb01dd06d61bc803a831b043c0c680b7120a06761bb803a816f067405b418d988a043e01d8377128a0dd44f2962b021e27c4323818d00761f5c1bb89450e5e0aa408f86a7088e06d41b68a14836b06440c584ba831b5c24523408d8a46023205cc18d0171043e0018a468187147c10740bf8a3e1de436396db245d02be2cc946d2551024614181b702c60bbc0088081053e024204fc2210e961cbc9b08d5d0fde0c6c13b83fb0da9024e3bc86c70385021628f895c80f34a643468659241e01e43d081df010a51dc32180930a46027a049c6590f421a340428559005202fc04984f3015e25c4180815a815f077c32392ff013f2684a17815a8127085c25084bb286e043c00484de810b077c29d89c1093e13ec99b851f2672047c4b886472c360aa203cc079094219642ac859d0d1a000c25d810f010a081c1c682190615021625084bb035e146405b85d9085a137c16240798b3a483c32c868d0a76130c2b0849f00f20b1c1a7858500c20c1c06184bb058212e40498085054602bc0cc809f08820d740da82cd072e17343b580cb2c210b367ae8fe51df60584696939b125d0b1e00184bb071a043c160821989be0864162d1e3125501e6245800300f2061c48282e720d6445c8f9876704c101e6346920f0a76158432c8061093e167494c80790cfe246425d86ef2b720f9203cc48b093e1964339807923361eac25c40798d1a16a403c807d00ee0bdc18242bd800625aa09ec13d155101ce15e89c08093012403990fc824304847ad812103b238320e9c1d31c750b0e54c82630eb2147c1a942bd87162aba0e8cf3703a23f0215cc6470c8a2b52157c2af16050ac62cc8196855f05941bc8b5a82cb2d5c00182b116a605942f08ad127aa1f643c182af131230bcb1180c68563000c0b2851f1142228c56893d50fb21f443ed87650f06471436480e5169e33ac4c482af86ee2c0a0cbc67f005219e20c7d44f01e905260c78a4b195e065c15787d70e5e191c59c82fb06864e343f7821d17ae065c5f093d50fb21e0c52582e70c8e0c3459c837515660ddc4e2819126d205245ee85fb2e261664b06969f173905262d28149014249aa157d139032d0aa617d8318854f3d44999910a854b29c41be8b1e853f191ca4241c9948e147c09441b784c60d5a0c4c1a716c62dbc5bb86450bce51f20bbc19502ee07540e4847b031104760db917a8017002c3a14029805219d4a1b400b80160472141c00b05b10a06005844484f3002c17940f7801603da139c00b0665099e005826683fb002c0fe408d80160232056c00b015909be00595dc84d3002c4b1426380164a3212ec00b24f1096e0058b44849f002c588424d80162cda121c00b165d09060058ab0847f002c55c4237801629b2119c00b137108a60058aaa844f002c5b2422580162eba111c00b1359086e0058984842b002c5b8420d80162b620fcc00b138507d60058b7883e7002c57f41ef8016275a0f5c00b14f9078e0058b2683c3002c4cb41df8016274a0eec00b154d07560058bcc839f002c5a441cd80162fa20e4c00b177506fe0058aba8377002c5df41b980162eaa0d9c00b17e906a60058a5a834f002c5c5419b80162eca0cbc00b17c506560058bde8313002c5f7418780160daa0c2c00b159905fe005897282fb002c579417b80162e4a0bbc00b174d05d600589a282e3002c58e416980162b8a0b2c00b16b1051e00589ea828b002c52441438016290209cc00b146d04d6005894c8257002c50e41298016295a093c00b0bed04460058bd481ff002c4e540f580162e02068c0e9244900a6005802901a20daa075cb7d2ab2086a068c6690ab201841838008816f02dcb82822306c210ac21680c5861200b203dc78d24e500a633a930f19e619d439b86690ab21284050807b040e1a3c33a8673021e3114900832f260203140cd81a701a2512c28986ad00520a6c10c84410fa5034603d86750ce6583424587d2818b2d0caab95270b8e15ca050c00b0d7501ee141866902f901261fe83ce807701ec0248a09014253f401d407b81a227ec506807b071224ea03dc07b140203140888a0281a301ec50080c514060344b2d893a81a30dfc50640c5941a208c504800b141a282c28f807b140204ac19a869713fa1e7c4ff8533093e011407a805f02120f2c3dd8a0680f7002c5068a0b00f6280c28f8169226227fc3228a090f9e04ac02289fc80f701ec49d80c51419) (ReplayFast.packedGroup 6 0x5b9c32285ed01621f3a036c06d020e2f3a036c01901d21dfc00c80e90a3e01b432280d71752011c5f5406d8142006428280e90a3e44c45d48047000a444c29c806d171a0d8c1418b0110c240d2036c0e9003244c434d87d70142355424c80871695006600c80b702b600640679675151631140508379091603a497d8ba8803303e44e080ef1786033c0828b7701fe33ac5d880f30fb21e7c00c8aaf0b3e2f64306934901a900660828b7701f2270407f80f30fb21e7c6758bb10cb203bc5e1829d0182185406a85852bfa068400c806d047a095c13840d581f2270407f80f30fae1cbc3ec876519d62ec40778bc3019e2bc417d8343148e1fbc5e9804701aa2e6c3e48bd8820b0db406740f986ee033a077c0cf01de03e41bb89c081f303bc07c80ff97c20de406740f981de033cb158375155d03be9d480ee819f033c59a40f381d2498c9628bd3008e2e6a067c7a1188a03a4b3a8a8b01424bf2058c0472695020eaad807880af1434a5a84191759011e90f804501fe020c1228285008e0f1c06785cf0842240c26084110ce2015c058845107861cfc07981c5037a0b5407c8191030d03e629d86af0121033e02280e2808f033c20e8245243e0a14098804681c3197c30680e0819f487c067931b01fe166407c8a4714a628d451f81c9065903e607c82450106487c1d380cf263603fc2cc80e9020a2bac5788afb15ce106426785510f9a18144b8879b03224da42da8a6a820b03a42f680f9048a487c0419511074e033c98d811f01fe0874323810506821a6418e4105a7d6047c2cc8119021a14e430480e90c8e17b489c905921ea1f643e885810afe1e7c894930b020a2f3a086c6910cb204345d2411981d2191c2f686910c7a44e424b87d70e5e0c6c17d8b2528a22cd2085c0e9175a51445e1410581d204145de82c9176904163e6929117e103e698d808301fe487c2cc80e901f21acc56b8b6f14362d8c3e68647089103e6067931b023e020c07f921f0b32091410e80e90d0603e42f68293020a2bac5788afb15ce154430287cd08324772082c5ed023e091410e864705fa227a07cc0e913ea294c51a8a3f0c8e0bf418d920d0f99020e122822f243e0a141e385f3020a50ac26084a501064ae422a80f900ad0416122822f243e0a1409781330106042a07fc4fb117503a607481df06ee073a077c0a1017103a607481cf01fe0284b1580ee81ff03a40e7963d06f206ca074c1cf01d203be1ba81be81d303a41bb81df06f206cc0d181950d0e075424c8129269207cc09281cd03225c14675861505da035402d817681d30db40d340d58b4a46ccae593012a2215da05fd68b23824da2040c49f0cc613ecb72402b8cb24b4a00dc65923f20d5c00d80b90cb247e4040401b8036196406a83af23ee02e43588613047600f4279802b017e47e407480ef07a6413c51d824902b2147c0e740ef86ea2c92074d66b267a19ea06ac0d526a602e432c966103961ac42e7930681ab02e401e80bf06de0dec4ca402ba3ee02e400d803d017e19648fc82ef00220b7c529401b8056196433e80bf017247e48fb868d112e199417780110576006a068c1e726f100ae05f80b90cb21ac430991f923ee53dc1f783ed27d600ac34095c927ae158a05fc0bf0cb247e405c80d1007a47dc33c859901aa0eac4f440d58da228a43e640bf8cb247e405f86b10c26007a05fc0b70172034401e86590d62184c2fc91f923ee03542f080bf153e03a430c80930f6d03a62cc93fa817f4c442f085690f721edc8c680bf0651035611f81dd0482106498886d081a31964358861323f247dc55b8aa501aa034405b80c681ab06fc557851f02b24d8c19640d18cb247e49a9852f0d29008601080d481531264092405382d214740be404384420422020c51f0bda5b9c3058a748063081c01d402f86c628f2003c1c5008203bc05380a91b323e9477a85151f0e00ec1368005067e19cc33a8f991f9e05b40b083fd008603a401786cf0e2205e413e955900a60c340188f87000e0342018c30d01d20aac1728f8700620cac73f40dd81ba07ba020c0a701de3e9407f80051b3219cc33a8fcf02da0ff408280411c2207a40e0404184ea03a401780411b0e0afc41e82e705561bac7c387510da6168c531855f0455041607780a719320ada07fcc9902e6071c2d440ef872e001405386752a5e05b206ec26903be03740ba85e30c2a041432c80ff00f25934119803d03f202b420b92ab0efa1d6c21b83ad0972130462d818b035e4b3206ec0dd0466077c08c809d23a214c407741198c2a116403c40ef8002127c07784ea81ff1854a7e807881bb03740fc84a101ba07e430a966d00f1018e0318b1a81bb130c28280ff02fe19649ad853b01ba086a082c1e106da086a07fc00303bd037624c8687026a04941b680ff051a078204ec223013a26ac05789a7023226bc0828541110e4c74291899a815f26ac04e8223027a02bc293931d0182266c4ac852310e902be4d589af0bfa04f411189ab0bc2027406e865d09f650bc0cb80af133504f6082811992f60dd40818958820b26ac04e82231352147cb4287d1225226bc328897a813b26ac04e82228207185403c40dd93160db44bd409d8c8e0af2039d20f00e606b49f393e10cb253fc9ef920f0c2a4f648fe8073263a1a3408c93ff096e12d41e083c722fa)))) (q (q (ReplayFast.packedGroup 6 0x374026804b0d06147c0309359136226f44b780490962049201fc02119d600b4a7e8613017e006401e8025018219649ac8061007e0126b828097058100fe030829d046217ccae2842f0d2206ac1aa81af0362066428d84c102360b041e0807f07a20a8403384032516094cb21821303ee17340a8804905d209d488d86cf064e139c064402d804233ac01986a700a609a428f837714ed008601f802d038e00642ce802500360bbc29d807303162e14010403f818200fc02ac01b0a7500b601986a7005a014e04280dc805b00642ce84a3033e00b40c8818b170900fe30a80c1053a00fc1ef81e7026d00fe01680190b3a064401f9369026e0334059402d80360064012859d0066196434882ef04e600b40ee8147048217fc20c85cd029623bc3da81910c721d7c24881f0805b00cc00c851f153e0d8c2ff8a1714c900a601986a7003200b40d180dd0052148c0818956805b00cc3488053015a03dc30a829d05da0644b82803f26d204dc066802c80a7006c35380190052015402b805305ce034c518877f145d015e00c86a7005201542458267003600cc1a7813903ba066c0bd822505ce185424c826b032210ec101803f26d23dac051830500de1bbc0918ea480ab006c00c859d0cb2014c16e82e701a601541318191028a050c30a806f2e0a4aac4f38a2280ab00640878aa108721f643e887db0eca1e0c8e286c92d8e20b4072405389160644844803f803600642ce82ef222e0bb4afe93690ed6054cb088035819607c2014c04b01ba027417385ff0b95006e35380192ab600d401f805500360b74177964f004602b404e85ff00a5008e012869100460d542b0402385de57f4011401b80aa00d4aad80190036593c09b80b500520b9c069804b036a0a0409c91c30bfe01ea014c035007e556c24580190b3a173200dc055007e556c01a848b00660104182801b005203dc8444055aab601b201fccb9004900d60128cb9004a02f401a955b09de01e4012836300465c1432c80352ab613bc03c8019004a16740109369026e01bc3209395144606f412a92dd09a613b42c59610804301041168021024100d630a82ef0c1a1744aad80190b3a1964348803506c21904184803f22f213b429a86ad0baa4ca404c403f8b9e17048b1917d27c24fd4ae840358c2a0bbc0128363003216740d581b103221fac0208a3d10da1ab404c402b859645c4ac3402580564b34184803f292e0154a4b802b259a1854184829d0d220094016c02d0032167462d83bf05820ee40fe402b85de00fc01581c7008208047d28035103a3c6c0ed8e32807f00acaec82ef038e080401f80418032098c17381b4807f0d742e885c9038e1a447b38fa503ae076401a803f1be500aea4b8033003200ac02080572bb20d741ad82ef0ba20a8c184805b04720164277803d058101664a880a5126e338c4af40578cb200aca4b80190b3a128c030805480831964020402b8cb200ac020c11d0b0900aea4b80330d2200ac02b95d906ba1e5c47c85c90ba20a8c51e89010c62010467580d91eee41ac6e78a33181e393202bc02b147a240400d8675032245443e94041a2a2001a015d4970032015c245804100b201d4aec82ef20d630a4978802a80eb122c05d826080b3015c02080190676016413d827f064200ac0c89283014d00aeaec802b06b6029429a803d2c210106019807503460644aec802b14e607ac53b803b0a6a010203ac10312a50166a4b9181046a064403c40578cb21a9c00c8ceb29fe14c4b26804d01ba02b49a18aa106761f448e2805700fa309411a818300b225bc1a190a280af00640268ceb0cb253fc2989343007a012c173832123e647ac3e940538b960372019c01905c60dec02940218042556c06d8077006500860aa815700ee0082029c0190006020402980570032180404386ad068e01d42e586470a3e25ba043c01900f20dd40264053834600649a481912e0a180403a85cb0c8e191428f89d900a5020635380dd034633ac9a4808106ea078a040c0190c020204343841906ea061401d82910bca0504076857504b605c4084959b01c102061ba824c80bf000c00c4057856a057c00c4053811a014a025c05f0269006600c81c706ee1e82023c2fb0fdd0066023804b00ae33ac040806d00320dbc5874019808e012c02b8ceb00da00641b68b628033011c025805719d601b404080b106de22d4458801880db14d4036408199d614d4b158a7b06da031c036d6370c1a020200cc0e90032106428f94510d3a127424d87d90fa258248e2829505320bd202bc04700ae02849384057808e13ec24f80a107d60a2c08a404b808e03a400c804b015e18ec4ea87a1010618541ba89608097556c0b589d4808f012c023899506da1e82023c04b136e02c43d080e90032147c24c86830efe1a744d087d70fa2011c8e289c90a16206c0c1883512e1012e074808700da19641a780190a0a33ac28f81c30e6602c434e87d90fa21d6c8e280570306062c2c2804b11ea23cc5d68b2d147e042c57582fb0686189424e849b10e20c5c5e3821f008e5a2400980892245012e07480190a3e1a743e891c501261e1c02587b12dce106c5928a3515ce048c17d8343104902c607480b11499021e0438b6f06da2cb2043c06d19d6006428280e90efe021c0c48165008e2dfa043c06d19d6039c0748019087e) (ReplayFast.packedGroup 6 0x44004802b055e011c0129349163e28b41ba8a9b003256dc0508030808f00440048377163d00ae008834f005e0062008c01900160abc008801386e20092008c00b055e33ac20f8c450022011cb8487db0d921f4489b91c50fae1cbc3ec87830eca071c00582af000617fc2f0801314fe0dbc17e8a9501ee014c20c9347040a00aa023c00b055e191c001801386de297a008c5e1185e004431286470006514456f4011ae121f643c185e101a6576a004c0190d4e028400886a70142011c00480510bc217f402493592616013432791170ece004a008c2ef00210146001830280130024016c37f00490026023804926920644b8286a700a2015417680a10012013416e802d0b32123c0188280805b0644b8293492b2a4da414e857318ee17042e3802d10be0334b6487a680ab1a9c1bc82a480a30644b829349033e1b341ae404d8d4e02840b340119aa60042025c377004901261b982ae808f0de40b84013a4e2004a021d3df00d501061238258807b009402180190016010402f803d06e22c245609203160900f600c800b00be01040218659004a011c01e80490212065c2cc85a50c4600eca3c864706e22b02024c8c7001601243ec87830bc219641588618809317fc1b88b04808f010c1974045923e0092021d20100820064005955b004a010c061851f06e2070c5508b07055e1cac3e88499238a14242de803b008a000c173810924ee2b02021c02506e22c22020c02500160dc4127403f825a0b4201cc5ff0eca1e0c981403582c24df41fa84c50ed900ce00080a080630b9c0089117003a002c1d58767006206440d781ab004a48841bf837701fa07444418acf072a570cac4824a8063445c3b3801d053a00cc1b082ed006100ce00e91170ece1a4401987c3004a00d434084fb02aa47cc0784035804a445cae080fb01e249c40aa4033804a445c02880390b52032c0784031a22e49c4028803902a600d2017c0a101bd00a65af836f153d009600c802900160284012805f0052002c01789750c8e4f543eb872f130e4e3410e87d90f06012c1ea82e7139a00441229117134a1d9c60185ab2d3d00be012805f005e191c1bc8966805f0094014800b014217f42f0970911261f448948651017225f2014c0250bc2017c01489690c8e00bc4cc80a10bfa224c4c6802507d61664132402f8052196427b80c70c2a012c35b802909ee04fc157802500be25a49ea87d1238a1f643c187290c8e178417395db013a14ac298898f131a147c3d885bd0b6e0e4493b9479043a583c4c8402b8406045a014c04b00520dcc1b6898680530064001834f0b3a19641738187005641bc836854320d63e948fe964d005100ae88b88dd23e61f4a014c0250a3e02b4405896f008a4f5415989bc804b086c1bc80dc80470284002402182fa0d0c126401b801600c400c800b01420eaa005c00b05de0a7406086150016445c00d83df2c560bb401081910845008600d829d0182002c00c859d03da032c96a93690ed6584200dc00b222e18548f9801b0046020a00dc00b0032167432c801b1266008200dc0190066006c00582dd016e00942ce911723d647cc0148659051200fc2e380c10a760a7430a82db04f600ac17b802f0cfd00fe348864126d20554060853b053a185435385d308ea04ec16d935904ae03aca19859900d2023c06e80ad0c3637642fd8637136a1dfc4df4029816e030429d800b222e006c00c859d0cb21a442c28767004200a409385d300e21094290802d860e0312014c6590d2207fc4e3861c8043032c33f400b816e0084016801900160b9c0ce400b8016008406080550042009400c859d0182006c09b8a6f0c2a01bc14e86590d2211d423c8028805b009400c859d0016030400d813714de1854037829d0cb21a4403c804b08ea11e41738029824e46cc511970503561732010c033003603dc0058041211200cc00d80f70016010448b8fad004208044ae40218036002c48b80190042167443640218036002c48b8fad091629bc0e9803e8017006c0198ceb0346122c01080f70016440c35690fe8017068c019801b004203dc675848b09de002c84440218036071c67580c1026e079c014401b805a006c0c882ed2e0a00642ce80950581006e016861526b2018c01086a70032006c06e80790106012c5508231009a1f5c3e887db0be61cbc8e286c9040a010c0c18047296a142c40289b312da1894316849d013d011e4b789bd0686011a021c02d0c2a00642ce801b00f24da418480488037006c016861526b20064012859d0182018c14e8021070e02fc2c685f32b8a015c0d5853b06a611e410083771f220ab456280430075015e016936906120304031853b00321674024402da85e00b2029c5e1122900b601080330d4e0064016805303ba09040a3826303021794aed82010f6e03743bc806d2d8e08a2029c0190bc200b4019802115421f643c180570082014c1bb95db14e5015e00c8aa10fb21e0c2f080332692006c02b82d313c25b9c23440578bc2576c54f8a9d14e6013c530405380320104aed809c805b00cc675802d12ba00fe0198ceb12a61a9c06e8019004a556c1b1895b009e2542016cceb04d233ac177803300421a4400c804115421f448e2837714ee556c53a94b503ae0f147924021a85e19643538019004233ac01694fd0462009401e85f3007e)) (q (ReplayFast.packedGroup 5 0x3d200fc01f00430db40f1401f8bfe0db40c2803b0746042200ec01300020074006401b800258ac00d801d86da07aa00dc0010016004429a868d000608341279353068600cc27585610cc6128c0a692f52dbe00dc1ff83e92bce183433984412161005e11382150d66194c1f1818f0da1004e1ba8012802b0ad4000801680270ad400080170002002c1b7824e80030054b8487db0d921f4489491c50fb21e0c3b280130002007c2f095db05ce00ec3288149108620fc0a74015802600542f0862528a100563238001003e05240018379158d004e000801f0026028401180150c8e000c01889f0802b0004050801f0026058c00f800100260524b8487d12252194400080230142007c00981490e8e4d64018803a8027004c2f0851f0d3a1f4489480010046028400a83632d9600c401d865113f228e4027919109e201045214015800200ba006c01b018d001e050801c8003000c005818700021964675800704221f4c1048b892b820a1c33f4007804a00040028021001233ac01c86ad000e0034013906b20da41bc2a184a31f4a559c0f3873f080e0052006c5e105ce06341cb8914800f007c01e803900020084004800319d6007c83680070bb241bc005851f01c600a40c685ff2a9a52641b782b8800f41ac00286ad19d61a342f081c70882156c83380071b6a0fe40fd80d11326079439c808b20d23c6c00680348073196400f935b007a41c2012c0010cb2000c675801f2c5614d49ff805d004a00e4835803d80260b4a01cd3df0b4e5aa2012c349014e1cfc021840109f9000600080048043148c675842f0916000c00581872191007e62280a11516064c00f9557084e440a00fc5230011004e28f801300062a843ec8783030e008c2f08021004a33ac00f96e708d2576a012c013008900860018013030e147c02280230a6a435a009c0030a0a002c050809124e20fac27d849f19e628f410584ba8023004c0048011188a00941bd813e80270044622801280230044126836d03e900460088021042a0db412140218012105c2f18021008e07ac955851d0c2a1df432c803d19d6078c147803904b5011e004802106da04fa010c0090bc646f49554011808e0044012837700410046008955b091619843468535220e42c43398003093e13ac33180ab19e605340894049882a105c0cd4047ac560024080836d00790086127838503d50046008824f0d1200f4675962b0012178cacd826f03c607ac12d8415052e0192008c3430012012cb15853519d6122c00880030686083401082371a8a0942008d62b0a2208341c082368013004400481b900160abc1b68170805700941bb803c8023) (q (ReplayFast.packedGroup 3 0x510c0a2400980260004004801b803606ec000801300160084113401b8002004c0124009802600742098c4708320024011814880130004009801d0826311c20c80490012002c32f81f506de090400d815d003e47e2011c0010826311c011402586f2078a009cceb000202840db8ceb014233ac00180010026037a011c3790499007e30880330cb6128c04d8257007e0b0200ec01d001e005e01780a100060004009d5b7006200ec1bc81a8801f004c00d8001001600446228003003e005c0008187001e0db40f1824d00760b9c2f2816e803f000400580110026006c622825d00064c6c00f812b042a07d4106824f0152) (ReplayFast.packedGroup 2 0x6400180010059000e0018005000200aa002c0070002002c00480a1000a06d2004c00b014206a4002c0310009000600080130036003c0048011002a0032008c009002d003e00480a1069e037a004c0090026000c000800b00223114007841304f21064071817d0222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33155 : (runProg 6 (evenMask 217) (s33155,get4 s33155 0) p33155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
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
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h40 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33155 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4080,Z7501,(R u1 Z8 1)⟩,⟨(R u48 (R u32 Z768 32) 48),(R (R Z5093 u86 86) u91 91),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u68 Z1851 68),Z5970,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2810 53),Z6920,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4312,Z7668,(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),Z5223,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2026,Z6266,Z2026,Z2026⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7074,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z384,Z4626,(R (R Z7838 u40 40) u110 110),Z384⟩,⟨(R u121 Z1268 121),(R Z5414 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6512 u40 40),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3425,(R Z7199 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z592 68),(R Z4960 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u31 Z1564 31),Z5575,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2633,Z6753,Z2633,Z2633⟩,⟨Z3741,Z7398,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4124 u86 86),(R Z7540 u40 40),(R u65 Z28 65)⟩,⟨Z882,(R Z5127 u86 86),Z882,Z882⟩,⟨(R u117 Z1905 117),Z6034,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2914 57),(R Z6953 u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z228,Z4373,(R Z7689 u30 30),Z228⟩,⟨(R u117 Z1067 117),Z5262,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6330,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3205 u110 110) u122 122),Z7110,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R Z461 u14 14),Z4692,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1316,(R Z5458 u91 91),Z1316,Z1316⟩,⟨Z2356,(R (R Z6558 u30 30) u47 47),Z2356,Z2356⟩,⟨Z3505,(R Z7232 u40 40),Z3505,Z3505⟩⟩,⟨⟨Z639,(R Z4998 u120 120),Z639,Z639⟩,⟨(R u65 Z1689 65),Z5696,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2690 u60 60),(R Z6790 u47 47),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3791,Z7421,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4186 u86 86),(R Z7577 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z924,(R Z5163 u86 86),Z924,Z924⟩,⟨Z1951,(R Z6099 u64 64),Z1951,Z1951⟩,⟨(R u121 Z2944 121),(R Z6981 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z304,Z4472,(R (R Z7747 u30 30) u64 64),Z304⟩,⟨Z1141,(R Z5313 u91 91),Z1141,Z1141⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6398 u64 64),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3321,(R Z7151 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z515,(R Z4910 u86 86),Z515,Z515⟩,⟨Z1394,(R Z5498 u91 91),Z1394,Z1394⟩,⟨(R Z2452 u112 112),(R (R Z6657 u40 40) u110 110),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3632,(R Z7272 u40 40),Z3632,Z3632⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5032 u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u106 Z1749 106),Z5790,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2737 117),(R Z6826 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3832,(R Z7443 u64 64),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4232,(R Z7639 u110 110),(R u4 Z157 4)⟩,⟨(R Z969 u91 91),Z5197,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6164,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u121 Z3037 121),(R (R Z7031 u47 47) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4546,(R (R Z7807 u40 40) u64 64),(R u4 Z335 4)⟩,⟨Z1186,Z5357,Z1186,Z1186⟩,⟨Z2233,(R Z6454 u30 30),Z2233,Z2233⟩,⟨Z3376,Z7177,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z555 4),(R Z4933 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1499 u95 95),Z5537,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2576,Z6716,Z2576,Z2576⟩,⟨Z3682,(R Z7306 u64 64),Z3682,Z3682⟩⟩,⟨⟨Z735,(R Z5062 u86 86),Z735,Z735⟩,⟨Z1803,(R Z5834 u120 120),Z1803,Z1803⟩,⟨(R u53 Z2755 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3881,Z7472,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4090,(R Z7508 u110 110),(R u1 Z14 1)⟩,⟨(R u78 Z786 78),(R (R (R Z5098 u86 86) u91 91) u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u68 Z1859 68),Z5982,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2821 53),(R Z6931 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4328 u91 91),(R (R Z7674 u40 40) u110 110),(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),Z5229,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2060,(R Z6290 u64 64),Z2060,Z2060⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7080,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4634 u120 120),(R (R Z7842 u40 40) u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5423 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2316 u47 47),Z6526,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3441,(R Z7212 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R Z620 u14 14),Z4967,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u31 Z1569 31),Z5580,(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2648,(R Z6763 u64 64),Z2648,Z2648⟩,⟨Z3760,Z7403,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4136 u86 86),(R Z7552 u40 40),(R u65 Z32 65)⟩,⟨Z889,(R (R Z5134 u86 86) u120 120),Z889,Z889⟩,⟨(R u117 Z1913 117),Z6054,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2922 57),Z6959,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z253 u14 14),Z4388,(R Z7706 u40 40),(R Z253 u14 14)⟩,⟨Z1082,(R Z5281 u120 120),Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z6346 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7114 u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4708,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1326,(R Z5463 u91 91),Z1326,Z1326⟩,⟨Z2440,(R (R Z6566 u30 30) u64 64),Z2440,Z2440⟩,⟨Z3531,Z7236,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z680 78),Z5004,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1703 65),(R Z5704 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2701 124),(R Z6800 u40 40),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3797,(R Z7428 u40 40),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4192,Z7586,(R u68 (R u65 Z115 65) 68)⟩,⟨Z935,(R Z5170 u86 86),Z935,Z935⟩,⟨Z1963,Z6110,Z1963,Z1963⟩,⟨(R u57 Z2955 57),Z6990,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z316,Z4496,(R (R (R Z7755 u30 30) u40 40) u110 110),Z316⟩,⟨Z1158,(R Z5321 u91 91),Z1158,Z1158⟩,⟨Z2209,(R Z6409 u30 30),Z2209,Z2209⟩,⟨Z3337,(R Z7158 u40 40),Z3337,Z3337⟩⟩,⟨⟨Z523,(R Z4916 u86 86),Z523,Z523⟩,⟨(R u124 Z1435 124),(R (R Z5504 u91 91) u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R Z6666 u40 40),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,⟨Z3639,(R (R Z7280 u40 40) u47 47),Z3639,Z3639⟩⟩,⟨⟨Z706,(R Z5043 u120 120),Z706,Z706⟩,⟨Z1761,Z5806,Z1761,Z1761⟩,⟨(R u117 Z2741 117),(R Z6833 u40 40),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3854,(R Z7448 u30 30),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4246,(R Z7645 u30 30),(R u68 Z161 68)⟩,⟨(R u4 Z978 4),Z5203,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2009,Z6178,Z2009,Z2009⟩,⟨(R u124 Z3085 124),Z7041,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z346 4),Z4590,(R (R Z7820 u40 40) u47 47),(R u4 Z346 4)⟩,⟨(R u32 Z1200 32),Z5372,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2237,(R Z6471 u40 40),Z2237,Z2237⟩,⟨Z3384,Z7186,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z563 4),Z4938,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1545 78),Z5551,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2585,(R Z6725 u40 40),Z2585,Z2585⟩,⟨Z3719,Z7335,Z3719,Z3719⟩⟩,⟨⟨Z742,(R Z5068 u86 86),Z742,Z742⟩,⟨Z1814,(R Z5858 u120 120),Z1814,Z1814⟩,⟨(R u53 Z2760 53),(R Z6900 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3885,(R (R Z7476 u40 40) u47 47),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,(R Z7512 u30 30),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z5104 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),(R Z6006 u40 40),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2845 117),(R Z6936 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4340 u91 91),(R Z7679 u47 47),(R u65 Z207 65)⟩,⟨(R u53 Z1027 53),Z5234,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6302,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7089 u40 40),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4646,(R Z7848 u64 64),(R u65 Z422 65)⟩,⟨Z1302,(R Z5429 u91 91),Z1302,Z1302⟩,⟨Z2334,(R Z6541 u30 30),Z2334,Z2334⟩,⟨Z3489,Z7220,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z628 78),Z4973,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u31 Z1573 31),Z5654,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨Z2661,Z6768,Z2661,Z2661⟩,⟨Z3776,(R Z7407 u110 110),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4160 u86 86),(R Z7560 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z905,(R Z5140 u86 86),Z905,Z905⟩,⟨Z1933,(R Z6077 u40 40),Z1933,Z1933⟩,⟨(R u121 Z2936 121),Z6971,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4405 u120 120),(R (R Z7720 u40 40) u47 47),(R u78 Z269 78)⟩,⟨(R Z1100 u30 30),Z5290,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 Z2164 106),(R Z6361 u30 30),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3259 u95 95),Z7120,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4720 u120 120),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1337 u122 122),(R Z5480 u91 91),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2444,(R Z6626 u64 64),Z2444,Z2444⟩,⟨Z3568,(R Z7242 u40 40),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z686 78),Z5021,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1734 u42 42),(R Z5728 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2721 53),Z6816,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3806,Z7432,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4200,(R (R Z7619 u40 40) u110 110),(R u4 Z144 4)⟩,⟨Z942,(R Z5182 u86 86),Z942,Z942⟩,⟨(R Z1972 u110 110),Z6126,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3012 57),(R Z7015 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z323,Z4508,(R (R Z7759 u30 30) u110 110),Z323⟩,⟨(R Z1176 u95 95),Z5328,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2220,(R Z6426 u40 40),Z2220,Z2220⟩,⟨Z3352,(R (R Z7162 u40 40) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z541,Z4921,Z541,Z541⟩,⟨(R Z1472 u30 30),Z5523,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6686 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3645,(R (R Z7287 u47 47) u110 110),Z3645,Z3645⟩⟩,⟨⟨(R u31 Z711 31),Z5050,(R u31 Z711 31),(R u31 Z711 31)⟩,⟨Z1779,Z5823,Z1779,Z1779⟩,⟨(R u117 Z2745 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3873,(R (R Z7452 u30 30) u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4254 u91 91),(R (R Z7649 u30 30) u47 47),(R u68 Z165 68)⟩,⟨(R u4 Z986 4),(R Z5210 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2013,(R Z6193 u30 30),Z2013,Z2013⟩,⟨(R u124 Z3095 124),Z7051,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4604,(R (R Z7827 u47 47) u110 110),(R u68 Z366 68)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5393 u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2241,Z6486,Z2241,Z2241⟩,⟨Z3412,Z7190,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z577 68),(R Z4948 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u31 Z1556 31) 32),Z5557,(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩,⟨(R Z2607 u122 122),Z6734,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3727,(R Z7347 u40 40),Z3727,Z3727⟩⟩,⟨⟨(R Z752 u95 95),(R Z5080 u86 86),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1818,(R Z5865 u120 120),Z1818,Z1818⟩,⟨(R u117 Z2784 117),Z6906,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨(R Z4051 u86 86),Z7481,(R Z4051 u86 86),(R Z4051 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R (R Z7525 u30 30) u40 40),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z5110 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1885 53),Z6022,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6942 u110 110),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4356 u91 91) u120 120),(R Z7683 u110 110),(R u65 Z214 65)⟩,⟨(R u53 Z1039 53),Z5256,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u57 Z2095 57),(R Z6312 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7101 u40 40),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4678 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1311 u30 30),(R Z5448 u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2346 u110 110),(R Z6549 u30 30),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3498,Z7227,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z633 78),Z4978,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1623 32),Z5679,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2666,(R Z6783 u30 30),Z2666,Z2666⟩,⟨Z3784,(R Z7413 u30 30),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4176 u86 86) u120 120),(R Z7568 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z915 u86 86),(R Z5147 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1946 u40 40),(R Z6090 u47 47),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u121 Z2940 121),Z6977,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z295,Z4416,(R (R Z7729 u64 64) u110 110),Z295⟩,⟨Z1132,Z5305,Z1132,Z1132⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6378 u40 40),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u124 Z3291 124),(R (R Z7131 u30 30) u40 40),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z500,(R Z4905 u86 86),Z500,Z500⟩,⟨(R u31 Z1346 31),(R Z5487 u91 91),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨(R Z2448 u112 112),(R Z6642 u47 47),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3589,(R (R Z7251 u30 30) u40 40),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z695 78),Z5027,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u106 Z1740 106),Z5746,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2729 53),Z6822,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3828,Z7437,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4220,(R (R Z7631 u47 47) u64 64),(R u4 Z153 4)⟩,⟨(R Z964 u91 91),(R (R Z5189 u86 86) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7023 u40 40) u110 110),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z330,Z4522,(R (R (R Z7765 u30 30) u64 64) u110 110),Z330⟩,⟨(R Z1180 u95 95),Z5338,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2226,(R Z6446 u64 64),Z2226,Z2226⟩,⟨Z3359,(R (R Z7171 u47 47) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z546,Z4926,Z546,Z546⟩,⟨(R Z1495 u95 95),Z5530,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6702 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3671,(R Z7292 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u31 Z719 31),(R Z5057 u86 86),(R u31 Z719 31),(R u31 Z719 31)⟩,⟨Z1789,(R Z5828 u120 120),Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R (R Z6870 u40 40) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3877,Z7466,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4284,(R Z7661 u40 40),(R u68 Z169 68)⟩,⟨(R u68 Z999 68),(R Z5216 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2021,(R Z6222 u47 47),Z2021,Z2021⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7069,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4614,(R (R Z7833 u40 40) u110 110),(R u68 Z373 68)⟩,⟨Z1235,Z5407,Z1235,Z1235⟩,⟨(R u106 Z2270 106),(R Z6494 u30 30),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3418,Z7195,Z3418,Z3418⟩⟩,⟨⟨(R u68 Z586 68),(R Z4954 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u31 Z1560 31) 32),Z5564,(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,⟨(R Z2611 u122 122),(R Z6747 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3735,(R (R Z7361 u30 30) u64 64),Z3735,Z3735⟩⟩,⟨⟨(R Z757 u95 95),(R Z5087 u86 86),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u4 Z1833 4),Z5954,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,(R Z6913 u110 110),Z2806,Z2806⟩,⟨Z4060,(R Z7486 u47 47),Z4060,Z4060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4086,(R Z7502 u30 30),(R u1 Z11 1)⟩,⟨(R u48 (R u32 Z777 32) 48),(R (R Z5094 u86 86) u91 91),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u68 Z1853 68),Z5974,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),Z6921,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4314 u91 91),Z7671,(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),Z5224,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2027,(R Z6270 u40 40),Z2027,Z2027⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7075,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z387,Z4628,(R (R (R Z7839 u40 40) u64 64) u110 110),Z387⟩,⟨(R u121 Z1270 121),(R Z5419 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6514,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3427,Z7200,Z3427,Z3427⟩⟩,⟨⟨Z599,(R (R Z4962 u91 91) u120 120),Z599,Z599⟩,⟨(R u31 Z1566 31),Z5576,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2634,Z6757,Z2634,Z2634⟩,⟨Z3756,Z7399,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4127 u86 86),(R Z7543 u47 47),(R u65 Z29 65)⟩,⟨Z885,(R Z5129 u86 86),Z885,Z885⟩,⟨(R u117 Z1907 117),Z6042,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2916 57),(R Z6956 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z238,Z4375,(R (R Z7691 u30 30) u40 40),Z238⟩,⟨(R u117 Z1069 117),Z5263,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6334 u110 110),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3207 u110 110) u122 122),Z7111,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4696 u120 120),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1317,(R Z5459 u91 91),Z1317,Z1317⟩,⟨(R u48 Z2362 48),(R Z6561 u30 30),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3506,Z7233,Z3506,Z3506⟩⟩,⟨⟨Z641,Z5000,Z641,Z641⟩,⟨(R u65 Z1692 65),Z5697,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2692 u60 60),Z6791,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3793,Z7423,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4187 u86 86),(R Z7578 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨Z926,(R Z5164 u86 86),Z926,Z926⟩,⟨Z1954,(R Z6100 u64 64),Z1954,Z1954⟩,⟨(R (R u121 Z2945 121) u122 122),Z6984,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z306,Z4478,(R (R Z7750 u30 30) u110 110),Z306⟩,⟨(R u31 Z1143 31),(R Z5316 u91 91),(R u31 Z1143 31),(R u31 Z1143 31)⟩,⟨Z2189,(R Z6400 u64 64),Z2189,Z2189⟩,⟨Z3323,Z7153,Z3323,Z3323⟩⟩,⟨⟨Z517,(R Z4912 u86 86),Z517,Z517⟩,⟨(R u32 Z1395 32),(R (R Z5499 u91 91) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 Z2467 48),(R (R Z6658 u40 40) u110 110),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3633,(R Z7277 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5034,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1750,(R Z5792 u120 120),Z1750,Z1750⟩,⟨(R u117 Z2738 117),Z6827,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3833,(R Z7445 u30 30),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4236,Z7641,(R u4 Z158 4)⟩,⟨Z970,Z5199,Z970,Z970⟩,⟨(R Z2003 u47 47),(R Z6168 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z3039 121),(R (R Z7033 u64 64) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4548,(R (R Z7816 u47 47) u64 64),(R u4 Z339 4)⟩,⟨(R u32 Z1191 32),Z5361,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2234,(R Z6456 u30 30),Z2234,Z2234⟩,⟨Z3378,Z7181,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z557 4),Z4935,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u78 Z1532 78),(R Z5538 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2581,Z6719,Z2581,Z2581⟩,⟨Z3683,Z7318,Z3683,Z3683⟩⟩,⟨⟨Z736,(R Z5064 u86 86),Z736,Z736⟩,⟨Z1805,Z5837,Z1805,Z1805⟩,⟨(R u53 Z2756 53),(R Z6883 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3882,(R Z7473 u64 64),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4091,(R Z7509 u47 47),(R u1 Z15 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5100 u86 86) u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1860 68),Z5986,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2822 53),Z6932,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4334 u91 91),(R (R Z7675 u40 40) u47 47),(R u1 Z186 1)⟩,⟨(R u68 Z1016 68),Z5230,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6292 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7081 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4636 u120 120),(R (R Z7843 u47 47) u110 110),(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),(R Z5425 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2318 u47 47),(R Z6530 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3445,Z7213,Z3445,Z3445⟩⟩,⟨⟨(R Z621 u14 14),Z4968,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u31 Z1570 31),(R Z5582 u120 120),(R u31 Z1570 31),(R u31 Z1570 31)⟩,⟨Z2649,Z6764,Z2649,Z2649⟩,⟨Z3761,Z7404,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4148 u86 86),(R (R Z7553 u40 40) u110 110),(R u65 Z33 65)⟩,⟨Z890,(R Z5136 u86 86),Z890,Z890⟩,⟨(R u117 Z1914 117),Z6058,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2926 57),(R Z6965 u40 40),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4390,(R Z7711 u64 64),(R Z254 u14 14)⟩,⟨Z1088,Z5283,Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z6350,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3243,(R Z7115 u47 47),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z472 78),(R Z4714 u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,(R Z5475 u91 91),Z1328,Z1328⟩,⟨Z2441,(R (R Z6568 u30 30) u64 64),Z2441,Z2441⟩,⟨Z3534,(R Z7237 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z681 78),(R Z5008 u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1706,Z5707,Z1706,Z1706⟩,⟨(R u124 Z2706 124),(R Z6803 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3799,Z7429,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4194 u91 91),(R (R Z7591 u30 30) u40 40),(R u68 (R u65 Z116 65) 68)⟩,⟨Z938,(R Z5171 u86 86),Z938,Z938⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨Z2999,(R Z6991 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z317,(R Z4498 u120 120),(R (R (R Z7756 u30 30) u40 40) u47 47),Z317⟩,⟨Z1161,(R Z5322 u91 91),Z1161,Z1161⟩,⟨(R Z2210 u47 47),(R Z6410 u30 30),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3339,(R (R Z7159 u40 40) u110 110),Z3339,Z3339⟩⟩,⟨⟨Z526,(R (R Z4917 u86 86) u120 120),Z526,Z526⟩,⟨(R u124 Z1436 124),(R (R Z5505 u91 91) u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R Z6670 u40 40) u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64)⟩,⟨Z3641,(R (R Z7282 u40 40) u64 64),Z3641,Z3641⟩⟩,⟨⟨Z707,Z5045,Z707,Z707⟩,⟨Z1765,(R Z5807 u120 120),Z1765,Z1765⟩,⟨(R u117 Z2742 117),Z6837,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3861,(R (R Z7449 u30 30) u110 110),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4248,(R (R Z7646 u30 30) u40 40),(R u68 Z162 68)⟩,⟨(R u4 Z980 4),(R Z5204 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2010,Z6182,Z2010,Z2010⟩,⟨(R u124 Z3086 124),Z7042,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z351 4),Z4592,(R Z7821 u40 40),(R u4 Z351 4)⟩,⟨(R u32 Z1202 32),(R Z5386 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2238,Z6474,Z2238,Z2238⟩,⟨Z3385,(R Z7187 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z564 4),Z4941,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5553,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2598,Z6729,Z2598,Z2598⟩,⟨Z3722,(R Z7337 u40 40),Z3722,Z3722⟩⟩,⟨⟨Z744,(R Z5071 u86 86),Z744,Z744⟩,⟨Z1815,(R Z5859 u120 120),Z1815,Z1815⟩,⟨(R u53 Z2761 53),Z6901,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3970,(R Z7477 u40 40),Z3970,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4106 u120 120),(R Z7516 u40 40),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z5106 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6010,Z1871,Z1871⟩,⟨(R u117 Z2846 117),Z6938,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4346 u91 91),Z7680,(R u65 Z208 65)⟩,⟨(R u53 Z1032 53),Z5249,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6306,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3158,(R Z7092 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z424 65),Z4648,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u65 Z424 65)⟩,⟨Z1303,(R Z5430 u91 91),Z1303,Z1303⟩,⟨(R Z2342 u110 110),(R Z6542 u30 30),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3491,(R Z7221 u40 40),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z629 78),Z4974,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z5661,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2662,Z6779,Z2662,Z2662⟩,⟨Z3778,Z7409,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4166 u86 86),(R (R Z7561 u47 47) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z911 u86 86),(R Z5142 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1942,(R Z6078 u40 40),Z1942,Z1942⟩,⟨(R u121 Z2937 121),(R Z6972 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4406 u120 120),(R Z7721 u40 40),(R Z277 u86 86)⟩,⟨(R Z1101 u30 30),Z5291,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u106 Z2166 106),(R Z6362 u30 30),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3260 u95 95),(R Z7122 u40 40),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u106 Z482 106),Z4730,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1338 u122 122),(R Z5482 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2445,(R Z6630 u40 40),Z2445,Z2445⟩,⟨Z3570,(R Z7244 u110 110),Z3570,Z3570⟩⟩,⟨⟨(R u78 Z689 78),Z5023,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1735,Z5730,Z1735,Z1735⟩,⟨(R u53 Z2724 53),Z6818,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3823,(R Z7433 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4206,(R (R Z7620 u40 40) u47 47),(R u4 Z145 4)⟩,⟨Z944,(R (R Z5183 u86 86) u120 120),Z944,Z944⟩,⟨(R Z1974 u110 110),(R Z6129 u30 30),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3013 57),(R Z7016 u40 40),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z327,Z4510,(R (R Z7760 u30 30) u47 47),Z327⟩,⟨(R Z1177 u95 95),Z5331,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2221,Z6430,Z2221,Z2221⟩,⟨Z3353,Z7165,Z3353,Z3353⟩⟩,⟨⟨(R Z543 u91 91),(R Z4922 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1478,Z5524,Z1478,Z1478⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6694 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3647,(R (R Z7289 u64 64) u110 110),Z3647,Z3647⟩⟩,⟨⟨(R u31 Z713 31),(R Z5052 u120 120),(R u31 Z713 31),(R u31 Z713 31)⟩,⟨Z1782,(R Z5824 u120 120),Z1782,Z1782⟩,⟨(R u117 Z2747 117),Z6867,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3874,Z7461,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4256 u91 91),(R Z7650 u30 30),(R u68 Z166 68)⟩,⟨(R u4 Z987 4),(R Z5211 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2014,Z6206,Z2014,Z2014⟩,⟨(R u124 Z3096 124),(R Z7052 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4605 u120 120),(R (R Z7829 u64 64) u110 110),(R u68 Z367 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5395,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2242,(R Z6490 u64 64),Z2242,Z2242⟩,⟨Z3413,Z7191,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z580 68),Z4950,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u31 Z1557 31) 32),Z5558,(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨(R Z2608 u122 122),Z6736,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3729,Z7351,Z3729,Z3729⟩⟩,⟨⟨Z753,(R Z5082 u86 86),Z753,Z753⟩,⟨(R u4 Z1822 4),Z5868,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2785 117),(R Z6907 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z4052 u86 86),(R Z7482 u64 64),(R Z4052 u86 86),(R Z4052 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R (R Z7527 u30 30) u110 110),(R u65 Z25 65)⟩,⟨Z859,(R (R Z5111 u86 86) u120 120),Z859,Z859⟩,⟨(R u53 Z1891 53),(R Z6026 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2881 u64 64),(R Z6943 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4362 u91 91),(R (R Z7684 u64 64) u110 110),(R u65 Z218 65)⟩,⟨(R u117 Z1062 117),Z5257,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2100 57),Z6318,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7105,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1313 u30 30),(R (R Z5450 u91 91) u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2347,(R (R Z6553 u30 30) u110 110),Z2347,Z2347⟩,⟨Z3500,(R Z7228 u30 30),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z634 78),Z4991,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5683 u120 120),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2667,Z6785,Z2667,Z2667⟩,⟨Z3786,Z7415,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4182 u86 86),(R Z7572 u40 40),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z916 u86 86),(R Z5157 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1948 u40 40),Z6094,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z2941 121),(R Z6978 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z301,Z4418,(R Z7730 u47 47),Z301⟩,⟨(R u31 Z1134 31),(R Z5308 u120 120),(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6386 u110 110),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7132 u30 30),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z506,(R (R Z4906 u86 86) u91 91),Z506,Z506⟩,⟨(R u31 Z1347 31),(R Z5494 u91 91),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨(R Z2449 u112 112),Z6646,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3613,(R (R Z7253 u30 30) u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u78 Z699 78),Z5028,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u106 Z1743 106),(R Z5748 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2731 53),(R Z6823 u40 40),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3829,(R Z7438 u40 40),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4222,(R Z7633 u30 30),(R u4 Z154 4)⟩,⟨Z966,(R Z5192 u86 86),Z966,Z966⟩,⟨Z1990,(R Z6146 u40 40),Z1990,Z1990⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7024 u40 40) u47 47),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z332,Z4524,(R (R (R Z7767 u30 30) u47 47) u64 64),Z332⟩,⟨(R Z1181 u95 95),Z5339,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2228,(R Z6448 u64 64),Z2228,Z2228⟩,⟨Z3372,Z7173,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z548 4),Z4928,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1496 u95 95),Z5531,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6706 u47 47) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3675,Z7295,Z3675,Z3675⟩⟩,⟨⟨(R u31 Z722 31),(R (R Z5058 u86 86) u91 91),(R u31 Z722 31),(R u31 Z722 31)⟩,⟨Z1790,Z5830,Z1790,Z1790⟩,⟨(R u117 Z2752 117),(R Z6872 u40 40),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3878,(R Z7468 u40 40),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4292,Z7665,(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),(R (R Z5218 u91 91) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2023,Z6226,Z2023,Z2023⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7070,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z4616,(R (R Z7834 u40 40) u47 47),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R Z5408 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6502,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3420,(R Z7196 u40 40),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z587 68),(R Z4955 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u31 Z1561 31) 32),Z5565,(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩,⟨Z2613,Z6748,Z2613,Z2613⟩,⟨Z3737,(R (R Z7385 u40 40) u47 47),Z3737,Z3737⟩⟩,⟨⟨Z758,(R (R Z5088 u86 86) u91 91),Z758,Z758⟩,⟨(R u4 Z1834 4),Z5958,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2807 53),(R Z6916 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨(R Z4064 u91 91),(R (R Z7487 u47 47) u64 64),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4087,(R Z7506 u40 40),(R u1 Z12 1)⟩,⟨(R u48 (R u32 Z778 32) 48),(R (R Z5096 u86 86) u91 91),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u68 Z1854 68),Z5978,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),(R Z6926 u40 40),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z175,(R Z4316 u91 91),(R Z7672 u64 64),Z175⟩,⟨(R u68 Z1012 68),Z5226,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2028,(R Z6282 u47 47),Z2028,Z2028⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7076 u40 40),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4630,(R (R Z7840 u40 40) u47 47),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5420 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R Z6518 u110 110),Z2295,Z2295⟩,⟨Z3428,(R Z7201 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z615,(R Z4964 u91 91),Z615,Z615⟩,⟨(R u31 Z1567 31),(R Z5577 u120 120),(R u31 Z1567 31),(R u31 Z1567 31)⟩,⟨Z2639,(R Z6758 u40 40),Z2639,Z2639⟩,⟨Z3758,Z7400,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4128 u86 86),(R Z7546 u40 40),(R u65 Z30 65)⟩,⟨Z887,(R Z5130 u86 86),Z887,Z887⟩,⟨(R u117 Z1909 117),Z6046,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2917 57),Z6957,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4376,(R Z7695 u30 30),(R Z249 u14 14)⟩,⟨(R Z1070 u86 86),(R Z5264 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6338 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7112 u40 40),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R Z464 u42 42),Z4702,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1319,(R (R Z5460 u91 91) u120 120),Z1319,Z1319⟩,⟨Z2438,(R Z6562 u30 30),Z2438,Z2438⟩,⟨Z3527,(R Z7234 u110 110),Z3527,Z3527⟩⟩,⟨⟨Z651,Z5001,Z651,Z651⟩,⟨(R u65 Z1698 65),(R Z5698 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2694 124),(R Z6792 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3794,(R Z7424 u30 30),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4188 u86 86),(R Z7582 u40 40),(R u4 (R u1 Z91 1) 4)⟩,⟨Z928,(R Z5166 u86 86),Z928,Z928⟩,⟨Z1957,Z6102,Z1957,Z1957⟩,⟨(R u57 Z2951 57),(R Z6986 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z307,Z4482,(R (R Z7753 u30 30) u64 64),Z307⟩,⟨(R u31 Z1146 31),(R Z5318 u91 91),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2198,Z6402,Z2198,Z2198⟩,⟨Z3325,Z7156,Z3325,Z3325⟩⟩,⟨⟨Z519,(R Z4913 u86 86),Z519,Z519⟩,⟨(R u32 Z1406 32),(R Z5501 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R (R Z6661 u40 40) u47 47),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64)⟩,⟨Z3635,(R Z7278 u40 40),Z3635,Z3635⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5035,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u106 Z1752 106),Z5795,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2739 117),(R Z6828 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3837,(R Z7446 u30 30),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4238 u120 120),(R Z7642 u64 64),(R u68 Z159 68)⟩,⟨(R u4 Z973 4),Z5200,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2007,Z6170,Z2007,Z2007⟩,⟨(R u124 Z3083 124),(R Z7036 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4550,(R Z7818 u40 40),(R u4 Z340 4)⟩,⟨(R u32 Z1193 32),Z5362,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2235,(R Z6469 u40 40),Z2235,Z2235⟩,⟨Z3380,(R Z7182 u40 40),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z560 4),Z4936,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1533,Z5540,Z1533,Z1533⟩,⟨Z2582,Z6720,Z2582,Z2582⟩,⟨Z3684,(R Z7319 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z738,(R Z5065 u86 86),Z738,Z738⟩,⟨Z1808,(R Z5853 u120 120),Z1808,Z1808⟩,⟨(R u53 Z2757 53),Z6886,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3883,(R Z7474 u40 40),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4092,Z7510,(R u1 Z16 1)⟩,⟨Z811,(R (R Z5101 u86 86) u91 91),Z811,Z811⟩,⟨(R u68 Z1862 68),(R Z5989 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2843 117),Z6934,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4336 u91 91),(R Z7676 u40 40),(R u65 Z202 65)⟩,⟨Z1018,(R Z5231 u120 120),Z1018,Z1018⟩,⟨(R Z2078 u112 112),Z6294,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7083,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4642,(R (R Z7845 u64 64) u110 110),(R u65 Z418 65)⟩,⟨Z1288,(R Z5426 u91 91),Z1288,Z1288⟩,⟨(R Z2319 u47 47),(R Z6537 u30 30),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3446,(R Z7214 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z626 78),Z4970,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u31 Z1571 31),(R Z5583 u120 120),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨Z2659,Z6766,Z2659,Z2659⟩,⟨Z3762,(R Z7405 u40 40),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4155 u86 86),(R Z7555 u40 40),(R u65 Z34 65)⟩,⟨Z892,(R Z5137 u86 86),Z892,Z892⟩,⟨(R u117 Z1917 117),(R Z6061 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2928 57),(R Z6968 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z256 78),Z4392,Z7716,(R u78 Z256 78)⟩,⟨(R Z1098 u30 30),Z5287,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),Z6354,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3245,Z7116,Z3245,Z3245⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4716 u120 120),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1331,(R (R Z5477 u91 91) u120 120),Z1331,Z1331⟩,⟨Z2442,Z6610,Z2442,Z2442⟩,⟨Z3563,(R Z7238 u30 30),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z683 78),Z5010,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1712,(R Z5721 u120 120),Z1712,Z1712⟩,⟨(R u124 Z2707 124),Z6806,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3801,(R Z7430 u110 110),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4196 u91 91),(R (R Z7596 u30 30) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z940,(R (R Z5179 u86 86) u120 120),Z940,Z940⟩,⟨Z1969,Z6118,Z1969,Z1969⟩,⟨(R u57 Z3010 57),(R (R Z6995 u30 30) u40 40),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z321,(R Z4500 u120 120),(R (R Z7757 u30 30) u40 40),Z321⟩,⟨Z1165,(R Z5325 u91 91),Z1165,Z1165⟩,⟨(R Z2211 u47 47),Z6422,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3341,(R (R Z7160 u40 40) u47 47),Z3341,Z3341⟩⟩,⟨⟨Z532,(R Z4919 u86 86),Z532,Z532⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5508 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2507,(R Z6678 u47 47),Z2507,Z2507⟩,⟨Z3642,Z7285,Z3642,Z3642⟩⟩,⟨⟨(R u31 Z708 31),Z5046,(R u31 Z708 31),(R u31 Z708 31)⟩,⟨Z1770,(R Z5812 u120 120),Z1770,Z1770⟩,⟨(R u117 Z2743 117),(R Z6838 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3866,(R (R Z7450 u30 30) u47 47),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4250,(R Z7647 u30 30),(R u68 Z163 68)⟩,⟨(R u4 Z982 4),Z5206,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2011,Z6186,Z2011,Z2011⟩,⟨(R u124 Z3087 124),(R Z7047 u40 40),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4598,(R (R Z7822 u40 40) u64 64),(R u68 Z361 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5389,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2239,(R Z6478 u110 110),Z2239,Z2239⟩,⟨Z3386,Z7188,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z566 4),Z4943,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u31 Z1554 31) 32),Z5554,(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,⟨Z2599,(R Z6730 u64 64),Z2599,Z2599⟩,⟨Z3725,Z7341,Z3725,Z3725⟩⟩,⟨⟨Z746,(R Z5072 u86 86),Z746,Z746⟩,⟨Z1816,Z5862,Z1816,Z1816⟩,⟨(R u53 Z2762 53),Z6902,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R Z4049 u86 86),(R (R Z7478 u40 40) u64 64),(R Z4049 u86 86),(R Z4049 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4108 u120 120),(R Z7518 u110 110),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z5107 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1874 53),(R Z6014 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2847 117),Z6939,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4348 u91 91),(R Z7681 u64 64),(R u65 Z212 65)⟩,⟨(R u53 Z1036 53),Z5250,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6309 u30 30),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3175,Z7093,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z427 65),Z4674,(R (R Z7852 u47 47) u64 64),(R u65 Z427 65)⟩,⟨Z1308,(R Z5443 u91 91),Z1308,Z1308⟩,⟨(R Z2344 u110 110),(R (R Z6545 u30 30) u40 40),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3493,(R Z7223 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u78 Z631 78),(R Z4975 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z5676 u120 120),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2663,Z6781,Z2663,Z2663⟩,⟨Z3780,(R Z7410 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4168 u86 86),(R (R Z7563 u64 64) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z913 u86 86),(R (R Z5144 u86 86) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1944,Z6082,Z1944,Z1944⟩,⟨(R u121 Z2938 121),Z6974,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z281,(R Z4407 u120 120),(R (R Z7722 u40 40) u64 64),Z281⟩,⟨Z1129,Z5302,Z1129,Z1129⟩,⟨(R u106 Z2171 106),Z6374,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3261 u95 95),Z7126,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4732,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1339 u122 122),(R (R Z5484 u91 91) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2446,Z6634,Z2446,Z2446⟩,⟨Z3582,Z7246,Z3582,Z3582⟩⟩,⟨⟨(R u78 Z690 78),Z5024,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1736 u42 42),(R Z5743 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2725 53),(R Z6819 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3826,(R Z7434 u30 30),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4210,(R (R Z7622 u40 40) u64 64),(R u4 Z149 4)⟩,⟨Z950,(R Z5186 u86 86),Z950,Z950⟩,⟨(R Z1975 u110 110),(R Z6130 u30 30),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3014 57),(R Z7021 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z328,Z4512,(R (R Z7762 u30 30) u64 64),Z328⟩,⟨Z1178,Z5334,Z1178,Z1178⟩,⟨Z2222,(R Z6438 u47 47),Z2222,Z2222⟩,⟨Z3355,(R Z7166 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z544 u91 91),Z4923,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1479,Z5527,Z1479,Z1479⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6697 u64 64) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3649,(R Z7290 u47 47),Z3649,Z3649⟩⟩,⟨⟨Z716,(R Z5053 u120 120),Z716,Z716⟩,⟨Z1787,Z5826,Z1787,Z1787⟩,⟨(R u117 Z2748 117),(R Z6868 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3875,(R Z7462 u40 40),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4268,(R (R Z7651 u30 30) u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z989 4),(R Z5213 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2018,(R Z6210 u40 40),Z2018,Z2018⟩,⟨(R u124 Z3097 124),(R Z7062 u40 40),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4607 u120 120),(R (R Z7831 u47 47) u64 64),(R u68 Z371 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5396,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u48 Z2249 48),(R Z6492 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3415,(R Z7192 u30 30),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z581 68),Z4951,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u31 Z1558 31) 32),Z5561,(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,⟨Z2609,(R Z6742 u40 40),Z2609,Z2609⟩,⟨Z3732,(R Z7352 u64 64),Z3732,Z3732⟩⟩,⟨⟨(R Z755 u95 95),(R (R Z5084 u86 86) u120 120),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u4 Z1827 4),(R Z5871 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),Z6909,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z4054,(R (R Z7483 u47 47) u110 110),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R (R Z7528 u30 30) u47 47),(R u65 Z26 65)⟩,⟨Z864,(R Z5113 u86 86),Z864,Z864⟩,⟨(R u117 Z1900 117),(R Z6028 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6945 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4366 u91 91),(R (R Z7686 u47 47) u64 64),(R u65 Z219 65)⟩,⟨(R u117 Z1064 117),Z5259,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2102 57),Z6322,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7107,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z436,Z4688,Z436,Z436⟩,⟨(R Z1314 u30 30),(R Z5452 u91 91),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u48 Z2350 48),(R (R Z6554 u30 30) u110 110),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3501,Z7230,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z635 78),Z4993,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1659,Z5686,Z1659,Z1659⟩,⟨Z2678,(R Z6787 u40 40),Z2678,Z2678⟩,⟨Z3787,Z7416,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4184 u86 86),(R Z7575 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,(R Z5159 u86 86),Z917,Z917⟩,⟨Z1949,(R Z6097 u64 64),Z1949,Z1949⟩,⟨(R u121 Z2942 121),(R Z6979 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z302,Z4420,(R (R Z7731 u47 47) u64 64),Z302⟩,⟨Z1135,(R Z5309 u120 120),Z1135,Z1135⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6390 u47 47),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3317,(R (R Z7136 u30 30) u64 64),Z3317,Z3317⟩⟩,⟨⟨Z512,(R Z4907 u86 86),Z512,Z512⟩,⟨Z1349,(R (R Z5495 u91 91) u120 120),Z1349,Z1349⟩,⟨(R Z2450 u112 112),(R Z6650 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3619,(R (R Z7256 u30 30) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5030,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1744,(R Z5749 u120 120),Z1744,Z1744⟩,⟨(R u53 Z2735 53),Z6824,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3830,(R Z7440 u110 110),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4224,Z7635,(R u4 Z155 4)⟩,⟨(R Z967 u91 91),Z5194,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6158 u47 47),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7026 u40 40) u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z333,(R Z4538 u120 120),(R (R Z7768 u30 30) u64 64),Z333⟩,⟨Z1182,Z5354,Z1182,Z1182⟩,⟨Z2230,Z6450,Z2230,Z2230⟩,⟨Z3373,Z7174,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z551 4),Z4929,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1497 u95 95),Z5533,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6708 u47 47) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3677,(R Z7301 u40 40),Z3677,Z3677⟩⟩,⟨⟨Z732,(R Z5059 u86 86),Z732,Z732⟩,⟨Z1791,Z5831,Z1791,Z1791⟩,⟨Z2753,(R (R Z6873 u40 40) u64 64),Z2753,Z2753⟩,⟨Z3879,Z7469,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4300 u120 120),(R Z7666 u64 64),(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R Z5220 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2024,(R Z6230 u64 64),Z2024,Z2024⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7071,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u68 Z378 68),Z4618,(R Z7835 u40 40),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),Z5411,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2276 124),Z6506,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3422,Z7197,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z589 68),(R Z4957 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u31 Z1562 31) 32),Z5572,(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨Z2623,Z6749,Z2623,Z2623⟩,⟨Z3738,(R Z7386 u40 40),Z3738,Z3738⟩⟩,⟨⟨(R u32 Z764 32),(R (R Z5090 u86 86) u91 91),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u4 Z1838 4),Z5962,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),Z6917,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z4068,(R Z7488 u64 64),Z4068,Z4068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4088,Z7507,(R u1 Z13 1)⟩,⟨(R u78 Z785 78),(R (R Z5097 u86 86) u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u68 Z1857 68),Z5981,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),(R Z6928 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4322 u91 91),(R Z7673 u40 40),(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),Z5227,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2029,Z6286,Z2029,Z2029⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7077,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4632,(R (R (R Z7841 u40 40) u47 47) u64 64),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5422 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2304,(R Z6522 u47 47),Z2304,Z2304⟩,⟨Z3430,(R Z7209 u40 40),Z3430,Z3430⟩⟩,⟨⟨Z619,(R Z4965 u91 91),Z619,Z619⟩,⟨(R u31 Z1568 31),Z5579,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2647,Z6762,Z2647,Z2647⟩,⟨Z3759,(R Z7401 u30 30),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4132 u86 86) u91 91),(R Z7551 u64 64),(R u65 Z31 65)⟩,⟨Z888,(R Z5132 u86 86),Z888,Z888⟩,⟨(R u117 Z1911 117),Z6050,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2921 57),(R Z6958 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4380,(R (R Z7696 u30 30) u64 64),(R Z250 u14 14)⟩,⟨Z1079,Z5266,Z1079,Z1079⟩,⟨(R u121 Z2121 121),Z6342,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3211,Z7113,Z3211,Z3211⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4704,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1325,(R Z5462 u91 91),Z1325,Z1325⟩,⟨Z2439,(R (R Z6565 u30 30) u64 64),Z2439,Z2439⟩,⟨Z3530,(R Z7235 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z679 78),Z5003,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1700 65),(R Z5703 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2700 124),Z6798,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3795,Z7426,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4190,(R Z7584 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z930,(R (R Z5168 u86 86) u120 120),Z930,Z930⟩,⟨Z1962,Z6106,Z1962,Z1962⟩,⟨(R u57 Z2953 57),(R Z6988 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z310,Z4484,(R (R Z7754 u30 30) u40 40),Z310⟩,⟨Z1156,(R Z5319 u91 91),Z1156,Z1156⟩,⟨Z2204,Z6406,Z2204,Z2204⟩,⟨Z3331,(R Z7157 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z520,(R Z4915 u86 86),Z520,Z520⟩,⟨(R Z1418 u60 60),(R Z5502 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R Z6662 u40 40) u47 47),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3637,(R (R Z7279 u40 40) u110 110),Z3637,Z3637⟩⟩,⟨⟨Z705,Z5042,Z705,Z705⟩,⟨(R u106 Z1755 106),(R Z5803 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2740 117),Z6831,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3841,(R (R Z7447 u30 30) u40 40),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4240 u120 120),(R Z7644 u30 30),(R u68 Z160 68)⟩,⟨(R u4 Z976 4),Z5202,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2008,Z6174,Z2008,Z2008⟩,⟨(R u124 Z3084 124),Z7038,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4552,(R (R Z7819 u40 40) u110 110),(R u4 Z345 4)⟩,⟨(R u32 Z1197 32),(R Z5369 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2236,(R Z6470 u40 40),Z2236,Z2236⟩,⟨Z3382,(R Z7184 u110 110),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z561 4),(R Z4937 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1536 78),Z5541,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2583,(R Z6721 u30 30),Z2583,Z2583⟩,⟨Z3686,(R Z7333 u30 30),Z3686,Z3686⟩⟩,⟨⟨Z740,(R Z5067 u86 86),Z740,Z740⟩,⟨Z1813,Z5856,Z1813,Z1813⟩,⟨(R u53 Z2758 53),Z6889,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3884,(R (R Z7475 u40 40) u110 110),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4100,(R Z7511 u64 64),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z5103 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),Z6002,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2844 117),Z6935,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4338 u91 91),(R (R Z7677 u40 40) u64 64),(R u65 Z206 65)⟩,⟨Z1023,Z5233,Z1023,Z1023⟩,⟨(R Z2079 u120 120),Z6298,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7084,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4644,(R (R Z7847 u47 47) u64 64),(R u65 Z421 65)⟩,⟨Z1290,(R (R Z5427 u91 91) u120 120),Z1290,Z1290⟩,⟨(R Z2321 u47 47),(R Z6538 u30 30),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3488,(R Z7217 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z627 78),Z4971,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u31 Z1572 31),Z5586,(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨Z2660,Z6767,Z2660,Z2660⟩,⟨Z3763,Z7406,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4158 u86 86),(R (R Z7556 u40 40) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z899,(R Z5139 u86 86),Z899,Z899⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u57 Z2929 57),(R Z6970 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4400,(R (R Z7719 u40 40) u110 110),(R u78 Z263 78)⟩,⟨Z1099,(R Z5288 u120 120),Z1099,Z1099⟩,⟨(R u121 Z2128 121),Z6358,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3258,(R Z7117 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u106 Z476 106),(R Z4718 u120 120),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1336 u122 122),(R Z5479 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2443,(R Z6614 u110 110),Z2443,Z2443⟩,⟨Z3566,Z7240,Z3566,Z3566⟩⟩,⟨⟨(R u78 Z684 78),Z5011,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1724,Z5723,Z1724,Z1724⟩,⟨(R Z2715 u120 120),(R Z6812 u40 40),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3803,(R Z7431 u47 47),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4198,(R Z7617 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z941,(R Z5181 u86 86),Z941,Z941⟩,⟨(R Z1971 u110 110),Z6122,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3011 57),(R (R Z7000 u30 30) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z322,Z4506,(R (R (R Z7758 u30 30) u40 40) u64 64),Z322⟩,⟨Z1167,(R Z5326 u91 91),Z1167,Z1167⟩,⟨(R Z2215 u47 47),(R Z6425 u40 40),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3351,(R Z7161 u40 40),Z3351,Z3351⟩⟩,⟨⟨(R Z540 u91 91),(R Z4920 u86 86),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1447,Z5521,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6682,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3644,(R Z7286 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z710,(R Z5047 u120 120),Z710,Z710⟩,⟨Z1773,(R Z5813 u120 120),Z1773,Z1773⟩,⟨(R u117 Z2744 117),(R (R Z6842 u30 30) u40 40),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3868,(R Z7451 u30 30),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4252,(R (R Z7648 u30 30) u110 110),(R u68 Z164 68)⟩,⟨(R u4 Z984 4),(R Z5208 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2012,Z6190,Z2012,Z2012⟩,⟨(R u124 Z3088 124),Z7048,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4602,(R Z7826 u64 64),(R u68 Z365 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5391,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2240,(R Z6482 u47 47),Z2240,Z2240⟩,⟨Z3388,Z7189,Z3388,Z3388⟩⟩,⟨⟨(R u68 Z574 68),Z4944,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u31 Z1555 31) 32),(R Z5555 u120 120),(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨Z2602,Z6733,Z2602,Z2602⟩,⟨Z3726,(R Z7342 u64 64),Z3726,Z3726⟩⟩,⟨⟨Z749,(R (R Z5073 u86 86) u91 91),Z749,Z749⟩,⟨Z1817,(R Z5864 u120 120),Z1817,Z1817⟩,⟨(R u53 Z2763 53),Z6905,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z4050 u86 86),(R Z7479 u110 110),(R Z4050 u86 86),(R Z4050 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,Z7520,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5109 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),(R Z6018 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2848 117),(R Z6940 u40 40),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4354 u91 91) u120 120),(R (R Z7682 u47 47) u110 110),(R u65 Z213 65)⟩,⟨(R u53 Z1038 53),(R Z5254 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,(R Z6310 u30 30),Z2083,Z2083⟩,⟨(R Z3179 u64 64),(R Z7094 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4676,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1310 u30 30),(R Z5445 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2345 u110 110),(R (R Z6546 u30 30) u40 40),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3495,(R Z7226 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z632 78),Z4977,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 (R u31 Z1614 31) 32),Z5678,(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2665,Z6782,Z2665,Z2665⟩,⟨Z3783,Z7412,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4174 u86 86) u120 120),Z7567,(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,(R Z5146 u86 86),Z914,Z914⟩,⟨(R Z1945 u40 40),(R Z6086 u110 110),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2939 121),(R Z6976 u40 40),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z289,(R Z4408 u120 120),(R Z7726 u64 64),Z289⟩,⟨Z1130,(R Z5303 u120 120),Z1130,Z1130⟩,⟨(R u106 Z2177 106),(R Z6377 u40 40),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3263 u95 95),(R Z7127 u64 64),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z493,(R Z4904 u86 86),Z493,Z493⟩,⟨(R Z1340 u122 122),(R Z5486 u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2447,(R Z6638 u110 110),Z2447,Z2447⟩,⟨Z3586,(R Z7247 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R u78 Z692 78),(R Z5025 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1738 u42 42),Z5745,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2728 53),Z6821,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3827,Z7436,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4212,(R Z7626 u64 64),(R u4 Z152 4)⟩,⟨Z956,(R (R Z5188 u86 86) u120 120),Z956,Z956⟩,⟨(R Z1976 u110 110),Z6138,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3015 57),(R Z7022 u40 40),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z329,Z4520,(R (R (R Z7763 u30 30) u47 47) u110 110),Z329⟩,⟨(R Z1179 u95 95),(R Z5336 u120 120),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨Z3357,(R (R Z7169 u64 64) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R Z545 u91 91),Z4925,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1481,(R Z5528 u120 120),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6698 u64 64) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3651,(R (R Z7291 u47 47) u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u31 Z717 31),Z5056,(R u31 Z717 31),(R u31 Z717 31)⟩,⟨Z1788,Z5827,Z1788,Z1788⟩,⟨(R u117 Z2749 117),(R Z6869 u40 40),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3876,(R Z7465 u47 47),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4282,Z7660,(R u68 Z168 68)⟩,⟨(R u4 Z990 4),(R Z5214 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2020,Z6214,Z2020,Z2020⟩,⟨(R u124 Z3098 124),Z7068,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4608 u120 120),(R Z7832 u64 64),(R u68 Z372 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5403,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6493 u30 30),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3417,Z7194,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z583 68),(R Z4952 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u31 Z1559 31) 32),(R Z5562 u120 120),(R u32 (R u31 Z1559 31) 32),(R u32 (R u31 Z1559 31) 32)⟩,⟨(R Z2610 u122 122),Z6746,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3733,(R (R Z7356 u30 30) u40 40),Z3733,Z3733⟩⟩,⟨⟨(R Z756 u95 95),(R Z5086 u86 86),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u4 Z1828 4),(R Z5914 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6911 u40 40),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z4056,(R (R Z7485 u64 64) u110 110),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4122 u86 86),(R (R Z7530 u30 30) u64 64),(R u65 Z27 65)⟩,⟨Z869,(R Z5114 u86 86),Z869,Z869⟩,⟨(R u117 Z1903 117),Z6030,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2885 u40 40) u64 64),Z6947,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z225,(R Z4368 u91 91),(R Z7687 u64 64),Z225⟩,⟨(R u117 Z1065 117),Z5260,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6326 u40 40),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3183 u30 30),(R Z7108 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z440,Z4690,Z440,Z440⟩,⟨Z1315,(R Z5453 u91 91),Z1315,Z1315⟩,⟨(R u48 Z2351 48),(R (R Z6557 u30 30) u47 47),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3503,Z7231,Z3503,Z3503⟩⟩,⟨⟨Z637,Z4994,Z637,Z637⟩,⟨(R u1 Z1663 1),Z5693,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,Z6788,Z2679,Z2679⟩,⟨Z3789,(R Z7417 u40 40),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,(R Z4185 u86 86),Z7576,Z88⟩,⟨Z922,(R (R Z5161 u86 86) u120 120),Z922,Z922⟩,⟨(R Z1950 u40 40),(R Z6098 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2943 121),Z6980,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z303,Z4470,(R (R Z7742 u30 30) u40 40),Z303⟩,⟨(R u31 Z1137 31),Z5312,(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6394,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3319,Z7150,Z3319,Z3319⟩⟩,⟨⟨Z514,(R Z4909 u86 86),Z514,Z514⟩,⟨(R u31 Z1358 31),(R Z5497 u91 91),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2451 u112 112),(R Z6654 u40 40),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3620,(R Z7266 u40 40),Z3620,Z3620⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5031,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u106 Z1746 106),Z5752,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2736 53),(R Z6825 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3831,Z7442,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4230,(R Z7637 u40 40),(R u4 Z156 4)⟩,⟨(R Z968 u91 91),Z5196,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2000 u40 40),Z6162,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u121 Z3036 121),(R Z7030 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z334,(R Z4540 u120 120),(R (R Z7805 u40 40) u47 47),Z334⟩,⟨(R u32 Z1184 32),Z5355,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2232,(R Z6453 u30 30),Z2232,Z2232⟩,⟨Z3375,Z7176,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z554 4),Z4931,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1498,Z5534,Z1498,Z1498⟩,⟨Z2560,(R Z6710 u64 64),Z2560,Z2560⟩,⟨Z3680,(R Z7304 u47 47),Z3680,Z3680⟩⟩,⟨⟨Z733,(R Z5061 u86 86),Z733,Z733⟩,⟨Z1802,(R Z5833 u120 120),Z1802,Z1802⟩,⟨(R u53 Z2754 53),Z6876,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3880,(R Z7470 u110 110),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4310,(R Z7667 u40 40),(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),(R Z5221 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2025,(R Z6253 u30 30),Z2025,Z2025⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7072 u30 30),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4620,(R (R (R Z7837 u40 40) u47 47) u110 110),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R Z5413 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2278 124),(R Z6510 u40 40),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3424,(R Z7198 u110 110),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z590 68),(R Z4958 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u31 Z1563 31) 32),(R Z5573 u120 120),(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩,⟨Z2632,Z6752,Z2632,Z2632⟩,⟨Z3739,(R (R Z7387 u40 40) u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u48 Z765 48),(R (R Z5091 u86 86) u91 91),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u68 Z1848 68),Z5966,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2809 53),Z6919,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z4076,Z7499,Z4076,Z4076⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33155 ok33155)
