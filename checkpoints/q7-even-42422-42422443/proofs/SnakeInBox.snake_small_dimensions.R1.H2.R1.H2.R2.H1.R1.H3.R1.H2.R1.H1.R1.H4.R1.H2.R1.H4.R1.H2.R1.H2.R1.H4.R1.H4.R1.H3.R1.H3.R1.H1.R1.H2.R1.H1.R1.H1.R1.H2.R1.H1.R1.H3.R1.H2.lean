import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37106 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 14765096972) (lf 90117)) (node (lf 125355399856260) (lf 1008908580038639674) (lf 999895885439959078) (lf 125355399856260)) (node (lf 12249124497688531337228) (lf 139649654702126) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136905372803303) (lf 9298276031209849946212) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1384593) (lf 3473751) (lf 5903633724897170210836) (lf 1384593)) (node (lf 34637904994343) (lf 1144031962157006934) (lf 107764756545596) (lf 34637904994343)) (node (lf 123709085573321) (lf 126457662455886) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211023) (lf 1022418280549646358) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940557) (lf 3473789) (lf 14765162516) (lf 14026940557)) (node (lf 16711622825) (lf 1026922976333217820) (lf 16711622825) (lf 16711622825)) (node (lf 48934106603593) (lf 8265105217603160948794) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056403) (lf 11811971120) (lf 2056403) (lf 2056403))) (node (node (lf 102264984453258) (lf 131948911886341) (lf 999900283083882528) (lf 102264984453258)) (node (lf 8412634141899923931268) (lf 13690830892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025113761) (lf 9298185947122674466894) (lf 123710025113761) (lf 123710025113761)) (node (lf 139104664395965) (lf 78074720927756) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1204359) (lf 3178809) (lf 990879888481452046) (lf 1204359)) (node (lf 2751782949) (lf 963882476215304197) (lf 118758396592166) (lf 2751782949)) (node (lf 130306960629901) (lf 9150512897748741242926) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052579047833768) (lf 1022407284762116108) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403045515) (lf 3473761) (lf 990879888884105236) (lf 10403045515)) (node (lf 1071953480082866342) (lf 1144039658738401380) (lf 120960775290942) (lf 1071953480082866342)) (node (lf 8855446076609906933904) (lf 131955757547606) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718383) (lf 124809469181978) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 229381) (lf 990895282181341206) (lf 14161240211)) (node (lf 1126003273486450858) (lf 1026933971449659420) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 136904298930391) (lf 9372080998813587701818) (lf 136904298930391) (lf 136904298930391)) (node (lf 958549) (lf 15235252284) (lf 958549) (lf 958549))) (node (node (lf 14966595739) (lf 95666437783598) (lf 114359947362336) (lf 14966595739)) (node (lf 127008023109831) (lf 1116994970222805036) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 1026943867054456916) (lf 1876069) (lf 1876069)) (node (lf 140204511772894) (lf 999881590043754508) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1351813) (lf 3195205) (lf 999895883829346318) (lf 1351813)) (node (lf 15637749925) (lf 1008919575289135182) (lf 107763951239216) (lf 15637749925)) (node (lf 131406606508239) (lf 8855473078959908634670) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941707) (lf 1022413881966198798) (lf 1941707) (lf 1941707))) (node (node (lf 112159649513604) (lf 3359083) (lf 7674638249566820237332) (lf 112159649513604)) (node (lf 16174686383) (lf 102258474057756) (lf 114362497499206) (lf 16174686383)) (node (lf 12544308434414017740820) (lf 136354877866086) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192074417) (lf 16845635616) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429642899) (lf 125351036682245) (lf 6936714446720102334490) (lf 14429642899)) (node (lf 16980091067) (lf 1080981565829988380) (lf 16980091067) (lf 16980091067)) (node (lf 190221015138330) (lf 9150548943038434689100) (lf 190221015138330) (lf 190221015138330)) (node (lf 17114783959) (lf 1022435876628267088) (lf 17114783959) (lf 17114783959))) (node (node (lf 53328528777233) (lf 13825515598) (lf 8560081973902582349860) (lf 53328528777233)) (node (lf 7047159881) (lf 136347495596076) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 1135043453861691476) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 990882087370522636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335877) (lf 3408207) (lf 990899679691046926) (lf 335877)) (node (lf 26941055131685) (lf 126450682986503) (lf 999906881764360248) (lf 26941055131685)) (node (lf 53331750412361) (lf 138550948364346) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194605) (lf 1022420479438716948) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 3473779) (lf 122055723302932) (lf 1140973581)) (node (lf 4094058533) (lf 13690830876) (lf 15571075176) (lf 4094058533)) (node (lf 135804250415255) (lf 9371864826031473524794) (lf 135804250415255) (lf 135804250415255)) (node (lf 974931) (lf 1022418281623388198) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 360453) (lf 122060555894810) (lf 14563877015)) (node (lf 13356277955) (lf 1135033558256893980) (lf 13356277955) (lf 13356277955)) (node (lf 14967038159) (lf 1080977167783460942) (lf 14967038159) (lf 14967038159)) (node (lf 1121531563521933528) (lf 14899970147) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11208532131) (lf 16107217008) (lf 122056797044772) (lf 11208532131)) (node (lf 614467) (lf 1117019159478976556) (lf 614467) (lf 614467)) (node (lf 57731273498697) (lf 9298239994716249522262) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227927) (lf 103363488743436) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548871) (lf 3457325) (lf 7674512145478718750734) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1080966172666970117) (lf 101166210285606) (lf 88859811084653856798556166)) (node (lf 121509793849541) (lf 7896044228741662457902) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835915945) (lf 9372026979807314968678) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1646761) (lf 3227993) (lf 5903651739295679725588) (lf 1646761)) (node (lf 25841409253391) (lf 1117015860944044039) (lf 990910677894496316) (lf 25841409253391)) (node (lf 132505178595473) (lf 139651802185806) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449927727) (lf 124809334931478) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 3383707) (lf 6051252714582900473878) (lf 1204243)) (node (lf 34638710399019) (lf 1144016568389681180) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332287348761) (lf 9298122885732774887482) (lf 53332287348761) (lf 53332287348761)) (node (lf 1728691) (lf 124806918291512) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 138547391594540) (lf 999902482107170848) (lf 15944730714125)) (node (lf 1630279) (lf 15301640236) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 9371981930616901648462) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054572732) (lf 6124985642184786214924) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335435) (lf 3309881) (lf 7674584203072756809742) (lf 1335435)) (node (lf 3288670245) (lf 1026932874152804428) (lf 127554489745446) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1080959575597416494) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893003) (lf 1022431474018287628) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 3391845) (lf 738671706910261268) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 1135039056419192944) (lf 1818686) (lf 1071952929991475342)) (node (lf 696403) (lf 125359358771296) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 1022408385615937568) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704491029) (lf 112155286536197) (lf 108861718052886) (lf 5704491029)) (node (lf 1126002723126591642) (lf 1135020364117164060) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904298930377) (lf 9150512914241415659596) (lf 136904298930377) (lf 136904298930377)) (node (lf 138555110105316) (lf 1022425980218163268) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10403111055) (lf 1026916379263352837) (lf 14765260832) (lf 10403111055)) (node (lf 8486466157489772093574) (lf 1008918473160097836) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598382910851810972958756) (lf 1035953265466703956) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195139) (lf 990876589812301836) (lf 3195139) (lf 3195139)))) (node (node (node (lf 319495) (lf 3342661) (lf 7969822180245194080270) (lf 319495)) (node (lf 8560118009301034123428) (lf 1135020364117164039) (lf 118759067680816) (lf 8560118009301034123428)) (node (lf 131406606491847) (lf 9372026949020989390894) (lf 131406606491847) (lf 131406606491847)) (node (lf 1958091) (lf 1022435872199081998) (lf 1958091) (lf 1958091))) (node (node (lf 9961593089371192508422) (lf 3539307) (lf 7969822183543728963604) (lf 9961593089371192508422)) (node (lf 1466419) (lf 117653515894812) (lf 14899789894) (lf 1466419)) (node (lf 12618104419557713788998) (lf 138554572243056) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 132506789224625) (lf 1130506871569350692) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797335) (lf 126452763508764) (lf 990893083426488346) (lf 2214797335)) (node (lf 174830805049402) (lf 1026943867054456860) (lf 174830805049402) (lf 174830805049402)) (node (lf 15034196172) (lf 9298167931624653324364) (lf 15034196172) (lf 15034196172)) (node (lf 66527500640313) (lf 1044959922079203408) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1297089471455658000) (lf 1106004) (lf 999900283352317988) (lf 1297089471455658000)) (node (lf 15638012103) (lf 1035945568885194796) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 8486511197877514797142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162383) (lf 990883186882166796) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598033) (lf 3244369) (lf 990900779202691086) (lf 598033)) (node (lf 26941055082509) (lf 136347495596037) (lf 122060556140600) (lf 26941055082509)) (node (lf 62128917192781) (lf 117661435084876) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501005) (lf 1022431474555158548) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731789) (lf 3375481) (lf 990899680093700116) (lf 2214731789)) (node (lf 4094107669) (lf 15033171996) (lf 4094107669) (lf 4094107669)) (node (lf 135804653068487) (lf 8412643141396086767674) (lf 135804653068487) (lf 135804653068487)) (node (lf 679987) (lf 1022431475763118118) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 102263507337260) (lf 6789140497428692369440) (lf 12416458905)) (node (lf 14161600707) (lf 1144046255204073500) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 8265105228598277226574) (lf 1843297) (lf 1843297)) (node (lf 1121531562716496056) (lf 2056412) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013854883) (lf 16912523388) (lf 107763145932836) (lf 12013854883)) (node (lf 13758980235) (lf 1144050653250650156) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243881) (lf 9372081014206750490710) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162395) (lf 9395748876) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 81373390077966) (lf 286739)) (node (lf 127005338443943) (lf 1135009369605242938) (lf 891803990382592038) (lf 127005338443943)) (node (lf 130306155323589) (lf 9371783754641110941742) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 9372081028500401651824) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812045835) (lf 3440987) (lf 84672327663636) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 1035953267547095140) (lf 14899707964) (lf 91277957943850287122169870)) (node (lf 123709085556881) (lf 15435874388) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 16845553686) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 3506559) (lf 87970996813846) (lf 10134659219)) (node (lf 34638576050203) (lf 1026932871938015260) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865689) (lf 9298167921729048674362) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131109) (lf 1022435875017654328) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477269) (lf 11677319173) (lf 1044923081460006944) (lf 33537319477269)) (node (lf 98531217821732469624815622) (lf 17046683692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976446263456) (lf 9372081009808703979598) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 69826975227967) (lf 7231790286609372577804) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1597603) (lf 3473723) (lf 747675607630135310) (lf 1597603)) (node (lf 7046832169) (lf 1117004865827602437) (lf 999902483180912688) (lf 7046832169)) (node (lf 44535523106831) (lf 8265105211006091182126) (lf 44535523106831) (lf 44535523106831)) (node (lf 909355) (lf 1044959917515800588) (lf 909355) (lf 909355))) (node (node (lf 24740957921293) (lf 3539301) (lf 999889287162134548) (lf 24740957921293)) (node (lf 62125695688721) (lf 1144046255204073479) (lf 990906280384790596) (lf 62125695688721)) (node (lf 680003) (lf 138553498501216) (lf 680003) (lf 680003)) (node (lf 62129454063665) (lf 124805307678752) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10000416900) (lf 113254932381701) (lf 122060555862038) (lf 10000416900)) (node (lf 8389107771) (lf 125351037141020) (lf 8389107771) (lf 8389107771)) (node (lf 1117015867454570648) (lf 1008918473160163404) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121147479) (lf 15235317828) (lf 8121147479) (lf 8121147479))) (node (node (lf 87971266216078) (lf 1135002772535476270) (lf 999890387747520548) (lf 87971266216078)) (node (lf 5436416071) (lf 1144026463994478636) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644037) (lf 1144039658134208596) (lf 134705812644037) (lf 134705812644037)) (node (lf 3449251) (lf 720652910354235404) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 3260743) (lf 990895281644470286) (lf 1368199)) (node (lf 3959808043) (lf 117653516222471) (lf 14899609648) (lf 3959808043)) (node (lf 8191291231262545068174) (lf 113262180548666) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056395) (lf 15234875406) (lf 2056395) (lf 2056395))) (node (node (lf 11745239183) (lf 3441009) (lf 846758097967349780) (lf 11745239183)) (node (lf 3959840803) (lf 136347495268380) (lf 122060556337232) (lf 3959840803)) (node (lf 122610110882003) (lf 139654889193596) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919390896) (lf 936838889090973732) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825410069) (lf 131948911755271) (lf 103364428267546) (lf 3825410069)) (node (lf 12416589985) (lf 1144037459110920220) (lf 12416589985) (lf 12416589985)) (node (lf 138553499295948) (lf 9298185946023162839116) (lf 138553499295948) (lf 138553499295948)) (node (lf 113643491687329514818043960) (lf 120960775381080) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15100813465) (lf 15033475168) (lf 7231970443788607258660) (lf 15100813465)) (node (lf 14564335817) (lf 1144031961552699436) (lf 14564335817) (lf 14564335817)) (node (lf 135805189808295) (lf 9150611998930776129622) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293455) (lf 96766418878476) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253511) (lf 3375445) (lf 114358739402766) (lf 1253511)) (node (lf 90671650296583557193433100) (lf 138547525812308) (lf 14899675192) (lf 90671650296583557193433100)) (node (lf 101553310987325458780586000) (lf 131955086458956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980517101) (lf 1044959918052671508) (lf 16980517101) (lf 16980517101))) (node (node (lf 5436088337) (lf 3473785) (lf 108861583835156) (lf 5436088337)) (node (lf 11363716799950966112292) (lf 16643981340) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 9076798002144061571270) (lf 9371873833230728282170) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007267) (lf 15235072038) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 5637505029) (lf 90170691190816) (lf 1269787)) (node (lf 55531042086981) (lf 11677319212) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556769312) (lf 9150548944137946316878) (lf 193520556769312) (lf 193520556769312)) (node (lf 2056379) (lf 15571116136) (lf 2056379) (lf 2056379))) (node (node (lf 3020202019) (lf 17046757502) (lf 122060555976740) (lf 3020202019)) (node (lf 44535388921869) (lf 11677630510) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738601) (lf 9298194964217533874272) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522845) (lf 108861046964236) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 990876589946519566) (lf 1204357)) (node (lf 1035920284480454790) (lf 1144016568994218042) (lf 11140579366) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 927837186387722286) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063176) (lf 1022398488668962828) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722763) (lf 3318163) (lf 720657308400746516) (lf 9597722763)) (node (lf 131403519221903) (lf 1117018059967332359) (lf 122058944577598) (lf 131403519221903)) (node (lf 8855446076609906966728) (lf 17046683732) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718439) (lf 1022420479841370138) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 8925839388) (lf 96767089967126) (lf 10403111059)) (node (lf 11584825526706189451290) (lf 1144026463994478620) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 103972048106303450790821912) (lf 9371972912422530613306) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389566549) (lf 1022435875286089788) (lf 8389566549) (lf 8389566549))) (node (node (lf 10478020865789331144716) (lf 837765192095219717) (lf 8560181050895361425440) (lf 10478020865789331144716)) (node (lf 127008023060679) (lf 963872580610506796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876195) (lf 1080981565829988436) (lf 1876195) (lf 1876195)) (node (lf 210015244632126) (lf 81373255860236) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 303109) (lf 3309887) (lf 8560036925811680657422) (lf 303109)) (node (lf 12416524455) (lf 1144026464464650316) (lf 1044931877553029168) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 9298122879135705120814) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13355938164704931299370) (lf 1022398488803180558) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 7231871355800711905300) (lf 81000833945388945089052676)) (node (lf 11216124826914795094032) (lf 1144052852743716988) (lf 14765555780) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 136354743648356) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510795824) (lf 124809335013408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256777027746147745798) (lf 117656670355484) (lf 6936696432321592819738) (lf 10256777027746147745798)) (node (lf 4094009373) (lf 138546787287068) (lf 4094009373) (lf 4094009373)) (node (lf 5570650139) (lf 1135019264605585484) (lf 5570650139) (lf 5570650139)) (node (lf 17114800375) (lf 124809469542470) (lf 17114800375) (lf 17114800375))) (node (node (lf 122056529330318) (lf 12483338298) (lf 792723698531827748) (lf 122056529330318)) (node (lf 5973286981) (lf 1135020364117164076) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 1144040757645852756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211529) (lf 87970325725196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335879) (lf 3440973) (lf 1044913185855356942) (lf 335879)) (node (lf 11745452171) (lf 125351037140997) (lf 882806686598283320) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 125356808634426) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 1022405086275698708) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 3539313) (lf 999902481301864468) (lf 13892706443)) (node (lf 102266595197074) (lf 918829986595848220) (lf 14765719640) (lf 102266595197074)) (node (lf 135804653084887) (lf 8265060181606887161914) (lf 135804653084887) (lf 135804653084887)) (node (lf 958563) (lf 1044959919126413348) (lf 958563) (lf 958563))) (node (node (lf 5973155865) (lf 139646432673797) (lf 108861986488346) (lf 5973155865)) (node (lf 12349472928) (lf 1135032458745249820) (lf 12349472928) (lf 12349472928)) (node (lf 140202833862863) (lf 9372062994310682837068) (lf 140202833862863) (lf 140202833862863)) (node (lf 136905641238745) (lf 1044959922616074328) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15100813465) (lf 15435874309) (lf 8560136017098110894116) (lf 15100813465)) (node (lf 1663051) (lf 1080989262411497516) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 9150621006130030886998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277077) (lf 101164465455116) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3490133) (lf 1044956069359321102) (lf 1253509)) (node (lf 90673421238059478307602444) (lf 1026938369496236039) (lf 122058407657532) (lf 90673421238059478307602444)) (node (lf 114912858317001) (lf 13825114190) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980484301) (lf 1022401787874983958) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 3375485) (lf 8560262109091584475156) (lf 11879456911)) (node (lf 1515577) (lf 927843783054671900) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 1080966172667183162) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023651) (lf 1022431476434206768) (lf 2023651) (lf 2023651))) (node (node (lf 3959644171) (lf 123154228576300) (lf 96767761055776) (lf 3959644171)) (node (lf 112713432342723) (lf 1116988373152940076) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212113) (lf 8855446074954330406990) (lf 123710025212113) (lf 123710025212113)) (node (lf 208915598835772) (lf 6493893502061884063756) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 6778363941) (lf 927843783054671877) (lf 127554355527716) (lf 6778363941)) (node (lf 12249124497688531386436) (lf 126455514972206) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108807751488355205487591464) (lf 9150621013826612281444) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277089) (lf 990910674673270796) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 14899314700) (lf 155653)) (node (lf 125355601207428) (lf 1026922978548154426) (lf 8560081975002093977638) (lf 125355601207428)) (node (lf 114912724082885) (lf 7527109347266800336942) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 9372063007504822370404) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1646737) (lf 3490135) (lf 6789077440436839301140) (lf 1646737)) (node (lf 26941189316623) (lf 1026943869403299936) (lf 108864268189756) (lf 26941189316623)) (node (lf 132505178595529) (lf 131955220676686) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584210991) (lf 1022425977131155478) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879587985) (lf 3506557) (lf 1044957169273602068) (lf 11879587985)) (node (lf 16711622809) (lf 1080966172666970140) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882133) (lf 8412679170193105797178) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056371) (lf 15235153968) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 131950321729580) (lf 101165807632416) (lf 18143888236565)) (node (lf 1026930679425286276) (lf 688172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961617) (lf 8855473096552094679118) (lf 123709890961617) (lf 123709890961617)) (node (lf 139104127525053) (lf 5682263784414951669772) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335431) (lf 3211577) (lf 87970459942926) (lf 1335431)) (node (lf 3288670247) (lf 963882479369502796) (lf 122060555993126) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 9298086850338686091310) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052578913616040) (lf 1022408384273760268) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624270987) (lf 3490145) (lf 999887088138846228) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1080990363332509798) (lf 14496235582) (lf 8781442908838841073806)) (node (lf 8855446076609772716176) (lf 136353804124246) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040714415) (lf 1044959918455324698) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 1089564) (lf 103364159832086) (lf 7748434236364146507923)) (node (lf 1126003273486450842) (lf 1035941170838618140) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709622509721) (lf 7896134317226884448332) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980582645) (lf 16845865020) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805764239) (lf 963865986695086126) (lf 990910676015448096) (lf 10805764239)) (node (lf 7896134315035445444742) (lf 1144016568389681196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139018789) (lf 1035951066443415636) (lf 57731139018789) (lf 57731139018789)) (node (lf 140204511707358) (lf 82472767504396) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1613957) (lf 3227973) (lf 8560081961807954444302) (lf 1613957)) (node (lf 12416589993) (lf 1080977169192976462) (lf 108863462883376) (lf 12416589993)) (node (lf 122609573945487) (lf 9150620984139798331438) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941675) (lf 1022425976594284558) (lf 1941675) (lf 1941675))) (node (node (lf 112159850864772) (lf 3391851) (lf 990888684977258516) (lf 112159850864772)) (node (lf 16174686377) (lf 112155286667292) (lf 990910678565584966) (lf 16174686377)) (node (lf 12544308436063486509076) (lf 138553901154406) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507191877809) (lf 1022408385884373028) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963853893275631750) (lf 125353251864604) (lf 90170288537626) (lf 963853893275631750)) (node (lf 16912982202) (lf 1117010363385823260) (lf 16912982202) (lf 16912982202)) (node (lf 190221015138330) (lf 9298122895628379537484) (lf 190221015138330) (lf 190221015138330)) (node (lf 16577781975) (lf 120960238510160) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297054836503805968) (lf 13825531982) (lf 96768029491236) (lf 1297054836503805968)) (node (lf 13490512069) (lf 138546787287084) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 1144050653250650196) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195149) (lf 999889286625263628) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598021) (lf 3440975) (lf 8560172033800502018062) (lf 598021)) (node (lf 26941055131661) (lf 131948912214021) (lf 114361557975096) (lf 26941055131661)) (node (lf 62127843434569) (lf 139650460008506) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389501029) (lf 124804502372372) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 3506547) (lf 1044916484390240276) (lf 2214731791)) (node (lf 4094058517) (lf 13825064988) (lf 4094058517) (lf 4094058517)) (node (lf 122609976631495) (lf 927843783457488954) (lf 122609976631495) (lf 122609976631495)) (node (lf 974899) (lf 1022424878693253158) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 1089580) (lf 14765211674) (lf 10805780629)) (node (lf 13624713411) (lf 1144040757645852700) (lf 13624713411) (lf 13624713411)) (node (lf 17114587351) (lf 1117005965339295822) (lf 17114587351) (lf 17114587351)) (node (lf 1121531563521933496) (lf 127558584336488) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476967587) (lf 16644087928) (lf 1044925280483262500) (lf 11476967587)) (node (lf 614411) (lf 1144040757645852716) (lf 614411) (lf 614411)) (node (lf 57731273498665) (lf 9372026971011221946454) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277079) (lf 882782497342472204) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3506477) (lf 990873291411587086) (lf 155659)) (node (lf 10847144904496058220550) (lf 1080966172666970119) (lf 846767993571999782) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 8412553062806469427246) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 9298276032309361573990) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454317793767374980) (lf 3277145) (lf 6936669407425293664276) (lf 7379454317793767374980)) (node (lf 34637770743823) (lf 1135030259721961477) (lf 118759872987196) (lf 34637770743823)) (node (lf 123709085556937) (lf 14362001492) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735119) (lf 124809469149206) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 3408255) (lf 6789122477532624715798) (lf 1543675923)) (node (lf 34638710399003) (lf 927853678659469340) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332425) (lf 9371909862027747311674) (lf 53332287332425) (lf 53332287332425)) (node (lf 9224480056518695862450) (lf 1022424879901212728) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025429) (lf 139646903238700) (lf 103364830920736) (lf 33537051025429)) (node (lf 56630687948871) (lf 15435874348) (lf 56630687948871) (lf 56630687948871)) (node (lf 8302034753247350751392) (lf 9298239990318203011150) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1139548160517701820) (lf 6493920523659648335884) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597579) (lf 3359035) (lf 999889286759481358) (lf 1597579)) (node (lf 3825541157) (lf 1035940073407561804) (lf 999900284157624368) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 1116988373153251374) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892971) (lf 1022435872064864268) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3424613) (lf 7231862348601457147924) (lf 1155085)) (node (lf 1450033) (lf 1135039056553410672) (lf 15570108478) (lf 1450033)) (node (lf 5704933443) (lf 126458870415456) (lf 5704933443) (lf 5704933443)) (node (lf 62129856716849) (lf 1022413883174158368) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980732527781374738436) (lf 112159112134684) (lf 114359276273686) (lf 83418980732527781374738436)) (node (lf 1548349) (lf 1144027563506122780) (lf 1548349) (lf 1548349)) (node (lf 136904298930329) (lf 9298086866831360507980) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023543) (lf 1022431477776384068) (lf 2023543) (lf 2023543))) (node (node (lf 14966546583) (lf 1035923580733145134) (lf 14899478560) (lf 14966546583)) (node (lf 8486466157489704943750) (lf 1080976068271767596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076771388835266596) (lf 1080989262411497556) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260675) (lf 84671790792716) (lf 3260675) (lf 3260675)))) (node (node (node (lf 581639) (lf 3162439) (lf 999900281875922958) (lf 581639)) (node (lf 1400875) (lf 1144027564110495822) (lf 122060556075056) (lf 1400875)) (node (lf 122609439662223) (lf 9372062977818008420398) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958059) (lf 124809334865934) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 990893083023835156) (lf 81605370723237347941498886)) (node (lf 483379) (lf 123151745122332) (lf 127556637229126) (lf 483379)) (node (lf 12618104419557713788950) (lf 139654083887216) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1085498367919587536) (lf 124805576114212) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410071) (lf 126452897726492) (lf 101165404979226) (lf 3825410071)) (node (lf 12685090993) (lf 1035951066443415580) (lf 12685090993) (lf 12685090993)) (node (lf 16913268957) (lf 9371954907919625748556) (lf 16913268957) (lf 16913268957)) (node (lf 13872496543863466164312) (lf 13959454800) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1297089471455625232) (lf 14362001413) (lf 8560118002699601379364) (lf 1297089471455625232)) (node (lf 14027399365) (lf 1080981565829988396) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777095) (lf 8855446079352376918102) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211535) (lf 7231916387398939181068) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014184452) (lf 3260753) (lf 8560181040999756775438) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 136348368306260) (lf 1044956072177893432) (lf 33538393350157)) (node (lf 62127843418129) (lf 123158993305676) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389500973) (lf 1022435872601735188) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 3408249) (lf 999906879348441108) (lf 3288473613)) (node (lf 3825508373) (lf 15301640220) (lf 3825508373) (lf 3825508373)) (node (lf 122609976533143) (lf 8855364999165921312826) (lf 122609976533143) (lf 122609976533143)) (node (lf 13651122103079349665842) (lf 1022435873809694758) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14563942553) (lf 112155286667269) (lf 6936714450018637217824) (lf 14563942553)) (node (lf 8338874188302428700867) (lf 1135043453861691420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 8412679181188222074958) (lf 53332287299617) (lf 53332287299617)) (node (lf 1121530463204868280) (lf 1818723) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013887651) (lf 17046683653) (lf 108862657576996) (lf 12013887651)) (node (lf 13893198019) (lf 1144052852273938476) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642341) (lf 8486529217773582450784) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277083) (lf 990899679556829196) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3260721) (lf 6051207674188580175886) (lf 548883)) (node (lf 127005338427555) (lf 1144016568389681157) (lf 972868784883220518) (lf 127005338427555)) (node (lf 114912724033677) (lf 7600977388355065577518) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899561) (lf 9372081032898448162936) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033271307) (lf 3473755) (lf 6051252713483388846100) (lf 5033271307)) (node (lf 97318524510375) (lf 1080989263820882020) (lf 127555966140476) (lf 97318524510375)) (node (lf 132505178579089) (lf 16107044948) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 1022405086678351898) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 3539327) (lf 90170020102166) (lf 10403094675)) (node (lf 11584834534455804051498) (lf 1035940071326973980) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769417) (lf 9371954898024021098554) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131093) (lf 1044959920468590648) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477261) (lf 11678031918) (lf 10737926176) (lf 33537319477261)) (node (lf 98531217821735768159698950) (lf 918836583665713196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013430876934635680) (lf 1008923970718318676) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 210015244697710) (lf 7674512144379207122956) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7674593210272011567118) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 1117004866700378188) (lf 103365904662576) (lf 7046897705)) (node (lf 12322920481182758551622) (lf 8486466139891008454702) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811083) (lf 9396051980) (lf 811083) (lf 811083))) (node (node (lf 42333143965709) (lf 3359079) (lf 90169885884436) (lf 42333143965709)) (node (lf 62125695672361) (lf 1135043453861691397) (lf 8560226106682844512324) (lf 62125695672361)) (node (lf 14430134467) (lf 139653010145376) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 1022425977802244128) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10201768068) (lf 113258757996572) (lf 14765178902) (lf 10201768068)) (node (lf 33539064438813) (lf 126450682986524) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117012018962432152) (lf 1026932871938080844) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800679) (lf 16845930564) (lf 8523800679) (lf 8523800679))) (node (node (lf 999887088542466190) (lf 1135002772669693998) (lf 8560036937906308562980) (lf 999887088542466190)) (node (lf 5973286983) (lf 113255335444524) (lf 5973286983) (lf 5973286983)) (node (lf 128108474179749) (lf 1080990361923141716) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 7674566187574735667212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3293511) (lf 8560136005003482988558) (lf 1630343)) (node (lf 3959775243) (lf 123154228576340) (lf 127555160834096) (lf 3959775243)) (node (lf 8781587041621250719886) (lf 12482936890) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056363) (lf 16845488142) (lf 2056363) (lf 2056363))) (node (node (lf 13892722831) (lf 3457393) (lf 7231970434992514236436) (lf 13892722831)) (node (lf 3959840787) (lf 138546786959388) (lf 14765654096) (lf 3959840787)) (node (lf 119311441748167) (lf 7600977394952135344186) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367650955440) (lf 1022431475628900388) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972893717) (lf 136348368306204) (lf 120956614328346) (lf 5972893717)) (node (lf 12617973936) (lf 1035953265466703900) (lf 12617973936) (lf 12617973936)) (node (lf 123710025162959) (lf 9371972922318135263308) (lf 123710025162959) (lf 123710025162959)) (node (lf 136905775456473) (lf 124809335472216) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319057) (lf 15301640197) (lf 7969840206738331500580) (lf 1319057)) (node (lf 15638077641) (lf 1080987063388209196) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394310) (lf 9298185951520720978006) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326223) (lf 7674674273965792755724) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384583) (lf 3391829) (lf 8560262105793049591822) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 139646433132549) (lf 127555697705016) (lf 90673421238059478307651620)) (node (lf 101553901283135817486237712) (lf 136353133035596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177933) (lf 9932922900) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 3506553) (lf 990906277163565076) (lf 5436219409)) (node (lf 11363716799950966112276) (lf 16912449564) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8191327264458147414166) (lf 963872580610719802) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007251) (lf 16845684774) (lf 2007251) (lf 2007251))) (node (node (lf 1946378259) (lf 8926167084) (lf 747685503234785312) (lf 1946378259)) (node (lf 97926090784102505085681668) (lf 837765192095219756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556703776) (lf 9298122896727891165262) (lf 193520556703776) (lf 193520556703776)) (node (lf 2072701) (lf 16846225512) (lf 2072701) (lf 2072701))) (node (node (lf 6778298403) (lf 918836583665713157) (lf 1044956070835716132) (lf 6778298403)) (node (lf 42336231399437) (lf 117659421818926) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 9371981940512506298464) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178785) (lf 990906276626694156) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 84671925010446) (lf 1335429)) (node (lf 1035923583082487942) (lf 927853682350473292) (lf 8560172046994641551398) (lf 1035923583082487942)) (node (lf 130306960629957) (lf 7896134300734210031662) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063144) (lf 1022399588180606988) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403029131) (lf 3375457) (lf 7231844334202947633172) (lf 10403029131)) (node (lf 96218744414351) (lf 1135032459349426276) (lf 13288128574) (lf 96218744414351)) (node (lf 8265082710607389065360) (lf 123159664394326) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040911055) (lf 1022425977399590938) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 2953019399) (lf 7969822184643240591382) (lf 12013723795)) (node (lf 11584834533905444192282) (lf 113255335444508) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103972048137830297584074776) (lf 9298239979323086733370) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1024117) (lf 124809335242812) (lf 1024117) (lf 1024117))) (node (node (lf 10478020867438799912972) (lf 837765197262700590) (lf 108862389141536) (lf 10478020867438799912972)) (node (lf 118211393151171) (lf 1008908577555300396) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892579) (lf 1117010363385823316) (lf 1892579) (lf 1892579)) (node (lf 1720444884563640382) (lf 5682272791614206427148) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 565253) (lf 3350935) (lf 91268994875406) (lf 565253)) (node (lf 15637749927) (lf 1144026464598868044) (lf 11811668016) (lf 15637749927)) (node (lf 122609573945547) (lf 9371909855430677545006) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958125) (lf 1022405085873045518) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017453136398098436) (lf 3228009) (lf 91269397528596) (lf 81000834017453136398098436)) (node (lf 11216124826914660876304) (lf 1144052852877934716) (lf 14899773508) (lf 11216124826914660876304)) (node (lf 12544308436063486623812) (lf 138553766936676) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13577312605488242360368) (lf 1044959918857977888) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1252047977019793414) (lf 117656804573212) (lf 990879889286758426) (lf 1252047977019793414)) (node (lf 8389107757) (lf 139646433132572) (lf 8389107757) (lf 8389107757)) (node (lf 23220338762) (lf 1144026463994544204) (lf 23220338762) (lf 23220338762)) (node (lf 16712130791) (lf 1044959921408114758) (lf 16712130791) (lf 16712130791))) (node (node (lf 122056126677134) (lf 12483354682) (lf 7674638258362913259556) (lf 122056126677134)) (node (lf 7047028805) (lf 117653516222508) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 1117024657037197396) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227913) (lf 6936714439023520940044) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598023) (lf 3457357) (lf 9529966606) (lf 598023)) (node (lf 12550758563) (lf 125353251864660) (lf 122058139222072) (lf 12550758563)) (node (lf 1712209) (lf 126456320278586) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 1022407285298987028) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892968591) (lf 3359091) (lf 103364025614356) (lf 13892968591)) (node (lf 4094107699) (lf 1008901980485435420) (lf 14899937368) (lf 4094107699)) (node (lf 122610110881943) (lf 8412634134196832010298) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 11006664740) (lf 958547) (lf 958547))) (node (node (lf 10268893333) (lf 139646903238684) (lf 990906277566218266) (lf 10268893333)) (node (lf 103366442483872) (lf 1144039658134208540) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321423) (lf 9372081008709192351820) (lf 15101321423) (lf 15101321423)) (node (lf 136905641238713) (lf 14496325720) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15100813457) (lf 15436128358) (lf 103365099356196) (lf 15100813457)) (node (lf 5302231115) (lf 1135032458745249836) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 9298194958719975735382) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 846753699920838668) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384581) (lf 3539285) (lf 14765113358) (lf 1384581)) (node (lf 1433647) (lf 1080981567239487574) (lf 1044938474622795836) (lf 1433647)) (node (lf 123709085573325) (lf 117661569302606) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 1022405086409916438) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 3391869) (lf 118757188632596) (lf 14026940559)) (node (lf 8120639529) (lf 102260219002908) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 1116994970223018042) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 124809335144496) (lf 2023635) (lf 2023635))) (node (node (lf 10404224881745549475850) (lf 123154362794028) (lf 6936804522011184791584) (lf 10404224881745549475850)) (node (lf 125907840311491) (lf 1135002771930857516) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212065) (lf 9298167932724164952142) (lf 123710025212065) (lf 123710025212065)) (node (lf 208915598770236) (lf 7674485122781442850828) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 92370051022980) (lf 927843783054671879) (lf 6789194543922755797030) (lf 92370051022980)) (node (lf 12248998395249496195084) (lf 131953073193006) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 108807751488355205353373736) (lf 9298194966416557129828) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326241) (lf 118756651761676) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 127552744914956) (lf 548869)) (node (lf 1368103) (lf 1026922976333217799) (lf 96768163708966) (lf 1368103)) (node (lf 121510062301387) (lf 7600896323561772761134) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789404841) (lf 9372081021903331885156) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1384601) (lf 3178841) (lf 7969669061156398088212) (lf 1384601)) (node (lf 34637904994319) (lf 1080987064797626464) (lf 990906279847919676) (lf 34637904994319)) (node (lf 132506252353743) (lf 136353267253326) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735143) (lf 1022431474689376278) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 3539325) (lf 14899380244) (lf 14027071633)) (node (lf 136351858360472) (lf 1116994970222805020) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332287348809) (lf 8855401027962940342330) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859795) (lf 16845766704) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 136347495268357) (lf 846764695037116448) (lf 18143888236557)) (node (lf 1026932878448541828) (lf 14362001452) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961569) (lf 9150621001731984375886) (lf 123709890961569) (lf 123709890961569)) (node (lf 1139548161054703836) (lf 5903624713299868942348) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597575) (lf 3227961) (lf 738668408375377934) (lf 1597575)) (node (lf 3825541159) (lf 963882476215304199) (lf 14765309990) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 963865983540953134) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 1022418279878557708) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3514795) (lf 87970862596116) (lf 11476885643)) (node (lf 1071953480082866318) (lf 1117019160351539302) (lf 1802302) (lf 1071953480082866318)) (node (lf 1728595) (lf 138552827412566) (lf 1728595) (lf 1728595)) (node (lf 9372026984762097385646) (lf 15234973722) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1946361877) (lf 1105948) (lf 10066837526) (lf 1946361877)) (node (lf 1126003273486385306) (lf 1080977167783411740) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 136903762043081) (lf 8412643151291691417676) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114405) (lf 124808529051710) (lf 16712114405) (lf 16712114405))) (node (node (lf 14966595735) (lf 963865986829303854) (lf 118757993938976) (lf 14966595735)) (node (lf 8486430125394151096454) (lf 927853678659469356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 1080987063388209236) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1148555360443678942) (lf 5903651734897633214476) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 122887) (lf 3260741) (lf 96766553096206) (lf 122887)) (node (lf 15637815465) (lf 1080977169327194190) (lf 990906279042613296) (lf 15637815465)) (node (lf 122609439695047) (lf 9371981913024715604014) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958115) (lf 936826794463068174) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 3457387) (lf 999895884231999508) (lf 1171471)) (node (lf 16174686353) (lf 113254932512796) (lf 118760544075846) (lf 16174686353)) (node (lf 1761367) (lf 139653412798566) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 1022418281489170468) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 125351036682247) (lf 990888685379911706) (lf 1253401)) (node (lf 69823216705583) (lf 1135024762163740700) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103322218701) (lf 9371909871923351961676) (lf 139103322218701) (lf 139103322218701)) (node (lf 2039929) (lf 124809335406672) (lf 2039929) (lf 2039929))) (node (node (lf 10625756950164750401552) (lf 688133) (lf 7969822192339821985828) (lf 10625756950164750401552)) (node (lf 14027399367) (lf 139646433132588) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 1144052852273938516) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244301) (lf 90169349013516) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204817) (lf 3457359) (lf 107761669537806) (lf 204817)) (node (lf 33538124898317) (lf 131950321729620) (lf 990910677626060856) (lf 33538124898317)) (node (lf 62128917192783) (lf 113263388508236) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693645) (lf 1130511268542185492) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 3539315) (lf 9932619796) (lf 3288473615)) (node (lf 3422855189) (lf 688156) (lf 3422855189) (lf 3422855189)) (node (lf 122609976631447) (lf 7896134307331279798330) (lf 122609976631447) (lf 122609976631447)) (node (lf 811091) (lf 1022425978204897318) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 1105964) (lf 14899429402) (lf 12416393365)) (node (lf 14161584323) (lf 1117024657037197340) (lf 14161584323) (lf 14161584323)) (node (lf 17114587343) (lf 1135020364117213262) (lf 17114587343) (lf 17114587343)) (node (lf 1121531563521802424) (lf 1802339) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013838499) (lf 16643981319) (lf 11006361636) (lf 12013838499)) (node (lf 13893214411) (lf 1135039055815114796) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642343) (lf 9298276023513268551766) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293463) (lf 120955674804236) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 999880490666328078) (lf 286731)) (node (lf 10847144907794660253702) (lf 1116994970222804997) (lf 103365233573926) (lf 10847144907794660253702)) (node (lf 121509793849485) (lf 8855274920576303972398) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789388489) (lf 9372063008604333998182) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1138699) (lf 3359067) (lf 990876590349172756) (lf 1138699)) (node (lf 34637770711055) (lf 1135030260460388448) (lf 1044956072446328892) (lf 34637770711055)) (node (lf 132505178579145) (lf 15033172052) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735087) (lf 1044959918186889238) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812111379) (lf 3441023) (lf 7969714098252183502870) (lf 1812111379)) (node (lf 33539064422427) (lf 963882476215304220) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769429) (lf 8412724206189379584058) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007157) (lf 1022425979412856888) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025421) (lf 139646432804871) (lf 882793492458749984) (lf 33537051025421)) (node (lf 98530627489893313900199942) (lf 16107044908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976714764448) (lf 9372026966613175435342) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9335178535360133824700) (lf 6936642381429482881036) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3391803) (lf 8560027918612425900046) (lf 1335443)) (node (lf 7046766629) (lf 1080976068271767557) (lf 8560118009296671146032) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 1135002771931168814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909411) (lf 122055186735116) (lf 909411) (lf 909411))) (node (node (lf 24740957888523) (lf 3457381) (lf 7969732111551181389844) (lf 24740957888523)) (node (lf 62125695688749) (lf 1144046255204073477) (lf 990900782826569796) (lf 62125695688749)) (node (lf 5704933395) (lf 131956428636256) (lf 5704933395) (lf 5704933395)) (node (lf 62129722695761) (lf 1022418281220735008) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83572884127876) (lf 112155286536199) (lf 990910675344359446) (lf 83572884127876)) (node (lf 4094124077) (lf 117653516222492) (lf 4094124077) (lf 4094124077)) (node (lf 1117015867454570696) (lf 9371873843126332932172) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523817079) (lf 124809335308356) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966546575) (lf 1080959577006932014) (lf 127554087092256) (lf 14966546575)) (node (lf 1646665) (lf 1117004865827602476) (lf 1646665) (lf 1646665)) (node (lf 130307766132933) (lf 1117018059967332436) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293443) (lf 6493974566855176880140) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1171591) (lf 3211591) (lf 8560117990604973473806) (lf 1171591)) (node (lf 3154485291) (lf 117653516222469) (lf 1044956071641022512) (lf 3154485291)) (node (lf 131405532684431) (lf 9372080992216517935150) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859787) (lf 138003608616974) (lf 1859787) (lf 1859787))) (node (node (lf 9961593105863934074886) (lf 3375473) (lf 999900282278576148) (lf 9961593105863934074886)) (node (lf 417827) (lf 126450682658844) (lf 8560262142076933308496) (lf 417827)) (node (lf 103367511405016791359471638) (lf 138555109113976) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587504) (lf 1130511269615927332) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893719) (lf 131948911755269) (lf 990895282449776666) (lf 5972893719)) (node (lf 12685090977) (lf 1080987063388209180) (lf 12685090977) (lf 12685090977)) (node (lf 138553499295948) (lf 8486529206778466173004) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496543863466164280) (lf 15235416144) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10625756950164750401552) (lf 14362386518) (lf 101166076067876) (lf 10625756950164750401552)) (node (lf 14564270277) (lf 1117010363385823276) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 9298167937122211463254) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244303) (lf 7674638245168773726220) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1106053) (lf 3293521) (lf 108861181181966) (lf 1106053)) (node (lf 59926672416781) (lf 136347495596039) (lf 14765457464) (lf 59926672416781)) (node (lf 62128917192777) (lf 125358016593996) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315497005) (lf 120956211978260) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 3424633) (lf 8560172037099036901396) (lf 5435957261)) (node (lf 4093943829) (lf 15435874332) (lf 4093943829) (lf 4093943829)) (node (lf 135804653068439) (lf 9150512904345811009594) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023669) (lf 138003608813606) (lf 2023669) (lf 2023669))) (node (node (lf 14564139161) (lf 112159112134700) (lf 738678303980027936) (lf 14564139161)) (node (lf 1613893) (lf 1144050653250650140) (lf 1613893) (lf 1613893)) (node (lf 193520556769360) (lf 8486466157483194499150) (lf 193520556769360) (lf 193520556769360)) (node (lf 2072827) (lf 1859806) (lf 2072827) (lf 2072827))) (node (node (lf 8338730055520019054755) (lf 17046741118) (lf 114360215797796) (lf 8338730055520019054755)) (node (lf 13893197963) (lf 102266258800686) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227529) (lf 8855464099248444571744) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375389) (lf 8560172032700990390284) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 7305586271203111387150) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 1144016568860000314) (lf 120957419634726) (lf 783718705347707014)) (node (lf 130306960662733) (lf 7896125293534955274286) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803273) (lf 1022395190134030348) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1812062219) (lf 3490139) (lf 6789122476433113088020) (lf 1812062219)) (node (lf 97318524510351) (lf 1117018059967332357) (lf 972885277557686334) (lf 97318524510351)) (node (lf 132506252353737) (lf 16643981396) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 1022407285701640218) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 136348368306183) (lf 7305658333195195957270) (lf 12013707411)) (node (lf 11584834534455804051482) (lf 1080976068271767580) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769369) (lf 9150611983537613340730) (lf 66526963769369) (lf 66526963769369)) (node (lf 991349) (lf 15235219512) (lf 991349) (lf 991349))) (node (node (lf 33537050976269) (lf 11677319175) (lf 107762877497376) (lf 33537050976269)) (node (lf 118211393167559) (lf 927843783054671916) (lf 118211393167559) (lf 118211393167559)) (node (lf 827491) (lf 1026938369496236116) (lf 827491) (lf 827491)) (node (lf 1720444884563640382) (lf 990873291277369356) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 106501) (lf 3522875) (lf 990883187016384526) (lf 106501)) (node (lf 11342766245) (lf 1117004865827602439) (lf 882802288551772208) (lf 11342766245)) (node (lf 100949364581849158054887438) (lf 8855401021365870575662) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811051) (lf 15234859020) (lf 811051) (lf 811051))) (node (node (lf 42334217805837) (lf 3408231) (lf 6494001592850987663380) (lf 42334217805837)) (node (lf 62125695672337) (lf 1144050653720461432) (lf 114362363281476) (lf 62125695672337)) (node (lf 14430134419) (lf 126459138850916) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 1022431475360464928) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 5637373957) (lf 14899396630) (lf 1237015)) (node (lf 68723570860077) (lf 131948912214044) (lf 68723570860077) (lf 68723570860077)) (node (lf 9150593986187843141784) (lf 1080976068271833164) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523800663) (lf 1022431477910601798) (lf 8523800663) (lf 8523800663))) (node (node (lf 122056529363094) (lf 1144009971790233646) (lf 91270471270436) (lf 122056529363094)) (node (lf 7047028807) (lf 963883575726948396) (lf 7047028807) (lf 7047028807)) (node (lf 134705543946405) (lf 1117019159478976596) (lf 134705543946405) (lf 134705543946405)) (node (lf 3383707) (lf 990879888347234316) (lf 3383707) (lf 3383707)))) (node (node (node (lf 139271) (lf 3342663) (lf 103363622961166) (lf 139271)) (node (lf 11745452195) (lf 123151745449991) (lf 990895284463042616) (lf 11745452195)) (node (lf 8781650092566125297806) (lf 117660227125306) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1663147) (lf 1022399588717477908) (lf 1663147) (lf 1663147))) (node (node (lf 113811198713999) (lf 3482023) (lf 7969840197942238478356) (lf 113811198713999)) (node (lf 12550824099) (lf 139646432804892) (lf 14899871824) (lf 12550824099)) (node (lf 119311441748119) (lf 918836584202731578) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085497268139327664) (lf 1022435873675477028) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825475609) (lf 136347495137287) (lf 10335272986) (lf 3825475609)) (node (lf 12617973920) (lf 1080989262411497500) (lf 12617973920) (lf 12617973920)) (node (lf 140202833862871) (lf 9371981929517390020684) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905775456441) (lf 122060287008856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15100813457) (lf 15301910628) (lf 990895283120865316) (lf 15100813457)) (node (lf 15638143177) (lf 1135030259721961516) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394278) (lf 9371972927815693402198) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178773) (lf 990893082486964236) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646727) (lf 3424597) (lf 118756785979406) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 139646903238740) (lf 936852081955291196) (lf 90673421238059478307651596)) (node (lf 101553901350691461298454544) (lf 138552156323916) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980484325) (lf 15234924564) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956877) (lf 3187075) (lf 999913476418306068) (lf 9731956877)) (node (lf 11363716799950563344404) (lf 17046683676) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 9076798002144061571222) (lf 1008908577555513402) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007219) (lf 1130506872374657072) (lf 2007219) (lf 2007219))) (node (node (lf 1946378251) (lf 5637505031) (lf 91270202834976) (lf 1946378251)) (node (lf 97926681079912863791333380) (lf 95663149137964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401054597152) (lf 9371909873022863589454) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 208915598835820) (lf 5534662810227242549260) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3020234789) (lf 918836587491065914) (lf 14765293604) (lf 3020234789)) (node (lf 44535388872717) (lf 123156980039726) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 9298240000213807661152) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211553) (lf 999913475881435148) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 6493974567954688507918) (lf 1597573)) (node (lf 1035923583015338118) (lf 112155823800325) (lf 108862791794726) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 8486430111093989425198) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855486620552901755048) (lf 1022401787203895308) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476770955) (lf 3408225) (lf 7674566191972782178324) (lf 11476770955)) (node (lf 131403384938639) (lf 1135032459483644004) (lf 120960238354494) (lf 131403384938639)) (node (lf 8855378520966094717072) (lf 125358687682646) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911023) (lf 1022431474957811738) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 95666437472284) (lf 990893083158052886) (lf 14161207443)) (node (lf 103916399648923) (lf 963883575726948380) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048137830297449857048) (lf 9372026955618059157562) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852564565) (lf 1044959920737026108) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805797015) (lf 918829990421299246) (lf 990906277968871456) (lf 10805797015)) (node (lf 127007486173379) (lf 1026922976333217836) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859779) (lf 1135024762163740756) (lf 1859779) (lf 1859779)) (node (lf 1148555360443678942) (lf 7969669056758351577100) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1155205) (lf 3547567) (lf 7674638246268285353998) (lf 1155205)) (node (lf 11879653541) (lf 113258623828046) (lf 7969876242132420296752) (lf 11879653541)) (node (lf 122609573945543) (lf 9298167915131978907694) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941731) (lf 1022407284896333838) (lf 1941731) (lf 1941731))) (node (node (lf 79174300680324) (lf 3309929) (lf 792714902438805524) (lf 79174300680324)) (node (lf 11879702697) (lf 95660598984732) (lf 127556503011396) (lf 11879702697)) (node (lf 12544182333624451366932) (lf 139653278580836) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13577312604388730732592) (lf 10738229280) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118207768879251) (lf 123151744991237) (lf 999887088541499418) (lf 118207768879251)) (node (lf 8389107741) (lf 1026938369496236060) (lf 8389107741) (lf 8389107741)) (node (lf 23220338714) (lf 8486466156383682871372) (lf 23220338714) (lf 23220338714)) (node (lf 16712130775) (lf 15235334214) (lf 16712130775) (lf 16712130775))) (node (node (lf 1318945) (lf 13691297868) (lf 990888686051000356) (lf 1318945)) (node (lf 5973352521) (lf 123151745450028) (lf 5973352521) (lf 5973352521)) (node (lf 9003056068993060733092) (lf 1135039055815114836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260681) (lf 7231862344203410636812) (lf 3260681) (lf 3260681)))) (node (node (node (lf 139269) (lf 3490125) (lf 7305793436785970806798) (lf 139269)) (node (lf 12550758539) (lf 125351037140999) (lf 1044936275599540280) (lf 12550758539)) (node (lf 53331750412365) (lf 131953878499386) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389533805) (lf 1022418280415428628) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842263877932630150) (lf 3391859) (lf 882786895388983316) (lf 7600842263877932630150)) (node (lf 3825623077) (lf 1135002771930857500) (lf 1818844) (lf 3825623077)) (node (lf 135804250415303) (lf 8855355991966666555450) (lf 135804250415303) (lf 135804250415303)) (node (lf 958515) (lf 15235055652) (lf 958515) (lf 958515))) (node (node (lf 10805780631) (lf 139646432673799) (lf 114359544709146) (lf 10805780631)) (node (lf 1597507) (lf 1080990361923141660) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 963883575726997582) (lf 17114603743) (lf 17114603743)) (node (lf 136905641107641) (lf 15235481688) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1335331) (lf 15436144742) (lf 882795691482005540) (lf 1335331)) (node (lf 630859) (lf 1144039658134208556) (lf 630859) (lf 630859)) (node (lf 62129454243941) (lf 9371981935014948159574) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162391) (lf 990895281510252556) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646725) (lf 3359063) (lf 14899331086) (lf 1646725)) (node (lf 26941189349415) (lf 1117010363385823237) (lf 12616974396) (lf 26941189349415)) (node (lf 132505178595533) (lf 123159127523406) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211047) (lf 1022407285433204758) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 3416479) (lf 122060555845652) (lf 10805715085)) (node (lf 8120639513) (lf 963872580610506780) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 1135009369000935482) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 124809469362224) (lf 2023603) (lf 2023603))) (node (node (lf 12550627475) (lf 125351036813317) (lf 7969822190140798730272) (lf 12550627475)) (node (lf 125907840344261) (lf 1144009971319816236) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179345) (lf 9371954909019137376334) (lf 123710025179345) (lf 123710025179345)) (node (lf 1711436585663037500) (lf 7969633027961332547596) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1026913085091496068) (lf 102260219002885) (lf 792724798043455526) (lf 1026913085091496068)) (node (lf 12249124497688531386380) (lf 136351119769646) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404901) (lf 9371981942711529554020) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162407) (lf 122060555780108) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3440941) (lf 6493920524759159963662) (lf 90119)) (node (lf 10846892702916925472774) (lf 1026922978682372154) (lf 8560118003799113007142) (lf 10846892702916925472774)) (node (lf 114912724082829) (lf 837765193840148526) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 9298240003512342544486) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1646745) (lf 3211609) (lf 82473304375316) (lf 1646745)) (node (lf 34637770743847) (lf 1117015861816655968) (lf 114361826410556) (lf 34637770743847)) (node (lf 123709085573265) (lf 138552290541646) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449927759) (lf 1022435872735952918) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 3359103) (lf 127553281785876) (lf 14027202705)) (node (lf 1531963) (lf 1135009369000722460) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 9150548933142830039098) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 1022420481854636088) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 136348368306220) (lf 990895282852429856) (lf 33537319477275)) (node (lf 1026932878649892996) (lf 15033172012) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890896033) (lf 9298194954321929224270) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548161054703804) (lf 6051198665889813790732) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1204363) (lf 3277113) (lf 7305649321597894688782) (lf 1204363)) (node (lf 7046766631) (lf 1026932871938015237) (lf 14899527718) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 1008901980485746734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 1022425976460066828) (lf 893027) (lf 893027))) (node (node (lf 13624369291) (lf 3375461) (lf 6936714443421567451156) (lf 13624369291)) (node (lf 1071953480082833550) (lf 1135033558861054054) (lf 127558247841854) (lf 1071953480082833550)) (node (lf 5839167571) (lf 139652339056726) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1022407286104293408) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 102263507337244) (lf 990900779739562006) (lf 46731190542357)) (node (lf 9224218816401005428890) (lf 1117005965339246620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043033) (lf 8855365009061525962828) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549861) (lf 1859646) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966595727) (lf 1008901983103090734) (lf 122060555943968) (lf 14966595727)) (node (lf 8486466154191170060422) (lf 963882476215304236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 1135030259721961556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162371) (lf 6936669403027247153164) (lf 3162371) (lf 3162371)))) (node (node (node (lf 188423) (lf 3293509) (lf 7305739393590442262542) (lf 188423)) (node (lf 15637881001) (lf 1135020364721520718) (lf 114361021104176) (lf 15637881001)) (node (lf 113813078204559) (lf 9298239972726016966702) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056431) (lf 1022431474152505358) (lf 2056431) (lf 2056431))) (node (node (lf 9961448974183116652550) (lf 3506539) (lf 96766955749396) (lf 9961448974183116652550)) (node (lf 1080961229026295952) (lf 5637505052) (lf 14765572166) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 136355548954736) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 1022420480512458788) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910037) (lf 125353386082332) (lf 96767358402586) (lf 1677910037)) (node (lf 174826577149998) (lf 1144031961552699420) (lf 174826577149998) (lf 174826577149998)) (node (lf 138553499295948) (lf 8412724216084984234060) (lf 138553499295948) (lf 138553499295948)) (node (lf 66528440164409) (lf 124809469624400) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1297089471455658008) (lf 1089620) (lf 990893084097576996) (lf 1297089471455658008)) (node (lf 14564270279) (lf 1008923970718318636) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 8412724221582542372950) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326221) (lf 7674593209172499939340) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335889) (lf 3178833) (lf 7969885230639977381902) (lf 335889)) (node (lf 33538393350181) (lf 131950455947348) (lf 118759604551736) (lf 33538393350181)) (node (lf 62127843434513) (lf 13690896460) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315693613) (lf 1022425976996937748) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957263) (lf 3252619) (lf 7969876226739257507860) (lf 5435957263)) (node (lf 4094107685) (lf 14362001436) (lf 4094107685) (lf 4094107685)) (node (lf 118211661586583) (lf 8265069188806141919290) (lf 118211661586583) (lf 118211661586583)) (node (lf 811059) (lf 936839988602601510) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 102258474057733) (lf 127553684439066) (lf 14563877013)) (node (lf 13624729795) (lf 1135039055815114780) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621446862) (lf 1144027563506171982) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 9187586568371679461560) (lf 1859804) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11476983971) (lf 16912449541) (lf 990899681167441956) (lf 11476983971)) (node (lf 13758980291) (lf 1144046255204073516) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243913) (lf 9372062999808240975958) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326231) (lf 1044912086343729164) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 8559955861018387841038) (lf 548875)) (node (lf 127004935774371) (lf 1116994971095728186) (lf 882796790993633318) (lf 127004935774371)) (node (lf 121510062301381) (lf 9150422825756193669166) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388457) (lf 9372081023002843512934) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1006739467) (lf 3391835) (lf 999883789603913748) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1144037459580928096) (lf 14765490236) (lf 91277957943850287122169894)) (node (lf 132506252353741) (lf 15301640276) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449731119) (lf 15234940950) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812127763) (lf 3473791) (lf 990879889018322966) (lf 1812127763)) (node (lf 34638576115739) (lf 1008918473160097820) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332377) (lf 8855446063959214129210) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389599349) (lf 1022431476971077688) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888187405) (lf 139647037456428) (lf 120957016981536) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 16912449580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714698912) (lf 9372062995410194464846) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2089087) (lf 666609714825691148) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3440955) (lf 90169483231246) (lf 1597587)) (node (lf 3825606697) (lf 1080976069681348684) (lf 101166881374256) (lf 3825606697)) (node (lf 1695823) (lf 1144009971320127534) (lf 1695823) (lf 1695823)) (node (lf 909387) (lf 124809469067276) (lf 909387) (lf 909387))) (node (node (lf 42333143932939) (lf 3506533) (lf 990882087907393556) (lf 42333143932939)) (node (lf 62125695688745) (lf 1144046255673950320) (lf 7969930296323065118788) (lf 62125695688745)) (node (lf 712787) (lf 136354475212896) (lf 712787) (lf 712787)) (node (lf 62129722499121) (lf 1022420480244023328) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83572884127876) (lf 112159246352412) (lf 118757322850326) (lf 83572884127876)) (node (lf 4094124061) (lf 123151745450012) (lf 4094124061) (lf 4094124061)) (node (lf 1008925627905540248) (lf 963882476215369804) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147495) (lf 1044959921273897028) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966513807) (lf 1116988374025961518) (lf 747687702258040868) (lf 14966513807)) (node (lf 4899528773) (lf 1135019264605519916) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132901) (lf 1135032458745249876) (lf 130307766132901) (lf 130307766132901)) (node (lf 3416479) (lf 6936696424625011425292) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3227975) (lf 101164599672846) (lf 1237127)) (node (lf 3959791659) (lf 117656670355540) (lf 14765391920) (lf 3959791659)) (node (lf 8781650092566125297862) (lf 112162668904506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859755) (lf 1044959917650018318) (lf 1859755) (lf 1859755))) (node (node (lf 96216999387275) (lf 3408241) (lf 101165002326036) (lf 96216999387275)) (node (lf 417811) (lf 131948911886364) (lf 118761215164496) (lf 417811)) (node (lf 12618104419007622332438) (lf 139654620758136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8892402629997261095088) (lf 1022425978070679588) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797333) (lf 131950321729564) (lf 999902481704517658) (lf 2214797333)) (node (lf 12685025441) (lf 1135030259721961500) (lf 12685025441) (lf 12685025441)) (node (lf 16913244364) (lf 9150611993433217990732) (lf 16913244364) (lf 16913244364)) (node (lf 13872496543863466033208) (lf 16846028880) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1319065) (lf 14362001415) (lf 846766894060372004) (lf 1319065)) (node (lf 15638012101) (lf 1135024762163740716) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 8486529212276024311894) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260687) (lf 990888684440387596) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187975) (lf 3342673) (lf 990906276760911886) (lf 1187975)) (node (lf 33538124849165) (lf 138547391594580) (lf 1044957171689521208) (lf 33538124849165)) (node (lf 62128917192721) (lf 126457528238156) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177957) (lf 124809469132820) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 3449251) (lf 107762072190996) (lf 3288604689)) (node (lf 7852040213) (lf 16107044892) (lf 7852040213) (lf 7852040213)) (node (lf 135804116066455) (lf 9298086856935755857978) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056437) (lf 1044959919260631078) (lf 2056437) (lf 2056437))) (node (node (lf 7969822190145161576596) (lf 113258623778860) (lf 999889287967440928) (lf 7969822190145161576596)) (node (lf 46734412161093) (lf 1144052852273938460) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401054597152) (lf 8855401038958056620110) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2089211) (lf 2056414) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 17046683655) (lf 118758262374436) (lf 1351717)) (node (lf 1679437) (lf 113261375242286) (lf 1679437) (lf 1679437)) (node (lf 62129454227497) (lf 9371972933313251541088) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490077) (lf 107761535320076) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 82472901722126) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1144016568389681159) (lf 1044926379994890278) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 8265060175009817395246) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803241) (lf 666609717308719116) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885804043) (lf 3539291) (lf 6936696429023057936404) (lf 2885804043)) (node (lf 97318524477583) (lf 1117018060839911524) (lf 120959432949822) (lf 97318524477583)) (node (lf 132506252353681) (lf 16912449620) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 1022418280818081818) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 2953019397) (lf 91269531746326) (lf 14161191059)) (node (lf 11584834534455803985946) (lf 1135019264605519900) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 103971162662587912732344344) (lf 9298185936127558189114) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566565) (lf 16845832248) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478020867438799962132) (lf 11678048302) (lf 7674737335355692335136) (lf 10478020867438799962132)) (node (lf 127007486189767) (lf 102260219002924) (lf 127007486189767) (lf 127007486189767)) (node (lf 843875) (lf 1035945568885194836) (lf 843875) (lf 843875)) (node (lf 210015244697662) (lf 999880490532110348) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 172037) (lf 3162431) (lf 999890386271125518) (lf 172037)) (node (lf 11879653543) (lf 1135019265209892940) (lf 120958090723376) (lf 11879653543)) (node (lf 12322920481182758551566) (lf 9150548926545760272430) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 614443) (lf 16845471756) (lf 614443) (lf 614443))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 747678906165018644) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 1144052852273938437) (lf 8560262135479863541828) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 131956697071716) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225344864161882050265136) (lf 1022435873407041568) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1252013892092182534) (lf 8926167068) (lf 127553416003606) (lf 1252013892092182534)) (node (lf 68723570860061) (lf 136347495596060) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117015867454455960) (lf 1117004865827668044) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7986798679) (lf 1022435875957178438) (lf 7986798679) (lf 7986798679))) (node (node (lf 122056529363086) (lf 12482723845) (lf 6789194542823244169252) (lf 122056529363086)) (node (lf 5436416069) (lf 1117005965339246636) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 1135033558256894036) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178761) (lf 999887087601975308) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204807) (lf 3375437) (lf 120955809021966) (lf 204807)) (node (lf 12550791339) (lf 123154362794068) (lf 103366441533496) (lf 12550791339)) (node (lf 8781650092566125265038) (lf 123157785346106) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023323630321834) (lf 1022401787740766228) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11745222795) (lf 3506545) (lf 990895282047123476) (lf 11745222795)) (node (lf 12550824083) (lf 11677319196) (lf 127557308317776) (lf 12550824083)) (node (lf 122610110881991) (lf 7896125300132025040954) (lf 122610110881991) (lf 122610110881991)) (node (lf 974965) (lf 124809335046180) (lf 974965) (lf 974965))) (node (node (lf 5972959257) (lf 138547391594524) (lf 990899680496353306) (lf 5972959257)) (node (lf 12617908384) (lf 1117018059967332380) (lf 12617908384) (lf 12617908384)) (node (lf 15101321431) (lf 9298239989218691383372) (lf 15101321431) (lf 15101321431)) (node (lf 136905775325369) (lf 124809469689944) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1843361) (lf 15301927012) (lf 999902482375606308) (lf 1843361)) (node (lf 8560262142083443769540) (lf 1144037459110920236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076843046387410583718) (lf 8855473100950141190230) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195157) (lf 999900281741705228) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187973) (lf 3473749) (lf 122060555796494) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 1008923970718318599) (lf 972880879511126076) (lf 90673421238057828838834188)) (node (lf 101553901350691461164236816) (lf 139651667968076) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906676941) (lf 16845537300) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715087) (lf 3219847) (lf 114359142055956) (lf 10805715087)) (node (lf 11363716799950965997588) (lf 918836583665713180) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9076770979996205891734) (lf 1026922976333430842) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056439) (lf 936845486160740400) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 123151745122309) (lf 7674638256163890004000) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 963865983540641836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212121) (lf 8412724217184495861838) (lf 123710025212121) (lf 123710025212121)) (node (lf 1711436585663037500) (lf 5903597691702104670220) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 6778331173) (lf 918836583665713159) (lf 14899511332) (lf 6778331173)) (node (lf 59928551661581) (lf 125356003328046) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751456828358694338600) (lf 9372063005305799114848) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244321) (lf 114358605185036) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 7674566188674247294990) (lf 1138823)) (node (lf 1384489) (lf 112159112200268) (lf 114360350015526) (lf 1384489)) (node (lf 130305886822541) (lf 8855364992568851546158) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150634525732254580904) (lf 1022405085738827788) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624254603) (lf 3440993) (lf 7969714097152671875092) (lf 13624254603)) (node (lf 792729753094504590) (lf 1144039658604183652) (lf 13959299134) (lf 792729753094504590)) (node (lf 8855446076609906966672) (lf 126458199326806) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718415) (lf 1022435873004388378) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 95666571690012) (lf 101165136543766) (lf 12013756563)) (node (lf 103916399583387) (lf 1008919572671741980) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509769) (lf 9372062984415078187066) (lf 123709622509769) (lf 123709622509769)) (node (lf 958565) (lf 12617277500) (lf 958565) (lf 958565))) (node (node (lf 10805797007) (lf 95663149137925) (lf 999913477223612448) (lf 10805797007)) (node (lf 127008023044291) (lf 1080966172666970156) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 1144031961552699476) (lf 1859747) (lf 1859747)) (node (lf 140204511772910) (lf 990874390789013516) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1220741) (lf 3178821) (lf 990888684574605326) (lf 1220741)) (node (lf 12416524453) (lf 113255335444487) (lf 990899681972748336) (lf 12416524453)) (node (lf 114912858267791) (lf 9371972905825460846638) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056429) (lf 1022408384407977998) (lf 2056429) (lf 2056429))) (node (node (lf 918813498284261508) (lf 3342697) (lf 7305703368091958116372) (lf 918813498284261508)) (node (lf 11879702673) (lf 360476) (lf 8560226107782356140102) (lf 11879702673)) (node (lf 12544308436063486623764) (lf 131956831289446) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507192074449) (lf 15235022880) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429659287) (lf 123154228576284) (lf 87971265249306) (lf 14429659287)) (node (lf 68723570745373) (lf 1035945568885194780) (lf 68723570745373) (lf 68723570745373)) (node (lf 23220273178) (lf 8855401037858544992332) (lf 23220273178) (lf 23220273178)) (node (lf 17114783975) (lf 16845946950) (lf 17114783975) (lf 17114783975))) (node (node (lf 53328528777241) (lf 13825064965) (lf 999895885305741348) (lf 53328528777241)) (node (lf 7047094345) (lf 131948912214060) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 1144046255204073556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 7674584201973245181964) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204805) (lf 3359055) (lf 7674728318260832927758) (lf 204805)) (node (lf 837765199679471754) (lf 126452763508820) (lf 12348538936) (lf 837765199679471754)) (node (lf 62127843434573) (lf 136351925076026) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194637) (lf 846758100450377748) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 3424627) (lf 120956211675156) (lf 1187857)) (node (lf 3825623061) (lf 12482723868) (lf 15571058792) (lf 3825623061)) (node (lf 119311441649815) (lf 9150503897146556252218) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 16845668388) (lf 974947) (lf 974947))) (node (node (lf 12416393367) (lf 95666437472300) (lf 118757591285786) (lf 12416393367)) (node (lf 4765294659) (lf 1117019159478976540) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 1008919572671791182) (lf 140202699579599) (lf 140202699579599)) (node (lf 136904835801273) (lf 16846094424) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2617548835) (lf 16107044869) (lf 936838887815757860) (lf 2617548835)) (node (lf 647243) (lf 1080990361923141676) (lf 647243) (lf 647243)) (node (lf 66527500755045) (lf 9150666042126304673878) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211543) (lf 999902480764993548) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253521) (lf 3424599) (lf 127552879132686) (lf 1253521)) (node (lf 26941189349391) (lf 1117010363385823239) (lf 8560172059089269456956) (lf 26941189349391)) (node (lf 114912858316945) (lf 125358150811726) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523751535) (lf 1022408384944848918) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456909) (lf 3441021) (lf 1044956069761974292) (lf 11879456909)) (node (lf 1405189058262794264) (lf 1008908577555300380) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332287348821) (lf 1144016568389894202) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056419) (lf 138003608895536) (lf 2056419) (lf 2056419))) (node (node (lf 12550627467) (lf 125353251864620) (lf 990893083829141536) (lf 12550627467)) (node (lf 918844288368394372) (lf 12482723884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179297) (lf 9150611994532729618510) (lf 123710025179297) (lf 123710025179297)) (node (lf 1711436585663037500) (lf 990869992742436876) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1026913085091496068) (lf 102263507550266) (lf 990888686185218086) (lf 1026913085091496068)) (node (lf 12249124496039062568972) (lf 138550143057966) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835916005) (lf 9372026978707803340900) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227943) (lf 1044956069225103372) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p37106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc45ce4a07940e4d0c1988a02940f0cc45034a9d88b61dbc3b88e051a2e2a6c54e8dfb01161a1424484931b0235445ed820307be19b4127832d1d924f3c1348ef4a87b5124a1d86f70dde1d8c30b86152879512e54d8a9d285d50f6791943d065a0cc45ed543d8c8e1dc45038a03287a022c368810506b55126a1d86f70dde3c8c18187651e2e059c1748e76a88f1bdc377876102da1d8a5cec33b173951162c1854aa887124ca20c5471ed13dbe2b38f6ea87f21c425f543d940e280ca17543b8ee20d0a3dec51d00d61ef444554398f76239c434543786961b32a1ac04d05512a8654f8aa1011550ce07d808aa86305b404548958e6a12bc29e8895114a20cc48883170c621e6aa17c2c50586022aa16c697054950ae0a58159099550a697387190c521dd22a1c31727f2150aa13c2d705aa4ee29a5c76f26954fe641a883d112d4cb63b7873f0d321e7a446d32d11194e9e9fc879e90ff23bc43f48c18c721acc9d388c0a84b168c8fb54238cfe1cd49775421820e022a9a4c1772691507e41e88349173235445c541d8aba4baaa0dc3a10ba5241e483882b28331e54a0bc6e30625505699988f8a8270d04995c771265550461a08788a81f23f444e485f91f2242442f45c98b2e1722a06c7330d0a1e4a9dac38b0b89228e45193b4a6574cac19047878ce21e1aa05c0b506e20ffaa04c47d08a54f461f2842291870f3c045488f911e230c9e8540787be4c86257853a8f131dc43c4878b0dea4c823f4c8f50fd150163fc94038f7a01aa412c8e7104920a644c8828a80312bc26553ff8b9a187a3dac7b510094ff633986caa7f74fb43c953f98dfa0c829fbc67f0f254fd634b86d0a7e7231431c53f1816a400a3cec7410f391ebe3d788faa7df117c35c53ed920e242c3da87af11f2223c9c4d3890c521dea9f5c3dd25cd4e8e1ee866927454fa63b8825706494f9e06d8454a78f228c9da888d0f261ed436b93c6a7cb242444653b58a7e14f431793b4a7c71a2c3cc47a38d261e8a451c90712161ed43d788f9111e4f8a3d9c7b311454f8e29f853d0c521b6c3ba539d8a9a4b72298c66b273914b629680870a614f863b887a4a7bf0d042a543298ee20ca227cc7710e821e82279c4f90df613ca9eec3ed07d600ca9edc775271e4f6639986850f294f5e2cd869b07421d0c2ec477f8e321dfa9eac23b046a16e29e9c59b0b3e085a977d2ef0f254f4629d86e50c714f3e1fe938510ae1b949e6c7b5118218e29e5c77d0c7223e448488c0a7931ecc44a53c791f21dd29e2c66927874efc3ba93c191f21ed4446890726314efe1ef868b0dae1b6c3c993bd893e14ea9ddc8fd111d4ee61f483e700654ede3c9849f893e223a9dac6e10f254ece2ce859f00654ec639a8792a75f240442dc8d510b54eb62a286790f154eae35a93a991f623f446753a7921223329d2c7170ee94e8e48587af111e241c3da88f90eea1b6c29d53a18cfe1e529cfc5990e4e19d42dc539d8ef64e6e47c93998f6a241c3c95397a32643949cac18f1fd14e4e06d825705494e4615686b8a71f4e04483538d91de22da976d2ed0c7117261c585c8910322e446a8880a71718e444988d511894ca6994879aa71314ec36d8778a70f18ac31b86b904fe10da9c2c53b07fa22344848856a70722349c0c90911f1203e46a880ea6ff085434e8218a6fb0bfc03588270f7b232c3de537b86c20e920fec041046a07f29bcc8f70fe94dde07481c2822f045c08a870a826700fc099537589a21364385519787660ef48cb53638b9a0f249b153738b36173c32b41fd83c207f29b8c05306ce0f941d14445888a0d9c1d1536f87860f142114b79888a2de29b6c69b26d70f9432b536380a24d8a9b4c0510472022a096c11302594d9e089936582ca04b29b1c21900620e9a9b0c4e909c61c2a9afc3c5087a12829aec0530792022a9add1ad0d62468205ec03d01794d661a8923aa6ab01449aa5357846a01440f08218a6ab086400d808aa6a7014411b821a800f003c003800100d60e343db884b91ea212a9a8c76f0e724d2a9a7c48b01154d363da88f90ef94d2e350879ea6930c649a3c6e90a811ec60fc83390f614d163b686750e4e1e1a9a1c3010606022a9a0c3d30115189e313877d11f21ed441588db062618d437546278c4e18ac3758313267f237c477882ea67b044409847b186e21c7405a85950b5622ac3d8933b900e216499cd2ff0c6e0ffa99bc07f0a5d4cd63518458a66724244155331a60a1e52997d30f0ad94cb6484889a893f1ebc48544998932020c24f532b8dea1e1a416c82d10661ebc3d9890b112a1e4c317853ea5ff19b497f5329a60a0c5a97dc5950e3e199c97d532789524c9609484bea6471dc41a087872643190c190531f89fe15b298ec5990b6d4c6e3f088e70f994c6634583df262f1e4c370853aa62b0ccc1278316a6270ce40fc8129214d4c461e68760a61f4b8c44d530d8e464c2e3b68788a6131c6c983c66b06761dda982c90b260723f44165301862a1b8c3cb52ff816a09da97ec76d0f0d4bee0fc85aaa5f311742b652f7837a15d297ac88d111e1ed43d788f912164bce3ba86250f254bc63ca92ef8c72242c976c8fd11854bae3b787a2a5d30b5410c52e7895214ea972c36107861c941c152e39212241a5bcc3670755186e128824f16f1186630c80890c35) (ReplayFast.packedGroup 6 0x522e3a588eb11fa23ec3ba5489a4a649243a4922ea90f1c2c091947ea90b193c12e825b0e16520e25984b5006552068c592870ad64a2aa3fc64f28fd3b7e0a9803b1dbd51fe32680a9276510ee21d857909350d9e1b383a4a8fb1bc437c8760a8f71c943058760a8f3199c0fc8272a8371cf434a859b0c02506aa3bc05309e551d61ed845d086d416e82d8283243116de39293110b6d51ce8a381851fa151c639e84f50de61d923b5c13f0a4e1cf427984f5078a0da41d247698ed21bb43b5518f9fca437c0c7918ea8df0f1c1e6836a9ddb14a4776546d8306063c7d4546b8a561642a33c69507ca1152a31c52709e5460687e818f1ff945be8b790a305d646028abc37121d2455c0c48fea9e2f1a5423e86d09d831a5424486d089071a5430a84830d9501b603e807b00ee01e44f4806d116e1804a3394631e2d20d641a883d1d811df63be88f910572424415817706313c5e03689e900861e6c4b189d5116e176c38b85950cd607e478b5469a5c6229aa33c2c10d2e095c9aa82a080db01b44f4540fa81e23eaa32c1d706b1518e198833b12d151860a8937c8f6b1ed4415545f8de613543b2406d80861e6c4ea899312c6198c0fc824d06765184139899300da01ec00d82150082517c14091b4a8c3203441e89052611517e02091e4a8bb165445388170b4e0bc42ed82f90ec5516e38b86630eed25be2cd896ea8ab1ce44d254499036202646a8808a883476c86d82eb24ad50e601e8043091e10b29c0c3df25cd4d960c48e92a69b42940c48fb892df180439d896ea67f4294978cfb9031244fa92cc695090a1b4289cc6011f5f1a443664fa783f2470a7b7c4af0a793d7e3bb8907a702241a432c8d510c93d3e79f8faf031244e279fc183031e3e9a799d34d10553b7e25c94409d9b0b643854ec192264f62732c2f1115b22b446a881a9c6f09cc5edc8ab11de201a5cec64b0da12a9e86e82eb24b129be99f86ea948f08847774a0780864af24e1c695090a1b2a4d2c6930f3d25be34885d4918b1cf42908760916f1a5c16086cc8f3716643cd488f916e23bc431479b8e4a182c2db451d8a3a2f6c30085db140e1dbc32986470ee2269422d86c9118a11f43cd888f1c6e262a447c6631c6e4f0c4b7479b8b2a2ae45088aa71312291c12787330d0a199c1ef888f11fa218445a890b086e171c3cd80c5051a081415189b0918b18042ca876f0ee22e7433289c315722844553898907ba093c3428639118a235444983dd25ce29ba4e1c6650bb616543b787710e2e270c7324e37807a010471b4e7791aa22b271bcf051dbe09a471b4b9d947228ac4fa8a3712da1ccc34283350a61269628e803d00862f6c30085db140e16543b786510c8e1dc43688427134a198c38b8b9d1ccb27fc4b98a1f14ea297c19a824f0d0a0f749e54b9d937a270e38b8663007e0104021859506e216947328ecd115623bc47f82ed0ef926962ca8ab914222a9c51b87330d0a0b0433283dd131226c4127834525e122262ad859090d71a142e247c9839621ac46587f88f77239c3dd806a88eb11d4377d43900d514767b786ef0dee2e745ed86170c8e26943688a072892270ca2a86010b421c0c37f86530d4e1d147a78ec101e214743af82c50116149c0b081671cee00dc4448f3f07620b0410187c926a607b278bc5a71de71ddc748c8ab11de23fa444ce77006e03c41d3803106c23ccc1db82c10f933a440238f1702aa085c779822526f914767a786ef0dee515476080f10e8a1d947af83bd02ae15ac23a886910ce239c47a88890f92147428d84c528b60e9c01783611e6612e49b28e76a8b73cfc02584c71d22057c04580ff01f238dc729808f019151660af808a9edf10bc5039449134a270c32386d1173a1dbc37b86ef058a50bc9a187650a4e14ac7b7545789ae137c0dc4ec983963b2428d54559a2e040c3b25453910a1f7647a87dc9ddb14ac0454e4d9172224a081c1690205270e33189c291bb23f446e86ea93871944026864700a6114c3b789c3278627c24d2cbdb173a3bb437b86ef1c9a1d9436489a52685513e0e28dfb9bf61f824d2cf5f1e0a1c0437b86530c8e013c026805100a63a447298ef305463cfc27b8283098e2692a20d4410256221e44387d791ee1f5aa26c3311735510e1988ba2a8830ee428e4eff8fee0732726ce4d1ddb125ca2147d18572031c40a88990fa139363648617288215f4a26804d1c9a3bb402886470ca6013415194531dfd3bb60288eeca883510423e944f0c8e0134329805105463c147298ef328a70a0c4cb5451821604e2a27c76f0116149c7b7537983861f0e9bc87c2a89b14aca25c497011551265ed8617140e16841018b8f03f23b7aa23c71f11bf23bc46f86eaa87b239c444543b8fe63dce47a87c89deb0714764c8891bf7239c3fb48818e6e132444085c49aa323dc3e14d1782d6040e081808a97b7281c5ce86470d9a1b2c5ed804100863dcc76f85a31e652f6e08386ef0dee1d8c12194470dfe191c045936900a617544ee8f731de6170c79f4a07973a1bfc37b86470dde5124503860b0d9a1b2c2db87630b72090c08380430116008c12181fa940f2e74323943d140e090c30b86cc973b1bdc32386ef0c2a1b2c54ec3d10ec1281ea1e944928762a74a2587711e460b145034a9da89250ec32387710da21b343008a9d1e46)) (q (ReplayFast.packedGroup 6 0x13c2aabc70b06ca0dfa3d2c73f0d321e92aaac4af0e6a554e387939ba5ea14ec314862f27361dd2aa7c72111bd50a638c942925ea14ec485954ea5e7227444d87af25c64bcaaa8d2e30a76553e3178792aa9b176c3b0554b80520b62aa4c5db0712174aaa3c5ff2a7155169e4853caa73174c2eb863b0d3a4f54a9c8214aa874e3c3bb55418d3a174aa9fc1e503f554f6094833d09821ddca9dc879120554e60f085b8aa6f0d841d154b1a962240aa9ac37109760fe442d8876aa671c4425785032a21537e2a294deaa63237ca97c8910a7554b629486070ec1033e12c80cf054954ae8d0919b0862408aa94c23b0429549e0f48214aa4b12e4882552382524362a90c33d0eed547e38c94c8aa3b0dcc41d806aaa37140c26455198cea1c9c3c25517878e0f243b04611a34a466c26391108b6f18442db437d8cee0df498e551584ae0aa2a89d3c91191538633a94e0aa230dc4a4d550f8e4652841ea8764aa1b1ebc475550b87b64f2aa84c4870b21541e01783a4aa0b091c30e5503854a0a9c12a8218aa03132443f8890a9ff059409754fd84ae0c82a7dd4ed0a7d53e60fc88e4a9ef46b48d28749230553d63dc881505714ed633293b4a937526c9f554f388f653c62a2858ea9df242c9dd93ea91eb23d49705125a24a131c95154eda7061ddaa75c66b0eed53a61b892b8a8534eec3d79428a9cf1ea43e554e58272538e3ee87aaa9c31c9c98e53f38e7a0214293876927e61d92a6fc6790f09537623d83e5089d536e39c87a490d71cdc487886b1219536615f82bd011521ae45c887f10d61324a6bc5db09fa1da2a6ac6a10f39534e35092eaa9a31694a67c4bb299b21e445754cb8a921e12a64c6690ee9531e3a0934aa98b4e0c3bc54c386824d12a60c669295e52fe9c18774a82b505418b54a987be52a497354bd90ca224aa5dc67925f952e634f879ca96f141c96d54b58a1a15b2a59c50d025207e485654b18f6615b2a57c4af295b0f7429d54ab8d3e15643d254a99126219421b53cb84a20cdc9e554a785be12faa52c1bd06b1528e11e8202a9431c8c3b1549f848a1872a4ec3df0a75526e25d949990ea2242a4bc7130a1a1d2aa4ac0f328bf1ee440a82baa8bb19ac5c654518bb616929f9c7250c394ed61b885a4a74f141c3a5538784a20c6a9a4c23d03f53cfe122862092131ce447ec69f0f49218e431887f099123de12688d288a3192422848f5a4e21d2496d48ef86c20e9a476c3dd11a51e9e3d387aa91cf140c3a548e58e3e51723e8c0e50fa1238e34793868ed701c43b548818b2e2202470c3dd269116de2cc85b691b71cdc9da48d58ede4e9a21dc4050875232e37d945e9177064479f48b3808e5142435c59710d5040e12181028b4b16542d245c58b2e17121bac03b06e90dce01d837286ef00ec1bb40b7806a02da05cc035017102ee01a80ba8273011c09c413b808e04ea09bc047026d031e02280c68197011406540c9808a0322066c0450199082602482088417012410542078092081a106c049041904ae01b812a871f012c1c7439180960e421c6c04b07190e4e02583928b8f165c2e3487391fa21ca454c8fd11511f0648487c0914b2424459487d921221f200ac8cb0029211646588449003232c40048139196204a3e7c8cb0f9d21464658850909f239c45d484391ce210a3ffc8e70ffd1f8647387e0907b239c427481f907a207a406c83d10191fc641e87f0910722944414879914a21e242ec8a510b91fbe45287ee91a723549f948bf91aa234a455c8ef11d92066477881890eb23bc43a484991de22aa41dc83b109122f641d88be90df20ec43748559076215244cc899117920e644c8838902b226440a48039132200a3d4c8f70f51210647b88408f4f23d43d3483791ea20da3fec8f50ff91bae47286ea9193238c37548c791c21baa3e0c8db0dd518e646486388f7f231c31c406b8f8201aa3dcc7bf00d51ede3dc806a8f571edc03540158f5600523d6c7ad00291ea63d48014a6530d14346817704a24ca22d3c5950b4d16a62ca85a88b5716542d547b18cda1ec21b3c05306cd51be2ce946ea8ab1dbca2a49a58ede2692a33c47d28cd3c5e3398f16a87319cca1c451d8eda14723d1c76f0f451e1e3b687868f3b1dbc3ce537f80a24dfaa49c0ff01794f562cc93d4a6f7014c9bd53938d464e4a9d6c76d2759524634593b096f3014c5bc444580a611129b3c03f26cd4d8e11d9362825b00fc096548f813602f210ac0510429085e02882168433014410c421d80a208721d3c053074d0eae02983aa874b014c1d243a380a60e8a1d4c05307511e863b787a08f3f1dbc3cf47a58ede1e9210dc05104354ba602892e8818300f406041ed8b3e07b21b5c59d06d504c601f813081bb013406e45d98b36176299ec03f2679050e0278142817f00f405f40c3807a030a097c03f025d16e62cc85b88b7b16642de45d78b36175a2eac59b0ba9174e2cd85d283f701040fd42038082080a0ffc04103fd080602082008703010c1c0437f80860dfa1c2c04307090e0e0218382870f010c1c343218ee20c82191c77106450c963b88324864f1dc419345bb8b3216ea2dfc5990b7d1e363b6878c8f171db43c547858eda1e123cdc66f0f354f4e02893d2a5cb010c972548d84d6099c7e247a78f4e0052051c0a30cad23ee47e88fb0eed) (q (ReplayFast.packedGroup 6 0x5b962e685d10ec15886024903b009641b47298e510ad215ac838907d078a10f4b1084eb088a0ea401780310b9a173c0a1808500fe08549af849b0ce61b3414996ceadc707840fd56e1846e09142eb560f895e583ab6fc1ff03fa09042ea56dd85aa096c19056db8bb254a42e956d98b7e090498e56d7a2823eec0c490a6adab059c09656758e2259d2b69c7390f3d48c67ef91d704d248c2b68c673091a0de4213566f8a1a1cb4b378570ad9f1b1c3618656ad9b013c02681baad9712bc2a056c98da60d443b456c7a686022c30b8768aab70f9423e955aad8b4e6447456c383f247dab60c34125f95afe34886010d955af6474874ead771cd4257939aab235644a575543aa861e4ab5cc4af29691b56a1786d38daa18ec36956b78ce6123c36548db8b2e236ab5ac7230f0d5ace9c18540ad634e0c98454b58eea4e0ca4e53e18d3e15949f0488d911a52d22acc55925d55abe39885072915229645288f8ad5b240445f86b2ad57126496a4eff8f763bfab54c2ab06b55a9e2ed86b2ad4b17ac3a556a381360c929b6c59b26d9549695d952525b559ceb3985a6ad431d0c2e9569f87f2116c365569d8bfa1a44365569b83a2148c2c8479d8d261e72b4cd3cd10095a5e2aa87a4ad2b234c463550983aa5422b49ce7711255a4642e88aea6230e1c1e79310ad1f0904101568d879e0e1ab45c3cf07015a26a4e93c912061deab43c2f909fa1d92b42c67f0cbe11a43595683849e0c4ab40c24f157959fe2ad858eacfb11ec9e8567b8cba1deab3cc6fd064d22a645488ceac23584448656778bd6169cb39874caceb17ac2d25673915223aa46cc80d11b159c632e8774acdf4c3c3c9566d8b864b7ab35c7190ee9549e30495270bb159a624c84a301f6116208ec4a10c020ea208dc11b023a1d4e3ac87530e1504f60168027027a57dab33c28d040d59960a19663823a046c38547d3813203d405e442d90aa1f4a212c63b0c92109a210c42d0c821092206c421081a195ab30c3af06be04ac3ed8372acbf058c09742098b860822b2ec15f04720c129b5c38306fe19dc9b555998a5a14dc04295990c41596e01a80ed0f55596632186550851595e016802903015956086818302551f9e337861e88af21543f3445188a2115a41dc56b25b51f1e1b9883b0f8d594e08384a2aca3105c251564f82021282b26c1370022081ab25c3c90751592631d86490851591eb23850d0a0e2eeab23cbc109fe2f323edc83b0fb559160b58534ac871ac4970564181120204250563f8bba0dd29d5c65d275558f61da87baac77101c20c8656ac7310fc06e5637823e026c18e8180ac6b16cc1c15633823e1c2ab18c10b025558be0f281feac5b08d410a562b89be050ab14c4c50a5d589e3af8304ac4b14840a15623821a06240955621887a13ac1d1561f813602fab0ec1df0415586e04780c901721f2e6a887ca8197023c06545b18b620e0aa0cd2e326665062b0cc7952c2f4c141895615847a07fa9d5d3ab0ee9230e02188c2ac27500c03587e310aa04e4009838cac2322ac3a6560f8e62141c264560d85962e8ab05c74f0f8223a2b04c10f026d581e07280e322ed581604a80c8ac0703c4073901ca47b0ef41db923cac031f8409b55ff806e00ec01c90aaabfb0ef47a44eeb9e6e3bac2e18f58abf71ee444c85faabf31c543908dc2abef520c27a553d8e3654f2477c3c311dd57d6455890cabe7176c3b455f18712133aaf7c66b0ef557b60b38132abd74e3c3bd55e985ae0c9aaf3c4ff0252579625384beabc703f406155e18fae1f7aaefc0f5018557763468794abb7206417955d982520bcaaebc45d1a7d57561169402aba7095c9a586fd065157463878778ab9f0cfca75c71929d5573619183250dfa192c3cf55ad8cca56b2ae5c3dd07fd377ea018dde8fdb4f943f64ded9bda07e45e955c98e5a1e5a6efc88b0a3136ee6dd8d990a1a377a6ddc50709fe36eaae3c7230ec1571639a8796ab8719a43bd55c19222240c3cc87970c4a56fe36b8774ab7b192c194554d89fa5532addc69b0e860e842e955b983f21c7c2d355b78f2e18c4371831aab6b4f8c67555718e321de2ab7c3412ade55c497e55b38e461d92ac6d58d063156c60fc82f097b3198c3358bd8ab5f12a429e55ad86e216aaad5c31d0e1556a624f853eab4f21cc4855485a90a0c9aad2c4a92aa555b63d092eb0dfa55b2ad1c47b2b430f94aadc69b2ab5551e3929546ab3f18cc29d559d8e721e82620c68d188122560bb8894ab37536415255218e365482accc7430bb1565e3468c1eab2b140c26555938a0612eaac8c66929d94bd638d92f51145563e3a185d4ab1b18dc29f48f78d1e23daac5c25d0649106e20d8656ab130cf4ac3c71b0ef1561638787191b75560e3e088f8ab034f9429f5405a80a070aabfc0892afb021429b557ba7f214faabcc6352a2555de19e832f1a3555d640f86eaaae708e410d55718c76190c46a556f8dda1bd43cf956d8c960c825f2c33d06722f92ab5c07f0945546e253951aaad319dc1c155678e3253249c193eaaacb0b2c18c55638d46195a9bec22b26f955861278318aabf503c2b842df90ea22ac46f84bf05be1d3a377c3bf046611ce3778472aaa71cb4aa953a58cc64e92aaec09d017950a62549428aa8f1cecaa3555b8742113aaacc69b0de61bb41d085d30eb2) (ReplayFast.packedGroup 6 0x589abe5c5cd04315f260c497b4af8f0f3c1c157c5883a02fabe1c16d0ebe0f542995717ae2e070abe0c0fd017d5efe07e80bcaf7b0d841e1837eaf77104c24d57b9879a14babdbc0ed07ea02e2bdac09101715ece1d8838ca89f0524a278138af63091c04557af826e5eb617f976b90521f92795c1472ed63caabd5c64108b15ea604780e101915e9e30597a58cde1b32bd1c11902855e8608884eeaf3f1a7c975579d87a2162429a563d809658f2bcdc0190042022abccc017003e022abcbc07f010614dabcac04728095e4e00580b8af231cf439d83a6af1f012c1af951caf1b091c30f578b8d361752b2ac14f2ca95e2604e809f0cad5e1e1e8816109b614ba1c0c5b3070158d61e79634af0b0a340635783846a5b8abc0c43101915d4601b9750aeff0d7c2e1838eaefb00f407e808aaef70ebc1af838d06e6210442654b98e1e1dda2afc55f29715de61b28384aeef19bc4e1444d888e113432b4295852a0a6432b4279898e04e2138c2710c5609e2105c80304155dd601c814d008e0f04aea57738292043ca278136aee30ea41d5808300560372bb7c167025d4cde0419336aedb091c11f85b8aed75784095400590a2500c002838c80af03bc02b57698942126cbb3c67308555d961e1844b2a6d4d060839340aec700ec1dc94029f07025406348bb91763e0c0c38f8caec3131c746575f81424ecabaece9f0ad63a72badc56b1e213c1e7638ec51e0e0bb472e575981c6391ab28c4b92ca15d5e72c81531d6d5d562f28da8ae7f0fd407680ba9e5f051c795c10b026d3b667958f2f076e3d22523d73f148e3b62ba9c157029e39aaba8d4030fb204aaba7c0e9012202daba6c5990b3e5852ba5c1670a6d5d2607980e51c8d5d1e1e68382ae8b0cbc67c4ec79d8e39841738e5a9d8f0ba41758ec6ae8703ec04c9741882e02fab9fc22d044e3b0a795c3bf07763caa74cce990322061c72b4e999cc2060c74c573d81d203c4714573b883a0e12b9ac1912e695ce67a4856b1eb15cde04c80dcae6b064c70c56f5878e5bd2b99cf470ad63d5ab98ce6b0ad639a272ace67098e3952b97c183021a3b7ab96c8d310620c62b95cf712dd316642cd96e8ae53161c3c2572782c604cab92c7ef10655c8e6d685dd1b695c8609c94530a2d5c2e0898130add35ba4b85971f8bca17ac5a9571d81c2500ab8dcf73018d5c663e181c4ae2f1fcc3ee8136ae2b16642cf8e8aae274ccc40b4f0b9e1e3c2c1fa8e249d2b3a5c74a82eb1cad1f4602482830fa15c460a481389d07012c0238e82a8bf03bca2f570f8df21c142cd859d09ee13d421e83a4ae1b3dc47ae87491e295c2e2cc859b2e132d742ef8b54ae0f034c22a57058b36167c10c5703863218dc2a057018b32167cb7fc24103fd5bf6a4c84bea9a319941b894d0adf73cc425c8f5cadf316642ce8382adef22643dc56f58b36167426b83a6ade7354405b491d923a247c04556f19eba3d342b58ebeaddf103cb76c3cb07015bae76c8e7105d63c4ab74c5990b362d965ab8b650bba2d7ab6fc165026559462cc859b166a2ccc2ee8b30ac570f2c080841309452d2e5a585dd16995886080965080af1eec02b55178202126a9ffc6150d952a7637c86f107a62a7279cc6f90de2545a745c23f03fd394e38f85a305e12a667568ea705d63962544cf391eae131c7454a798b32166c04380850c3929b644b941f062929761ef853e94ab0f4c3648915820e12823c6c7270f19174633f872d0f2905761e4815c80ab011c02a90168b9f18ec32182a48b6b07a416c44ef82c258aa0aec23b27fd056e3a485a3153101661b0838280ab012c836805900aa012481d804b20da4d8c83f84ef20ea056c04380890786050c832802d0222086480885cf097229b43a4965d209d056e2779075009641b4024903b26c641fc2da814302ba056c0af9011209e1da43a48a6d14fe12e427f906520f62a241b0953706fe156c20785908b6b0154025906d005e00b408883a72022173c02a804920765974827874914da12e41759065205e16d41c145cf809641b4024903b0b9e1bb497287252dbe419481784b90b462972277c04b20da012481d805502c20f1c0a1853302221d743929011209e07f4175902e80ab012481d804b20da394c728805502c2137c1e38143005e598c2e883a680ab012c8368059009240ec277823904761da4827907520fe1d245368055204629fc0eb84ff14a913be7288e53009641b4024903b00aa408c0ae84ef209e24540a1802d2cc6174410c4915809240ec025906d1ca6394402d81e904325b94b2e44ef80aa408c0e9805520460574024903b009641b47298e5109de086401681e900b6050a277d075009240ec025906d009e394c72885cd0ba25b9483f96630e92050c48a83990115016e27384ef0e15015602a804b20da0166275907c80ab41d4024903b009641b453c85c10b9a1744b72805520fd015e3fb81ca80ab394472996632c42012481d804b20da015402b805b00b25974827874914da050c043815b2022072c25c87f720ca213c1b085f70b420e0a53cd075009240ec025906d11de4194b74935726c640bc2de907f0b46297453c850315315ba69b196e902be1da2b74c14326c600b43b48a778472086252ad075009240ec025906d14ee29542818a892dca23bc83284b920225b9e088815b0285)))) (q (q (ReplayFast.packedGroup 6 0x5a52c7bc117026163d601780311d9963ce43c881cb1e3117cc0858a18e3a197cc5093b4b1df5a44ae558ed90ea1302c75c879119163a62cb868711a5639e0bb98d731cb4fe418b58e38d0e4f32c70c03106f65b62473c71311cd637e2a08637062d45263899148ab27129cac958dd8c6e0c62c6dc3712ce963661c18420b1af05dcc545703a7ca4cccb8158d587ea43ca473c73111cd236646c86b8b1a704840c058d1810e633e04286228fdb62a43f68198b19b196c2f586b2b19720e43f258c988be1acac63c6810bd6196c1b8845f2cea22a645486b2b18b4954b6f90d6b187610cc5458c18e6e237ac5fc503097d62f60a997f2b16b0f74c5a55958e625652c5dc3e50851628e1b898a2b1731b9c46958b7816a19b413a58b5a71662a2c59d0d71fba063c8c358b18cda234ac57c195230d62b625498ab87be15029f7c68127dd45162f286b4883f430c8a281891f9d102e205841f0cad627638e8371313a62a625498a6acef196cb3b58a787ba1502c52d789017d628e32d85eb2cea628645486b4b13f1f04453589dad2616aac4dc3e527cd626607f80c2b12f18ecc4ac649084559f633c967c8b4b1c7432d85eb09520dc41ee85a52d261502c49c6830d6961e62ff873b0ba90dfeb6c987906fd62461b1837eb11f5e24a49588d80d621bc238588b83de622639285ff2a8e16e42de83c306c219dc1bf51498e62140c3a74fd5a19645240c48fd4873f014c1cf8032b10f08e410b5885a7161502c41c101291d62062ee8e0e9bfb17946fe587f8d3a084c0f6968f0ba961f62548540b0f7013c02681b8b0f35b6404483cf03f616e2c3bc66104e9237625488dcb0eb156c06d81b6adb316fcb6c81fab0e71cb439a8d9ab0e319cc34a83e528ce113c3e98059084d4f9e35193e6b0df095c194463987ba18e4469941f112623829ded3b1095e4ef2c36cfe122a261ae04d80c0b0d347941378fe8b0cf034c22854d58aaa535269bcb371a6e02d45e058658e5a3252c31c5db30c30aac369585f8cc61c5c2d3534f89224d3ac2ec7110e2e3702c2dc671134a1bb497e585999f205dc59a58578ce22efac2ac24d28f1614e332859503f2093419c93cd100a4bfaa7dc3dd29f5614631d86ed0f3d4d1e1ee984a86371a34128834511a620c4449934706355a8e156824d2d3209d27ddc0b506723eea04ec0c1013a5a8ac27c33b049a0ab49849847a8f22034482544b892a512ac1cc1d706ad5a0e165832d2d055d562f59754ab330f54acc54858ee252129e7c3dd279d584e1d99612823b15f408e451982a61462bc7c3af2f1d00160258004aa4f1bf4a93538587ba4e12c18c677308d60a61e09828a89f043ca2757fb8e5a5fea09ec0790279526e254949aaa231c74a8853f3810e4fcabe5c15f30615e060739780aeff0eecbbf4279829a09e2b0dc0e12c3508261138208ad37155cb4d55098ab65422a96c73b2a595e760b0983888230f4c208578782d65e72ba7c57d2f0d589e123962687030f3c1c0571b84765f2ab68c3e72da159d632d9674ad3b0614ba748db8d0e236ab03c66f2d3916c61e785b081970384065560381ce581a5ecc0f32c0522ce32e8bd89023051c45942b981ca0ae4b8d881082c7058c0964055808a015202cc3c300b15cde07a9736b09b0f34b7c5537878654da28ec63f0a394dee1e1937a8c1b1a8c06d82a886fb18341be584b82ee14fac23c5fd2d3a103c98e58458c5218acc238da1177a19ac3308da71b4a1c9c3c3832b068233d459782cb02ee6112c24d3c90a7d611e3338bbcb08b14fcc21d3f90631610624f8794b07f0f5429b5431848650c2c1ec3d30d9260ee1228622b07313840a157ed86fe5fb41c15837877a03cc3d558358202030ac19c3c5087a0ea2c18c3050e7a050a2ebc7430bad584e02584c72c26001400187e3027160be0448087042a00b40a1582d808e05343dd582b8e4a16e214ec259053a028ac14c233304f05643dd5825af9a04ba004c03b10861eec0048372b04703fca4758218c96195422c581f8f864dda409c101082e587a08ec43d09ae047429a45ad90261fe2208c4110b5a0e1ac0ec0fb01b94d061229340814b029c0528656957b0a0c55e581b820e091436482c6b0330414251562d83c258b2c0bc443302b03ec24d58138d2a0f943398656b0230f6c1fc53a9a7521ae2c07c72329bd603637986fb0ec9232e279873d119613c2c05c3c507495f46b02810f2fa10a9e7b987dd0192002c09b429f854e192c14f42918d060a42c04c5970cfa4f32c03c55d0ac635a23c6c6750f1960163008768aad355a42145803920239dc2d54575a7ee4c3c2ba5801858250b2bffc32f06295ff607e948eaff71c3caa150d582524352bfcc0bd08415fde37d86f30ec122061c585dd11015fd61c585df11013cae0858f2aac63051cb1857f3a806222c28d57f186fe5ef41b1844eac670e8cbc583a682430484b1957ef811e038405c57ed8cee16e2bd9c35f2f655fae0ef8206afd300ec1db9402ae335c6405c57e78ad6072abf2c3c701155e0604a9780afc7061401a80f12f2b0524bca57e18eae1d7408b57df80963bfa443c3c5087e0e8a28cc12b110e1462ba0c1012e815f7604897b6afb758f43e69604afb31614bebc16b0a6d5f5609c97d388ae0e42be8d31b026d5f3e2e08218af9b009c05e562782da) (q (ReplayFast.packedGroup 6 0x5f1cb5b5a419122225c46f941f0c6a0c62d1fc47d089d68ce0439a32b47b1a84a0e5a3b831e586ad1cc54b25b1645e43a88ab322d68de33a992a8f6b1ed497f5a3581b64cd2d19c07f093968c634084650d6568be4178318b45b507c18c489986da176ca7047ad91321eb2ca1c74132851e762aa879cb457094418953ef8cbe4fbac66c68108ca6332cfec74333f968a62838d9cb44f1a542295a258dca52b2d11c4650d716886234865f0d71687e0749404975f197c5d75721829a5c82233c46708655ffe0bb97feb21b19a4c865a1d8c9210aad0dc68d04a2234ad0cc24f0cc2234ab52c7112d49349623284691a49685e0779404b42b1a2cb37567f890a59fac4ac673091e0f541e698952d6d53bea778794b2ab6554cfc5a13809e04fca255a1187be612ad07c32d065e2b3ad06c4853329682e283856cb413075cc3a5a0785825192d02c62f0a8167be24799eeb407179446d5a018ce24962cffc6e50a81629e0bb98a6b3fb0e8427d53fd8d2a4ff2cfdc671116d67e63458794b3d71a34cf559f7a1b642940c381932122587c7cc59f58c82192436659f38e861a742ea59f1810201fc18259ef8ce66652cf6c18d1f7167ae3458c22b3d3123c36959e78a9e1632b4dc5572d36164428f942eb3cb180c3a186910732174ac1cc2c13071568e2a995a286f719dc9dc837b0065678e1568ac89ff3064c7fc59d180fe67421bdc37b0845645e3899916b3c30ce4cefc24d055a62daccdc251066602d415683130f6a61dab50c69d2d41343657f999b1a19674e094832f05e565e601099de8bfb1a442fe41c9b3a60724658834115d204a4ce28ae9170e0ce486d41c983921c4c57481292b1223fc43a98bf1936157c3a08c7d134a65e465658bf8e2662facefc071025d677603f82c6b3b70e6c1b559d9809e01340d855dbabb623faceac53709ed54e698e97bd2a71674e62b99d519561cbcce959d78bbe199ccce59d5a65a32cc62b872d33a7232457459d1827e073cca959c382521f04ce15959b2b266e2ce6c56101b66732aa4c3db0d66552421959cf81020344a8141c9ab4a32ca0e3c1c700ca07229fec47d27f9673635195bb07424cd4c10845107ca0a941e982c12ca5672e45b99c9853e08eca8145fd8cde17f2ce3c3d30935567e47f88f911be4f94acf59c5ae1604c416b8322b387205c17959c1849e62c61ed98b0b37f1654c4f93b4b37b08ec10d59bb8bca1712cdcc72d27ed66de43c84beb36b3dbccd9c49f276166c633f93b0b35f0b0478b59ad82ee56bacd5c0a50301655e3c9890d32ae242ac38c47d30e162e6199824f0cc262e2cd4c59b0c323dc2cd3c65b055a56e45edcbdb28f1645e2539916b34b026cbe059a385560be41ac59a1adbe5c9c1aa599f82520b2cccec1f92b7222b417a599b97361ec466c599980b2108ab89c2cb049e07e418c971305e9618605a83710cce39dc42d8809276a1004c5b85db08b66182ccbc1f90672429accac2c127e95c96b928198b32765947fd598d8e626632cc8c2cb0e5a5862cc7c18321f558661a2868d04a25862cc6c713094e140c3e0943eb31712fca4c853aad2b165c3429694b31319c43c55987a666229a2fec5fd0d99642e34783db279929be1ef990a919312a40948713059605dc19788c90a8218dc3198a6f0631661606d81b8b30737ec09d5981ae1643eacbfc37b06d50bf6389851105fa1d3acbec68b0f25638e2cb98e2b2f7177cadc55dd868a5772cbcc65d32815ac6b589380b2ef240cac45415a82a1de2cbac2cb32e7094418c59718bd637aa464c2cb0e26224444b93c910ea2064a0f84bf05e60c643a38635119165be19b8778b2db4e0cad7596b8cb6234acb4c237058d202e43c880ab2cf02d47e85965b06a626436859638ce21e12cb0c7cf018d657e1d087430d365b6a9dbd3b727d565762fe95baad3f19941b883dd0d2619c49f588931cee216c9da85db2d3d656e88092d909724ae2cacc49f2701655e46f93bb2b3d174647c92e30ba1655624f949cb2a706e40da80a101b9654694592810972436aca7c3cd0a6d65361e484f2b2971bcc27d59498b2e0f7cc715947adbe4402ca2d1a92202063c80059438ac61e82ca0d4bf2701150e0bb8542b27f0c7c32b593d8ce611f4c5d58078aca601ac9dd3f92b5d64e623e993787ca109ac9ac3cb070d64ce37484be91fb159447e5931814a634a7d2c1951f492236232888d270164be4499380b19f60fc1ea98ceb25b1a642e95929879a0e1ac6dc8bf114123c6286871331b617acc948e770dc223c43a5592b808601042df59298e260dc4a6798daaa2312a4a88592780de00cac5fc4a7317d56562539594b24b165c34383df11a5645e28188e7322e12ea482c81f1209648e1e097f2b17362e418c589b8ab6626ac90c5a306e958962959624b23f1c94b6c591d877e1eeac8dc371302164663518454b22f176c1b6931cb13711ecc4d59158e76174ac89c6f50dfa1d9ac88c5db321f19dcc15590d87b6234aa85c6690d1e542ac85c68f11a564260bb98acb1bf4ccc9f284a902ee637ac83c183097d641602880530bb1200610388010fc5451633e9144b2070f741fe45c78cfa179439785c6ae33024407481852e31640633b931cb1ff00dc01d84c0908721a44218374b1fb19dc2dd58fb902e165c39b87c0b183165cc6058f98e6e) (ReplayFast.packedGroup 6 0x6cfe32e93c2b67b45c47dc826922f16cee0e48caeb673068496e52a1a1be4a8425c9296b66f09342ee99a6b66b46a496c856b25a56cce09481f921656cc692391ed04d23fdad97db2120016cb603c8077007e010403e895b15424c4c53a5b2b8392294ad94c55703ae654abf8c3cf2fe15af6396871335825544b5e5b27b5821d3aaedd5db0eed6c96334870f0bca5ab4a645b238c2a185c0455b21a352063c0c29101025a458abd5c63b2f556c7e23d8450b52b1c3cd4a5b1da5aa4b24218907cb637119496a5b1980ea01c429754098d2a014c02683e528116c5e2ff8c5ab62b15b444e9b13a776501ad88cff722ba062487b5b0f8d1669da7e9c5dd18b53f1e1ef93bc948b0f1c1e8844e920b1804c8a47a7867a6bf2256c33d2b12241417a44ab878e13bc26f802f074507ce7e38fd3032f08e410a40b3948a290c01940af82526bac48187ef033202bc059819711fe21d44808e770e3219a41b88ef32b5a54f4261822d078207cc25584ad02ae1e9ad86c37121d16c2e31b8276b61315840da57e580a65f92d65c0ff020e59629ccd39910ad5ffe16597fea8c3243440c890f101239dc333824f05960cb438f81f92b7209cc1789acb05ea16ac1dd823128c16c1e9bd84f2866b0cd412783451ebf1a347af59c389521c84ce15b0582e266d2d81c66b067e1dda97fc24d25fd52f61ef9407297a10e2d15c33d27f53f6e0c78fdaa9831c6ca6046dd90621b74d1558ab895e62aac8cc3e53231236632f8683055a2364c5b5725ae4a0c62d80c3c5074d172639b85c8aa9f12a4aa745b58b361d0c1d0869b33fa1c2c2ec96630b6965ae1f680d908b155960bb95649e671654cb546279e660c62200c6e50db21b7c373862687f7100431483fab5ff166c2cc861eac2f19a4c814f5f9ebe6bfc36e9616b5ff1e5436b8f5eb5fb19743bb5afb866a19ac1278833120605dc3bb86dd06316be60bb95608f7f165433283db0f7d6bde16a825b06516bd638d83392b9e04a447f881905ed6bce9f292e30a7e14f43179af18dc21e52d02d2e327ca12bcd0293b08b931a1c2e45aef8cfe550ad76c72102520bd2af4c1312e1657a2d75c6692a414e1e04d8032a6631ba4370834526624e1a6fbdac11bee13fc6f35ae9836a02840dc5ae788fe5c1ad72c4c928020e3c22b8136afeb1a1cbfa5ae391e64e9ad1fc3e5347d4e9e39893a6b1931a04c645ae187920e92d5ec59535796b7e2d382610d696b762a592dcb5b710143655ad98ac261c2c30c24d30c16b5e36586cd020e126ad6ac65508456b4e92085a32385546e2ab86f30dda148c09f84f4aa1b1cc4a8d54b9aa1a52e2d68c5db071264b2d67c32b06451446288812709856b3663d989b18d163262f598c8b59709dc0758272b59307040cb5ac7b58a15cc07780e904e96b1607980ed04e91f263e48476aaa34f94aa8449fa702127ccbe5ac3816a4002d60c50d03916afe73b93b4b57b199c47b4c058d161a346025abb89fa116c2c95ab9867e0cd457d5ab78cfe1a346145ab58e5a66e4afa96a4b56705dc4514b438e6a2d0aaf2c4ff2bc96186ae78901067e6182a0bc7990f2e18c4a0b4a6f84a229bad58d4ed27016abe2548371098117e61ee84a90cca0dc42ca9a9127d6544444988911cee216c4698875276a0ffc1fc8685098208b41df80ed02a617e2c77c37131de56b2d56c4ff1bc96aae1a28c36b5531cd4a145aa78e6650a2d52d38b27016a8e33f8798acd7198cca0531f88ca59aca07931eb543041c24e4ef39de64ed2d4fc4ff24916a761638358b5371974b355a99a81e1de223ac3b708e9241e3468251068a0cdc483996eb2db65b4b355a97873613ead4ac72f0cba1794a455841b0823dbabaac55d0f415846396961133715c8ebaa97229c0317942ee8e00b527021c042861d0ed15bde30586d28bf35bdc2fc532fb37211a49975a91a7d65a4cad65a8f878e0e9aa5fc6690dc21b5ca5f94acb51b09ac80057b187a65ec2d45c3dd27796a2633f93bcb50f1a7ca0e5a858cda02d49c249098aca2422d41c73535034f9497187930c5e4c82d3fc4650cba15b4a078774b4fb1a4ca0e5a7b87be69e634593bcb4ef1cb43c958edb1da2242b7ed381025212a4b7e5a7582d6022c1e39a7387a21142d38c0db08a55936b268c50b4df08dc0f3829304295936add8c548fc31f843ff964cb4db023c0635a6b8e461e12d34d249218e12e49205a67a32a469425c90a4b4cb4ed41b898eea67702d4336933ab36f66dc40e5a63ac0e383a479c50311d623cc9dd88730f6656bcc5f81830ae169863a198f6b4bf0304c35825d064d6976013807f025d544ea5784af2a25696e19c8e64b4b303fc210556384ae558aca4d94911f1695e4199347a7924d1ad2ad39f2f061752cbdc66732f566a62cc99a8b2df1c64cb7592187766482c57c18f315d638633b98e0827b01c409e55ad8e3a56b2c9cc67332714ed638e93b4b0bb1c74c2e55b98cce56e2d29d35d0116013422842df8e2a0b7a732c6672b7207e47325a518ce61b32d27c5df1bfd5a461b89995116e116c2ed98112d224ed2d26d95301f206e28c0d181234d692e01380dcb493050c013811901ba06dad23c7430d2256ec36686cb0ba60b141cc849ab48b0f4424d5a438f424bac376863b25f95a061289680b25b1cfcc9656b7891e10a4210964907ce))) (q (ReplayFast.packedGroup 6 0x166431e859b164635fc590547f8c8a193431e859b26f61154b7a86cb28fa5caa088cf3102226e447a64f578b3216741c28f4507de1074bf78e288d9f16642cd86ce95130eccc1346cf8d92527a088c3890bc60314322864d08b6114c0888f31071216642ce97c70b362c8c2cc8b210c8a18f475d98030bba2c94aed86ce82233cc4dcb8f310bc619341c48645018a116c2298111309a068437c870509e206745448b1c82233cc41c4864d0c8a031422d84531266010ca3f81110df2031438286f112661c1c02186ff290e16642ce97c7309a2c6c0d284f1163a3d5c2818761164d04461c486f90e0a16642ce984d022213dc58e8a89371e15ec1c28b1b163e0fbc27f961b1c556e3e7a984c71d11465e25384c09aff17743658b248bc73cc4dc785e31afe3ae473cc5990b3a5cea6bfc045018a1be4322864d0b3216743788e1f006a4d94070984d1d723adcb778d6b2dbe465c75a84531d660e14be38ead0ece10c41f78ebb02b21d246bf45e3b71e3cc42cc859d373a3d9cc2696ef1ad6178c73c97c7373e6e64790818d1c696e6637c86f12dbe0d3c3b29b61ae1a331c750cf7136c23d3273ccf31018a3d9c6b585e31cf21934b77864508a61be4750857b37313a8673781891c5d39e66b5984d0df21c1427881a509ed35ae2cc80588bc7387407080351e623d9cb778e9d008a0314322864d08a63a6c21885e32df23cc402186f90e0a1c1c37f86f100ea521c0d28ea08bc73a6cb778e9d309a3a7c1de86f90e0a16642cd859d070a5f1c99e83ef1d4613dc73c814d098e35ac2f18d6cb73f191431e86cab73b3cc4dcbc0fd372e3d9adcdd31b10216e663cf8566b72f10740615b958eca6e4e32285990c7a166c30c9aff0da16e3edc78f6ca70f013c08c9386b7230f2cb7c5b8f83423afa6bfc5990b3636146bf85e38bba178c2395b8d82265be4043812e816f1f2c05b5b8b8df21c14dc4c04f00a613dadc3c10f02716e0e1a69b6cb7030a1415c574b87a25d2adb7c63d0de21e12db5c101082e030aa21c04d28856c062cd859d36016d8e20b8548b6bb145cd60851aa70f167c2ce803d270d6d6e11b829727a56d4604c9492b49f089410358818552576c1524f278c8a18f4db78f2736c61b32793cf270c7a22dccca823b36a13c9e37c86f11daa3c9c3b14e37809a01441544a198b3232f450c8b910cce6e04dae82ab0c7a1bc497e832b06826d6c63195b9049e38dac2fca6f12012866c408c0136ba33445c8824d349e0cac155859b198a166465e8a190df21bc40fc9479100e2124c2f997b0bb66daac40db5d05826d7450c970131016e062cd8cc50b3232f450c86f90de2176c2ef9b6b8ec6333adaec59b0b3e6d7410e8c4918016d7650c86f90c8a193c31e86f105423c9c3b186cd31016d6e2cc9b811979693e378863d25fa3344790833b172162062cd8cc50b3232f4dae8cceae031be42cc859b0de26d6c3b155db8b36167c11b8218a86b576c02886450c9e50d4aedc707370d510e01f859f0b3a028408980329fa7060caed4f278b36167c778c23b043137f63f981c2988b191432782a094335c047b897010c8a18f47788a190d9a332a50ccef11996090c6fe816d060a1c1c622864f06420aac378863d25fa5c0417c86450b321b2c162806d07a250bc5508abb131e0cec50c4ef18b321bc431e8c4525fa620432787070b360c8477883311fa63462778cf21188b5c047b88ed5349e0d2cb809b6b188a31267789b831e4d31162cc859b188a31242ee8c3e9bfb5c0437c86f10ec2510c6fe5a4f8c8a193c1a582a0a887167c2cc97010c7a191436682c303fe1c1cdb5864f06421bc43c38edd28863c826fecdfd1ee13ba67748f34b007600c7594dfd9bfa16642cd8cc7349e3822afed5fd07820efc7a055fdabfa3d62b77c5990b3a5bba774cf490b863ba2c01cea90b863aea9d2db891ee13ca6331871730064e9276ac59b0b3e29da767cf290b463b3a72dced50972396adc4cef10b863cf2dc3d3b330dd62062cc859b31016e167b88f310b463b729d9c17d02fe4eca779c71d1de55cbe73a972f1d496d7edaf8dfeb7070a0478157018b3232f4b808edd370307e45c85b7f810e0c12dbec80d04ed661eadc99872d052866a248a18b6f75e6405e5b7987aa6bfa9b2d36536ef063c0c28e56b5ff0914d7f5b6b8c8a18f4a1b5443b6d60ceca215b758c8a18f43684ef38cc63bcab7dd6fb1ce9649e2cf859d00ee649aa5cd4b90e996dce11d8216a6cb4d9472c5b71846e4f4adb7c59b0b3e0b0c16082169cc73b2c78482eb1cc56db637c86f10ec93b8e77085c31e193b0e76185a31dc56206c408e04b6d738140fc8beab6d30bac76a4d898cfa1a046c45b679dba3c0c1348e34b6cb3b7478a82eb1ce96d8e11d93d2b5c316642cd8e0d8106020430e4e038b361674d704dfd8b3637f42f585dd1c1937f62cc859b1bfa380adb0c6b11e056d7e0fc8be6a8930b2c38f824f03f251e4a2482f09e5b3b5c2d18f2cb6bb177ccd45b5b8eca0f54a4f575f82325d7adacc3d50c396d5e17482eb23a96d561e884a0b6a704a44ad59a7849a669ada8c3d335fd571e29095c6b69f2dbc0948dc4b69b190c32586ccb69715543d05b4996c62db42f28b68b68f03a40a7818f03856d1687290c7050a4042da1c72d093d50ce1e89432b68347dc92882692005) (q (ReplayFast.packedGroup 6 0xd444ee89db1aff0134367816b07a21be438286f11a2e1d8cb2284fb1afe110cb2049dd822216642cd8e4f13ba32d44ed85a31a2e08f471e4dcf88ae3afa442ce3508ae22146b585890b063ae26b5c0ed1e99221671a80ed0df21c1444284f709ea154c6ec8f4c910b38d422b8d6b1c2a373c71088851cf6161c7444e219d6e161c7a94dcf82220db4326863d0856161c75f48858ad203ac070845700ca01a408885990b36386c71d8eab1d661b3cdad835f098e600c1c88d3d1b9e212c1b888850a2d386e2c38f669c2b38d407684571d6a3d142bd8f469ad738d407080ed0b361674d8083ab1c8e112c7a348bd878a5c3a22bc069022203a407188bd1ad65cf470a86cf36b638c47118e291c4e0d7c2e18e5d1c3639ac70e810f1c4238941c884572e2138967148e27098a131c7178e2b0afa0f440b3852e9c4335ac0748e5d1c3601a4b9e80e31c2a22f4dad8e230d9e38c47148e270b86399c088835f009a037c70c8e69098e38ac1e894312e9a38941758e209cd706b47174e69afa62042733c1110b32166c0208a910b46388272ecd6b01d2038c70a81af1c5d38e61858ade9ad7038c6b58e509c5310fc6ec4e0182220db476785c31d8537662cd859d301535aeda888bc8d9f0f4c3674a4786be0e32400c801026d22f60778f0282233cc4c2681108f7b0ec4a0141cd876a500a088cf310b321674be3811082cb1be43789b948223044410f87bd0b32167c0ff8ed5148d04463de8f311ece5bbcafe81110b32167445e8f41039a5cec0b28e2b025a3a7cbf1933d1d0d073645e975d1e6e35ac0888f311ece5bbc7a080f11eb216642ce97531cd600dcb1e87f7070a10740e68e2a9ad73cc47b396ef022206f4b7848bd9e623d9cb7781111ad6044471c87bd1e623d9cb7795fd2eba376445e81570b32167470080370f6e35441c28f311ece5bbc088856b2e66055c1f7841d1c52063cbad97ef035a391a700c1111c7215ac3de8f311ece5bbcafe975d1bb2055c17c85990b3a5cc4b9d8165070a3ba47008e2907de395e3db8d511c9138e679885990b3a51fc7988f672dde04446b58f671e625bbcafe87bd2eba39746ec811102ae0be47428e791c0238d43db8d511c9238e473393671d3538e6b778e3902ca04b47524e399cd2395c2188e39035a39ba73cce791e613a167b38f312dde57f43de975d1bb204440ab85990b3a00dc3dd87f7039a5cec71a41cd8222063c0e64e5d9bb204440ab82f91e625bbc02185990b3a5be41c28075010e1074b9e8e010f6e01ac6a8886f08e23cd47148e491dd23a740c780b92fde001c72384c72ebe3a12724c1852f69380601c80353339376676a8ee492ab060c4aa4d6b81be5d64b9e80992f8922f6798859900b204447988f672dde3d24078973902ae57f479d804b117a38c401a8d6b1dfd22f67988e791ecd1ef67988f670b3216746ec88bd0f7a5cec7184955821a5d423decf311ece376445e86f90de21d9c0889b912dde57f42cc859d070a01641f7841d1c4e38ac7148e2500961d242b580f1195e1514700933d1c3200dc4aa97350f793806713804b1c561be438284f71c36131c53e97f29bb316642cf821f1bb208cc11681ff1d89376610f859b0b3e3c4c11282191ddd22f66ec811137223cc47b396ef2bfa22f46b5811101d200d4798859900b25f7c79d4d6b82223cc40c781851ce26e3475148bd82223cc445e8d6b031e061472e9b8d1d2d35ae7988f672dde22f46ec811101d200d4dc895fd1ad65f7c78648bd9bb2044407480350df21bc43b39b911e623d9cb7795fd0b32167476988bd1cd65be41c28059010e0fbc79b812d2c7a3a7c3e281851c9122f608880e9006a3cc42cc874912aa06140c98059195e5bbc2cc859d2df20e1404383ef0a8a3ba43de804b1d064cf473347bd8b32166c03587bd10de22f423b84710d5a38042fb8e0b30ba6502700ce011e1f1c64d584ee99cd204b474e49558e9225540884ed39bb2044407480350df21bc43b39b911e623d9cb7795fd031e3ba43a4895592aa3bfa6ecc1111e623d9cb7797391da65cc46ec8f111dd33cc42cc859f2df202240ff9b689bb304447988f672dde5ce47699731031e5ccc07480350df21bc43b39b912bfa010c382859b0ad63c3c3a482332eb65d7479a804b2c7a1edc3e287d7373213fc7ab96f91c8e01d4044975f2e0a13dc7748dd8b73358c40d58e84aebb35ac798575b8222063c7988f672dde03a4bae975b1ad63cd2badc091006a16642ce963d0f8a51fc05c4ed3822203a401a9b911e623d9cb7785990b3a5be41c28059010e0fbc096975d0122061405c87c51da658f479b856b1e693b4e76982332eb502ee3e180bab72f124cd705443848e230a724c0b92fde024472494431d3d667671097151c493b4e119822d1e1e5c5476945ad8e3e667215bc1cd0b5a0ada772c04b00923b92dc8c15702aa3c429e9c21f27a6291abacc0f12eb15d867ac97611e756e3e0879720a8ff0fbc1c2411182223afca3f8e50b04f15ec7b641238b3e1674026809900661c1438381a3033e048aa3fc1a71ed935fe026942e8bc71b2cb9541118bc6044479896f90796166c217937b0b3a1664be38d7f309a1be43789b9f0ec25ba26bfcf4908623cea591c08f057104462f181111e626e4479885990b3a5f1c06286450c9a51fc2298f3b0c8a) (ReplayFast.packedGroup 6 0x28aa4bcc9570ad21dcc03b807d1486151c742849b12f24b4a742ca4312ae271cab38a1a92f328dc4ab89c70e321174b358978948728dc4ab89c70e320fbc4bc866312da6504521496d92ae1dcc4b68e96946f255c2b4877300ee00f4021807d0d4e28dc2508ecf00ee01f43538569146e12844ab89c73536240c3d9865d0ee6010c2a38e9d1d0a11a495884b90ad93a764e389570e32650450d4a379422255c4e39a9b120222fc32e867f0ad228dc77c85db1d3a1aca77cca371422255c4e39a9b11f24b8ccd8940d1da656ecab38a2a9da7255c4e39567144528de5088957138e6a6c48088bf0cba19fc2b48773007a010c1f280db146e116c35c82ab0b9e152c2154a3787ca28444ab89c7353623e497193e70ac228da767c54b08413b1e0948922929304a44a44e9d93a211a44de4e01825224aa54dc3711d8d28decd889cc92f33a5c4bc8a93145e1c9477c497992ae1dcc74b80430f3601b43398a2892db19cc036495792da26244bc8a9b138e00fc0209b3312ad25e64b68e970e4a3be451b8989138e00fc01e8ecf12ad25b670089c71d2e3114391834125fa19e44b68efd1da628a24b6ce011d2e1c8c1a092fd0cf21e1c4e3803f007a010c4b683711d3a260c48c89790252434c7c8819303ae426a74ec9c706823a5c39192fd0cf23a744b6c03f008225b4989892a9c0326e44b189c71c02248c755c71d1d553c0e38e8667333d25e64b686a700ee010c03e8979094611a495a4efd931231144bf4ef98082010c33b85be929f04a44a74ee98cfe1ad2771c67134d53b4e4a1803f007a3b3e09480b51f313b1e9848e9125f53b16336940a840b08144b74ec385564e4a74fc18503063e6274bce9713c62844ad289c69d2f3a5c4c389e91d2e3a7c4b689730cf228443968eb904ae504a75cc9691192246274bce9713d13ade9719b0e9d2f3a7c7008eb7007e010474b99970252271a74bc9371d6e3b0c0fc8e9700f201ec1828eb89d874eb44954eb980f200fc020807d0a6e6b0485691d305d2471275bc1f912460d0401f80411d6e6ccc4ff4eb78682006400b8041030205dc8a14eb38e5a232274bca6b0e3a07e474b834112a6283c755c1291c553a5e74b833912a53a5e535803f00823a5c8534e9f9c02258c4e38e9d8f62248a74dcc4513a93a5e09489529d1302d40948f949d0f0dc40fc91e69d0b00fc01e80431f2a63548744e798d164eda737c67f351539ae02394e49cd34be49879b0e9ccf0b049c94e539ca64bea72ec6e127ed396e0fc8fc49cab17945484e518e1e0bb417594b89c9f19bc2df4e4b8b2a511a723c1f91f75390632c86630cba64ac5494e3f895e5a2271ec66929f538ee8b482ed22f52846508935113d929b6536853c9c5f197498f4a1594ea6d4c4ad8c45153e1c8403d9b2d1c560d0450a4e2b867205dcb894e27807e00f40208f9504d242ba712c677323d388e1b880b51f95284650889ec9c4301e401f804300fa3da496e995b26ea14ca70dcf8d212e06148454a5382aa4322508ce1b13c6294c03c807d142213142998a11098a007403e94d3347a4cb42b29b2b074e276c71089c094a729ac350807900ee01ec03e94c72696534c0d69a3d149e4cb4376856514a6141c9aa8a5f147a12bc15497f50c8664ac52d4e1b938e278c70d807900fa0724a6a8533007e00f44e6850322be43ec7fd81891245386e03c801d00fa15a429b89e31c36284426283a31382388499689da9c4314341c592c49c371594a694a11a98e2732501ca03188a2842700c9d5188a27a26e7c72f0bca525a05bc08f01c202dcd364d7f8b2a4f3440294789ad71c74a684cb58cca07e4c4e4bdbab720cb45ed4c918f62262a622c727346d27761af806b10aa58a41c6488581f265a2429c23b0792173430e476782fa0b5cc37420b806a0114b8e412382925c5a034cdfb0385019ed9d8b2e803f14b496c40119b9e019c70d806700221f4cc1a841700d2004403380df017a009c00f948f0fa6048c6e7803d0b32167cb0a86cf2bb6082c45e965f36022772105c6cf0df21bc41e8816b285e1d8c25081bb0ac25e1a091c01100ce60d420b87d31b9e0d44034cefb01ca392a033cdcf0022082c0338069007a048a033c20b1b9e16642cf80672c2a0d3c783406780221f4c033420b9b9e004406f97cd2cbd01a61a88067ae9239040738ef880cb10f46ec40119c6a004407580e11c82115c75581a71df900463b38e3501c2115c0089b5b06a238ea008c767188a1b3c44288bd3602115c032806900ce044464883511d6e3aa4c018eb306be131c1c897d510a600441054c918ece115c1a88e7a8ecf311444295db0df21b3c3788767117a6c04ba6970d0b32166c65c8cc119463804bb048bd8df21c1445e84f693bb044437886f90ece16642cd8c911cb632d477589dd1eb132462cc859b191e324470096ea996b044425c9ac11caa328a622cd6b1c69221671a80ed110a3d324eec5a3196922164428e3501d6038406f83d11b9e05ac4ee8e41009a38a46bf84a11c42385403d80172e0a311406e4e218df21c14b2281a709f53856322863d36461b326bfc9dd1c6a03ac0708e4108863bf24eecdcf110a38d407089dd1c5239424eec35113ba1b3caed8e151afe393c72185c31c7d3856aed8041007e3854771834f1d8d385601f80412dd5277636783d10b36))))) (q (q (q (ReplayFast.packedGroup 6 0x644d286ed0dfa1be4d3e89c70a96388200ec01900da19cc021879b12ae006c03d821512de27a44c9896313aa26f44ed824d0d12274200cc01d00f2010403d8019096e250c8ed82eb060a495a4a1c01914b512de00c801d00f200fc03d84b721b524fe9198fd104de470a49bdb2b150d247649c8e5492331c7cad8401d9232006648e87390e4655bc00e8c450eda01e400c801b00f601f4a2a959d265a1e7c30e86450ec20b649ba852e923300746228079008201f429b89491286254c49f8937123214340fc91ee9293007403c807d0a6e2474ab78773007e01044a48a03140227fc50794b312d1252648e956f007e00f400c8017008205dc0c0914321223eac175818f22960d3489f492b82ee695c18c49278e62544a48ec205142a262a00ec01d110308144f643f18aee4fac3b088930bb66afa00ec3f128aa24741f8980f188a081403b801d00f601f44408a75143e299439c94ab125628f424e8a5f074a187422f85dd2b8e4afc1c58a4e910324741f8980f040a255c03b807b110226d451c8aaf12b6262c16382ad124d220648e83f1301e1c8c622895700f601f439c94ab125618743b084fd12922204a88899c9293544450d488187e21ce4495868f110124aea5589570036007403e86991c01220625483f10e722474c078723188a01ec03e861d0ec2571c27e9511145e288c4408a2a923b0fc4622820500f201dc03d807d1542169639c975487e33a6c622895700f201dc01f807b00fa0fc44d7891d1256188c2d2899d0a8a2684163895f0252389c86145a592ae24ac4d689a10bd6196c01f80430b4a69941b8818921d924ae4ab8205136a1c444bc899d2d3e26821f8c20507e22ad44958979146629ac38e969e92570fc44a98cc714d601ec03e8c450c46255c03b804100860b1c4c382ad124e28cc2a2924d247e168c8de4927807a010c71143f1938e08141f8895b124e25e46488a38924f0814622803f008601ec03e8623155e17ac4938d7f36a643b2493c205007e1514da990fe87e31c4462289272d3e0dc433283ef12ae01dc01f803d002e006c021807b00fa188c495855f0aaa037424e87a5042e24e49da90ed1fda418c959921b114e253c4a483f10512602249cc5eb0bbe2a8a495c07b00fa188c1b88079007e010c299892b0bd6253c74e8a7a92570dc45034927b28601ec03e8c451256188c01f892714f624e451185eb0252151487f492780fa01e4299807b188a24ac3118957007a006c00e80430e62140c493867929be1514b3e842b0dda0e8c32496db275a0cac388956f13720b2c75c89db1d8e675a493c03f145e249c2f590f8925725e43ce892b144655bc39888c913e93a7628190e69c031e942aa83a32db535fe1028a3906e229d2548c6671afd25fe1ef9aa48a870d1412885428f6b0ccc0fc87b52d0525e62a29438924f380450f420592c63a5c1028e9d12f225fc126866703f22a444934e9d92c63a5c102897912fe01dc4ab807b058e01047d3497f80ee255c03d82c7188a00fc01e8041152625fc15691c3218e3f4474e82eb246648bc1a68943031e45e274ec03f007a09bc1768f8a8ba30ab44b1426d8312451a102c979040a258c74b85d1007a2a4413682691fc20d040fc8a03068a3fa2136c963040a2a4474b824d007a01047e2826d124f01048ed8341188a3a5c3468ecf1286249c74e83450596506414787230e562392767c341007a01047e2803f2166006400b81890302450a74ece97124e66444a94a91807a0104a464205840a0cac4bc96b514b701e403d84b794b60c1425b4a5b807e010417382e9216512de01f8041239a0bb48674205840a25e2147c2cb2c3108164b1803f0082010c62282052d6a1e1c78f91db21b64a0438681f9152e296c17582e50e5a12e425b960a840b3a5c3468963049a31142e883411d3a280c1a29683059620c4b0c880f0e5a1ccc1478a97040a2a4274ece970d1a258c1268341007a010402186671d9e3a740fc8d7f1f8a0fcc8f44ecf92ae006c00b89631d2e1a3412686710682097c3b68667007a010402181f91afe470c76e83d92d9e109a74ece97049a1a344fa9479068a506440249798ba227a24b6dadb35ad248e020804331f917462e889630676248c33b896c92e7176c9d5496d92ae264c4b6984f13a9248e4ab8979134225cc38d892292f3255c38c89631326248e4b69afd1202202433f80410086093415693ab28f2176c2dd89d48ba317444e389bd12c6547c4808809067625e22e8c92312da271c4de89e30ba2547a491c9bd0e3625b432e80412ce24f6c47c89db138e4b8cc4493a113aa1b841b8953d12453a5e4ab8992942304a4c5f49cd868a27324e8c33b0cd216540fc8a1125f64c24480880913a2234a508c84911fe4c224e8c3f304ed24163488904939b09447af496d938e27844b6877300da19cc021879b0e32255c4c989d5137a258cc30892292f3255c4c9824d00f6006c10a803f007a248c76380b5316e0a047c4496dab4a278a4abc96312da2844399873512ae3a5c4bc89c7261223e49f29381139a27444e095a313b525b674b896d13c2255c335833b138e1c64d778a109d2f255c4e3956713793a1638c866929da4faa521d3f7146f4e3cb384979946e00f40218979148664e44f04a4392f228dc5088957138e3a5cd5494292ace3b4c3998a2f2836) (ReplayFast.packedGroup 6 0x28aa3dec04b0f7915660aa85588247043c0914ab98e3e38aa3dac24f0f692a260258a888a231c4c2884ab58cca646a557c65b31912aa60e48c8c954b1cd4c204aa38e3e696a54fc719328116b633385ac952f59440884983b09a260a4abc56112ad250e22f894295271dc4ab14a8f849e2f6a543c32d28911e9e38d87a6950b1a349984a7b8e26564a53ac3e535cd29ae38e9aae94cb1994c774a0f8e42283a501c32d1405297e332989c948f0ebc5234885852e221252dc2212fd5293e0718f82947b1d04da54a398966676a519c0e134d928be38e969094571984b514a298ce65ada511c7332d29287e12a987e94375be49b544678d02119a50ac71f1cc9283e16599d2940f1c84aec4a038e3e5c4a500c7112ced27fe0a69612823b0f4c08e49f580765e3a4f6c65f31e11ef607887bc93d30fd44a949db93b649f49a289e103f24794101823f13c708f41a949e186722c024edd27d268a5b7410091e530d2099c91d982306460c9437a864325f9275619b94148c6b18dc31a84a92a9e54ba4e8c7212bcd271ecdc94692ce92706391807100a6013c03a86ed0de667524dec6ed0de613da4dcc15702aa1d3a4dad3eb2d264ed24d8c8ef327126bed4d938f336126b677a9b5c935719cc482896f0b36147489c96bf007e69bc9b896ce934718147d749a181325f024cec0172685264e00b97b0871b00d472b400f8f9e2144064800f0719262e00b823902be3b5402881b71316085410c937f0e76598c0a184eb09ca1c2cb5082d90c0e095cacd498b9daa057c11c802d03d25f2c0a184e50e150dde1af83af06ed26261db803b01e205543db4987806a03843d5498382ce0f3429b97e129fd25e607480f11fed25a609b98cb068d258e1c5960e911f1714447843292bf19e4391876906964bf24adc0db0d4654524abc0170d461d0c1d085d9346a65ac10993dd2906050427d495381d239224a7c037006a3e124a4c681117e219422f954892870f6c34084329273089449bc2ff2ed604ea491c2850506485248ed03f206a0a0482b48fb88d252bc9f2889b34152206330824d055a09ca344d1d12d1e49fa301d0db031e3f822e8c02b005e06022acc18526ed130e07d963886e70ee41b944bd81ca03ac7bf449d829a052c93244358072575200ec18500390fde0a6813885df11a422f8ce684fb1c8c2ed85dd0ec21cec62d421789861b6c25e41f3802e022ca1882450ec501f600b8107268250c43b1407b8d3a61e4bc1988880f319bc305982a80ef005c027945880874a747f283f5252d010638c94ed30f900fe3398691091a180c365403dabc662641ab401d806a03a4bca401b901224043bd401980f241fa00bc1f3110200644ab803f00821a24996801d003601dc00b89b1133a26ac32e803d135e1cbc8838e5123f1006e02080430b7a61442dd4017803a006c03d895711024cb410b8079002d0076440932d003a006c021807b00fa187431096d30c76647a03cd2ab051a48a203bc881265a1a240f9801d123a01dc01e8aa50bba2a5a01ec88100f2007401e4077945617745144017802e01dc4ab807901ba416400d807b12ae22049968217002e01dc03c80dd007e010481c902d201e0a0417682eb2086414c1a5904c807b01dc01e804300fa5674b69863b0c9210942158579094107ce0f98079138107ce03b807d003a01e41f7849d12ae00f4020807b03e626b422f82c73662257a0f9c27d0cda09341fb83db1102007400c81f308be2aa4984890131d21e9455141f380ee00744ab807b058e01f403c83ef093a005c06e803d05de0ab421a826903e63dea177c66d049a01dc00e895700f60b1c34783db00fa01e41f7849d003200fc02090c123763bdc17782ed25da62c446789010d721ddc55443f780ee00744ab807b058e01f403c83ef093a23ec1fb81f304fa15642e8427d803a00644c1827d131123ee440801d0032117c22e8aa913062a1438d833b0aaa564453d45d180ee01f400e807907de12744408019248a15742a3455980820a1413491de83e7255c01f803d003601047c98fbf1f9a0bac14181f287ef01dc00e895700f60b1c34783db00fa01e41f7849d002e037400c803f007a0104021905f1ef640a4804903d086e0fdc13482ed05de218447d8988886b007400c8aa90e361a3c03b807d00f20fbc24e801712ae03740208ed120525324480990d0516477a13ec65f0e361dd422f865f0d1e0f6c03b807d003a01e41f7849d1102005c4ab80dd003601ec48088f910ca22fc35c86b30bb6156421a8e450712642cc96827d042e40ca2acc45f0cbe255c00d807b04fe0a0cc8582151dcd12de32a8426840b0ab4c2a4079840a007425b8aaf0ab201e4547898b0032081455c865d12ae26d43419309309e240454f88bf0d721ad423485db124628e22acc20512ae26d4156898a80f3006410284b71572255c4da807900ee00f4021807b00fa156451c847b07ca109c4c586770676093498498471541156600e84b7040a255c03b803d00f60b1c4c5996712b512de74b86890ba21a7c2ac8041008623f4376873900fa007403d873f0c4216f42af84b71c8224dc38d801d0eea23e49f28943198e29ec54989392d5d250e38d801d12864eac48e89e29287255c31786832642268a344c01d13c112de00c89e880db5a0c0fc933311c9007600e820513da)) (q (ReplayFast.packedGroup 6 0x12d46b745c5b546572466395c90ad21a742cd82570ee24f8c3cb872b0e6a641466687810b8a15241f48e9707ce604cc18870b143e00cc25a8d70933f2444ae493d918b66a8c9f187970e6a31744b7cc5f12db1804b2649058e76180489c834b294100fe34e89050c0225bc01f913927fa25b4d37937292c324d448895c912c26bcc43884a92b926a8c9f187970f321b5c39587350c4a63fccb6896b18c225c662e96b518bd25ae33d99050d1a18c42b487710a9625ac12b897112fb320c4bbc957194125c6b5a8671190a328c4f2936d32ba31cc2fc8cb892d72fecb5a8bfc92c324449ec856912c21e6433f8cbf2d6a152a4b0c911127b4f646604935922220ccadb89110f3124c643888170e4204a45079687097d215e1a093ac904f6394c56482182ee27523f7c3dd2d6653223a8c6950ce21b2a2e2c76d0d2219c432b44cb8ce21b42244c4892e0d12b698d97a887f71c44b39875085ef15b4c6d86b283ab52bc0bb984281af0b2c5e8824f065a2d1c06b8d9e8333074c0e7808a81af05dc031d93b06310186336880910b602d499c405f855a624a02ec3e706d5006e01a8039007600dc8578f87083a42aa002c9d9061e26dc195801b13ce3d5c002866b12c10016002805d122e4c2438d88ff03aa24d202ec03700721c6ca9088ff1032075417a86e90dc64e6c5398739134a277a002c035007200dc353877b1202240c40487ef07f60174002897d128222040cc871b095a26a40b882c930dd01763bd89030fde24044048035007200dc4b5892904ee1c6c02e84ac800b017c3bd89030fde240440488ff0cee00142ed8061126a1c6c0ea40618e4a19dc2dc98e1006a00dc0cc817100c2215c01c89711102267a030d78304ae6bdc19481fb26920b5c039829f01ae00ca02fc035007200dc4bb893d0e364c2448088ff1206202440c87ef04ee0bd402ec19904960b240b88328800b19f401d811100721dec48088ff1206202445c88bf103221fc3f79a310d66001448b893111020f945498ad6800b00d401b819b0ad6000c02e805f00c6018401c80370e3612b417b86e90dc60bfc2e28821104e00143ee81370995006e00d89d89333274439089be803726dc19589e7003625824c0c65d2bd666c200dc01b0c62093c126899926a2284c3998530803719ac01a803900350fee01a8039007619a43bd890110b620241ff863704ee25dc1fd8980936f0cac1a089b6938b182c36549bf894e63aa4dbc035006e26dc49a897113fa093c0bb82cb2e4926de01d8039006e12a439084c110f6207c17a82cb136d0fee01a803b07f526168fc91eb0b8646d242cc7390ec9215e38c8f8d2a7659c22d4cfa31ff6131c7f841d5807200dc7c541d183a20754045430f93b216a418789e68b57075c2ad95090b561642187c859061e215a4b3db131169215e2d289ea822f045cbb745ab89022672187c857061e26fa1bec7250c1667a41be8e650a563d7a187c8590b56274c4e2871912ce276434287330b2e26142548f8d10e221d49f292e30f8223fc97395af0f2a0b243148171061e1ddcd678a08930b276439993f7121a21d438c8f8c92cf182cbbb48578b56215c4b38a5890af276442c898529222714486887510ad27ce38d9590930b2614d538a4c930b148439e947b13be503438d8a3692cf1c647c694992701215e38c885690b3276453485a915661c647c6887511fe4c1c4c24857807600dc8cb45ab93b216a42d589e68e3b1d7c1ad45ab807200ec79445a9806a00e401d85a90b562a5438e8a31275a0cac1a0898525f6283433388b1049e6df238ec5a90b562a5401a803914ca29a22d5c72729be28c438e8a688b5316a42d587230e3a00d401d8971126a29643368339268a572c1a0885713fa4f94999824f11c11c761ee803500761c847c6887710e2216c9f283ff0cb219b497e89170682635c4b345abb01e00e401b8a27268a0cac1a08a1d13e60b2c7d745a9b01e16a4332866712d516a601a80390e3a16a453289708b531c742d4832b10b200e401d933b109216aa42cc0350072299449a45a98e3a5ad401a80390076572c532885914c621242d4471db01e24a44b58ab92d6a28b450e85a90e3a53347c64ab9806e0d0455c89f28b5300e401d85dd0b510fee23483fa9f5f12a439098ff31e60bd22d5c03900761c7c2d54fa78dd20c627c6c4a931fd3e2e43a881931fe1ba417a4f578cc6516c7488f569f134ebcb0b4f5f86061da27abc03900761c5c2d5401b803609da7a9c10f02f5385610d821d011200c41d248638e6e0e2c34383df095e218c2194017802e38527a3c01728653d1600b94349e6f005c9d94f31802e6c8a78fc0172fc91b5600b86d49e23005cd3a4f0d802e694a77ec01734253be600b969a86f7005c1bd439f802e0e7a77bc017269d3bd600b944a9ddb005ca184ee7802e4d02769c0172d8d3b4600b94849d9f005cafb4ec7802e520a75cc01729b13a7600b94869d37005c7764d17802e345a081c01702053a5e00b94269ccb005ca174e57802e4f7272ac0172771394600b93689c93005c9ae4033802e00ca045c017011539163468aa49c833f3c92283f5247d38ae1d789dc9c4f2e545dc83371589388e7f0826923b538865fe834518bd380610d957304761da26bfc1d128d5324600b83d1284131160a5813697b715a4b5e4a2b8d06) (q (ReplayFast.packedGroup 6 0x275ea568b9292cb0d0462942f5920a0bd42dc834512ca2fc44e48c3e92cb0bd42dc83452d6a0cac338890517f2275c4b28a2f17fa3aac56b4bfd8c2a1a5c16099953392124c0268f31133a073c1ac49658c2a31044b28bfc945f176c5178f0315c128be33387b115ae1a5c16099c9145e036c57149d78c2a182c5fb89d717fb29cc34b82c117f92fe6b5a832b0ce2241445b8ad716e22fe465cc24f115f165c39982cb18e516e617a96b506822dfc33885b9116e2fb41268c53120a316c34285971dc622bc2a48c4f138619b4476992f18a122beb5a83410e422b7c391980f27fa315c62896fd09fa13fc3b0873d18a916e6b5a834115be314c5bf85db0c1631643d895b9189e229c457980f27ca21e462b938113a23144d6c8c5485eb5154b5a834118c65154b5a832b0ce21c8c5c88af51932093c09482cb0e4232e47558cbd0b7207bc17a882b9056205a65cc5db0c1616b465e4c7382ee553cd174c41868a2dc261fc69733f60b0430a8a7317fb673c4ce835897bb4c0c9dd8177309614f431b8fa691bb0b2c46e4b51865e0a3a55cc7212df92a5639a863494e7073c0e98f3094d34404af692d894c73f6c868496187ba197c23489610a7d297e0eb8a598aae1632526d54f112107660ed81d9149a3cc429485890da929360ed81d91da63cc424a96c8945b09441a28316944f12a44e887352aa221c250fc573281e1dea50ecdef0bb60a1c6898bd7049e0b2c196866703f256e42d688a711624ccc406831904ee06245a84a0d8bba56e24fec3391745279e0c88fb893cb0d044efc549331127561ce836a93a70b5c0be8322937f1c4cd93428786824d1414348d9a132064c7c743fb93a60852143c8d913aa16541a083fb0e464bf43218659261652ecb5a956f0952277c2a495e90fc2075cb6e83250dfa0d54100817126220c044df821517ce2ec456a8b7d07ba0dc40948683310a437414390b893bf0fec1a096dd04024fa40b884a913aa1c7c391930b297655bc2a489bf17622b541b898a9025263b24eac34107f61c8c97e864329765ad4ab78bdd1bfe354c1ee8db116b657a419c8129016a397c3f68a2b02e24fa461f49d3847208ec3b143fbaade0fec2548c9887f70fec46cd56f19310fee46c956f068232f41fd885718ee1ec457a43fb997a07e4667872114321db4d6083fb198a177c63b867915ea0ce4b7e8c8907ca4db4549825b32be080429691d28bbf0dc4a6795ac87f7199c0fc85950e421cbc2ef997b07f6229c45787c110f2529a4dfd56f0682215cce289b91aa62d6c19c8129016a1fb24dcc1f914be4c4c58c48d9aade2e42172c24d11b10b8e043956a85c30b8c17082e521b10b8e85882e323ad26de1658e4a936b10f42b349a98d0a19fc6204365879e0d941c1499f81d225f60c2812292ef00d4075940292e3072c6fd8c4492db053428d945307ed25ae07697c8905b05dc165832f309620b4c6e49618ae60614c8146ef81e21d3c3a589b90ddd24f6340846505ed18b6317862d2a611f1ebdb83f50f8d24d62cc87250e152006aa2803e8fc31c8c9914799936a5534a8847979126225ca0f98b8801b088c3f087cd018e002c0068800807f24443cb8911007e1e6240ec73b0bfe1c943b1403f8d162444d5195c1007e320c40e891127b26a8cae0803f197e5724663873b0cf6641439a8976903b2444d5195c1007e1a345fd40b3878a10fcc0a407b89ae159a01fc9110f3202cc40e803f12221a2c3cb873500f502ce01f80b2903b00fc48895c9127900fe338803f0f0a1c343c5832b2a323b8c48895c9103a20cc4578341133e17f467d8ba11a2a24d409481f90f62176c17a8cdf33f61b8c9fe8c050f2917f60bb896a8b8b05dc98a403f8b8a17f4391803f12226a8c4b0896d12e219e4b608cf892e315a42a4496f86722c0a4b6c5fd12226a8c2e28961341e2444d5185c50bfa25844b5817715dd25ae48888332601258648893d910665ad41958341120a316c4b09300920b5ad433889048bfb2444ae49aa3198e1714338803f27b222bc6da896b058222dc2fe85db1b5a56e45e0496b807e2444ae48c2b0d1a61943ca45c5922257242e2893d92061e5c3cc86d70c4a1dd466645c592226a8c48185c5127a4f8c3cb87990dae18943ba807b199124f648895c48b8b24443cc89111206189405995bf0f2d02ce48893d9198500fe2b4803f0a9501ee652941b190d00fe25489110f2e1b5c3cc862f0a76224443a98ff0e6a1cac9f1807b007e02ccd5195c92d6a1714ae4893c8b8b25ac4b8817715e101ee48895c93546331c9ec8cbf0e764f8c3cb87990e6a19ec346990512fa2fea01fc5c5085e240c1959571122257249ec8833282e1e5c3cc8735007e01ec4b78c5a807f1a34d5193d9197e317401f8bfa8b8b240c195957112226a8c419896d0b8a505cada45c5a7b26a8c65f803f0b8925b6481832b2ae22444ae493d91066505c9f187970f321cd434689a912da32043c195c9007e2414610496d98b625b467649a98ad2152a4cfcad12d062c124b0cc5b02ee5a0c56649359a2a56e45d040b38ad202cc2a545c5a7c6565c3cc40b392c224d41a0899e80f715a49ef403f8ad215243b885c500f619cc01f407b8b8a6a8c2b4869d0e7664142cd82570ee24f8c3cb87350a961e043c1865700f615241f48e9707ce4db43858a1f0166) (ReplayFast.packedGroup 6 0x33642328cd298d70d5c0eb8c3e9883451c8ae86b122cd30fe39182f5a9760bd24c8c99118022fdc5fd8bf328c266c25fec30306022674bcd979903025b324f1d34504060c044f14639866618e2543cc8f150e2e0a5fcc2871a392b6639e8ad896e341c45198ff695b365343b04abd8c8618ec71b4aa7865a276e6208b9091cb00ec01c80351f7922c66598c57068a2fd2411cb81049e0cb400b8c7115c219fc5ee817712160c643c988330dc25512406c17733691786127832d0e8a07e454788e52b7216b450a82b3266622c40a88319101a0bfc13b88230fae588a18ac33923b50bd62a4930a82cb0594485930305ea5a0c16585e106560c540bb8ac28bc34c0cb418ac3065e49f217acb8105ea31bc0b285e1121e39dc5068c4f06824d1463645e1802e31c217ac2f50e761c8c33a85ff2a710bd617a8cdb0682276a17ac73b02ca243c73b81f92b72176ca508301040647920b2c2f50bc20592535c5dd330d24162a495188bc3242463b45b98cce53e218bc73b0bc105966358c651702005c18b81652d0620cc9e485b9002e684458a45b9ad0620cc9e485b934222c622dcd68308ca1a0441993c926a216e4d088ad88bc317fcd2a45b98cc25a0c41888bf27210c5e17a8287189d0bd600b8165b54631c200bc165062e16e417a96b50656005c0fb85e1158e0f74bff81772af517862f08abe8fa322449f545e18252637c4388a6a802f059400b83170b720bd4b5a832b170207de16599872d06176c418882f0ed239dc40c82f91ca505960fb88311cee05942ed831705ea16e4cc3801717024ed45c141f785ea16e416580171dc65ad4195867106261524bff8583332a5a020b2c6711dc6005c0b283170b420b0c10189052d6a0bd40fb99292bda2a9c8f24165920a5ad43388ee305ea0c5c00b81f729421cf4a2a88b702ca1684c9495ed0d4e1b4cc1a8583187e020407d82030436159c65c91bf23623f0c81591c9045e023c3e841f78b4264a4af68745000a1a9c1809627069a0d2c10188b70da655ccc1a8583187e037c07d8bf916e217840fb91910b4646322f0d0e30b4643720fbc1f903ee01240a78abd0b4648d47f1945f031e17845664abd9fce48e482c818f15792dc602491e322da42a48dc91dd204a0eec118814f050653d20b2c6712d6a1a540b29627286d059633881651386005c2a48ee2906b05dc4004165862e57b417a90e50b425a3c8f282eb24bd005e18b85a105ea1d14b5a8905000a0d0433886a70eda0fbc00b842f0906502478b847d27fa61c4cd7834b069e3994b478145106a04447848ecb1d626dc40b28f2508ae5bd4772822b076e11ca41ac6953026623cc9c97c7005600c412f40179dc6603c18b85a105ea1d14b5a8905000a0d0433887230eda20d430a968f17fa589c3aa834d06965b7c5b894552552159c6d480172432464c951804902ae15ac8f290e5253648ec94f8221076603bc20b93952809005e3b68723120a5ad41a088350c2a2ff43aa874505ea589c1a6834b0ce2603c5b894552552159c6d484c5002e484c8b9921123fa0ecc0ab80ef1d91005e41a8bfd2c4e5ad41a59455301e1d14482800505ea0c5c2d0968f0eda4aa42b380170e460d0430a87551b525b7c30b8deb1bf5005e1819b8b36ea6e5c00b4deb898a1c246f584f7006201dc1c180df1bdd37ee3b68723120a5ad41a088350c2a2ff43aa8745000a0bd418b85a12d1e589c1a6980f28aa4aa42b38da9098a5b7c18186170e160d946f780df133a5e64c6999d89bdf012494d8def23ba437494a822102a60eccbf94def875e01248f290e525460884c5e4deb8e120b640a084f69b53138c1d28e0331e93456017803105b12ff6c07883517fa1c8c68a96b50682185c30a876d05ea0c5c2d0968f026636a4a2a856714e61cf401180210eca0b6473193749b530d64162895f1cc93536bcc979b03013456a2a85670e7a149c3b24bfd85ea4aa25b8c61717fa086a457d70b036920d6c07831705ea5ad41a09455106a2dc4a5087690e7a159c4578cc18112021429748af8b42080c4574cb99972168c87582eb24c132e688182eb24dd2dc61808303069a0d2c369848d0926022c4afd79b2f320604cec48afa5324a9c2d191e0906b5154771980f062e168417a96b5081e1b4c161834b12be080ca5095ed0e7a159c87091e105d6496a2e2c6290a7d0c5e18b85b905ea22bcb5a8ee3106a182c2e2883327920caca70836d00f207bc4188061101205dc1278b71321212a42a0862904e60aacb7b97a7081e1a546324b71862e16e417a88af2d6a20d430585c510664f2419594e106da01e40f7883100c2319c9fe9a1118f10c5e2dc8b7104a222bca2a82f52d6a0cac4828177062e507c4898b9127b22e2a5b8c8350ce2182c45b8b70915f2afc2dc82f52d062414a2a8af5283e244c17a93d915d920d65759455171216e417a85c510664f2441a81772b5e36c241ac90505ea16e45c488af166236a441a85c48c73093c3368638915f2e242dc82f5120a22bc5a985970e660b2cb41954f105d22be2dc8b89049e0bd4b5a832b120a1c8c65c84a902ee20044578dea9973093ca6f8cb931ce3532553ccc10b462a9a660d0e305d6497261fc6d30d9a1a54d224bf9a35e45cc90b920f216e40c411685a30776053c02295fa945f0f7429d84af1732340c57e98531811)))) (q (q (ReplayFast.packedGroup 6 0x1c8450182f30bb6205c50a93e50a7618ccce18733362e3162532c03d065604a4391873d0f1e12a439088a70682005ca5087650bb613f4af696fd097e21dc4388e7727ca4b8cadc853b0c6629943e0873318b6441440e856119d1299637193f718b9262e3da898a940704a4390872329421d8417c84fd336e281a4c5d943126300f41a08c628f6b1c8c39e87b5007924b614f898b0361229e01e8341114e2dfa494d57535d9229e391803d157e1cf43dac32b0f1f0b2c25481772e0624c2354d3e533591a265ee890b28190fc69409935250d09f639d94a084cb129cc75919680db0f74346824d11da224c4879af10a7500f601e83f1154900f639192fd0c764d14132806d007a5b4c68c403d80da0994496878f07ba00f439192fd0c764d14b4188332792612cb698b5a80db0994496878f007a1c8c97e865904fa0b2cb4187b500da20bc39587390e7a392c2578b4684fb24b413e878f07e2005c4948afa84fb24b40fc9a910f1d0996496878f07ba0fc439192fd0cb24d14a5d80170d52280c2ca871f03f224a4581867f15f612a41b895ad0bbe299445384fd279a236413e826523b25a34344492992521ec467c4a03925a1aa49a28c5892530ce40fc934512524a4cb4791da92531c8c97e863b268a52ec2ed827d0bba57b462d89290e7607f42ea46a98f1e00f439192fd0cb24d14a5d801705960cb412796831062507c4048913140616543da998700da51e4476873b0d521a145ae4a03940602d40bb986c94076a8c5aa492d807a1e3c1ee892d16fe2afc2fec177065e61242fe492d969a2e423c7c72329762b843b68723002e4d1497e863d0f1e280c46c83f1007a52ec4968b80940763dcb6f81330e766a4a496c339125234cc09490d092530ce40fc999722825b5c0c195e322d52366101968f06021da23c7c3f1007a4d1439194bb2616005c3a2878f1406236429085772bda2a9460e8b0d15ee24a4561892d162a2c4439a9461274130760bb8b9319aa0ce4a914aa58e464bf43218324940700f439194bb02ca0a1c39192fd0c7652ec985857729b633840bb8b188f1f1c8c97e863b268a52ec985878f050e23642bb94db1aa62ec46708c99163204a4501478f807a1c8ca5d81650f1e00f4391930b2976005c2c285210aee14ac0998aa5227a453c0c8908e969b1c8c97e863b2da527862579a8487e31c8c98583f12daa13f4a5d986b02e200f497e863b268a005c4f08c3f0b0a14842bb94db169a3074552cb19162a2a945864c1d983a2e24a888ac6983b5b0c5988b5b16aa2cf433f8b2d8e6a53ba552c67f154927869a28201005200b40f289e0950f07941004a63859601b6196806c93c7048438589b9aa9606021f8c3f1187d236601e8723297605923f0c6830d0219f460e43f1950e4d144f1830104061c8c9859367297661ac0b8803d0af60fc42ae88d913710fc665a872326162a1c2bd89e326ce52ecc358171007a4d141f8855711b22afc531868b154a31ac59643f18e464c2c543857b268a278c9b394bb30d600f43f088d90dfa2b9457083f115d532d62ad8a8698d72a945738c690f6232725d5c4af09522eea5a6c30916423f0c1768f96964306540c990a2954f121c240808a950f4d144f1830104064d9c01e90e124f20bb48f04a6396422b140fb8af89373326456a89b916b5236646c8fb1230a065484c48d994c6064446c41f7865a07da41dc83b25a90aa6321863b0551278e39194bb261615244f1857b06a9278e391930b0ed2278c1e994bb0a92075c2c849e3802e4d143b487230eca1ceca4f835293c31f840c0496f88d2117459248e5969a2c3c22f8b1e915b161429748238596208a424cd0d19e90c267ef90d9031e4622137c919115a4bea01ecc6b13c61c8ca5d803d268a4c2c61f826f1fc2668486d830907e6462c0c78aea8613476c0fc830887e715ec9484309b342436c01e8fe128820d448c5818f157d09be61f87232616278ca5d9345002e09bc1f983090b0a14842bb83552f862a9c9704309987e1c8ca5d934525fa190c00b803d13c631ac184826f07e625bc19086fd26220c940b882c92bd21d943b082f90bb62124c2b8a8706e22eaa424caa3166a32d458a43f397120ce45aa426f8e46005c97e94bb268a31ac61f930b06120aac4f1803d0cb2190c4248b8913c20a1c19095e90cfe1bf416b931111ca1d943b083510bb63ba44678def04de099476d917123d24bb40c983f3162137be7f78ffb1f723e6425c81911661239647285690b0a160c29085772c4a0d54be18def1bf63f147f78ff71f723e647d1822d076e03c40c8814f008e3bfa6fdc26f23ed37be8fc826f2009212639194bb13c630fc00b92fd268a31ac1848def055619643218849050e0c9433f8ee902e2233c46693bb25c61e4c370853c909331ac391801725fa18ec32c89e305565b4c631884916fd37be391930b25fa190c9a294bb0bb62a9c3b0827d1bd71bf41904aa7b25257b42bb9425150f43bc17691e886130aac31d96d3341e37ac18485db065a2e046f7867f31422e0a184cdeb0b2a0c2c18482ab0c765b4c32c8aa7065a2af415e82bf1d361da417c8a87170237bc33f98b49bdf0cbc56a4deb865a2e226d4c26f0b462e224b7cb03173e391c66e484983f256e48ed884912de23447744cdb810602241634cb9a462523492842ef85de) (q (ReplayFast.packedGroup 6 0x1e1433c9519007a5b7c1a68341002e05942c99835231e2c5457b8b13162229ac5614823a54a1c8c3c286791046319c39187610e7601b4b6f995a90470c0439187610e761e1431d803d0696208c33c95032bbe01b4b6f995b17066b0c57248238e7601b4180803d2a32080c39187850cf25b7c1a6834b0606018c411986b0182030cc1a802b004e020c06f91a932b64b640a1979116b9208e03683878e461e1431d96d32dbe208ccad8386904700f41a68303365d0e1e01e834119322d3457d406d8e461e14321863b007a0d2c18095190cf20e14018821905420d341c383cb0b26020c06196d32dbe0d0400b806d116232a4411918f157e2d2c4ca406d807a0d34a8c87230f0a19e41c283410c8618ec1a583010062086415083870796164cb69806d1322318c4f08a749323018c01e832b002e1d144c889da93c300f41a08063002e316c5178dfb13c128be01e8341002e2fe468c85dd1bfd27864d4879312164eec517499193220d146628cbd366e332a0eac67d0c7101b6031803d06820cac0b2806d13c22e8c5be8ad517a20b2c12881d493c30f7401f93c9295e14fc5648177173101b60b2806313c219b41ee803f279214eca5786e500da2fca4f0c16500c600f41a08017196a2fe46858b0908d2278265ac32b0596093c189883327924d1ca578b46932b0cac65a9683330e20c45a48b5516b622fcb424991932a26426ffc03d06820cac00b8ba31a323044cd38bf89bf71ccc39a8c9e9bdf15ac8ae4dab88d26a12699c1773086629a686c2cb16fd33661658c5685cb1d541724cb595ae2c0c56099a7160126464c889da991b619c7864c6b94da06c40698566983b165c31c4823807a0d046a5882319b105be0e7816e97fb03e4045497da14a42447cc897d210d2d762b58157248e44ac8ae91ed258243dc1148047076625524dcc121137127268c192670ad6498a4abc9571f2603c47c2495781da03a484e49058b665a3a2dccffd22c2062487e45b7849e07522afc3030eaa5992172c36d2d160444c7a40638abe0fbc031873d007a0d0419580170e461db417288c50a42075c2ab85db0eca16342c8830106961e0c1e98b5d17fa1744d7080fb024266ac0c0802906fe4dfc14f8c9317062fc4cd38c8e85cb255c2af83ef00c61cf401e832b002e1c8c172834d2dbe24146358c8d07de324c2348c8f17062b9405a85b903f216dc0c1917085cb650c03182e5193125965978bbd1b4a309c165999a85cb1cf4a5085db12ae157c1f78063002e1c8c1729845177a369460e85e185961782172c73d0e461d9429394a12a1e255c2af83ef00c600f41a0832b002e0b945df8b3514ce02d44b28eb906b2578c0e9808b0c26090472d8daa92cb0b2c4b242e58e7a1c8c3b28527007a13f4a50950f0abe018c1958469139232d45c18ae505ca2fc265ac5db2d0a235c3d984691d724bdc1ac4c3f90b6640a60ec9051b41157e031855f15c929d601e83411046313a2afc55f00c6319a229c3e50d36114a2afc55f12ae0b2c031803d065605dc53a8c793422225ca0f9561170529d6c0783e50ac2673406d86a327ce68d453a847900a61cf400b899d29424fcc77399c8969b0d145f84a6dad9a06ec0da80f7011507ae0f5825f1317009c16c4965985261644c5455f802e157c0318957059600f419589648b730b2c1278319266616e4647496582ee2594614898b868a2a14536496597e20d145a68a2c8abf018c4b2855f193125964ab82cb00c600f41959943178a359c1278177308668424abc063114f259401e42f3913615c2031c06312ae229c39e8723187e093c1799311183a31ac4c58cb5328619842b485491d0e2d6c254867f295a3d944768892996b262c39e82f318d6307461f88a700c6255c00b8b1103f232d42af8823163132d62b48499161611948f64c6b84065a3c18094a0983b0bcc61f8957114e1cf401e832b002e1c8c3c78b15183a2d5261fc0630ad2255c453803d0682262c57b8c1d120a2c0260ec1f9352128f623485b79f3260d487b42f380c615a44ab890480c7255c01e834100c60bcc4828d0c85e7148401e873d0e461d941a696df12ae229c1a087b505e61e0c2c998351d12313a179c73d114e255c39185210eca00f41a687b502520d04195801705e61b9c62789bb18ba1ec41ee80b50fda316451581710b6e2fb44ce855701a206da179c03d147a0d04631803d06561cf439185210eca0be445387b506820bca3dac03d06822b7a031c8a70e7a00f41a0832b0e46093c3da88c50a421d941a682cb0aae16441e98b5d02e2018a5aec1b701f62ff2355c0b50cc2093c1ee98d702ee224c44b885b1012507c1fe98b70d5662e23dac8a712ae1cf43da8b0f0e421c8c2a4951909522d2498881f906e2177c8f384fd11b1255e01e8341301e255c62b803d0e460cac39e878f12ae603c5744957802e262c577898b007a0d0456f994312ad2d369829aa292af12a416587211316229c4ab84a9049e19845a6867f32ae2b8c36f897e969b2cac340846527020f7c4498f3331d221945ad8b6308660e24aa34957859619e43b68af50cfe655c399892515da255c9b693d703ce657a552c0510476022a532d105030646aa501c0db2a05262e4c58129114e1cf401e834106561c8c3c78a6505f25b7c17986e3220a127c2b08c5085e71c8c3c784a90252) (ReplayFast.packedGroup 6 0x17862ca82cb0e6e627c50645d595ea018c5738021103a00f41a083fb02422b7c1658721094e076e0ed98c115d9076e48699b082cb00f41a08adf0e46537c09087210042018c16581db15aa2b2456184a70e6a0594566873b103a52845c485db337d0596253816483b70b2c39194df02421c841fd802100c600f41958661049e17540ed8b0d094e1cd42f08b133182288c417890d07be0c64aee8b0b02e2682456b45e18e7620740218b1083b7018c01083fb02421c8439194df0596198412785d503b612a41ee8a23167e1cec40e87652942178459e41db83b6018c01083fb02421c8439194df0596198412785d5094e0f745118aec83b700f4031802107f60484390872329be0b2c330824f0baa1cd4253867f06561cec40e87652942010c30489471d36076ca7745d58e462c645a384a907ba17545b1873b103a1d94a508b5b0bc313f42ed8d6a8bab165c33e98f883b7076c010834506b20afc56b40438596010a090cb83114e00f40908c9907f6008419585d50e56157c57245d58cb61c8ca5085db0bc1048657283fb0042018c01e8341065617546798b9719fe33dc39a86610cfe207462d81211cde12bc66a980f07ca33d4cd893bd2aa266d44358637100a226c46683890bf2116c37585db00be301c3dac6a334e11bae3b4939f09fa07bc2b8818504ed17e62b694d70d651756031803d06560b2c5c185d5094a367a2eac03d0656018c0108b83191e20746fd855f849e0b2c0bb831910664f2441643fb802e2e3400b855f07f60b2c031803d0656093c18b8ca08abf005c57743fb807a0d0400b8c5c81ab165c639402180c600f4195801701aa00841fd44a5849e0c5a1fdcaef171a0e1c650402181aa00f417c806306560fec0108721059612949968abf170a2e2c50784a731f512961658b91157e2e14189ca95062d008601080d5049e0fec01e82f90656283c165882a85e319fc406426f88ca218a068c6a31405008606a866107f600f40108783069a0d2c1818063065612943918af515ce129c39a87210596034439d826f15d6010e2ca804281a30b2c3908af515ce1cd42538925049e0be4391876d15da165cc6086eb105e207c189831912320bc41a2817115d607bc56b892d273e16fc0689442894b035433083fb00c64d44b69932d0d3e2b8c5738aed15ae129c39082cb0b2e1cdc53788c687f7035401e806306562e0c5728c8b070f093c165831782ee0c649fc8f6e84df1c8c13740d5807a0d0406a8c5284df17fc18b9547263a1a6ca9b41218cfe33cc7e38ce281ab00f4b6f834b00c60d0400b80d526a25b4c99695730d3e2b7c62e8c5502522fb409082ad16fd048662d90bd216a0a348038c512ee20e2c85f40d5807a0d0400b893118ba018c01e834118aa1ed4094812107de00f4b6f82f906820cac06a8d0d016a07dc51e8cd883ef02d437384a70cbe04a41a0832b07ba1fb49c28a2b02e2117c5f69a0918a10596c6087d0824300f41a08adf007a0d046318063007a0d0462a803d2dbe0be41a0832b01aa313cc078a2719b1035639a84a702521c8450388171ce61f02010c03d05f20d0419587230f0a546433c802115c22b9456f8abf15d60dc4165826e80431c8c3c283012a32080c33c96df0042319c5c08c6d00db04a40fc90ae8043546439187850cf20084bbc803d068201b462994e918b101b6a8c87230f0a19e401097790c765b4c0368c9929d232f2036d2a52a321c8c3c2867900425de437d84a5007a1964b6f834b068a01b4a748b8917ee3a24aef85ce80db018c01e832b0e46323c5c18c8b0b2a1cd438f82cb00871f04a7c4021807a1c8c3c2863b2a3219e431e830300c60d043b6806d32521d5c3af870b03d20304010852f078e0f442e9838700860592010c03d0e461e1433c83410eda18f403687570e1607a40608d150602546410196df325257fc3af863b2da61964321834d06960c0c03180170a5203540fb82a1070e463c56b8021189e2c445318ac280431c2c0f499290e8a00840a182d9004604847a389b90361048606083fa80431c2c0f480c132521d140109663024206c47a383fb9c822afc12682ad166a1c845b489510bf22d521c3c03d0e461e1433c83410eda18f403687570e1607a4060838712c907a6014898a81ab18ec2ea85d303d239441d183fb01aa173a1c3c76d0e461e1431e806d0eae1c2c01e863b0cf2190ca8c834b06020d0400b81f70542265401e83410e461e1431d96d335860b964ed8b7e83ef07a410c406da54a005c01e834b0e461e14a8c806d0eda18f43aa870b068219e4172863b0c8607dc70680c3070e0a840f48ef083ef005c01e834100c60c04181834b069a1c8c3c2863b2da601b43aa876d0c7a157ca8c870b1a2a07dc3039905133a26e463541f78eaa18ec2c983d32a0a64144c98aa701f60e8c2e7952680db00f439187850cf254641a080170ec21cec036882303ee2b844cacc4f05f22e046378c7118da17741658aa283ef07dc39187610e7600f43c2863b2da619e4b6f834b06020d044b2995b19322e0c05a8c53169a540caef900093230dc47448b8892cb00f4a8c82f906820cac00b8adf15de2bb455f8aeb0bba0b2c50a41f78e461d8439d803d0f0a19e4a8c96df069a0d2c1a0801713224a844b2918f158e2bec0fb8b3092cb577cc1a85cf0b26259467a49918e46))) (q (ReplayFast.packedGroup 6 0xab4b794ca9940632a2655c59f0e15280e10f96e3140532a61158233238131ce1db8efe930f099c5c440cb930e3dcc0654c718096012488a4c6fa38e08b49354c6d80a208dc0454c6b9c760ba4175916a937326e427b4bfd84aa07ea5fcc15102a6499a529c38f14a52fb607680f11f7125e64bc80ed1f712cf659e8cae97c705440a7814722152f860268bfc97b7451c7e889e924812f66028808a97af077cd274b8b97164b5c1da92c097170efc1d892ca97030384076903c96fb2df407480f11f992df67d680ed22ed2d7672b93348d7b1af480e80e11f592d365a68b5d01da039c7bb4b5d9f66038480f4b4d81d203c40718f7a93b705444ed485f914e217a5a5c1550292420a07ac04d01ea022a59fd60317b240f259ec5e532e11af607480e31ef11aee35e86250d752a560a78a948147096405182a29627039480f441388260e02588c0530786022a586c02702852bde0a781c2959b17ac2ee8be09587011480a4aa381ca03ac7bb4a9582a6051c8864a8f81923dcc6fe4a758292055c84241cd80960732535c1010945298e45b82c10b9d28f640895e12c6128be1e384df02c214d2513c03b2a39288e0b597b8943b32e41724a15808e03cca724a0d8c7a193421347c588625e042168a4688bb03b43d587bb1ee61f14bd4845d0171280e5018a0d0462088c9034a0d940647ec113922c94070894119822f240527869048223245d1f6e0e1943b018d0dde3ed837693b708ccc8e49d79e3e0f54aa049b9835613c24cad58b0065264e2548bda9177004c0c988ba9317331c23484651a5125963a184f6928f56a4d3b493f816a572a3e3c2cb065a2a3ccd18a148507062c0c68f8480273d3c70d400d85060032005cedf0972002c00987c69263349c9c08d3487eb4b4c80083f5257124b68228431248523467c084311fe1229e808843121e12266115822f238521ae49f948d1c45217e86790112122421c0a597d084db09b47e848498a0e6c52421c01715e120ce3169956905b19ac12683df0d1e20b446988931202527436d9306905b1b9436c94b4905704fc0b7482394e60d6240fd38f260d205e232868107be10cc42f96708fdb2344d1847d18ac65672137cae315d22bbc573826f15d91f062a6928e8f63050c0d8478f8e6a2b9a375dac115c91aa62579501280d1a267a28a9287f3197c45f885b07f22264359467582d204144c94635ab5e4e0ca7543358cd60cd22f0c46907ba1ae446793bb344a4bb22eac04d1e8d16ce1e596528b5b078c0fd44c1821e0ef4dc79ac112d90fee119803702a258f21c7c15302ae056484a427d88625e04216838e83ef011c15380c900021eaa0f5c4133069059608083cb2f7504861db884308e1035e2d981fc81ab131c085851880c705ac29740438ada1bbc2b8403d810a6772010c1eb0cad005e010803d0e72543c391876526a2018c00b96d30f4218ecd358577266e14bc042816b353900f613e80d7008604840b281290e420fec01e834101aa17540fb85492a3221220fbc12102ca0fec06b827d094e010c010803d06820cac0fb81d7100e22444eb94071ede52b429d817119a618dcc3a855b06b2300c0da82ab11024cf4c3b81ef030a45ba0fbc27d0242035c253804302ca04a439083fb004200f41a0872310ea12fc27e87650e76316cc608d0d03ee313a06ac27d0242035c253804302ca04a41fd8021007a0d041958ba319c21ec405a83dd1a321fb4a8c881d02e2152462d859714563044d0480d519e109f6021803d0682318cc0780d7008604840b281290e420fec01e83410baa315a06bc04300c600f41a08c5481ab117cd4240438e4600f4195806307f604840b2804329be035c12782cb0f1e1aac18b872b0e76035469e40d78e46010ca6f82cb024205943908063007a0cac06b8ba709521e3cc6b8d330e5655e206bc0d70242059401e832b0e6a0b2c31a831681af1c8c02194df059604840b281290e420fec010806301ae2f445d884a70cbe09f45c4859506e20994260872b10ee528473b945084fb129c39194df176220745f198c11122635a06bc7230086537c165816502420fec010803d0656093c06b827d0b5a20743558d550b2e1cdc63945ad8e46537c3558d5284fb129c16581290e421ec42d685e10bb609f46aa40d780c6035a021c0630086035c02181650242008401e832b0cea1a243758df30e6e1aa2375c73b103a2874a5046a9849e0b2c06a4689824205940edc1290e42076a33ac12100860594094872117ae076eaf286a910e1010e090816502521c841fd81db0baa010c5c345d5b362569caf2404387f6076c33087350242129c3908021007a0cac39185d50e7620740218ca88bab1c8c01e832b07f604840b281db19561cd425382cb02521c842cb85e10f82205c6549aed0cea07bc2df836d04c9076e0ed8021103a0594031803d06561a2464f41db80c62e14165812102ca04a41fd802100c600f419581db0b5a176c2ee94a10e76327a0edc063193905960318ae702ca175401e834107f6048456f82cb0e42129c3e886eb0e76076a3e8c735171266c4725890c8dd7059439a8121094e175401e834107f62b7c390832b0e4619840218aea82cb175401e834100c600841fd812102ca2b7c390872315aa2d1c5ad84a70bc22d8c39d87652942543c29785db02d62a3c2fcc2ab06b1) (q (ReplayFast.packedGroup 6 0x32d4927508d8b9a3852845c0fb36a932a6844876d13c51936326864508a9280e5018ca889c3136427081b8a1131dc4ad550858ee24212843caf7038605548655085863a3cdc385508390221f743f98af6a0c7418c1da905ca0df408cb0d8fb8a0bf4084b0d8fb4a0b30bac8fb5057a202414e93682eb23e9410e96a964324a1218e431907a9e5743dc795912a9f2754641e68f93325117de1df85f6915322a42d34e219c42333a81fd33d036940f631d8643054140e60aa8149223940d68b090fd0306469a819d55d065140c6c118be2a05b435c86582e7215d3fce8ce90f3031e3fca814c65b0cc22e22174d0ff24d60ba4946501993a604ba805d00b1efe062480c5025805202f280fd55d06493bc68d49001030a458a44cc8991de13cfe1ea8f3ea03b1c8c97e501587a21624b27501181ce03cc822500f83ae14b2566cacd1711401e07580ed248d3f1680387a0970303ac5c042ef9f8a0bbca69852d0a666a1c0eb995302c26922301c60323153cd679a8eaa9f0b4cfc74f8f8521214026baa9007a5d61bf4ade4fed9f46063c8434fe7845608948da4aa3802e0d0a35ecaa30d793f8e0c981911f313f7e2c18498996b32d48994fdb829e05248434fcd829e05548674af98d4e126457c4fcba2c644040c490009f8b0bbcace4d0d8d4e12646864fc386aa2426121828285df2424b6a82ee9f7f16b432b4f4fa00a46b40c79106921324247a74fa598de501279acf65031e3d1a44cc89924e524262ae890898e7044477f8c73075e3cd2484cfa50d4e4cdc4849b549f67038c0748f809f5f06841ac4fa59f5e3e943af82ef03423ec27d7c7390f3e005c7d7854d1f653ef60c78fd09f7705fc16a80329f671ce417781a10aca1e7cb248d0c9f63608c1ac4fa585de1ce43cf8fa51f5e005cc118eda9f5f005c7c34fa585de3e9499b961e9f4b15947d280170a8e34327d6d1a11f4f3fdc0c790f69a1b46a480092d31a1a44027d2c1a105dd349e9968d2685df15741774f93884219e4a8c842907ce0e0a0f3c1e704290bbe17786a7266e6d54484852c9f1f060c0c891509447051c0a8911e85df14b439c933736320bbc9a58f8f1ad6005c3cf8a23133a0f347c84a238a5a005c29687390f3e152c7c98a23312d170e2e192529db7152c79249239d56310449181831db53e4e29687390f3e06c40b0852f079a543c7c8c54b312d3e3e296873905de005c3cf8f878a9659224f0c89913c12a8e0778aa292fb25f47c392f09f1b06240c58fe09f171f4c0d84f8792fa060c7c2c18f1f553bc6939925325ae4b2c95e9137029603cc4fa4e73a26e4464358912a8b8748142e192429c5f1ac49554b3f8c766872589cb3f16252bfe923921f24c644ac57d907095fb46d485d82eb24112bee0728e7295f3151c7924863ac364002177c55d0d4e4cdc781852d1de213f44848549261a0bbc472932d2b9a456c942929d06162bfc4318afb15f238bc57e42ef8a924cdc1778ef11a8e577c05f802706aa06c40b6814285df3bc4353857f0a5a4cdc00b8f031212151cae692a5251e458c969830b05dd3dee3af8f249ef346a4947818722c53dde11f953e9ecb3f4480286b11fed3d7e5b292d69e8f3d1c8634ef19de23d3e2ae852c9e8f441c35890f6996b05248008cb520f53ca611794049de357b47784f25a5a6493c35892de9e136b4c9294f0387a2128a778cef10aba24242a486a70932394c47292d29de3157400b806307aa1ce43cf864b069a1d8c37a8ee386520d0a76fc08f151d07ce07c81f29db7431c35891069da7468487b818322b93b2e7589178917722ec8d44e53a20246a40c1916292473104755818321ed2476491891d1ca648da758d0c70306451a755d35b22f13a1eaae840c9ce7052c006441bb09a106a72fc42100560fa4ab444b7854a173c25b4d7782a227d26a3cd471aee3f740c2914c9aef061c6bb4e5b808e449a4cad6dd13a6265272bc64f3101394e14691fe9c8f1cc43978c9e9a1b063c4724ac3808e2b0a299c08300fe14ca654cca91a1a46dc116922c816f3fcc05b906e917751b484681851f290a0e0b68304802722ec00982831f4a422270ec32f067a318270cd3651c3e6ddc70c81831c3939061228be09aef064c7d44d47a30e3ed40c6913a817702ec9bb4aff969e0cc457f492392462472692cd251aee349422f8d4697c739045f190a09c8362cc0c981911f292f8ec578fb496cb1a9c5b24b4b96962f8a472c6a711ca25bc2328b0a96cb5c7c5b24e3b878e0ea271bd7a30371388e127972c9c37078c1004d898cfe36224c5c98b195d09fe0a7940484c7098c13f80b698d731ac849909505ce425a706c1612f452ebe32e8661175d380e32e96ad2cf525560a7895490c7316c684886319dd37feba6823d1bf354fc3854df3806e00ec01a8f90995707ecb178caa96fb2df46f94ac380962b0a5f1cbe32102052c84a4ca99a1a32a25bec0ef16f937ce5be80f301d63eca2f6c037007200d47c345e78bda17cc2f38df898df31bc115823323e535ae2b297369a6734cc1d24d558c866b5269ec095151d34ce2ce98f498e700ec0788c7298e3011c6384b3f81de2cfa693c6a12a052c4e5898b3e856f03bc15b4b4b829e2d2a68ac1493306070a589c0f3162534361188229045e280c8e54cb983f600c40f09632996b023c9bb87db0fea) (ReplayFast.packedGroup 6 0x91479f983b0e8637e42df4a338d3a64c21f3c3e72926623c0159747312d0a6696e854911a2005c519801d0f061db4353909b052a1f4c14c88850f0257b41a787c308122aa465499f329c234b42328ae31bff41bc8d54d2da5ae3fdc8d090f7031e2d92654c01d0d4e0f5479f983b2b321d0c2df84d31bfd28ce4688781003a0d3c0dc90a909c2135465443e787ce10a23e5d7ef0f9628ca0f9c04d03e50fa61f480dc9627401458984651a590f9e1f398d8a143608c729509b99b600f429b5079969624e2468c01d069e1f0c83c801d11a262641a787c3098a515c854909b09b61534b6a9096a13723449ce5097a0f64b1c96984312129234600e87c3069e234483cdadd09b606b42a5913323524b4c8b180f12bda394c091506fa20a063c80149238a96394a468dadd09b600741a781b12daa00741a787c330462d3426b84db07de0d2c2628b4b11a2248c7d3c54b3289248e491906e91a32d34a9589231f4e229e453818f11a101f639e852700f93ffe83c961b1ffd423e32e93a92cf5416e39185368f871a9c00e83d1122a0d3c3e1905b002e14dc0428561020e06e406d82c6a0b7007435383d1122a152c84e47c387a205843e184db35b940ee3c199aaa0130bac8e1500588d22c4a7ded05b05020a1481d4d77a45e491c8639243248240446bb4b71a1ee2dc4dcd912a803b00747de816b211e60fa13ec3b104f919468728fe903124552136c26d218d18fe31f8651084d114e1d084529f7b0074847983f02da0d627d1c0fb1e053e661d894049247248c0e14edb831e3f62755cfbd218d32ae8ca87c523352e06120953e92471fcc3fa87dd1aa210d4bf79097202d10d67cc88111f4500768478435003a0f4429b816d2fb20d62357d005235910d621a8549003910d6804908f003a131482184d109b22e0420e8e73008e5e5c76d86af0eda1e04a4794e11e8e00dc0a388110fc61f7421a97d9069a069c04483ad140632ac3d59011214510d67a38eab12461fcc01b843501de070a620c18918812e068218f65006a00747398047211e1314af68f47028e20443f1909b2fb20d340d383ad14062e04a01509b898a39cc7a388110fba1fcc7b29b471d5541fe3e9948f0375003e408800f0fc5419602587b700d6210442a909a800f01543dd80070f561f3442580c9148e4192802d005220e68ec83f4fef9fde063c877509b86be58fc1c85099a1e2063c7f84435a48e494c07883bf0f5610d411391c32f06481284bc7f30fea1f746a897930271423e00e908b802e152a843c10f2e211c0ea2b845080431c0c010506989ae3cf280ac44321153e4e7c98420a013136c8214fbb82fa3eea7e9c55d2011294e0a78a529ef70b2c63144898d2a1222002c74500093da60a4813a80bf198402f4f578442587272bc6451cad29d60a78a749cb70f9ccbf4e2f8d2a68fa715c23f03f528e61f58a389afb1ba4d7240af9eae02ba03ec3d100f9352e38d8fd28b6b15842da488f8d0e223a1c6c0e9071932d633e9b24962735f422f8d4a95f33eac1349142904b400c13491f688db38bc94f401d803a5b7c00e816d104a0074236804d0a4a267400b80fb0ebe3b6a3abd9f1291d11b600e834d0eae00740b6846d0eae3dec00e47578eae620c8544a6d837261ec08c80328eaf00740b683d10a6e1d743ab90a914da06e402784d5210a3da47b389e295b710bc84a4a6d835632d2412d83f0a6e0f44792401dabda20943e9801c904b209456d801d21421a9c53690970d4e428400e8825162629b61e8964f0a6e05ac5364825803a1f4c72d801d15b6428407e85270a4a1d1457c8edb154a2474969910124da493c8b1907b202205441178f830f9a209417f4af99cb6007485085270a4a1d14353962b14d6405420c842f0ac25b340dd977d09be087cc10855926da0014686910124da493c83d92c715f24ae2589ce53162646a484387f31ee60154969910124da493c7e68e2b006e08bc23194049cb700743e990a1215138ae8b1960520f53436025804520d12be60a880e51c552b6edb7876d003a005cbcb835902d614dc1e883cd2aba02f4af1989707d219e432b4a6d8ac2426c0d947c3802e14da357c1673049191e0258e5a8ab3191c3288458803b57b400e446db07e3c9200ed09d0f86428484c8559003a2be4c1f816b1a19007621083cd0a6e05ac0b088bb00ce46a4969926d249e40048b1913308da08bc00e45598f86428485785270a4a15643e190a108420d640d381a3211e29b22acc7c321421abc85783ef084215641e697d68d5f1f0c85090af0f863c94b2490a107de156429296590a4e13f40e982a5154a247479285db25a6493c7e588630d5e24f456d46138e4a184c3b150998f861a9ca8c8017213142be9698fcb11c94266c678f248f87428484e87c2a11f1cf484787630c260d9484c47c38d4e42bc845849907de156635e91632352440493690012f921f0c2ac50b1ae8e016425984faa15f0f44856c105094142aea70939f079a55f4a9f50a98362136c0db50a78dda652a851d0f723da0bac9315059a20a416493850a19f5e4b7284ec56125b9426e2b0813f09be69cc29b509980b213ea554caa9195d425e0b5983f1db54256800910120f642548994939a4da44cc49c9224a12b12b44084cb58d7a32d2849d94510c5423e39e86f325ca13ea65ad9452352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131405742bfa58e59b49124273884a1b2a057c34b069e0b147328c6d009e65e42a59078807f005cca1800d007e00741a795ed0a9602bc3e9994515dd02be2b0854b085e149485487033046594c1f79092807f00342928915007e57b42a585270a4a131415f82bd1d726dec5f08f1f009e425a01fc01d065600fc6df8dbd097a358201fc03f001a152c39e95ed069e0d2c3a284c5015e6b7426884db09ae2d2c13987590ba64d4c49c4273869e149c39e8525211207cc85440af807e00342a587712bda0d2c2928915003a13f431d86a5103a0f9c36d87c280fb05dc413403fb28600fc00685270a4a0d3c1628e650586257a01fc017001a149c292801d007e36fc6de8cf914ce3ae46148335177d00fe00685270a4a0074195807d0ac202bc5558eb91c2210246c5803f27924e0203ec00d069e0aac00e832b09be177c38c807d0e4a55644598cbf0eee240447c880927ca4b8c973940d0c6e2f9cdaf827280fb61ec293873d0a4a07cc03e87028bbf1494293834f30f63ae470884091a361b5c5b344df801a1494293834f30f63ae439e8745003a0cacd2684df0bbe05c485481f317c21c3439296e1015e384420485e71a35177e25495af2792240cab88e1108122002244c4890c823b022dfc4250da113eea2d866330bd12f69df93c10ef1085e9719318824b554444d40afa8ba3c3c641400db2860032011c66b1261003619584fd11a2008c10b800d015e0494369845b09f62cbc6988bbd35d602d47c440af801a085c292873d11a2184c19584fd0e320494369845b015e12f449e88ff10ea4c9a25ecb0f16922a6c5654125842e149439e88d10c26005c2a884fd0ebe5a3c8298a68801b085c292873d11a2184cc9480170aa257b42df86d3306a177c69c8bc3167236bc05a81f91f2a3f3c7fe8fc1024a136cc0b97831f3e12f47bf800d1f91177e00b983509fa177c09490e9132231d22efc721162e2b4c5ac81f90952177a305c285164516fe46880170ebe182c5388822842f008c468832b09fa19cc78b91390b7e085c33386d3116e116c27d8bbd308a368c6af8c27261224c612699488ccf234401185bf0cce085a2dfc8d10ce644e478b8aa30e7a57b42938525065613f4498897d0da66d3445b845b0926422c2df80af12f60c044ce95730baa24744d3497b8ec61bd44bd45bf815e2b2c2df8b1e92fb24c401188d10ccf149c292875f0c2e3c5c3398017065613f433386d11f0e6dec07e83588ccf116c2498666927b573ca2d8b88926323443399139154657b430586d3369a22dc2498931211624f437a875d12f725ec09490fc92f73ebc194493d802e149c39e85250ec60c044ce95730baa24744d9460b91a257b484589310c165a3c00b8b8f0c16005c0368cba9263005c57946d7895220d210bc017192d02bea58957080471cf446895ed002e149c292832b09fa24c40118551042e1b4c22d98350c2664a40578bc5167634ec6d8866b261202d40fc890110b62024d8583fc815f1b5c49e8bb1131a2e24057817122ad24f638c95cf11fe21d440c8e891316354a36bcad516322a6c5ad46138a3a1c9433786d72eda184a10bc75f12f62f149848e91042d008e00b88d1126219cc78b913900462f146dc8d670cd64c244808e77042e22dc617824d3249085e2ed860b2b7236c2011c8d11e2e0cac00b8aa312621cf4292897d042e1b4cd289b4d092624f403c87250ec626740118e2a931704a40fc84bf0dd26bb249ec0170e7a149427e893d133a152c3b183590dea0ca40d09883033a42c459f421791a2149c10b89f11e61085e27e88d10656005c498897d0ce6124c3688f9106da2e44ae788ff10ea04a410b497d9e2e2b542df8b2a926357b46e28b6f369e2fac4be85511ab624c474498352ded25f65b78dc509fa3c5c55c8d9092f725ec037882292f7182c30b85db1e622a847798a3a927b2ae452549319ab63714c949b0d1c09234600e832b09fa234449e81bd195a24c45df955f261124f6649957111fe206443a871906b20be45778a07025264ca3e1cdbd16ce04a42a590fd15721f0a498d55f2ae1234600e801719911f0e2b08d8a8db70cacab888f927ca3a1449846d780f21c943cd953f2aad199e3058f3109f62a0c5208a5712f6199c78744fb8ada13ec44d86db0dae55422f3c03f10f24f24254938131fe36045dc8d87149251849ec45bf8cd63c3a27dda990ad9102668d8345188d0a66088836d1db23aec7a48e311d465f8c746401d803a0a64ba685990b361a9c1a5834f2e0266a42f38409022200ec2cc859b0d4e131476e8f151d7e66a47a6822d02aa115c59e846920ca41a47b644098d4e5c041e886f90e0a14dc0b0909b1cae38a480a84fa85330a6446887c3003a1a9c00b909b213a1db43c185610a920f9414a99188533234414c84d90812007435380172696426a204c8d1053257b420484d709b61f0c00e86a7069e005ca8c909b319e5a842ec86a72a32633c27e8f930b7e3fcc7af45bf8d4e262c5899ab51a49106e76d90ce88131a9c00e88d1002e426c1a0876d053213643c095ed26ea1e0c1a784d709b61f0c27e8549083642acb5084090b7e1766c118f8a88130f342048383052a174485445bfa0521094c988aa90b7e2b8c5b2893c8b7f4cfc0e0897c8837135c26c84d107aa3cfc2df869d0bb21024149841a8b7f) (ReplayFast.packedGroup 6 0x604c12e8c171a7b152cc9e4c178fa65efc0d89a27026a57c25eada0511f257bc6584ba997aa34c45e342a9866a2c1c2a68ba90552095c34b899105824e4c15087d30ace5e0c9258ffd04d247c2154cc9b03c60aa43468c3d2982305a5d4cbd5178e53045d442a98e6a0aa2689cd131b252c1e1738b06961f17acadc4b07960e372c6e6867f0e36197419e8b0e960f34f40f18735160e32c269ecdf535523692698c71b2d750aa69fd82a89a27005cd9d4d11877e62324a4c65f12910cd6173833497eb0e2c4474b87895e262ed208f6e862f05dc18b863133691df616587153481198e0bb98aa8c4b12bcc534335866a344c6808d11355233d219accb119660cd44c586970582198cbd38caf0e1e326c312877c8cc70b0438d866319361df616583370eee23e4971949118fa036ca16824b0ef918963358625101a2f1a331c6630c4a20346e3433597ea0cd45c34a378e1e28dccdc498b931632ca687c3372cf5262e4c58d0f1a023444cd8890b195b1ebc3d3498b995a32c44c5867f0f260cdc9f64d2d8e32129cac1996e961f262caa1440d91f259ea205c0c3017a2c3c206840b0ce6027c2114023b00e37346188bc71b921c3c0119b029a4b1004a854d0d8c5a66d265dce9f2699279e0ca89e699533a647574c6fa1b6462c0c191508e671cd43998dc898d700a49bf82a4988f51cc8bc477f866e19743bf477b8c4a1dea620c549313222ea532ca6522c90c267fa90f5031e467a0c8c19106112c86755917895072a0c947419196423edc0c88f96984f38dc0db425b84b60b540f64be38a9622ea5a4c285051a4802067d37f019d2cfe34a83e70c92291436a46498c8219243654b3d857241da597c3d500c52c8e39a9328963f1bf43b14b138b9e4fd2583d3f70cba57aa236c46d24752b2e7a38c411ec92aae845852c95431a8caae82a4951f35742868d70832f065c1aa42e9a34a0ba48af4a4b94ea2a5484f4a0d82220db450640a984ba02a24ffc9ff0a1a6ab24ffda291b8127c66b185071ab92756043807f094126d667d850719e526ce6f7913e934f3ee42b58ff6907720ec8d5498d87966242468c091012a3e02431c09537011d5623e86952f4a5bb21e7c3cf154918369479a8d249d16ce3ad87550e15127636188d085d344bc4cf8ffa80033d9c00092dc83ef245420889d4800300040fb82e7802e2aa20fbc00105d2159c21781f70fa6351c57441f79ef22d3c0fb82e685d306b400081ab0ace10bc17481e395d20cf40f142e9a512461c0ab9187224241440718a4b03950b9e944918702ae461c82880e3229a414469e918685536a2c6a442a782ae44ba0fbc33b1595078e5ea8339169d000e001833b2899000e5ea832d1a21000696e9b3506ae159c4319989002e1e343b689b50882110c083983d03ee078c00081b1267a0a9c63585ed1a8e34345508002854f662400b82430f160b1cb2e82a88007294c63782e9280a0f041da92c280031db43c699890ace110408381e303ee110c4da8d0d002e60f421781ab054e1274637800100050a9e9b38b0680031db40fb8d0d002e1e34c1e82a700025c2c5f14001802e1e34c1e8c6f093a1db40fb8aa133122a8c3fc976305ce0fbc4f88fff00020f044d342e7aca616cc4d983ad1fd6418413d80ca854f4a247fc898c8007468c8c3902122fe3ed4070800283ef041c54741e3847a58540fe82c703c61832001c1f713fe000c1e0919883ef0b9c8844003854e07dc3d587cd000658024c6c98d155603a44c68aab006a070c58f87f720e6419c5899048963f3b7c5554b13846658f2587c101151d2a8e55181c2931b05540a4911a90c76cd41ab8b0f10c6041c1aa815f04865b9c03b8f790796050c4e98af3251e656c4c64b0fa5ba218c0d8856708866cd2547d8352aba58ea091c0f10245234636388d090c7218c0d592dc90c75c2c43149f1a0be2a840e187f51aa22a3c05c8f7e90c74b742b381ad085e27c41f78b0f17c6218a587d883366927c6d9a89f10ace10bc0d689b5160f4b6489992c7098e42524f8c9f136692c0e263800e95573df47ce80e3054e37f2551c157029244b205dc0e901752a8607480e31efd2396583832d15a51b5e47286d6953711fc23c899c950746a40c8910094e3683c19c8b9e94d32dbc19d8ad494cf55dc52bcb6706622c0a525c2a70fe529260718a8e94830ab46174a3b9b8a13fc6f449f18202587a4d9ccdb2ca5269e0ab8fa49323095cc00498db5722b1a1b5c3cb078a0daa151c21305451d3639696c50e99262e39a8c9a92fb1654165989f25f525ee33f99b492df1434734495f9bee367c28384ff1b85127681c849d221d24f679887608927124c246808a927308c4a01493181c634f2468c101314922ce2ca865b2845208e32086490da1200632787071e6e0ca222ac7d3018260d404f84548f874604a4790348c7f18fc21299308e074594801818922091b6e86f915303123f9236bc96f1629199e1188229044646ca31dc6772db110ae339865504ba355421584930179184e322863d37261b2a2f3c4a91065177e83183bb075e41aa2e9c697339516fe1d883b72559137e1ea83d10da5102608883bb075e3cea01fc6730b7d003600b800d0a963d9a006c017001a00fc00e8cac87cf01340298450807f005c01f40af8952662a01fc03f001b003429385250e8a)) (q (ReplayFast.packedGroup 6 0x57745ff44399846315c99442538392078c129843909f6342c6788d1f280e1c3c9e4890336062e8a27dc4fb19ca30244168b9889f73014aaa8fc719d910e619b85c502ee10e461d8d751bce1a3c1ef870f09f637542f4950b0b9235122f4c6e50dbe1b9c54645c98e1e123cb038ddd0b2e4f2c3358bd088733224a0393c935f610e45f445c5866e12f42e28d7118361c3c12883451041171619b87352aaa4ca461042538392094c0f144cf867e2e8a129c25318aa094c628940711264f2442d88091206133c2e28c0b0e2e6c0c5bf45c593361e6c1be8b7306da300c335893e899f38744dd945b18b201e41be8b7f03de4bfc627425384a6329c644866327926bec5c842538b8a2fcc12989ab1bf6133a2e2c3370b8a198c44a93c935f60b922e2c33716462fba267c3372651100639a93291825094e19b834518f631a433483db04a61004d0d86dc89930b2c4db440d811639944d14253866e34920f1c1c903c610346308cc90aba16943d28ca5190e094c6619a030b8a22d2129cab304a6382a206c1c903c6103462a85a519421574d1e87a50fc215743d2865d05de0cdc0eb859108b6328cae88901117e1acc2f28c9e881b07240f1840d0b4a3174d1e855d0f4a1f843d28c5b18a20e2c32e859709921c3cd0188a52ce113266078335297a0a2c95444678e4a1d82206c1c903c616942064439866e2ab4331440d8aba075ca0e867b0d321a842068cc70e1e2fec65f8c8307be165ca2e93ca881b0cdc177865d0b22116c206870f0eee240447c88bf27ca1acc2f294071901103632e8337061e103447c877f0eee1b646b182531886094419a440da7ca501c64241e383c6103421c8de31bd2342c6ba8ddd1b120cdc1ef85972cf62404d0c8bd0887310340f184391ae6376c684940d08c7242c9dd9a10887330f4206c1e3081a17247078d91156e3484708825387161a1c39b8597095e0f7c33188931122219445c887f087210cc23388db0992133c35684630bd260b453799250f9a094c06345c9881a078c5c68d8d1a3a0cdc2e48bd5198d2ab69e489032ba1172668e83371b1a38241c586870e6e2ab45588745095e0f7ca0394bd0d52224c44893c910ca22e443f89030866236c2e484cf28b60efc0738227029a57ea5c6cb8d19e2197454f8cfe971b0cdc32e8e3f191110362068b8d1b161a2c68d99b30cc52e360f1840d1b122e347e38cee971b36245c64c578666389a5c6c7350f26242c9dd8663190d10360f1840d18b61a149d8890b2776501c9d893ed067e389a206c1e3081a320ca0393c935f62e32206cd891019078e0f18c571a1637a419b8de3081a35d41ef81772b01315e6528c3d987a34146b78337097930f632e8c3d2786339261ec337097a31ea0f1c1e3039130c60c391aa982f1c3c5f44ba9895e05dc3be940683c7078c6688c61190e524448585c5a776198a0f1c1e31752318c5d485c497ab1c3ca62940697532ea4d3d8c50977b6c4c4854ba985e22a2eaaa8cc6936f04a4cc645c5866e171466544fb8b2a13ea45bc34306a9078e25781e31992321c668853d87be1a049de41e383ae14f40f145c58cba59ec71f88f919124b8ccd8453d8b46387429e8ccb18ba324c65b87350596165469645a38e761c94aa385ff31122074a96823f197114f6340865d0e366bf447f88f910324b8ca488c991ef632f4a9e8a0735da168c17c85f92755078e6448c51190631e439a83370efe23fc40c8c79059626dcd76988b18fd0726574802383c6008cab78c5703c617149969455195e391c0e4832f0a7a364a349c9a50df21bb43d186930ede22dccca82c107a6673c2e9843b0936069c32b840f06b2095431d978c8a7b12bc0bb877d0a7917160f185c50acb1594bcf45c58046344c01185c5002e32bc0e48cf48b8b008c2e28017195e07246d281c91b4607240bb84af1abe0f7c2a08e4d3405171699681e285130b2cd20402399620cf40f1828917aa078c2e28ba90e7232bc3878a8b05121de447c93e50f462ef40118991035a574a2e2c1e3051217145eac5650f4517160f18ba90e7232bc387877911f24f945ea85c51a012f569f285c5280e339a5d4c289134a078a545c1e305121cfc4d245c582ee17143134733895e1ccca4e450183923692144caa903c62ea439c93e1051237d46d28d7927024f2448195cf17a50a260f18ba90e724f8460b8bd51b9a2a2c6d384af1af637c4340938107be1cdc1c5889311221aa4a5e8865117221fc280843308ce172446d84cf0d5a089cc1699250f9a025c14480c697ab2ea432e81e30e724f845ea4c1783c61a64b694bd599362ef49e489032a412ef6a038c7c8c4f1ddc47c93e502ee14fc29e86370dd2189a2e3c5c7050245125d4ccb118ae000cac3817711f24ccc9f28cd92b192c1e00b806683c7078c5744a8db48215020f1c1e319651cce9e49976866b0f7c9c59406862b1c6c71e42a986820c8c37a878685431a34d4541e3866a078c00b834129866cecb6e8da1177a07e4100831483c72c1c19a81e3055219cc5d482a11b9a19acaf784bd11f235a497183e50d1230c434687932ff61ccc4d58cae85430cd45838ba9151a095c34b899105824e4c15087d30ace5e0cda04a8d866a2c1c5d482a90e6a078c3b88bd502e26a0c47c95ef151a30f4400868d095e4ef49d883d907be24346bd887f08fa) (q (ReplayFast.packedGroup 6 0xe2c354850318bd01e66798ce319f6259cd01406180fa01040e48289033633c468e8d0b19fe0f7c9c08893112221d40308a111a3d018642d980f2d6a338419582cd1a321e6c03c836d03de01845d142cd9d8a2e8a0cdc07d0082005c189819b19ca6d0c683419b8392010403e8289002e0c4cd3d8ceb13f627e467687130a060f9c2a293ad2a320cac5148129015602bcc5f877f07c60f84438887b059a0b3c3d4887d0fe21f7caca819b029204da1f3c6710952334ca9994ad19d222443939916862733ccd3d8ce2851301f402081c905120c4c6788d1f1a1633fc253949d112221d44558a7b06da140c39888e72d4a176ca708d1886270724020807d05120c4c6728cf332b2341a189c3e70a8a094c33f93b112164eec20083df270233ec189951919ed0c4e33f93b1121e22fc73b8313172d100633f93b112164eec48688ab10fe21d42578ce319da1c4c28191492a1a239c7b78a7b32ae50ac1da835f0bca05cc6be43e784a619fc1f38cf3276e335a1f3da8907be0f746694289b01e0a246788ce11a1633fc22f93811126216c43289ed156a250c1b684011a310a2614483e688030e2cd8b94e0851319fcc07872307be4ef46798cd727024edc449872b05121e6468143e78cfe603c6729a8b19a50c4e33087110bd66b7c45942758cc20ab4126827485e322fc1ef868119ae341c22f8aaf07f2340a03ec041039201f4178855d0f4a507400b87a32eaa19ec66386ed0e56537c4648d35177e30746d942f18aba1e94d1e82ef0fc20bc4baa872b062605dc25487bf32110c4e645817707be198c3cb8b8285e316942ae81d72eaa1634d21872b0a8a0cac63c8177095231943558bb70efa635a03ec0410392005c03e95f905e235d46cf8de709522324c848129112221d440c84bf0e8e283a178d5f90dc60f9c197817732120f7c2f48897283e0b2c2648319049e2fa203ec07d05e2005c18986dd0d16322c0bb84a9321210043dfc32f05961c84d2044018e5a0c6ccf78cc68627005c19782cb062610023bfc503331a39b4af68f508e7705dc5c3440185960cbc39a8c7902ee198c5d488971782093cd1642f185e2005c65386e307ce10e420046e39b86359c21cc32f08710bc600b86e30cfe0bc439d817732120f7c9e48797122266e45e6473b8cfe2eec0bb83df065e0b2c3308e230f2e67fa38bc59503f224a2371c01705e21b766ae8eb31ae1182619986aa8c0f0b2c197831688c7118cd8744018d02379c5f4817707be1e5c331431b8dbe1cb46a0863917990a2622f83f884a31cb4651407d80fa094461d8c2f002e1ab4625425184a2005c1449381095205dc19782cb0e42690439686088513005c7598c2084a3005c197831a80fb01f41448251301e4eb419583e702ee642444b941f32e90f9e1f38d7484a30a24128832f02ee31dc16598c287cf1ab46c742899ace367c25781770cc6225c9e4941f07ce34ecc0794df275a370c386832b0e620a221f3c1771ace1a3c12887bf1b624d14195997480fb1004c0793ad06560d1412883e700fa1b721f3c3e702ee3acc30346ddb0e61b8a200c32f0dba1cb439d87170d1a0d14128877f165a10023bfd8e71a451cee1f386e382ee0d14516941f122667e21f3c34507ce357236ec017068a094436e86e30e2f05dc1a28251104d1b8ec3993288dbb358cc738d288d5b1cc44644609986e1cd41658b8686373064615987317523092151c17707ba0a8c18d4607868a094472288271ae117264068c1488731cc45d442a38db217a20f1c5eb0f8d01060208c6103c60724d4382a287d7462c7f0818522a10a8e02081e3039210e466883eb090a332433f989b18ea325c0bb98d707ba224c44b941f31722e3a12ac2550545133ecfb89e70c050fae06d855b27ce0fac1f681d73412595c53644cdb69e435a25dd001251e06548804439808210e21cbc69b072e181cc8a420f8e761824107978a887332946688bff068a0f9e0bb8e44808307240f19a8703c601040e48337890a156c0eb967f024e153a169c4850ab6075c2c883e71afe3cc459f41279c5e61c4a3396070fa626c2020c439199610e40e481e30ab6075c0208d0b19fe0b4cc4d8c11099e11ec21783ef0e3219743bb88ff10ea240445f88090d06129c50b8a130b2213f425d84bf024e2e8c12682ad00be220435c822d07766b14c4642d3899e338467f87190cba1ddc47c93e505a668240b898a885a733fc38c865d0eee24044048ce11822677c5d14041994e075c2ad804131366824cc297a302be0cdc64c8c7717221dfca32824f016a2404155880930ed0b460af966480830cdc0eb865d0ab630044f589ef1932094438c84a70efe23fc47c887510fe4f9499981773152010418c8c7707c60f8437182d105a611ec3d485910fbe13f425f84bb1e5e0db4266838929ba6c7c3e9842489f716443b4981b06b110e60f181c9087231740eb855b09f6036cc4d9a0903725b9cbd1807f0a9e1f0a27dcbfb120e324a21cc1c903c610e462a81d70cfe156c27d8980887310e40e445c5b516337a2a1c45b211d13ee61899b4887319fc406865d066e27342178d0f11f24f949998bf3359a23841278b8484a71cb439a8d0683c707240f19a7d03c6072412983433071094e1298c6104a633440bb84391ae630e41ef8a850a860ccc5e744398e6a10e433193c91222) (ReplayFast.packedGroup 6 0x328c0588bf281b3072408c83371a62083a069c1d70ab66824706998480fb07240208119066e01f46fd8d3101a6375c3429a2a81a719740698cad119d034e33f81c90232156c0eb987b01a6116c24384810d7226742fc40d38392010408c807d0e8a0c3c2ad81d730f610bc6bf85910b1e309c29495ed01b2034c2a7899d1d360fbc1ac821f046e08f4155949321463ba47c28bed077e06a45a58afd00926232107cca70e3612bc107811903920a44c4d9a0902e21fbc63b420f839204642ad820f05a60b14244420f994e1c6cac485e912024f2445f8ccb039204642ad81d730f6083c22d848708f612044ce80c306b20aac35d95f30b0601e2107c7450392010408c807d061e156c0eb987b085e35fc2c8858f184e14a4af6854f01b2034c1f7899d01160d6410f8237047a0aaca4990a31f0a32ec5f681a92d962d2c57e862f009234449d5407d8ab6075c107847b306a153c03e420f8d36156cc3d8d7f0b22163c0998c270a9e036406987d329ba3a6c7c2839d041e05f401942518e6a0942164c9a91bf61e545f98ca1193e328c32e85c6852301042178ca718020c1c6658291199d02c6341865d067a1c3c3bb88ff10ea240445f8809085e272c4e78b85309e678415682751102017c64e8c690d7202ac058822d0be611ec33b9937311a0f8c64542138ab6075cc3d876701b6256cc3a821302fe29b41ce8b5c85231c3c32e8775120222fcb5d829100be2e42148c6830e1e19743ba8901117e203c40496bb0be62e4419f824d055a09d4cef86b9016211c44338f73106e5ea41a48290823304640e49a3d0392010408c855d0b4a3f14189855d1f8a05fc2d281d7066a0b242c8433583ae15743d18491303a654c613803d02be0d62189c55d03ae679c164ce0d349a654c132d9f106b1046608c8cd100820c4c0e4826533de153c3b381d71322681c3e994ff230206b445d42658232329408c8041062669ec39a84af1b1619fc19a82650db21b9ccab42659b1619fc2579b050e6a61bcd7b86f5059235945dc81290e4212fc1328d8106da18ea19acd8b0cfe6a2c6954313823207241898de9189a0cd46c8940711260f7c2578abb17d60934d5e8e050a82356c1be83e71c2515063369a85324a116cd3143359c223644626868f1bd20f7ca038893112220642008beb0cc20934d5e8335324a38143738e0f1b8a0f9c5038e1305f22072189c119194a0464cf58fc7190d046618981c9023232242a08bd1261223e49f2949d0952367a2a0d4072792240c2f499ef0a674c24d758bb082330464189804118f6562439a84af11f24f947b7817130de0b2438d959e8627072429983130a8235d461d882d17a1150619e871b1912501cac88891279221d4481930928b62ec44c78b8906fa2f145088be88627075c3048d751876378c19e871b07be19743bb890111f220249f285a3062609d447b86e51d7a06142a045a39012378c61d8d7517a2093410299251baa168c6ee46099912501c9e485e992064c24a90865d17cd14ce698811918f51446d759309174d13260f79910897f1c8419c871688eb57bcae895c317590c4e9e1831317a1100619c8bea87cf1c54da78dc50a0602ba1f1c36d0a210c4e60b96b88613030406187d3004e01fc3d842cd86722f3a0c8c69d0549046619e84bc808301842b2819100c201040e4831302320c24685411983920104030819106260b345cc8cd707c619c434a996534020aac6798485016a19b42ad81d70232164460495ed0d1a09340948339316e385c1ee969887c7341433f8b990626335c05a80170232341c60482ad19e6066cc5180c307ba340c7199345065628aa189c55b03ae53ca184cce119fe2e8c00b81191a3e304412683091a3a68040948339055662fc40598b68613005c68f99e10252201c43a98be859b07240208061059a046635180db0ab61db40eb9a09330a309c72b8e0d0232057c2c6903b06a90b360e4804100c206442ad842f03ae005ca7982cd0d4e121433886953402270c2c8996503360b0cbf883d52f8613f4af68f0d028a0584184831307c602d42579a851f423f5c7db8f9701e2042c4b843e3972e0f743898333825202ba189ccfb174202d40948f96861337cc66a89f719be04a4866830921d6255c17d8474859b156c0eb94f3002e066c06182cd181a33e466e8b9f07ba4fac346824d016a19b4716938a859b030c00b82cd27e2335466f850302524414af692da859b19fc5c98735276e2e5a0c8c0610aca0184020819103910a8e5a88c248323156c0eb801729e60b3424286710d2a66542c8996509fa57b40c895f9065e0a8c2548c7731ae224443a9324854757e40bb8d3b1b86367c1658625095e1cc4d204191802e06447598313179a30dc1518d40832306446978bbb184a0a8e199866d054506460bb8f6f0322225c195941f145a2fc2166c017059a0f8c66383e70d5a378a1f3c0171d66331a1f1c55b03ae53cc1f18c770c122e421f1c55b03ae53cc33f880d170a18246344313895205dc39a87bf1edd0b3664982cd0ab6075ca79801702ee34ec6e18d9f178a189439884af06661df2166c67f0ab6075ca7980170336030c4068d2f177602d4719863885134d9c1aa419b8a66542203ec58d00f36514b6a8ef080c3072403e80610aba01e43d18c5c80f315743d28c5b0b4a01e46288c550e6e)))) (q (q (ReplayFast.packedGroup 6 0x21cc3d789d10ef23712150ce1317d24c2447f887503eb27446e141ef8a0e07da036c05f033607bc2b4852d050e07d438a83150a0e1cc4036869505423d6c257833719c20b2c16e43378e2a02d4b06892680db07d438a83150e6201b419ac2cb0e750b760bb898a83eb356468f8be9062a07d20f7c19b0ad2017c1898309066a141c2a6900105ba02d46ad847511f2240c9f287b303de3dba19acd5913e6384a199cdbf14822f1218ac32f13f90bf63969551287d0a8e19c855e854319c4cc9425385421b84129872d355620d2150c793121a242c43a93bb05421c5416782a319e50b3e28684a92b5e641cb3742a19a0e2d4461b41db83b6370a13ac56912be347c67f87310252274447980af10e24e9c17e8dcf0c660f8443e85f313320b3c6be41f78a5a68e20bac1750c0e33741508c0c82eb19fc39a81750a0e4cbc6278b510b9105d640685c480db347467088fb1a3d017e0cd817500be01b43399409002e0d0c78b93fd09060b14539899d06a901b62b487710ce6502434a83e5002e200478b8657058a097405e8d3c80bf017c650801700be09c40368275194901b60ba819b002e0f942b4806d0d123d143b39393157a07dc2a58131069e4284ca2406d80be005c0368ca4861f48ac8df82eb218901b6036817500be005c138867f0cba4fec9e3817117e66bdc370865d170a322cc27953d193a0db471242758cba1c6c3138c5480bf05d4036801703361cd402f8be5095e554443888f9062a09d202fc19b3362242c3d7890d10ea19fc02f80170f4e27444bd880d277a05c431b8cfd121e202400b83e50d124e4c9f4867705560cac5c794791b5d017e02f8735095e554447c8871002e2744ac48dbc83df06142b8405fb362242c3d7890d10ea243c45f8809002e1e9c4e88bc3067230b45e1805f040a22042ed8daf03de643a0bac06d033605d418780170ad21534138833306864a3a199c6951cce0c241998c1535862dda199cc690d1a09c41ee8333179e093433680b5279e116c19a98531ba50cd633789c4866752fc9fd430f802e0c3a18bd8b70c626a2a187c19b00da05d42b4854d061e0d0c70e928e862b1dec9fd430f8612399c69885690a9a400463a80b535161a345bd4309b0d6578c18442cd85960c5a138c33d059907c6928922724e241f457d913482eb005c036819b02ea09c418a81f1067a59ec48088f91206216c9f287b3061d0c565338de11a7e34140bb8314861f6acc4b08cd683eb0b2c2db417580da1d14138817517ca2f2c6f08d3f26124e8c48094bf10121e4c318868d316e3b0c61a417583362ebc0ba81f1975e19fc5e78d4307ba02d46d5846907fa1b849cc41758cfe0cf42888901117e05d49c982ab344231a20bac51111f24b8c9f28901117e202433f830f174e30545108a2527f6228c12682ad309e017c440940d0dbe05cc0ba88d3211e07d40f885f707c21eb2187c9030f6623e49f2890110b62582138c19b00da09c46988d57295e224443a827593a236f2138c19b3362242c3d793bb121a21d4ac489d1095e52b469c40ab849e2dda036c19b0ad2286400b806d0a3a02ac78b9813058a557469e40ab862602ac6f48bd11a8a14cc33583dd016a240473b885b10120ff41ff845b06da1e6c1388dd481570c4c0558beb1ab619b405a84af295e4e14449845b1cee216c40495cb06da1e6c702827183f256e4c31827081571c6cac88c7680db005c189819b143215a4187806d04ea37a45408bd11bc64c2448088f9101222fc99980ab187607dc68582cb35f107de35183e527d24e4c4ad94fd15260af43848fbb25d20e741cb87b503ee645213ac275002e0c4c19a83331a3a2f9cd7d817727923dba19acd21070e2faa199c01706261c6c32e862718c509d600b83130ad209d42a599c5099909d62f4887913a23262036c3e5002e0c4c0cd8a190ad20d0c0368de917a2378c9848901101222fc0558c3b12b62a4cbc186771baa07e42a591f48157613c440805f09923752036cccb0336005c1a183e5062628645c880ab0ece4e4c4ad8a9305565e0c33b856904ea38142a5813100da371213ad3090bd224049e48809264218dca3c8cbc8157066c00b8b91062615a42a58333189a371451d89d110ee21c443a880927ca227c13a82051ede02ac0c28e050ade19dc22d98ba86674c242f4890110f2202445f89d1185e613c440805f099236c2187c01703360ccc189830f18ed0cce6f48bd11bc6351432e8533016a11a461f890086270cf4200430f895e0b74a578dab279217a470842dd97d627cc5d8412788fa049a169d009245d0b2632d88a885232e945db8bb3176a0f7438a85030665084e1b483aa81a7034c1a08040841f0304d2e80c283370724069804103ae005c1a08857338a02740cd84ce81a7072408c9a8700f902c634a87d328ce115203ec119039201f419b81d70ab602c4c4d80d333cd02c6668855b01622ffc6648251199a1c545c78339194a0ab425799b11ed64a44928890f121a0d2c40488df041e49c2058c55b03ae02c42958133184e1f4c6ff420f85ba2202058c55b03ae61ec05840d980620e9a058c5ab09f501f60e48119066e083c03e80b115163282058c1c902320cdc107807d01b21c6c0e480412ce223e49718901117e22e433f81d70ab60cf405882c92726034c15585430b2102c60e480410426) (q (ReplayFast.packedGroup 6 0x3b4caf19b1082270684c358fac81b715a40218499000a017c04b92d30f060cac96a8f4d2ade005c3b6820f1fee036c8ae81850ae6228444e8bdd05e1036e0d08113025a4d9c1ac99ab0d4200f2066c0970ad2159c2b496aa812f025c69184691add025e23295d680bf001400b80970ad2017c02180cd2ade4cb408c8127134a19c4c2d86ed0656658c34980db0c36501c9fc9564824f4cb4ab78017198e1a0423280db065e0f7ca038bdd1122218443a843313a20e2c6da4119800a0334ab7809700be141c21c8ab918a50336002801700be025c02181f7019a331c29e828703b6049a066c5690ace005c2968731019a0a1c09382cb02321b8a0fbc005002e025c02f8569008619c40fb8341050e530c97e932b338a1cd4296870d04ae386c2b382e1023252dc6158bc11b5a12bc1ef8595357a231a0fbc005002e025c02f85690086159c29694b701b60cbc16581db0e6a04642528bc0823313fc7aa899881b7036c67d40cd977a6c3a04ec6990e7e252202fc005013a4cb4ab78017012e010c06687310e2a017c62840cd9ac633b46c282cb0199027602180970ad2159c00280170a5a4b6c27f89f0812f0104002809707be69e41434097800a034c0e493ad0082010c0eb8017013a671414883390c0500160fb8005194901b65269380800b01b402181f718f6046400280972b1223e49f28a5d293a68440b8824d040a269437e827118aa0f7c194824b31c619ac5d5427198b6574c5e4882d18650816ac488f927ca29740b89a11040a3414ae98c34849b562447c93e52702025c39f89a51b31025e1ef833d0e361a0432e87a708ca205cd3f9689143e240447c8e03211e1b9437481c1037e219445f93e50462234c21b8a5d11c6025c0638d4b0f9a1d2453e963c800b010c08c806d03ee31ecb69932d0cf60014a2a9351186a08164168bca800b1d1419e871b0cba119440b8a1f211e012c0de82ab040a00141ab4205867a1c6c340865d08ca69fc54f908f1c06287c1e08231038206fc6ef41f780da010c0fb82050499094e3159a30849b04641269407112221d443f88ab13a2094c66689631985094e39f89a504a6331c38a960f35a24e9a129c46510923702126c11928aa5b4c33d83df280e224c448886510ea2744664932d08ca10cc1c58db6840b1ccc0fbc043190e010c08c958911fe21d44e88c78833705c41ef894682eb0b040b9c34306a5049e67f80db89fe2ae2066c5970e6e2662036c043023215a42b3856935b9017e19783348087159402f804300da05cc0cd8569170a0ce4066847d335e14b409380db02ea094c3468c09186e07be39682a282eb15a42968d0b12be367c0bb915f0252660206dc34105520684a4040cd8ce21a540cd8569085e65944f2817503de1cb41518cd7016a0f743368e33200607dc60480db058250b4cca8f811fa2092c22d843d01ca6a149e78ff1019a12c4342842d072507de346824d25dd07be19c8d451a160b2c127892a82eb379c6838d4107ba0a8c2fe8791063505ce0cd817302ea07bc651872d0e2a0a8c682867f33722434485887527760b3c67941ef867215a4a6183412dba14b4ce2820103de07dc6dd90d51b3107de38a867f3372243c486890b1cee21d49dd8b0f059e36520f7cdd12626366a0bacbcd17961c5433f99b9121a242c43a93bb059e2eea0b9c19b0ad22f446f38287062a1c5468582cb049e05dc18c882f10ea257c9938d9e80db05cc021805f00da09c40ba8ca30e5a0a8c0f78d09285233ca0f7c19b00be010c138806d02e605d4651872d0e2a399c0f78c390d1a1e4c486890b10ea4eec1678d9c83df1cb4a1485310d1a30920bacbcd179e1cb497a93fb02ee1a345cc8e6716ed05ce0cd805f0ad207dc0cd804300be01b40b9872d0e2a36ec52189fe82e73794663871b04a2290a036c19b0ad2257c0fb404380be01b4021819b06721cd4257955110e227445e08735095e5544474889b0a0e1c5413a40438336017c03681ef0e6a0814283871500866a0444d88e90ada1d2c22d85db0ea1010e0cd805f00da07bc13b82050e2a141c39a842f02ea0fbc25782cd02e655445058a09008505d60cd805f00da07bc13b82050e2a141c39a842f02ea09ec25782cd2aa2201444d88e90ae215b43a5874f038206fc1df823302e6282c5048b9f19ba53d418b41738e6a141c257955111d21d2c44d856d077e17940b94277840a141c2b483410a5a4a2a102c735040a12bc166955119f621c44e842058ad2530c1a08205198e662415492910a5a15240d0847d2901081633f99b12052243c4868911101221d43d989d1040a0a842b8897b35164ef40c28bad1a9e18dc0fc8276840b0f9433c86891b5a2f041028c2a8543142428299b1121a21d44e889110f66243c4048e77205219fcd4593bd14622eb451a8d4f0c6e0f84adc92fb0bde6b1ca8e42758ae21d3c0c382db1a19010e44d88e9008507be02f806d03de066c283856903ed05ce39a84af2aa2226c2b881bf0cfe66c44bd93bd32ae24340b983e110fe35f20f7c19b0e6a12bcaa8887111f22744ac48dc080db017c03681ef050e0c540cd82a10e621c5419a82751a3a4ff42ed9ae319fd09d638a842f04e90a8668f838717d107d62a5928e83df066c02f806d0542066c02f856903de384c2f4887903e90a8618993fd0bb60a8438a93a711d6) (ReplayFast.packedGroup 6 0x121c0188029091a5efc552838333ea5d9a0add9fb16261234552411999322dd40f78c06815b00141ac80b10ce202b4cfd869707ce174a056c35903a602c433881f704d20aa400b97272f060d4c3c080511e2e073c35381e5090e00c4207848d0636124c727840d154a0e9410f870302b60014ca19727034a194408c826d05ca02b457c814b021e311443187e31f02177c4bb42698802105c24341f786b202c4b9380050eda075c0e981cf0d4e07dccb19b6f2a32270420f955d2f7e102c0158029040212bcbe386bf312d07de1ac972703ee1c0c0028359016207dc0dd82a906a61e043b684c52f7e105c20e81e90996191402d92bb259241f48b287c525a907de058800532860d641548017053e5c9c78b81f70ca209b47108fbd18022fbcda18bf083ef0d640d280b1000a0aa41a98781097e5c9c78b83ef0eda1a9cbdf8417083a00a404686d30c7608040fb89e115fe404442f812904d105d61be84df20b502c61ac80b1034e128496e40b186a60d640e980b11e4e12dc1ac81cf016205d425086a7083d05d61a9812f02ea04543218ee282eb04bc240876702e9107e20f8fd4896f10041a1955d0ee26bdc205869104391206097802d03cb120410a40b1894200140f2856103764cf40588fca83cb12840f284b703764cf42dc44c18c862e720f2c00506b20d4c25081d703a6073c35384b72d9a06ec0a083430ee26bdc81988012bc65574bdf8e55081619cc0f2808d095e1afc21188c3043e247459e924a895f12bc36944bf8d220f9cac744b786b212840d2847c895f092424941e58dea2e040f281650da512960eb873d001a603427b876900a629ca134c2d315fe129407982b910be40bc175904e815b12bc05682693702404a257cf7510c63e6a252cfbd1aed12861ac848983ae152a169c2d3218d121e36886d30d2266f2241d33d1f0912064d1821c88fb44cc912926d249e2bec83d41f789d2138c0fb442dacf210b223ac03b0072479a231c5cd36e5115683b924b22622bec911407f826604c403f97cc88731d2449b442d89ea0df43848ed0871f1cf409e425d86461bf4192825d27d25b340dd838f01b9107e36d841f201608bc4319b81011e3ea2212d65908523a5c1944401aaba50b21ffc7710dee0c221f4c72f19890f9e3a199e5320a18140cc43e3b29e6c1a1d3c74307490e763b8993e872f2834844863e867329d419c4393829624da090c35f02410e3eb6e89d300663b1cd4b438789e6014c767424b833a092c27a437d8dda1bcc27a436989d2138c4f1424b8e1212d4125436782660214043862114f269821a4c3bd07624b0a19fc3bf14290a0eabf828286732a54525814d21010bf63e981b885e30bf417892cd07764aba107d48f203d056e0258045041e419c813905d02b641aa19bd4fd058d0cd60858e6a85fb0ef417e415194a60e3c0a84317a6f60c5c213808306cd0cbe1ca8be086370f44bec4319884a12da18bd93707d2109a18ac33905c90c2604d82e082a345f40a88155213d0bf61db83bf256d0bce115822d20990bc61dc83c125650b86b2b8ecf0282060216ec5270a4a022a16dc59b14650b3e647938118fd0b3610a85d70d490a8e26c84d113c50a86197833916fd0a4619c832f14e20c545ca8061173501c60398071060902a6054803284ef0cbc19c8b9b14e211945ca41e5950e079431d42759c9213da138c23926fd095e2b584c084a70a7c07e97bf2aba31aa128c5d1074a0f149bd863f1bb22832126cbfb1992562447c933332ea3172089ccc71852044c60f424b81360c840c042178b3664c2107c04b008a411a09ec133026257b409e4205877a146a0fbc3c91a65076eb6e965683ab0f14250419baafe3c7a0c4c0ff1d0d049e2a598c51fba06248a64119a19e452c0c48fd881a7034c8a840dbad1e090433b8fbe81a73e3486d40ab99062ae46494097878a6062030c4650ae6227444d93bb042d017e9c686290fd9010eaa882f2800b001404b805f0046034c9d6804300c219c497e86f534be075c1ab99c5058a133a02fc097000a036c2b4867100be010c00b932d134a616c376832b32c61a4c651956f023215a40558cf302276b0455c40ab859605dcd088897283e5594cb980aa81b7036c002801700be328a06dc005002e15a4021805f0a5a159c06d834125b64a4419c964681b715a42b380db1aea1b7467240db8ad214b496d850d12be118c4da4097812e008c0eb8005008601841a08355338a215c184801733e2133a04bc005002e017c02180971ae229fc53e8d9b157204a428593810a1e224444b88190fe2036cab78d07065e0b2c0bb8a0f35da6b249be40db80be001400b80431ae2366c6f38251093d025e002801700be010c04b956f265a046406d8112823335746728d6d0e5e232206dc88d19e6365c19782cb02ee68442f28893112e507c18c88bf04a5025e002801700be010c06d8097022736ec55c8d9881b735745478d750e2a04a425482fc812f010c2b48567012e001400b852d0d026c6c4ea813325ba4b6c20b895f03361c0a066c56725a9025e02f800500860334ab7932d012e34fc6b78d051bae2f2c2cb86870c71025e002804300be0334996956f012e15a424c8f4b01b6348c6728d6d03aa2ed206dc04300be025c2b4849925aa044c10780db1fee4a1c0c9818d234206848ae41138226))) (q (ReplayFast.packedGroup 6 0xaa41a9801704ba0d640eb8021000a029c0558703033e4944938822f065d02ae1a0876d03a6075c26297fd20fe1f4caf197bf2aba19e401481e915424db45fd821d123a31247de878136c6107402d80b0814f04a4554409f86a60d640eb8021000a158404f84fd003a02aa04fc359034209740eb809f0a92578c7e5409f86b2075c00299430552005c55481a70342158412e81d3039e06f4010809f053e5e0c053812903ca116c856935f07a64e7cb5090291b1215cc450889d117e4eec3598acd2e466ccc16741e5853e2b2c1e783188253331c649850d0155029e154835306b2069c14f97831cae09ec33c83ef03ae0014ca1801706822aa40d281a10ac21db412e81bd0042094cbdf8089043e590411d821100560234bc483a505a64e7c33d8383014e3d1c09497231131029e6638ccb057259bcc2c901a813f0d640eb800532860aa400b835306822aa40d08561065609740de8021051e027c328826d1c420b941568bef111a2fc204fc359034a00142b082a90eda074c0eb802132865efcaae8029013e42b49af9641117a58ec1e982cc813f0aa41a983592f7e027c33c81a5000a029c37686f30f021c9cccc84f6814f0aa41a9834106b25efc0f48029000a650c01081bd03ae005c1958561051e19e455481a700aa06940d0876d04ba13143c2841d0c76080400d9b6526c202c40f2952914060bc42368e731e8e029c17281470fc60ad4a0141e583ca2bfa147caa9198e332c5fd868d0e5a0a3cb378cf8865f4aa483e860b20050aa61ac82a9062f075cd6e42e7a202458c0c5928e85530d640d281a704ba075c2a5847d2f06415a124c2010c320922139c14b1cd502c6058924684bb5c9c1ac41e588ca09ca0e5c83b36d64b720bac59136d616320b7d0a505d645c20aec56b331e457a0adc9d50265029e7a388111ce500fe7e681ca804b44fc655902280430094010819d06aa00140f28fb106b20b0c027813f1cca00fc0ad83410ce24cf40a08181014e0b9c12e8493084e0f3441d415b833a4cf47d3403f8586056a010c1e5000a057401f82c3058a00840e7834f0f0e0df478f90a6804300fc16082c302ba0794012800506aa06e4c3d9ae9349a0d04b85816f004205d42428ef880431a5400b86710eda137426983c70986111c1d086130ea2008430f87270e1505d60ae800503ca00fc1609a4d0ce2429c71794ca82df13cc0b7832e807f00941a9815d0ce20014a3281e506b2073c0ba8785002e0d040e9948f007e1522134c05303a6073c7248199078a1b4a01fc67102ea1e140cf94670ba2085c1f18269007e0c6c27942178ce21db43a18691042d09a61f183a5091a00fa0aec1e5004a00140ae82a900a6137426983c704d20b0c16082c51cca345c16e99d106aa06e434a843f088e0d0c309839d210a19bc39442a983ca001413482c1058a0aa40eb9b292cfe38bc2a742a983ca6b72150d0e51fd2065493e42739f7a2fba134c15d000a0d641a984a528ca073c0fbc4df0a6d05ce7de923b240a0a34822415d83ca009400284f32e1605bc0fb81d704d266942a8815d069e12ea0aec00503ca51c4012970b02de13cc0fb81d703a6067c13497bd0aa266941be84c502e62644139962d1c9e057436999f5078a2b6cbb44273804a079400284f32e1605bc0fb819f03ae09a42a8847c84d300140f284f3004a5c2c0b781f703a6014c339826905862c4472484932ffa09ca134c1e5004a0014279970b02de07dc0cf94670ce6075c02981731322152c13484871c2a268c249426988aa49a20fbc05306b20b04d2683951cc9079601281a1000a07940fb8fb10aae09762a4994483ef001401281ad0342097427084d11f620d640fb970b06aa0d04b2b93490eda6d944f187813289097601281ad035600140d08fb106b20b0c16281f72e1609745618b4b07de0d541a096572692005c16085570d4e05bc6a683ad33ca12349a98aa913922d342f68fad1fce11cc453952a84bb19cc02984d702de2c44724849304e507de01281a1000a155c7d881e51f4d07be39e980d09ed0796b858024800f0ebc00340ad8a4251c2054c00d28e1009600280ad05860b041628025009a1f4c054834f03ae073c0d381a303320974cf2972703de19c49a299890f0e1524c3890a709260c5a054c0250fa63e1400280ad05820b14012933d02626c24d254025815a02a40eb834f004a277c0568025313202a40e781d7069e079480c854d097507960eb8e1d0f81009605680a9004a0aa41a7934529465c9c0d9c2a12881009605680a9039e075c1a782c3036607940f79af7064a0c8c9a486f50a96596421586c9091a124c01297ec83df387406941e5815a02a4bdf802926920d3c162901f1c3a06cc0eb854b24aa475417590d683675c9c054c0ad0586001405485570366056e0278efd1df102a605680a93132120c0d840a9815a0b0c00281b733b206c41aa90a9027e4cf427284ed092602a43b6801705522aa4d9a96f10f021c2c0f494931f0902a6cec80ad058600140d8813f09260b1404581b709d64cf40a090a906aa0d0cd7b88011caa056cb6880a882b71dc4339988f0d820f5c20e8e52815b0d6405681a72e4e1f4c38140ad86b21a9c05695e302b65c9c20f415b815a0d640eb85488163490c82292410f8a451a056c359016219c40e981cf03ee056c056951903ca) (q (ReplayFast.packedGroup 6 0x3874093407b800a155c003807b069a067c0638323064a1bd432192fd0251031e0cf800700f600141a68351034e05a40048563060a08e414f80d3062a194203dc00900eb067c7c24009818e001c0028557030e0d34af1800902d252ec82d83d101fa0d4426f93452f7e00acba385610ac601ec80f81bd0fa61314148928322a2415494387c52501002600381872f7e00a471580fd000a0d3480f8351011a00acaf183ef034a06f40cf87d30ac2031ca5d86790dda1bcc3c584f736d6107403a80050ac2155c2b1829120aa49f486d92332516476c94399510011031e0038187000a155c1a6819f02510026940828501ce031c0a983bd045200243e64187837e005c0c341bf800a155c0038187050606fccf88341203d06fe0c3819f000a155c0038f8b027e139427699f1060a02f412181e906ae2aa4729876d36d61e04b78870a836767c40614187833e061c002419fadbe001a0cdcccb198e1cb43c9890d115626fcba24193848e6dfc31141878aae248a0c0c1c1037e539201fc37d25fa190c01f416f8e860b6a0aec78b25fa5f641be415b9fde46520a8d88329e261aa090c73d0a4256ca05ac73d0e464074006876481570bac8fc40a7814e67b489f40a7830e064c7d54097917a5bc203ac6d30da20f2434883a480b703c4bf4402daaba00b46f5824a807f00b40bf96dd06421bf41c3402d89e6014c21640258dea0c8a010c813013d001e03a8021000a650c2628025012e15a40eb802d0eda005c090970b014e608c1a0987b328a4e5c2a287810f06595c2e8934906fe17b4db280070a3e148c2c18eb930760b9401f81412f3a1354766403f9f5a25e45a59ae90372693412f888517c210bc226821f18e22e2c3d5988d0fba02d421a4007804200b400b8075004a025c0eb81212e160014053834130466514b2b934936ca15142e887810f060dfc1c2939730f61db42b499430b2220ac0ad81410352060416c808d00b6015477381510bda1314003827b057a3ae4b5083ad043202ac7d990991fde00fc1af87f30fee212c7b987bb0722031c1798984815702aca7b8cc6800f041c0a88e2119b60b1ca7b9aa1043e3ecc84c8fef085e001a0adc5d130f66ba40dc84f305c210fc1e283a6824340fc7c28e530a8a6262065cf8f031644fa016c09703ae15a4012807500420014016970b014e608cc3d99450196148428f85230b060d0c75c8fad063a0c7c0be817f0a9e0fbc4bc815b03525e7427784d5210a6c7439485a11cb605742d8816f213204847f7416fa33604848ca415d80aa25e45c586af08e221a443787fb007e460c852894f13b5056e4bc987b169606e4d26888517c23904217821f047a2bf42f681ed00926234019839b1715032e0eb987b2e16650c2c8882b020e032c3b8831d063e3cdc0be817f0a9e11ec2458405082a3bdc6368eb90cae08f40f686a50e860e7cb7040cb83ae22da053c1d73046027e0658602805b025c0eb802500ea40fc0164097804a01d400280a7039e074c1a78097013e005c3c4854929761bd40ad819d0645027e0129adc812f029cb938075069e074c0e7802500420014ca184c502ba06740cf816f002e056ca5d92fd2616608c150809f062a09ec15e8abd0332025c27997ab0636066a04bc005098a025c1ca819b84ee2dc20b7c0a72e4e01d41a7816f0a9612ea0b7c0753046057603a80a7069e5c9c09493450365056e1be819b214d02aed3397232359029e01280a7015637fa065cfe31f72065485240ab80ea0094053982314c9029e99e88ae813f495c82a91231fc2436c070808f10221f8c3e782eb2f0a476cbc1920c805b3e14da881b6804b032c0f8834100ea0d3c00b80050ac2155c01084c5155200b401281ab035a3ec4b2b8b4b00aa4d2404f8107122a29549af9641075a336cb50821901563ecc20d85ed1fce538c05340ab82de460a04fc0050aae01d40f8834f0196005c1a08aa9005a00947d899450a921e04b2b93490eda28341518fad139205bc2b58ffb031e43ea012c76d000a13140558f8518821e04a4987d336c610740f481b121525bc4769805b02ba0092016c0cb03e201d41a780170eda00142b085570042131499e81332bda056cb85813100fe0214d9a81b105d200b40fd8781110a0d9c04f41f181964d14002855700ea0d540d0972705ea1bd419181b3a94606ca0f2c1872121032e002855700ea032c1a781a12e4e04a62a582e6819700142ab854b01565c2c7d899448157394c03f8ef0814f3da47f6409f936627244d38fe7030a4444a7b839280eb0aa400b835903ae073c065853700ea55fc0028353003a027c12e81d30042029c0558f11033e1c0a065c35903ae001415480171552027c12e8021098a04a421781e503e206740cf84f300a60e540cc821f00aa4aa4882907d24a244d4938900325b6288c14283930a26032a0f8c00500420d64154809f0252079412e870283cb0d4c1a080170eda074cbfe907f0fa6578cbdf955d15425b3433c802903d24db410e81e536d611e4a8c82490331079633c876d08a2193402d87810e4e01649e8412982520d640eb800505520d4c1a0809f04ba074c01081e50e0606740cf965709e607540f8971b208507961ac81d7013e0974bfe87d300aa4aa4882907d22ca494493892db006e2fe407282851f0608bc7b992dd306e6d8c96a4129813e) (ReplayFast.packedGroup 6 0x1d8c005818f0c8a166431e859b2e9a09043689b58831f062cdb2411382220db42cc8112831706242cd859d00160034d47875f2e2a0014088836d0b323b549d29b8516a5062600581878aee3db20c1c16f36b63b92005cf67002e152cdb6800b0606116c00286f90b3218f42cd86f10ec22a742ed86cf048e541492c848f1dea252cdc5893b126624bc39b838b07b6223a005c6f10df2002c3b241819cfa088473f40d5822200ec3db8eff1aa23ad474997dd1c3d002eb6f856901aa002a0bacf191e3a2a5c73040d5a8fa19142cc863d0b3605d49c398230da20354a8241758e8a15a475f81112e5e3d720b7c04b008a390a0aec111076e0ee47a0415baea65d5a005c1111eba0ee4002874502223d747a68e75001638d206acf39075a00143a2811106da3d74b7d8f3d1cea035474741538092011c73f415199523a64749818b1cb104a62b485570081049e97e854a823303fc0c480c282276e14db38b8882133afc73a8183031e3a94c118e3481fb3aa4008811100763a0c3dc880330063d5a069c0d31d5a052c73d40d38292055474040cba53e15ac95140c7a67a06c2055c2c30925029e2078550814b578c061989904c9027e71a8ebf030a3a9204bc10526bd01e663780cb03ca429203ac3cb093501c620b8498807f331c6dd8500805b105ca8b40258da61f9c3684013815649ca004c0a707d5001e9b783a4800b00240098005002e0c5a002c00700260d3400280250f1201d2012c007002600141a6802d004a274ca7f84ba804b001c0098e1d000a0d34947400580e2004c00381d7069a05a40048005060a55fc03a803f0a92067401294ba80eb00140048013000e0d341a88169060a022411c80752dbe08fc016994310d60b941504075a07a0a7c0d1815c80e31224009406f932a05fc019402d805a002496e402d8026001c0b483050112578cbec800500260024003834d005a01bc0b48305047202241a88679082e10740ae81a3053e001c0098169060a091c1a886d30012410c00396df0026075c1a680053286002417c8ccb25225494d5b819a80df004c0eb80710a9a105c0098007069a03f41078013000e0d44b1386d3001201ba038c0050012004c003834d00e200b607e802d033a407a038c01303ae001c0b48305048e0d44004854d082e1b4c037d0430026001c1a680092aee4a42009c07500de01e4009806f0012001c03887d302a206da03ac007001201bc00980750a8a025caf68dfe812f005c0d94075802601bc0038071802e0a0a009c0050012004c1c7806f0a4200345418013000a01bc290854a802701bc009807100f1004e038806f000e242404b858300265b7c2b4816d2c4e0c1410f823f0a9e0fbc03a81a91e6a2df45908f4f1f5a0efc23b886d102a0aecd9e8fdb0f9101c63e9801380de027c03c809f002605c4003806f02da00140048305047e242404b851f33e23944b1380712dbe160c3698f3506ae06e42709457053e0cac26a824d02fe0c7c842831d0a9e1ca40f68e5b14d9027e00387570025025e0378283000d01be003800900de025c9b38dfe812f01d4037c00902ea1f4c0028009000e0be40e58013291e608cc35988300de037ccf887450e7a005c84583ff06123cdc17e83572c6e025c04f84e70b6624d479280a4813f001400384c52352651c0a780d2802706dc004c0c7000a004c00481a1000e4d9c2ab8fa70682027a063c009002605fc0be80050ee206ac0d0800726ce155c262948f304661acc4180df33e2649c1ab87450e7a005c006963727be0ce404b80c70eb64d84069db3525b246a496983491d91031e00481a1366a00142ab80070e7a0be43b08f250e4a02966fa8da517a637b4d7a4097a8f61b4c41186730b660d942114013800a004c00481a1000e4d9c2ab801706860d5c8459030802700142ab8013000e00240d093672f2e523c04b8007000a155c00493670342004c0b685372f2e523c1e683d109b213441ab8343328a1e043c183970a91025e1a5809e80f7089c0e6401380260d0c3b68007069600142ab8009034206b43ab81ab26ce2aa4ca280970f021e0c052836900f50296b2b829f02de29da03dc0130686001c0049367000a158c2ab8561034206b43ab807b328a1e0c3c081ab1552025c1a58b21272e1db4b2b82f905ca388405286fb326219ec13886a51f7a175c5f781130bb6119438a86610e9a0bdc2868332814b001400385630aae158400481a1035a1d5c9b3807b0356595c715801306964e5c1729b3d1fda0d0cca287831552025c590805533e21db42f684c512ca29dc3528fbd335602945f781130212097c23282b30302195c7d683ad087501ee0028009034206ac2b185571552025c00983430ce21a9c0038561035a1d5c1a586bd0eda4d9cb2b8e2b0bda0ce402a9397328a2c843c08549042e29dc2e98fbd05ca2fbcd9e807b3262094484c88a71f5a103c35f815b0cce0ebca7a407b800a158c2b08bef001206840039367272e38841728557328a1524b2b8e2b035a13a44538fad081e393c5fb9b330231004e003800903421d5c9b3809e801300142ab800700f65b7c004800d0eba0bd4094400980120014003807b2dbe155c0098017069a2f8a009c005000e01ec06396df0e7a00240098169034a0c8c18081d30dea1c2413a8760818f01ec00480050aae001c17c80170686))))) (q (q (q (ReplayFast.packedGroup 6 0x68cc61380a1303a2c340da405780821514002805715ea005c572811902ea2b8473c8ae2827b2b9cd3d8ae2823312144444057800a010403e80570a8a2bbc57280a595c219fc0ba93b680fb001457a405d895218b4a774057802e0102010c02100f1010603e857900ae1e8c03e805700ba68f42bc87a50ad25674ca19a870082046407d981d32a6009c0528142823315a40208579184e06e4052c087010a057c31088f515e10286050981c80bb68f42bc87a52ada1694ca18fd32eaa0c7418f979f0f4605fc37686fb303a309c043808534660ea4310821b081e0174c8080a5040607b205dc73717e9024e1a5832080af001403e857908b6015c5b7854f167211ec248848b091e066c5948b6707be4e0444993c910ca22fc488843333720e245b5899d11961da45a285db07162d841ac85ff05562d6432d86b680af001403e857908b6153c1f7840f08f61244245848f082a105c049811900ae02ec5714057891e11ec22d856912b2257459d8b2b02a22da45b689010cba1a0445f86b30d72176cda485f50bd617cc3a18b5b320216ec09e951b34ce3bdc02b823f1f9904661c7899d10561da4773835881776cfc57740938ad204648d592db2006055c07480bb038e5c6433587f5030e354447c80b927ca024c29f4119933a1da42ed81f1015a0464d9f8b35295203141aa81b7065605c431a8ace83e32cec5958b6927021a0432e88931e1e22fc19596a90d6d046658d9aa91639002e005811881b7002c06d41e980160b420f2c00b0815072e005849c8147002c05141178016045a0e0c00b053906fe00598128367002c14a411b8016046a0d4c00b0ea5067e005865683371a3433f8add33de2d9a0a8c15116d101f603e8af300fa2b942c8855b157e5ac4571418f953e2caa03ec07d0aba16420c5c35f072101f603e8590831323a437741878eea0544ac241838cba19a458a4181998e2d9caaa8b4082eb1cb4578416f8c86192c365407d8ad2155c03e415d86760cc4560406fadba01ba0add34b15ad054e33e99ba8183030cc4c808101810546b3887190e1e2cda067c72d16850306aef80c101860a7c01480ce815b19fc3458b24815302b405441458eaa1b4a090c71f12f902d609080b482530614b0d409b810e026a03fc52500fd049e39683e882271a7412a411188062632084c03b13b903f6022845c81ab197c2f040d382ae26b2052ca6d036d027e07187da813702244eb407f86fa2b62005cf6700160196002892480173db406a809f00160294db5974d0335004608380648017027c1a7809f00fe002c00280a500220d2c06a974b2e9a002c088836d0b325c34dc28b5680cb0f447764011814a03540328409013e060cba68005022200ec04d834b05860b0479393d301fa32440a281610022501406940fd801604442cd970d16be2cdc73a84b91dd50356005800502a2029631e86f1014a4bf406a40a5813e002c3679b7900fe00141a796f100cd027e04f859f0b325bfc005859b0c32191431e80050da26dac05240d580fe152a052db67157d027e002800b0c8a18f4366972a80ff01fc2bc8f6c8137002c084972a80ff061c31e86f100fe026c0ba92fc813701fc05280d52dbe5c2c99e81272bb6002c099808735fe027c04d40d580fe18f437892fd0b2202942a286f90c8a03543cf8a1901fa5d341a0834b025206b472b8ad71cc60d1456f40fd8c7a002c3228599022503560ad863d0de24bf42c885690df219142cd859d1c3203f4ba680d506820d2c54c879f1cc6156c2ab83ab035e115c005811100760db472b8e2115c205bc63982fb1e15035631e86f125fa386407e974d02b605742b486f90e0a1c1c37f80111d3a6d6c0a9834b01aa2a6474a9773030102962a2800b0149044e2cd86d1024e1864089407fb04e01fa0bac34d069e049a04dc00b0c8a18f436581892dd20a6203fc18b00fe026a0a8c6450c7a178a07ec00b022219142cc863d0b361b4430c96e91d423d6473884b91669026e07e9823024e026c00599f1017903f607e864f0e0e0544193800b0c8a166431e859f02ea585478385e300166e4c043824500160c120bac00b0c8a166431e859b0da218640ba8ea114ad03f607e818b941a153a093c00b0c8a166431e859b0da21864db040fd8b2215a400586f90c8a166431e859b024e608c9c386d10f3e1864750855b01f9049e32787071dc503f62ab800b0b36166430c859d00fa0eacb7497611681002e7b3800b01fa1bc431e81268017075c00540fd8df21bc40c580fd0ec5062e0c583d51ece0034005816b1159062edc1800a81fb0d3400540d38812062406980fd1d4d06260c48233044e3b820c4cf13044a3bba005c00b2bda06240c5974d031d066e08885991e423dc471a8da91db9063e7908e7505da3b720c5c18906b60624005875f03165c540c7418b83120d6c0c5819b082e002c3af8112833706241ad971500161d7c7509b75000a04441b68599370a2d520c7c11106da166478d8efb1ec63b5c796898683173d9c0c7800b0df21bc43b1818b07a218f432286cd0b0629ac089d7150225062e0c78ea10c8a18f436880050315063e0c4871d001506260c48f66831704442cc8b3516aa0dc458a41898016003437c86f10316059cb6f8189031d0036290800c831f14bc1ea87628317002c0c580172889062e0c586f90de2) (q (ReplayFast.packedGroup 6 0x126c106842f2fb6494a110c3b100890836025804f0936128c2178f312c0a1f343dd8a89075e4924ca792408413042404080c2825b04b408492430102587c104814522f108267e89119009e03a410484c5098e33049244209a232001468a412d84a200b417c94a522f104269279243009600b410f81091fa200d4096917904a244640a58209248e401c1d89403028a1f8c8a3810f18890826016812d22f2094488c814b02123f4401a9243081e49040a29147021e08240708165208908261d7804b043e013ca0187e304f204e492484c5198105160d09250825b04247e8803507de490c025802d043e02140aa80e9028a491c2079241075e0e348a3812d218e3aac13f4145a486012c1d8838d2cb6451c7b981452f52081e13a9044828b09d4496410987de490c025802d043e105c20e924724820edc01d820722f20554078814502121eac8e1842f125a1ff412082352e6e48142e1827b0419081e921802d04a244640a581df0212059480841df925a05960d39250828b490c1af803b076e012c016821f010a0204044815501e226243d588410ffa64849298aa5240a077c084842f125a5cdc13d81448213012c1db803b043e1eac42589f5010a022402797b3311a0424d4f4145843e081a016c085010202249178e51047e091c90291c324a6077c132917904420514016924702ca490c11383ef249e10749208f0906be0dd4423883f1006212c104977f04f610bcb9b892c844f491c1238145047e470c0408089010a3944902821f0102587c8a3826d01e200e402487ab1ee65e041134165a45e091c1108145047e470c01c8081011202147289205009209948bc802d248e03c410f8165000a50120b2c14902ae053c88c92492f42431a016c2210112013c0b2802d249d0596917822103d60224027826522f20594b10924e82cb10bc11f82471e1249040a291c30072020404480851ca248140249253043e013c3538f172c3e08a4aef9147208a58143e6883d109e1eecbbf85fb0292055c9218745223228bc9244145a4a6013c1df83bb076a491c920924302ca58ac1b0814484430884917426d8292053c1419118844309948bc8fd1047e470c0408089010a394490281df043e48ec136904504424464147c1af24a10a0e99e90c68443087c0408089010a3944123823f238648140ef826522f23f4491d826d208a03a4929814904424924bba87e32c1209de8a38275835a4942110c1491fa203a41239253010202240428e51240a08fc10f804f04ea431c7558221038509d68e180390092013c782898324820eeca0187e32c124d9c8a3426d81d2481404797850f9a1ffcb334265847e470c042834d26b248cc00282ed218e4d9c8a390191c71058e128911904ca043c085914702c6431a132c251223202140448105154a481412091c303be00d40a58047026e1f943ef880314b60bac13d90c702c604bc8a38027012248ec3d4828d06be4114261924284bf1cf43b292e51195094e11f8e8b0e4a0c12128c1a524a109361e98aa4809f013c927424984660732114c0e901c6089c7e8404f84a608a488c804f09fa09240204229a49e08a4923857924a108a6128824d0452493ccbc804084a30944927424d845245e407881490ad2431c1268eab04bb071412ac7f30fba3cba126d24f049a094e92482518aee4942126d0c7045245e4078924f09fa0ef43e98041208a014c921892d1605092e044821f07460d7451342498af64942114d2510af6493a113d5df208908863f987dd2c522042100c3bb24a507ce3e98fd083cf0ef41d883b72492490c920844b09ae54da0ecc7d320890746487890d117e22ac3599abb0e95046634d93d7033e4f540f340f58d92164a035c5210e7a046446286f337121da403586d3092a125c4ce406b81ea148408c876904861cf446286f337120c0c0208ef500d503d629081190ed20d4429081190da6160407a41198aae076430a86170c0214840e881190b221dac77a41d98a42155c10040f584020762035c76906a2164a026c4d509a612cc25a84d10e02149439e852703e6003429084c5085e113c320865507ca4bf450d854725a6493c96392b92266191c2df80f3148e00ec42688551aa2013410f806b028e5dbc880404d8a4e0034292804d01ea0b74306900101ee6c84b9f40fd86163d4a022c08f008a03a401a80fd1dfd0876142809e82bb38740ae42178eca1da43868972841f1484177420380821632100c04f28ed07ee49a87250b7a3ddcc8941f18ac607220f6c341331104f6ca181c8824301042c540438952010a052d5f5292d017602e8ae52986215c00b8af115ce2b84a998aea80bb2b7c00b8af100da005c0528aef15ce2bd457284a7019e01745758121157d01760368307002e02945778af505962b943898671019e1c9ca6f8ae100ba04f4d06805682430b2c1838e4b024220bc1b8968315c267bc02b40a5802e01b457a8ae5014a005c0368af529be1c9c5738ae515e2140cd5a8aea80db01b49968aec80db55bc56f801715e2165c3978ae500da1594571406d859601b20dcc5950bd62302091d3c90f66220c7b785710ada048ca00419b9f7a48ea067c0cf168e1cc45b6415d82ba23920c3c70f291505fe1ea8649148905462bb804081432bd402bcadf068a2b5a020c04100ae15743d18545328615742c89a3d0aca) (ReplayFast.packedGroup 6 0xd6014828f208900a60149147006a003c8bc96d5218e00140718051098a49440d590832231014601a924f009e2aaa022c069102100d601a84c50052451c92881ab2232003c8bc800501c6345201ac029228e003c8bc924f006a491c4098fd1011e49240ab80051492494491d8005018a009c027842f0ace349c56b932d051a086c9024035801e45e4924800501c6013c2b583bd01a613140e44029805205c4062800f018d00a60b8800f22f2038c8638ecb005200b63eb87f515ed00a6863800f22f2053c0b88ecb1262003c8bc90c702e23b2c0718af7005a1a3c21790c7001e45e4b2a81711d9600a488c810d012a031478087f30fea1fa46a8817b095206dc01a892d248e5d3cd3481eb293a3f44449895333825a7201ac04f09d6159ca9b932d1c7669a2014c00f22f200d43f987dd005100d6863800f22f205c476580e315ed00b60079179149e00b488c81491ee61fcc0718005038500b699e800f22f2293c7b987f302e2038c8638ecb15ed00a60a49608801f49440d390452476003c902829f051a00560028ad6801f003c2628251223249440d09147021e069c8228047004e014400a802d0062077408981e101a2470c1d580392486131c9248029033100b602880270332005413d800f04a2446492881a1228e069c8228047004e0eb40169249098e490c1e283c90786491c9299241202200ec7c187cd305260b4917822d04e2470c5fe82a4805b49440d380270342451c82283d1079a0f1c923924124860d7cbe7827c805302541e883cd248e4904bc0835f29cd005600a924902d6014492881a7208a06848a38027043617040e981991e3e0f441e69243248e49041af827c802b49440d09147034e411404a82512232043c91d8027002a1f8c3f58c45245e085401481d3069a48cc05e802d01f9005600784c504a244642639243002a494c92881a7004e01141e29247202200d2022c051033100561e484630b9a0362007d2510342451c0d39045012a094488c810f2476003c92483f70fc61f3c00a924720225e04bc28f830192490c902827b085e423492881a1228e094488c810f001e49241fb87e30f9e069c8228015248e404491d80952f0a48147c1827b24a600d6bba962d23850056128911924a206848a3810f001e49241fb87e310a2069c8228095008e009c01a83ad07a60f2c1e29241248600ec1af818b002a17042e181dd043100d6928810504a244640d09147021e003c924814d2476069c8228027039e06645ec9205053e0a3448f817712d1003e92881a12476069c822802702d6016c00781050069003e92881a1034e016c013800f00a60662007d251034e491c8088251223206848a3810f208a013c78292430162077c1d88045001e1f8c8638c45130648ba02dc3d1079a0f1c05840458f9e2144bd49781148e3f4492381eb248100d65ec808b240a0a7c1468996805b06347e84027805a0be41ac8027028a451a013c02722f2094488c810f009e016c0e48035008a05c4039405b804e45e41289119021e016c01a925080e71f4c0dd403584a24464016814b098a04e43f2880300e60be410f8085010202240d384d7208a48ec01a948904822a948e19205051a2f5a02dc02722f2094488c810f005a087c02d9249006a141c0028ae680b7009c8bc82512232043c027802d043e0224b228745006b44640a597ae804f011401a8027082e493a013c0c3208a01540168155008a00d40b88073043e02040279247025207242628109017a493c7588027083a016cbb7811c8253491c027856b24a2492426b8cc0823b222c924923d36b9042626280e3289e079a061c7d30089016e20b841d248e016c9204045806a0fbc0b8802d1fa201148bc8c4702aa607c4a9404582ca3f4401a8073005a087c822804522f2094488c814b021e030c10587e31889030e1289119029603840619247076e0ef492092492fa210bca9b84d724a1030e0619241081e493a061c1630401011682280551fa200d41f78073005a087c0428081009e05540949719071a10bc230924703aa19cc4d1937b24820eec1dc925324920474928403580e600b40408089009e04248228035008a126c21e9250808b45e40aa8171043e0204923812d018645e47e88c470089079e88c84eb24a100d6084904500aa094488c810f006a578c7e84035805a094488c814b0102013c039821f011200d407081e7248e126c21797bd2f5249043e6816304021eea0f3c0e1006a00b41289119029601cc10f812d0f561f74622412d876e5ef4920410980e600b410f8085009e577c0598fd1248e00d4803810922f2094488c80470296043c62287e50fc620a4bf4940305fe49041de8745329e4922084c073009e02cc92395df1fa2087c92881af2232079cbf14073a4860424096914700e645e401682512232043c10487e30f9e08347e8924f13426dac8229781248d08360969147006a00b4921807322f2094488c810f04121f8c0a5810901020224027820d200e038424d904508864942106c04b043e0204044804f039a500c92983b3075e0ec49249241248e64a430784a284130944622911880e704b4921804b005a087c0aa82091fa251cc01a80e900e63e649234073811201cc0408085043e00b49218109025a451c1048fd128e60834822804f302e4942106c0e9006a05540278221248e))) (q (ReplayFast.packedGroup 6 0x33400e92cf0a2a0d043b9806715c60f6c34080730cbe02cc41888931142243c2b99b0f16122b5429f824f2d0605e406a92ed043a0216430808480af01cc02b878300ca1a9c1f792d51fbe5ca402040578656005c57183db0d0201cc036834102a654640ac81871582015c580418783ae061c56a81e316b5061e1ed86810cbe1cb40c3824f17121c442f581d132f9061e34081b915d505665828ad116ae093c1658f331522206c155891905f251920a9c3ef0d4e126403992d281670f6c340865f10b6219445f88d307fa51d4131804c807f12647ef803e80e7117c5714067960e2d3a02ec00b088201c202bc7150bd607e416440538aba075c039858c8087274c037403f8b0e010200fc01706820a1c00f803f0086015c2b493ad18ce1c7c64a8e6f0bd6196c2ca867f33726ad44e39611121e0ee40ac8e77117e23b428b85a70d663ba4029888b08d609844ba976280af0a1c01f80171552007c02180570cf201740028b3680bb0fbc32d85950cfe1cb4d3b87110bd66ad44e3890f1216584428385150a260db473b88b9117e4eec02985a70d666334774845b08de5dec0a9805d07b20f842138a270fa628fc528845314c10176469853b04c212c44ba8a2680af2aa432d8c6708d20f7402d885b117e0ff4b4285eb1a6d010e01f94c3000a2cc201fc341268a005c01f8aa9003e0a1c0028843095219fc3969ac113260264b3780b3356a08cc0aa85f308de25044a29404807f075ca088041000a015c02e401f800a2b941438017003e0fbc42b8067007e0a1c1a087870dea53f456b868d0e1a005c033884309521cb42869a771066243437382de807f331c59a8951129a1cb4286849f0e2612a40c38042803f007c01f9411000a00940eb8040807f2794058401f8682007c0f6878713ca062403286f500ba697c9489105032a400a00fc0170316152401f801e8317001402e4189abda5c9c0204187aaa20624059418587f2016a093c55702ed021e99e95ed026604c427b80872a0d0476341846901aa15b42b982b1055e14542899404815f197c9c293ef04c623b2039c1d732860bbc0204033898205c4da6402595ca148427e802500ae01cc057811d16da2da45b7865d352a2d8c019818e823b155427c40af80e61e7457a407380e6015c579407395ca569402b8ae50a422dac0ba942880af015ca08802480af009429085850309009601296970a422bd40198ae315ca05d424f40338aa600ca012cae50a46147c29084fd0ad2062c3ce80d1031a1c4c02b827b33de1a5c012821f12422bd40938ae109520f7408e845b090a160c2c4857d00e62b8c345938129363d8492580af2aa6469c449836f01de2bcc0a7827f056e6704a8c8a04823b1a5c36999950996176c32c818715e5009608c802480af06340c585230a3e1e745728199023a12142548af5024e015ccaa8ae28333589c0c585230a3e0344a32418b831606362908af083172bbc5768ae515be1c4c27e85970e5e17943a588dd11d506161a08fc306ad00ce1d0803282f705840944069a3ea58b4912406580ca01a20a8c06502a105de032820282430194090404180ca0102037c06500dd0046032801081570194055417180ca19d20b3c0650849059603282dc82c701940cc414980ca2a6a0a2c065127904de0328492825b0194539412980ca3242092c0651e61047603286d4823701941bd411980ca3bd208bc0651dd9043e0328ee682130194763410380ca3a6a080c0651a2d0366032810281a3019473240cb80ca3952045c06501150326032899c818f5574b2c40c5a0021f2c83d402180422a0a061c57f0b0a4b7205ec149054d02d688b921d098e4882059c1250ad901ce3328072806b052c01a40a588ca4b5a04cd9b90e5a0292026c681344500ce059804d33fa0584add983f0e861a6cc8295bb07aa4f5c11d804d33fa058404586010eb20264c33847f0baa4c44b34855914720fb408d81a900660b542da404dab760f549eb823b0e861a6cc8280bd307e022c3af84d50e021bcc21784c5009a11fc2ea81012f5602d42a38117212902f626a86f30d3602f422795a10c82030a05ed4630de656ec05e955b0d8a030ea65939c817b1c0437995bb27ae1a6cc6882e307ca19dc22c819f05360462026c6f3009a1142059d5bb07aa4f5c11d87430d3664142918aa7191902c60028aee81330e84aa3408f8f9e3e0a042c68107b6117c21b407389520f74a9a40698af6054202dc893121e397429d4053845e08cc35a40518196464a027c377025500d61128e6a8053095457b40278b961124b25400f8052411413b8029208a016c923800f22f201447e880e900a635440139249006a44640a4804f021e06144a983ef0166490c034827880b701440298d51004e492401a9119005241140079179009e016c8a38bdb04ae131426392512eca490a02dc029040d014e014904500a602643fa80272492003c8bc8035223205249279741248e03c4bf340538fea003c8bc8029208a3f44074805304ea311a029c00f22f200d488c81490385009e0149045001e45e49288035223206b48a3810f0292009c3ef8136804f57b43eb8d51005241140079179004e491c92881ad228e13f486396550e4201447e8896b13d2526a028c02903b1009e0079179006a44640149045004e17540b390c71e5e1f743f99b4703e5) (q (ReplayFast.packedGroup 6 0xa494580112246002486d810b00e65c84033807300524a2c00891230012436c085928f12da018cd6040798462003a039c029251600241de83b9078202749439281252600840b894410702104c20784ba80cf4a3c03383f315d1019e014815280af1f543ee881080530044891800921b6051c014856900ae462c03c825d0052015c0048a8300c70194948405780ae00a2017c0052ea100a601780112246002486d8029078e0f549418f2f25264a1c00891230012436c0a380370fc61f743f98063039a0924118925724660d448c5800515ed018e07680e71fc21f4c82a4029805e4a1c00891230012436c0858147005205ac0318537098a04e43f180670022448c00490db028e00dc02380d90ebe003c94980f3077e24e2033c0112246002486d8147006e011c92b9441010a003c079822f28065fa41df9281120a4a4a014c005005e4a1c8c580f1005100be1e8802f231605ac0338536805f00bc01a807b22a20044891928f36d63f84048800921b6051c03984c5266e14b49bc80b907de1544b5a8f0280cf1d141e8810502d6022c064821f0022448c00490db028e495cbd68f2e806b454400490db00ce0b9a017c0d3005e4a04053928e805f034c3e0802f098a03541e8810502d6022c00891230012436c0858147006e4a3c01a80b32881035601784c50022448c00490db0216051c09c87dd0fe6462c06a9b471fc10356409928e81a700bc26280112246002486d810b028e034c391930d2d6a52ec4098fdf1f463f842179055095a04e2069d34507a2002429b957f02da51040ed81fe805f00140fa80d3005e4a42069c3d1002e5912017d18b005e00a60089123001200a486d402d805a04aa066d29326c6483203bc1a725210026b938008805f03c4071928720aa110c03b4009a5220024032928e80130a248a880092bda4a2c948918b0022448c9478ae929026dac7f08073098a131c941843d078a0e8c017813080e7421c3ef8d5112a60fbc2a44009ae1657b48a88009251e6dac8c5928f00820044891928b250e5204039825680f303c403c928680f703a406a8fe080f303a407180771fc2415423d95de80ef3c8c07780e901c648cc7f090552bbe5cdc203841903650046008929080cf6dac7c640578b0a4a3a008c1a5231601e4033807b00224a2ca4083550356454493e81af02ae415404a821d2466090c0838077013e09ec146982f241900460d781ab22a2462c03c9055012a033494180d321b6053c02b927d043a48cc0089287086224c202bc0cd250606ac8a8905502c201e402b927c819b058403d856900ce0f1c297407b80ce462c08e807900f64a0c0d59151019a06bc82a8101029e03aa080c1c50fe63dccb02842f095501ee03d9257019a06ac8a880d321b6462c0a7803702c2012c08e8079038a51043f987f71ee60fecba79293250e0f5412083b12f02022c794905501f248ca03dc0cd0356454406990db2316053c01b816100ce047403c81c50fe61fe47b9974f2f864a1c94997810f7a01ec1189055043e48349198be1052e60ba069c0672dcd015e04a918b24ae0554498809f043a10c41469233250e015c90640cd80f2054a038d257045603348ed406780ce4cf486d80372316047409f810080cf019c26d928b09d64a0c1d9918b02ae131408e80791e4606ac0d785610aae454493e905501a64a3c04a9481082e01c410e81cb2465019e0af933d21b6136c94584eb25060ecc025918b02ae131408e8079035606bc2ab915124fa415446880d3021a0874a40923300ce043c94099512526013c4aa85f10a31054e947804115d1047607181af20a9040692b84db251613ac94183b30096462c0ab84c500f2155c0698f29290248cc087940504664a4a03cd33d035601e2075d6e721b5035e9a2855081ab03c4071928f250e5d0c82a40cda4ae0894119920d01ae4a4a059c239241a022406c800f000a49f41408ad7053e1f4c4358abe806b087c042823f048208d40079257252648341dd8035067e03ac94384171fc102be2d796fe813b0ecc1dc928306c24a02042c23d020101ce262802280cf090c1e5810700ed015e11b812880a7650c1778052807f015c0338b3b007e2dbc38c8ae30cbe6502033cae300e6019c9c0889307b61a044328437117e12a424f86df015d019e01f8ae3278a2ce202dc1d702ed015e01f83ef0a9e01cc1f786a7019a015c01f805b16d61ce459c8ae300e6083c340865f07de1a9c9699a330266656c1b6993530221c9442e876111ae5a9a02dd56702a6015c2d28b3680af01cc571803f00ae559c579405796721c3c65a94c916660274480403f80da005c5718073007e2db41ed868100ae06145ab405795a216541ed8681003e016cce08b04807f015c571807307de1a9c0338085007e019496a40858f1a007c0c38ade80cf015c3b98ae307b61a0403983ef0d4e126403380b307f2224c450890f361e25644ae82871612527429f856d0ae61b940bc8515010a0c341889274810b0f6c340865f023a4bb404f808481671dcc0338ae301662cc44b78b5a816723c4c668b3b1d6e233202bc07307de1a9c02b87810166033624c92d28167015c3938ae300e602cc1a08adf15d60f6c340865f318e06e41278ac68167015c393801715c60f6c340832b0682056202bc8430ee601cc1f786a700ae12640338f4b00da) (ReplayFast.packedGroup 6 0x22429b401d839e002c0eb8029069a0014054806b15d20074279808101120e541cc83c9078a0f0c0318ae329c22bbc03b80a48103074c0e7800b03ae00a4002834d0152007455f907f0116003c262913524e22094042824111e9007600e81f715dd01ae1a6802901520014ca184c5226a4aa4938814b15ea04ec3f2883915e60d0c55f830700d60d1a019c29f0106298a014c1a30016020414f8029034a00cc00a4081834a02041a6933d01364d5c82c409b8016068c0d2802901020d3499e809b001e00140e98211032216b4aae8825157d026e002962d15ae026c142830e8137412c80682eb2055020e1268b12810306940408083010200a40ce81a50016074c04d8215047200e204dd62d204a6bdc50e40838f4a55cc01c404f8322194c2e7869d02261d0c1cc8083009e042427840818072068c0ce800b039e4fa414f82390042005c1824075a4be439417591e52f060a7c0cd8ad6806b0014575402f829600ba019cb49206e0a0482040238046002c1a6800900ea19c4019932b006a2b7a03ac745004605a40eb834d268a0be40c98aef268a2ba4004872d026601d44c98b3080eb17ac50082ed220d008e0eb800b15d206f41a6800f0012026c040821f047e1c540ae8075004652342f6891b15a61cb497985710ae628dc28985152929026e3a281690609025e14f817315ad024611882232451021e38982cb0bcd021611783928107096405181c1054901eedab91c705da495203bcb652e12331a03ad36729fe0454191407383fa078412993572dca551a038c673084d0106020859280df240c3988507024501ae3468af10e1e207cd3b405b8a42016a025cb17007e2d9a024c73908cd00861a180208003515400040278096012490e40038dea2c7a000c00b058a0b0c00080272116000a033c31314d1018e005826880bb01942a540578aba07c2027c083013500e61a9800b06a900be11984388007000c005800106a9000e001832b002e00145728af31d0a2b82001c04f058a0b0c01c800b0002009c00182c1327a00bc0b085673499013e01c800b00023ec4c4c87d3005e05840d8402f8ce60b0c068802f079a625c9ff4039801600043b486c9366a0b14161802700060722013c103008203d43b44001858a032430a800102de1924181834b004e0c8419286f50dfa1c2408f814528de01ba013c34b009d0006181834b00060b0c00b800b023204a409b85510001000e16182c5002e1cf40b28027069603241818615028a5fdc37a8003078a00240ae89b90645000e39e82c5058605940138303028a1bd416080c933ca4d4c30a834b28f6236403584c5002e002c0b7832100060574a4040038e8a22c40019275230a49dc8e7920b24f6055c0788039045a0124c91402785860b140b28769024a009cb85882a804f002c16182c502ca1da436481250d826014c06873d00d6147400b802700ae1584043882a80af20ec1c7854b0b722ba2027c0170041002e002804f069e002c55f833b15e5013e00f8adf069e002c01ac32d157d00be08781290ed100b6ab681a12b9900a60d292a8804f55740f24023affa407a010c15d0011004639e800d0ec90026004800b00f6462a005c0091e4601dc82a80e701c203949438fe124664a442c0928f00161b0c02e4009805a495c01180292516009c27f80212522520403190550022448c00490db02160d4400781a107ee454493e87e3012a0a14cb0402d801200a4013995100464a2c27f8021250e0ef4008912321b6042c01b82f900e209ca013c0112246002486d810b028e00b4014928b0022448c01784c725061314010928725220ef400490db028e00dc0238f230fb2500c01a925705d60894117823323b64834919929303c217342318027015e2de4149819e806b004489180470012436c01b814700524a2c0109287077a1f64a01802f098e4a0c262802329020d44007823104460332017c0112246002486d80570022448c00490db028e042c016c0050255008694880230ad20044891800921b6042c0a38075005e462c010802c805f008c2b4807300ea00bc94183c500524a2c00891230012436c0a380471e46041404b849b07de00d426285052a6e0e8cc19844525020d74348824b144e022c0b492570466510406d9292806b008c2b480750022448c00490db147a068401a402f80e6008c2b4802925160044891800921b6042c0a380470766131c03a802f010a04140339281000a00a494580112246131c1d9800921b6042c0a385192cc2013c1f785f1338e4a4a042c00921b600448918021147901d622d80292516002486d995109724a3c20780d707e101ce031905500524a2c00891230012436c217807500e62c0c941407580524a2c1d9928300e710f4948406380c64a42033c3cb00e9018e011802900c64a0c039806680eb087c0388169011501ce014928b0022448c26380fb0886069c2b480290012436c008912300424a3c51e9951081e01d2031c0230ad200a400490db0022448c225806300e6069ca4080fb078a126c947840f32a228f2039c063089615a4014928b0022448c00490db0216051c26284ff2eca4a0409587d9108a019c07d83c5110e126c1ae83ef06e5018e014806300cf069ca404063835a00d2011c00900c6019c262929100e6008c03282e72ffa12ea039c00915060544011406380ce)))) (q (q (ReplayFast.packedGroup 6 0x9c27f92a324420a34641907507165dc49624027a8aa324a001c03b0fa2000c0138739265a4d2c180821b0ebe1e7c34f8e3b007a007a013c03900420d6200fc7d1003e1ce43cf869f265a51541778d8300e600a44168bde803f00c401487d10e724d2cace932d0ede009c00f800f1c0205cc0d383590eb600b40f48281005d00b63ad81e91c0202d200fc73900b21e7c34f803b14aa002c00f40278ed21ce43b08031265a276402c80290f3e4d2cace830306023804013805f001e05cc048802d011603dc07d80510502488490f856b22e900b66b58769075a001401681af0c2216a405e9a1e80bf1bd4325803b0042024c02ec08f001100c602c80290fa21ce43cf869f2696567499698332ee20eacb2580310ed2621c0b9800b00ba6cd202cc03b0279015623280bb00be236a017d125253500a6002805880470dac48a4021805200341608001000a0cac56b868d02ea1e4c48587af00420212006c029001a0014011807b012e331c01785610e5a00141958acf015a14c2017c0050119008e04b800d000a008c195867f15d200bc067879312161ebcb3d8084805f19fc2b0802f0cba5fec9e18b26805f0224040888d0105003601480b10cfe0d2c155832b005e1974002871b2a861cac006878e807b007415f402f800a0212014c02300f9003600682168047011cca1834b00464d4466d803d005e0914996861d0e4a216427e8565000a09ba011d9430aca002c00d802326960074014402f8a5e1da2001c005201e030c036806f00060074d9c801700160154c3781a715ae00bc007406f81862cba036c1d702d601b408283d101160c0403683d12fad01b6008852d005a002c0e980c9000a0d3426f8017079a010c015807900da02fc1fa806e80f300ac00e97f880df2c54634807f163226bc633402d869a00b400b401f803e6cd2034c2c50d2a002c2ad812102fe045c01c404f855a013a012c025024d016600d815a80ab075c04b4053800a2bc2023c01b134901169dd87af2711006e00d803bb4fa014c058401b8e722aa40028085009e006c39c800515e201bc984402999b600f429a8915366900869849571158d006e002874115cd001e00692d9000e15a40088005366a4b742b0814d008e04d426291a90036295400780ef154601143f991010fba6e1cb85916280371cf43b4876125be26f497283c1078a4ae4064803b01be041c03c9404800f44cc0a0813f0052297c008800525b246a40ab8007366a4b740d58561035e13ac8b192a500aa41ec96380950766087404f800f04f60a340878001244a4b7c24c962d025e006c0344007802246a496c815700521d1489984c500421fdca1e851b040a0f041d983b925a64b7c96392b908220444275825f2f7a0d8402c81490bfe001a014d1330052004452c8aa8805300a496c8569027e6cd496e91a9035615840d784eb02ae458c952805520f64b1c04a83b3000a46a410e800f14aa4b7c04c809f04f60a3448a9225079658b423a806981c6027ca02827b051a08b40344099a352001410e809f001e09ec14682c314aa02ac3639225348e086a010c005038d005e00b8020812f005cd6e404b802e012a047c01702b9023600b818080cf005c0334089802e2daa043c01715a5021600b8af28107005c59c4081802e2ca203fc017162d01ee00b8b6680ef005c6434075802e3732039c0171c0d01b600b854c80bb005c02e406b802e153a031c07b205901862c681290b1d013e0028abe807f2c2c01f8b24809b08f4b174037966a00fc63340338cba1dd448187b3120222fc232804d346269fc2b9823107821424d0b4023800a2ba200fc569003b152c00bc005003e2b9400e80170e5a021c56f401d80fa00140364017800a210a009c6d715d100460088039000a007400980110012002c00799430052073c0e98097002e39441338023034200ccbdf808d2f064794889902f228603f414280e5011e1faa019d7832919008e007826b012e41fc7c0948d1fd20a140f08ad7009e29da00ec0130022650c0e7801d01120c1200ec1a703a600140e7808b047e00a4005907f10d6005e56a802315a1004e008802903a6004c0d3803900fe0322009c0110012075c00581cf03a600e4180800502ca025c039908b23ea5c9c1769100802300a40eb800b069a00740d38013002e0034008876903de1c942a5812d10a611f2009c01d034e075c002834d002600cc005809726ae01da019c1d3039e002c00e81a703ae00140098037006609ec2b0819115de152caae803f018900de005800f15ae152c017d2a5050a41ea009c01302c600740d3856103ae00145749943069a002c0e781d3037a0d040078097005e00dc56b821b33ca5c9c0358075055a0d14560403795d2003c04b802f00662bbc574803700c22c9a01bcae90e5a66e448688ab006e1bac2ba403788ca1ac4a4b8b1a805f2db45958ad5005e00cc5b4888d167500be56b82ad16d2679410d4013803a069c00284c500c600dc0e981cf001600cc56b8089069a00a40078097154a08d4b938075368a0a140099075202e00bc82740778a965c9c82b4037801600140eb9943001e00742b08089215a018c10f81a715d2131401481bd2e4e01ac01b84650d622c9c58d8099165500de7959071225643dc967850f0a16039401b833480d7331c5928b69342a2cd2031c1d7039e) (q (ReplayFast.packedGroup 4 0x214d548af4800300140008047003200841608ad700160d5400482f900ce1a340ba8793121a22ac57889bf15c9006600580170ee200a400c801f2cfe01a42ad806b036a0c7c0df40198052009c002800b004a005c1618161161a0344a4983cd07aa05bc324807100d6006419482d70285007e002800b004a005c01480270582000416182c532a60194017801f312a00b2017c00b0bb100b633984210852059c72f8a2906c619240be9607023658d410d825a8053009c16082c3001612142be817b3499009e002800b004a0004020848f003f2b9c5788715157e0214570833b2b2100660b081ab00c1000ea2a87d1000600641778ca08033515400c87d10006328200cc73900061f449a58019001e0014cf18ad680331ce400187d12696515401d80210016002401c8301058e041c01d801900ea0cec5e34019803a6cd2001c01f00060e2c39c8027005200ec016800900420062016c79f0d3e01dc19e8ae28033013c007400380061ce49a5932d1c02009c00f805900525674016801925364874146906d035a35ac0d381af22b23fc48cd899f22510066001873926964cb47008027003e00a43e8879f0d3e1dbcbb8821311de592c0fd80190bba31fa016c0550bb617740248034804f000c00f805900521f4439c879f0d3e4d2ca2a932d1c02) (ReplayFast.packedGroup 3 0x4f9498b400b86ae0026004803b003a005c4e980432dba000400485650076004c065800b020e59040118709066d002e00b96dd13a6004c021802b001200ec09e800b0236007c1bc99c50042031c190804d00c6045cd9a402181fe6b2cb2488d4803f6964bfc4013802e002401d80010aca012c24c8013250a4b4400f827b27d203040d6833b016d007e000803f007612640098f43253a012c0c18ad70d1e00dc4bf828b295100260058039048600640128009003e007402e99c529fa4404a9f82ed23e9007e0058019004a007456b8019254a0284952800b2dba010c0cb802b244a0a3483d80f9213a037200ccae515ce))) (q (ReplayFast.packedGroup 2 0xe00580030031002e00680078022007c574801d000e002a006c00315ea05d4042871b1485000e3538002800300040584009808e000e00d934b002a000c00d88fd0076006c3d080050162650c02b8021001e00340044021855a014c48d8ac9010e245c56287150065007e2ab805a8027561c02288f91216) (q (ReplayFast.packedGroup 1 0x21438d80092d762b9c00b8009000e05d4a14800106762b1a000c009000e05d438d939b25ea14e40018001097a004c3468ad727262b8a004c00915e9) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37106 : (runProg 6 (evenMask 217) (s37106,get4 s37106 0) p37106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h27 h45 h46 h47 h64 h78 h79 h86 h90 h91 h95 h96 h106 h109 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s37106 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4394,(R Z7575 u47 47),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1950 u46 46),(R (R Z5221 u27 27) u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2697,Z5860,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z169 68),Z3721,Z7038,(R u68 Z169 68)⟩,⟨Z1134,Z4620,(R (R Z7747 u64 64) u128 128),Z1134⟩,⟨Z2061,(R (R Z5459 u27 27) u91 91),Z2061,Z2061⟩,⟨(R u53 Z2809 53),Z6190,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3877,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u96 Z1438 96),(R Z4820 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2244,Z5552,Z2244,Z2244⟩,⟨(R u121 Z2940 121),(R (R Z6489 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4173 u86 86),(R Z7441 u47 47),(R (R Z650 u78 78) u109 109)⟩,⟨Z1761,(R (R (R Z5090 u27 27) u86 86) u91 91),Z1761,Z1761⟩,⟨Z2489,Z5741,Z2489,Z2489⟩,⟨Z3203,(R (R Z6730 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3581,(R Z6942 u46 46),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z4477,(R (R Z7626 u64 64) u128 128),(R u4 Z973 4)⟩,⟨Z1970,Z5265,Z1970,Z1970⟩,⟨Z2717,Z5974,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z212 65),Z3761,(R Z7078 u46 46),(R u65 Z212 65)⟩,⟨(R Z1177 u95 95),Z4692,(R (R Z7787 u46 46) u95 95),(R Z1177 u95 95)⟩,⟨Z2081,(R (R Z5477 u27 27) u91 91),Z2081,Z2081⟩,⟨(R u117 Z2847 117),(R Z6282 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3989 u27 27) u78 78) u91 91),(R Z7253 u46 46),(R u65 Z431 65)⟩,⟨(R Z1495 u95 95),(R Z4853 u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2274,Z5586,Z2274,Z2274⟩,⟨(R u57 (R u26 Z2956 26) 57),(R (R Z6566 u64 64) u128 128),(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4214 u106 106),(R (R Z7478 u64 64) u128 128),(R u79 Z735 79)⟩,⟨Z1808,(R Z5112 u86 86),Z1808,Z1808⟩,⟨Z2560,(R Z5768 u106 106),Z2560,Z2560⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6761 u47 47),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,(R Z6979 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),Z4528,(R (R Z7666 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z2011,Z5303,Z2011,Z2011⟩,⟨(R u117 Z2740 117),Z6054,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3801,Z7112,(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 Z1217 96),(R (R Z4754 u78 78) u86 86),(R (R Z7822 u64 64) u128 128),(R u96 Z1217 96)⟩,⟨(R Z2161 u46 46),(R (R Z5500 u27 27) u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2892,(R (R Z6348 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u79 Z532 79),(R Z4025 u78 78),Z7310,(R u79 Z532 79)⟩,⟨(R u96 Z1530 96),(R Z4872 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z5677,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R u121 Z3037 121),Z6654,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z773,(R (R Z4326 u27 27) u91 91),Z7510,Z773⟩,⟨(R u4 Z1838 4),(R (R Z5154 u86 86) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,(R Z5786 u106 106),Z2613,Z2613⟩,⟨Z3359,(R Z6802 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3682,(R Z7012 u46 46),(R u4 Z150 4)⟩,⟨Z1077,(R Z4571 u106 106),(R Z7709 u47 47),Z1077⟩,⟨Z2035,(R (R Z5429 u27 27) u91 91),Z2035,Z2035⟩,⟨(R u53 Z2757 53),Z6130,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3839,(R (R Z7142 u47 47) u95 95),(R u4 Z335 4)⟩,⟨(R u26 Z1293 26),(R (R (R Z4801 u27 27) u78 78) u91 91),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u26 Z1293 26)⟩,⟨Z2225,Z5531,Z2225,Z2225⟩,⟨(R u57 Z2921 57),Z6406,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4129 u27 27) u86 86) u91 91),(R (R Z7392 u46 46) u47 47),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),(R Z4896 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2445 79),(R Z5713 u106 106),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R Z3099 u128 128),(R (R Z6689 u46 46) u47 47),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4354 u27 27) u91 91),(R (R Z7536 u47 47) u95 95),(R u65 Z840 65)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z5184 u86 86),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2669,Z5812,Z2669,Z2669⟩,⟨Z3425,(R (R Z6847 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,Z6895,(R u1 Z11 1)⟩,⟨Z940,Z4405,(R (R Z7587 u64 64) u128 128),Z940⟩,⟨Z1955,Z5226,Z1955,Z1955⟩,⟨Z2701,Z5865,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z173 68),Z3727,Z7053,(R u68 Z173 68)⟩,⟨Z1141,Z4663,(R Z7759 u46 46),Z1141⟩,⟨Z2066,(R (R Z5463 u27 27) u91 91),Z2066,Z2066⟩,⟨(R u53 Z2819 53),(R Z6218 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,Z3881,Z7188,Z387⟩,⟨Z1449,(R Z4825 u78 78),Z1449,Z1449⟩,⟨Z2249,Z5557,Z2249,Z2249⟩,⟨(R u121 Z2944 121),(R Z6498 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z657,(R Z4182 u86 86),(R Z7450 u47 47),Z657⟩,⟨Z1765,(R (R (R Z5096 u27 27) u86 86) u91 91),Z1765,Z1765⟩,⟨Z2498,Z5746,Z2498,Z2498⟩,⟨(R Z3207 u128 128),Z6735,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3586,Z6953,(R u65 Z29 65)⟩,⟨(R u4 Z982 4),Z4490,(R (R Z7632 u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z1974,(R Z5273 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2724 53),Z6006,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z3776,(R Z7086 u95 95),Z225⟩,⟨(R Z1181 u95 95),Z4714,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R Z1181 u95 95)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R Z5488 u27 27) u91 91),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨Z2866,Z6298,Z2866,Z2866⟩⟩,⟨⟨(R u26 Z459 26),(R Z4001 u78 78),(R (R Z7277 u64 64) u128 128),(R u26 Z459 26)⟩,⟨(R Z1499 u95 95),(R Z4857 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2285,Z5660,Z2285,Z2285⟩,⟨(R (R Z2998 u90 90) u106 106),Z6602,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z742 79),Z4229,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u79 Z742 79)⟩,⟨Z1816,(R Z5131 u86 86),Z1816,Z1816⟩,⟨Z2583,(R Z5774 u106 106),Z2583,Z2583⟩,⟨Z3319,(R Z6775 u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,Z6987,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1018,Z4547,(R (R Z7681 u64 64) u128 128),Z1018⟩,⟨Z2020,Z5309,Z2020,Z2020⟩,⟨(R u117 Z2744 117),Z6082,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3809,Z7123,(R Z303 u15 15)⟩,⟨Z1235,(R (R Z4759 u78 78) u86 86),(R (R (R Z7831 u47 47) u64 64) u128 128),Z1235⟩,⟨(R Z2210 u47 47),(R (R Z5504 u27 27) u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2904,Z6364,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z551 4),(R Z4030 u78 78),(R Z7349 u46 46),(R u4 Z551 4)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z4883 u78 78),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5691,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3072,Z6666,Z3072,Z3072⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R (R Z4332 u27 27) u91 91) u106 106),(R Z7519 u47 47),(R (R Z782 u15 15) u32 32)⟩,⟨(R u68 Z1854 68),(R Z5160 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,Z5797,Z2639,Z2639⟩,⟨Z3382,(R Z6814 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3691,(R Z7018 u46 46),(R u4 Z154 4)⟩,⟨Z1088,(R Z4577 u106 106),(R (R Z7727 u46 46) u47 47),Z1088⟩,⟨Z2044,(R (R Z5445 u27 27) u91 91),Z2044,Z2044⟩,⟨(R u53 Z2761 53),Z6146,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3858,(R Z7148 u46 46),(R u4 Z345 4)⟩,⟨(R u26 Z1300 26),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2232,Z5536,Z2232,Z2232⟩,⟨(R u57 Z2928 57),Z6426,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4134 u86 86),Z7400,(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),(R Z4900 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z5718,Z2454,Z2454⟩,⟨(R Z3103 u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4362 u27 27) u91 91),(R (R Z7545 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u117 Z1907 117),(R Z5191 u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2673,Z5816,Z2673,Z2673⟩,⟨Z3441,(R (R (R Z6855 u64 64) u95 95) u128 128),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R (R Z6900 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z950,Z4414,(R Z7598 u95 95),Z950⟩,⟨Z1962,Z5234,Z1962,Z1962⟩,⟨Z2706,Z5871,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z180 1),Z3737,(R (R Z7067 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1153,Z4674,(R (R (R Z7767 u47 47) u64 64) u128 128),Z1153⟩,⟨Z2071,(R (R (R Z5468 u27 27) u91 91) u106 106),Z2071,Z2071⟩,⟨(R u117 Z2833 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R (R Z7201 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1461,(R Z4843 u78 78),Z1461,Z1461⟩,⟨Z2258,Z5570,Z2258,Z2258⟩,⟨(R u57 Z2948 57),Z6514,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z664,(R (R Z4193 u27 27) u91 91),(R Z7459 u95 95),Z664⟩,⟨Z1789,(R (R (R Z5101 u27 27) u86 86) u91 91),Z1789,Z1789⟩,⟨(R Z2505 u128 128),Z5752,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3229,Z6740,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3594,(R Z6962 u95 95),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),Z4501,(R Z7649 u47 47),(R u4 Z989 4)⟩,⟨Z1984,Z5278,Z1984,Z1984⟩,⟨(R u53 Z2729 53),Z6022,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z242,Z3783,(R Z7092 u47 47),Z242⟩,⟨Z1192,Z4719,(R Z7804 u46 46),Z1192⟩,⟨(R u57 (R u45 Z2100 45) 57),(R (R Z5492 u27 27) u91 91),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z2878,(R Z6314 u95 95),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4005 u78 78),(R (R Z7287 u46 46) u47 47),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u26 Z1507 26),(R (R Z4862 u78 78) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2291 u106 106),(R Z5665 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3002 57),(R (R Z6626 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4246,(R Z7498 u47 47),(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1825 4),(R Z5137 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2600,(R Z5778 u106 106),Z2600,Z2600⟩,⟨Z3333,(R Z6784 u95 95),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,(R Z6997 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4555 u106 106),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z2025,(R (R Z5420 u27 27) u91 91),Z2025,Z2025⟩,⟨(R u117 Z2749 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3828,(R Z7128 u95 95),(R u79 Z315 79)⟩,⟨(R u57 Z1253 57),(R (R Z4765 u78 78) u86 86),(R (R Z7837 u46 46) u47 47),(R u57 Z1253 57)⟩,⟨Z2216,(R (R Z5508 u27 27) u91 91),Z2216,Z2216⟩,⟨(R Z2909 u128 128),Z6377,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4035 u78 78),(R (R Z7361 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u96 Z1649 96),(R Z4888 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5696,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3076,(R Z6673 u46 46),Z3076,Z3076⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4342 u27 27) u91 91),Z7523,(R u79 Z791 79)⟩,⟨(R u68 Z1862 68),(R Z5164 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2659,Z5804,Z2659,Z2659⟩,⟨Z3388,(R (R Z6828 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3707,(R (R Z7026 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1097,(R Z4584 u106 106),(R (R (R Z7731 u47 47) u64 64) u128 128),Z1097⟩,⟨Z2052,(R (R Z5450 u27 27) u91 91),Z2052,Z2052⟩,⟨(R u117 Z2781 117),Z6162,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3862,(R (R Z7157 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u26 Z1310 26),(R (R (R Z4810 u27 27) u78 78) u91 91),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2236,Z5541,Z2236,Z2236⟩,⟨(R u121 Z2932 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,(R (R Z4149 u86 86) u106 106),(R (R Z7410 u64 64) u128 128),Z599⟩,⟨Z1729,(R (R (R Z5058 u27 27) u86 86) u91 91),Z1729,Z1729⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5722,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6710 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z4368 u27 27) u91 91),(R (R Z7561 u46 46) u47 47),(R u26 Z869 26)⟩,⟨Z1928,(R (R (R Z5212 u27 27) u91 91) u106 106),Z1928,Z1928⟩,⟨Z2681,Z5845,Z2681,Z2681⟩,⟨Z3458,(R (R Z6868 u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z6928 u46 46),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),Z4420,(R (R (R Z7604 u64 64) u95 95) u128 128),(R Z967 u91 91)⟩,⟨Z1966,(R Z5258 u106 106),Z1966,Z1966⟩,⟨Z2713,Z5958,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z202 65),Z3756,(R Z7073 u95 95),(R u65 Z202 65)⟩,⟨Z1165,Z4683,(R (R Z7773 u47 47) u95 95),Z1165⟩,⟨Z2077,(R (R (R Z5472 u27 27) u91 91) u106 106),Z2077,Z2077⟩,⟨(R u117 Z2843 117),Z6254,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3978 u78 78) u86 86),(R (R Z7237 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1472 u61 61),(R Z4848 u78 78),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2266,Z5576,Z2266,Z2266⟩,⟨(R u57 Z2952 57),Z6550,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4197,Z7472,(R Z677 u46 46)⟩,⟨Z1799,(R Z5106 u86 86),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5757 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6747 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3611,Z6969,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),Z4510,(R Z7658 u95 95),(R u68 Z1004 68)⟩,⟨(R Z2003 u47 47),Z5283,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6030,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z250,Z3789,Z7099,Z250⟩,⟨(R Z1207 u32 32),Z4730,(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z1207 u32 32)⟩,⟨Z2151,(R (R Z5496 u27 27) u91 91),Z2151,Z2151⟩,⟨(R Z2883 u64 64),(R Z6334 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4014 u78 78),Z7297,(R Z515 u15 15)⟩,⟨(R u26 Z1517 26),(R (R Z4866 u78 78) u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u45 Z2313 45),(R Z5670 u106 106),(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨(R u121 Z3026 121),(R Z6642 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R (R Z4314 u27 27) u91 91),(R Z7503 u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u4 Z1833 4),(R Z5146 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,(R Z5782 u106 106),Z2608,Z2608⟩,⟨Z3352,(R (R Z6792 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3674,(R Z7007 u95 95),(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),(R Z4565 u106 106),(R Z7697 u95 95),(R u117 Z1065 117)⟩,⟨Z2029,(R (R Z5425 u27 27) u91 91),Z2029,Z2029⟩,⟨Z2753,Z6110,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z322 79),Z3832,(R Z7134 u47 47),(R u79 Z322 79)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4772 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2221,Z5525,Z2221,Z2221⟩,⟨(R u57 Z2916 57),Z6394,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4045 u78 78),(R (R Z7382 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z4892 u78 78),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2435,Z5706,Z2435,Z2435⟩,⟨Z3092,Z6682,Z3092,Z3092⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4349 u27 27) u91 91),Z7529,(R u96 Z803 96)⟩,⟨Z1871,(R Z5179 u86 86),Z1871,Z1871⟩,⟨Z2665,Z5808,Z2665,Z2665⟩,⟨Z3417,(R (R Z6838 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3713,(R Z7032 u46 46),(R u68 Z165 68)⟩,⟨Z1102,Z4599,(R (R Z7738 u47 47) u95 95),Z1102⟩,⟨Z2057,(R (R (R Z5454 u27 27) u91 91) u106 106),Z2057,Z2057⟩,⟨(R u117 Z2787 117),Z6170,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3873,Z7165,(R u68 Z366 68)⟩,⟨Z1394,(R Z4815 u78 78),Z1394,Z1394⟩,⟨Z2240,(R Z5547 u106 106),Z2240,Z2240⟩,⟨(R u121 Z2936 121),Z6470,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u45 Z619 45),(R Z4162 u86 86),(R (R Z7433 u64 64) u128 128),(R u45 Z619 45)⟩,⟨Z1739,(R Z5070 u86 86),Z1739,Z1739⟩,⟨Z2482,Z5734,Z2482,Z2482⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6719,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u26 Z882 26),Z4377,(R (R Z7566 u64 64) u128 128),(R u26 Z882 26)⟩,⟨(R Z1945 u46 46),(R (R Z5217 u27 27) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2691,Z5854,Z2691,Z2691⟩,⟨Z3472,(R Z6874 u46 46),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R (R (R Z6882 u47 47) u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R (R Z916 u86 86) u90 90),Z4398,Z7576,(R (R Z916 u86 86) u90 90)⟩,⟨Z1951,Z5223,Z1951,Z1951⟩,⟨Z2698,Z5861,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z170 68),Z3722,Z7042,(R u68 Z170 68)⟩,⟨Z1135,Z4652,(R (R Z7753 u64 64) u128 128),Z1135⟩,⟨Z2062,(R (R Z5460 u27 27) u91 91),Z2062,Z2062⟩,⟨(R u53 Z2810 53),Z6206,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3878,(R Z7170 u47 47),(R u68 Z377 68)⟩,⟨(R u96 Z1439 96),(R Z4822 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2245,Z5553,Z2245,Z2245⟩,⟨(R u121 Z2941 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z653,(R Z4174 u86 86),(R (R Z7443 u64 64) u128 128),Z653⟩,⟨(R Z1762 u106 106),(R (R (R (R Z5092 u27 27) u86 86) u91 91) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2491,Z5743,Z2491,Z2491⟩,⟨Z3204,Z6732,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3582,(R (R Z6945 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),Z4478,(R (R Z7627 u46 46) u47 47),(R u4 Z976 4)⟩,⟨Z1971,Z5266,Z1971,Z1971⟩,⟨Z2718,Z5978,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z214 65),Z3762,(R Z7079 u47 47),(R u65 Z214 65)⟩,⟨Z1178,Z4694,(R (R (R Z7790 u64 64) u95 95) u128 128),Z1178⟩,⟨Z2082,(R (R Z5478 u27 27) u91 91),Z2082,Z2082⟩,⟨(R u117 Z2848 117),Z6286,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z436,(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7256 u64 64) u128 128),Z436⟩,⟨(R Z1496 u95 95),(R Z4854 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2275,Z5654,Z2275,Z2275⟩,⟨(R u121 Z2973 121),(R (R Z6568 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4218,(R Z7479 u46 46),(R u79 Z736 79)⟩,⟨Z1813,(R Z5114 u86 86),Z1813,Z1813⟩,⟨Z2576,(R Z5769 u106 106),Z2576,Z2576⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z6763 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3635,Z6980,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),Z4538,(R (R Z7672 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z2012,Z5304,Z2012,Z2012⟩,⟨(R u117 Z2741 117),Z6074,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3803,(R Z7114 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1226 96),(R (R Z4756 u78 78) u86 86),(R Z7823 u46 46),(R u96 Z1226 96)⟩,⟨(R Z2162 u46 46),(R (R Z5501 u27 27) u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2895,Z6350,Z2895,Z2895⟩⟩,⟨⟨(R Z543 u91 91),(R Z4026 u78 78),(R (R Z7319 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z4873 u78 78),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z5678,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨(R u121 Z3039 121),(R Z6657 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4328 u27 27) u91 91),(R (R Z7511 u64 64) u128 128),(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1848 68),(R (R Z5155 u86 86) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,(R Z5787 u106 106),Z2623,Z2623⟩,⟨Z3373,(R Z6803 u47 47),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3683,Z7014,(R u4 Z151 4)⟩,⟨Z1079,(R Z4573 u106 106),(R (R Z7722 u64 64) u128 128),Z1079⟩,⟨Z2036,(R (R Z5430 u27 27) u91 91),Z2036,Z2036⟩,⟨(R u53 Z2758 53),(R Z6134 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3840,(R Z7143 u95 95),(R u4 Z339 4)⟩,⟨(R u26 Z1294 26),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2226,(R Z5532 u106 106),Z2226,Z2226⟩,⟨(R u57 Z2922 57),Z6418,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4130 u27 27) u86 86) u91 91),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u65 Z1692 65),(R Z4897 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2446 79),(R Z5714 u106 106),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3100 u128 128),(R Z6694 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4358 u27 27) u91 91),(R Z7537 u95 95),(R u65 Z843 65)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5186 u86 86),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨Z2670,Z5813,Z2670,Z2670⟩,⟨Z3427,(R Z6848 u95 95),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3533,(R Z6897 u46 46),(R u1 Z12 1)⟩,⟨(R Z941 u27 27),Z4407,(R Z7588 u95 95),(R Z941 u27 27)⟩,⟨Z1957,Z5229,Z1957,Z1957⟩,⟨Z2703,Z5866,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z174 68),Z3729,Z7058,(R u68 Z174 68)⟩,⟨Z1143,Z4665,(R (R Z7762 u64 64) u128 128),Z1143⟩,⟨Z2067,(R (R (R Z5464 u27 27) u91 91) u106 106),Z2067,Z2067⟩,⟨(R u53 Z2820 53),(R Z6222 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,Z7191,(R u1 Z389 1)⟩,⟨Z1450,(R Z4838 u78 78),Z1450,Z1450⟩,⟨Z2253,Z5558,Z2253,Z2253⟩,⟨(R u121 Z2945 121),Z6502,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z658,(R Z4186 u86 86),(R (R Z7452 u64 64) u128 128),Z658⟩,⟨Z1782,(R (R (R Z5097 u27 27) u86 86) u91 91),Z1782,Z1782⟩,⟨Z2502,Z5748,Z2502,Z2502⟩,⟨(R Z3208 u128 128),Z6736,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R Z6956 u47 47),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),Z4494,(R Z7640 u47 47),(R u4 Z984 4)⟩,⟨Z1975,(R Z5274 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2725 53),Z6010,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3778,Z7087,Z228⟩,⟨Z1182,Z4716,(R (R (R Z7796 u64 64) u95 95) u128 128),Z1182⟩,⟨(R u57 Z2091 57),(R (R Z5489 u27 27) u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2869,Z6302,Z2869,Z2869⟩⟩,⟨⟨Z462,(R Z4002 u78 78),(R (R Z7282 u64 64) u128 128),Z462⟩,⟨Z1500,(R Z4858 u78 78),Z1500,Z1500⟩,⟨Z2287,Z5661,Z2287,Z2287⟩,⟨Z2999,Z6606,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z744 79),Z4234,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u79 Z744 79)⟩,⟨Z1817,(R Z5134 u86 86),Z1817,Z1817⟩,⟨Z2585,(R Z5775 u106 106),Z2585,Z2585⟩,⟨Z3323,(R (R Z6778 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,(R Z6989 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z4552,(R (R Z7682 u46 46) u47 47),Z1023⟩,⟨Z2021,Z5311,Z2021,Z2021⟩,⟨(R u117 Z2745 117),(R Z6086 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z304,Z3823,(R Z7124 u46 46),Z304⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z4761 u78 78) u86 86),(R (R Z7832 u64 64) u128 128),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2212 u47 47),(R (R Z5505 u27 27) u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z2906 u128 128),(R Z6366 u95 95),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4032 u78 78),(R (R Z7352 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u96 Z1643 96),(R Z4884 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5692,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3073 u64 64),(R (R Z6669 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4333 u27 27) u91 91),Z7520,(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1857 68),(R Z5161 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,Z5798,Z2645,Z2645⟩,⟨Z3384,Z6821,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3692,Z7020,(R u4 Z158 4)⟩,⟨Z1090,(R Z4578 u106 106),(R Z7728 u46 46),Z1090⟩,⟨Z2046,(R (R Z5447 u27 27) u91 91),Z2046,Z2046⟩,⟨(R u53 Z2762 53),Z6150,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3859,(R Z7149 u47 47),(R u4 Z346 4)⟩,⟨(R u26 Z1302 26),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2233,Z5538,Z2233,Z2233⟩,⟨(R (R u57 Z2929 57) u61 61),Z6430,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4141 u86 86),Z7401,(R u68 Z590 68)⟩,⟨Z1706,(R Z4901 u78 78),Z1706,Z1706⟩,⟨Z2472,Z5719,Z2472,Z2472⟩,⟨(R Z3104 u128 128),(R (R (R Z6705 u47 47) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4365 u27 27) u91 91),(R (R Z7551 u64 64) u128 128),(R u65 Z854 65)⟩,⟨(R u117 Z1909 117),(R Z5192 u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2677,Z5838,Z2677,Z2677⟩,⟨Z3446,(R Z6859 u46 46),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,Z6903,(R u1 Z16 1)⟩,⟨Z956,Z4417,(R Z7600 u95 95),Z956⟩,⟨Z1963,Z5247,Z1963,Z1963⟩,⟨Z2707,Z5872,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z182 1),Z3738,Z7068,(R u1 Z182 1)⟩,⟨Z1156,Z4678,(R (R Z7768 u64 64) u128 128),Z1156⟩,⟨Z2072,(R (R (R Z5469 u27 27) u91 91) u106 106),Z2072,Z2072⟩,⟨(R u117 Z2834 117),Z6234,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3886,(R (R Z7214 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R Z1469 u61 61),(R Z4844 u78 78),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2259,Z5571,Z2259,Z2259⟩,⟨(R u57 Z2949 57),Z6526,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z666,(R (R Z4194 u27 27) u91 91),(R (R (R Z7460 u64 64) u95 95) u128 128),Z666⟩,⟨Z1791,(R Z5103 u86 86),Z1791,Z1791⟩,⟨(R Z2506 u128 128),(R Z5754 u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6742,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z6965,(R u65 Z34 65)⟩,⟨(R u4 Z990 4),Z4502,(R (R Z7651 u64 64) u128 128),(R u4 Z990 4)⟩,⟨(R Z1998 u47 47),Z5280,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2731 53),(R (R Z6025 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z243,Z3784,(R (R Z7094 u64 64) u128 128),Z243⟩,⟨Z1195,Z4721,Z7806,Z1195⟩,⟨(R u121 Z2123 121),(R (R Z5493 u27 27) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),Z6322,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4008 u78 78),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1508,(R (R Z4863 u78 78) u106 106),Z1508,Z1508⟩,⟨(R Z2292 u106 106),(R Z5666 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3010 57),(R (R Z6628 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z753 79),Z4248,Z7499,(R u79 Z753 79)⟩,⟨(R u4 Z1827 4),(R (R Z5138 u86 86) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2602,(R Z5779 u106 106),Z2602,Z2602⟩,⟨Z3337,Z6787,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3649,Z6999,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4562 u106 106),(R (R Z7687 u64 64) u128 128),(R u53 Z1043 53)⟩,⟨Z2026,(R (R (R Z5421 u27 27) u91 91) u106 106),Z2026,Z2026⟩,⟨(R u117 Z2750 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3829,Z7129,(R u79 Z316 79)⟩,⟨(R u57 Z1254 57),(R (R Z4766 u78 78) u86 86),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 Z1254 57)⟩,⟨Z2217,Z5521,Z2217,Z2217⟩,⟨(R Z2910 u128 128),Z6378,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4038 u78 78),(R (R Z7366 u46 46) u95 95),(R u4 Z561 4)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z4889 u78 78),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2432,Z5697,Z2432,Z2432⟩,⟨Z3086,(R Z6674 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4345 u27 27) u91 91),Z7526,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1863 68),(R Z5174 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2660,Z5805,Z2660,Z2660⟩,⟨Z3390,Z6833,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3708,Z7029,(R u68 Z162 68)⟩,⟨Z1098,(R Z4585 u106 106),(R (R Z7732 u64 64) u128 128),Z1098⟩,⟨Z2053,(R (R Z5451 u27 27) u91 91),Z2053,Z2053⟩,⟨(R u117 Z2782 117),(R (R Z6165 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3863,(R Z7159 u46 46),(R u4 Z353 4)⟩,⟨(R u26 Z1311 26),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2237,(R Z5542 u106 106),Z2237,Z2237⟩,⟨(R u121 Z2933 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u45 Z606 45),(R (R Z4150 u86 86) u106 106),(R Z7414 u95 95),(R u45 Z606 45)⟩,⟨Z1734,(R Z5059 u86 86),Z1734,Z1734⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5723,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3158,(R (R Z6712 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u26 Z873 26),Z4373,(R Z7562 u46 46),(R u26 Z873 26)⟩,⟨Z1931,(R (R Z5213 u27 27) u91 91),Z1931,Z1931⟩,⟨Z2683,Z5846,Z2683,Z2683⟩,⟨Z3469,(R Z6870 u46 46),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R (R Z6931 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),Z4470,Z7610,(R Z968 u91 91)⟩,⟨Z1967,Z5259,Z1967,Z1967⟩,⟨Z2714,Z5962,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z206 65),Z3758,Z7074,(R u65 Z206 65)⟩,⟨Z1167,Z4686,(R (R (R Z7781 u64 64) u95 95) u128 128),Z1167⟩,⟨Z2078,(R (R Z5474 u27 27) u91 91),Z2078,Z2078⟩,⟨(R u117 Z2844 117),Z6266,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3979 u78 78) u86 86),Z7243,(R u65 Z427 65)⟩,⟨(R Z1473 u61 61),(R (R Z4849 u78 78) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2267,Z5582,Z2267,Z2267⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z6554 u46 46),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4200,(R (R Z7473 u64 64) u128 128),(R Z678 u46 46)⟩,⟨Z1802,(R Z5108 u86 86),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5758 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6748,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,(R (R Z6970 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),Z4512,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u68 Z1006 68)⟩,⟨Z2005,Z5284,Z2005,Z2005⟩,⟨(R u117 Z2737 117),Z6042,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z254,Z3795,(R (R Z7106 u64 64) u128 128),Z254⟩,⟨(R Z1208 u32 32),Z4732,(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z1208 u32 32)⟩,⟨(R Z2157 u46 46),(R (R Z5497 u27 27) u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2884 u64 64),Z6342,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4016 u78 78),(R Z7303 u46 46),(R (R Z518 u15 15) u27 27)⟩,⟨(R u26 Z1518 26),(R (R Z4867 u78 78) u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z5671 u106 106),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3027 121),Z6646,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4316 u27 27) u91 91),Z7506,(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1834 4),(R (R Z5148 u86 86) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,(R Z5783 u106 106),Z2609,Z2609⟩,⟨Z3353,Z6796,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3675,(R (R (R Z7008 u64 64) u95 95) u128 128),(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),(R Z4566 u106 106),(R (R Z7702 u47 47) u95 95),(R u117 Z1067 117)⟩,⟨Z2030,(R (R Z5426 u27 27) u91 91),Z2030,Z2030⟩,⟨(R u53 Z2754 53),Z6114,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3833,(R (R Z7136 u64 64) u128 128),(R u79 Z327 79)⟩,⟨(R u26 Z1289 26),(R Z4777 u78 78),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u26 Z1289 26)⟩,⟨Z2222,Z5526,Z2222,Z2222⟩,⟨(R u57 Z2917 57),(R (R Z6397 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4046 u78 78),(R Z7384 u46 46),(R u68 Z574 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4893 u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u79 Z2436 79),Z5707,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3093,(R (R Z6685 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4350 u27 27) u91 91),(R (R Z7530 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u53 Z1874 53),(R Z5181 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,Z5809,Z2666,Z2666⟩,⟨Z3420,(R Z6839 u95 95),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3715,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1129,Z4606,(R Z7739 u95 95),Z1129⟩,⟨Z2058,(R (R Z5455 u27 27) u91 91),Z2058,Z2058⟩,⟨Z2806,Z6174,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),Z3874,(R (R Z7166 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u26 Z1409 26),(R (R Z4816 u78 78) u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2241,(R Z5548 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2937 121),(R Z6478 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4164 u86 86),Z7434,(R Z620 u15 15)⟩,⟨Z1744,(R Z5071 u86 86),Z1744,Z1744⟩,⟨Z2484,Z5736,Z2484,Z2484⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z6725,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4379,Z7567,(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1946 u46 46),(R (R Z5218 u27 27) u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2692,Z5855,Z2692,Z2692⟩,⟨Z3475,(R (R Z6877 u64 64) u128 128),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,(R (R Z6883 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z917,Z4399,(R (R Z7577 u64 64) u128 128),Z917⟩,⟨Z1952,Z5224,Z1952,Z1952⟩,⟨Z2699,Z5862,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z171 68),Z3725,Z7048,(R u68 Z171 68)⟩,⟨Z1137,Z4658,(R Z7755 u46 46),Z1137⟩,⟨Z2064,(R (R Z5461 u27 27) u91 91),Z2064,Z2064⟩,⟨(R u53 Z2817 53),Z6210,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3879,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z4823 u78 78),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2247,Z5555,Z2247,Z2247⟩,⟨(R u121 Z2942 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z654,(R Z4177 u86 86),(R Z7444 u95 95),Z654⟩,⟨(R Z1763 u106 106),(R (R (R Z5093 u27 27) u86 86) u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2493,Z5744,Z2493,Z2493⟩,⟨(R Z3205 u128 128),Z6733,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3583,(R Z6950 u95 95),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),Z4479,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z978 4)⟩,⟨Z1972,(R Z5268 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2721 53),Z5986,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3763,(R (R Z7081 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R Z1179 u95 95),Z4698,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R Z1179 u95 95)⟩,⟨Z2083,(R (R Z5479 u27 27) u91 91),Z2083,Z2083⟩,⟨Z2857,(R (R Z6290 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u26 Z452 26)⟩,⟨(R Z1497 u95 95),(R Z4855 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2276,Z5657,Z2276,Z2276⟩,⟨(R u121 Z2974 121),(R Z6578 u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4220,(R (R Z7482 u64 64) u128 128),(R u79 Z738 79)⟩,⟨Z1814,(R Z5127 u86 86),Z1814,Z1814⟩,⟨Z2581,(R Z5770 u106 106),Z2581,Z2581⟩,⟨(R Z3263 u95 95),Z6764,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3637,(R (R Z6981 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),Z4540,(R Z7674 u46 46),(R u68 Z1015 68)⟩,⟨Z2014,Z5306,Z2014,Z2014⟩,⟨(R u117 Z2742 117),Z6077,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,Z3806,(R Z7115 u47 47),Z281⟩,⟨(R u96 Z1228 96),(R (R Z4757 u78 78) u86 86),(R (R Z7826 u64 64) u128 128),(R u96 Z1228 96)⟩,⟨Z2189,(R (R Z5502 u27 27) u91 91),Z2189,Z2189⟩,⟨Z2897,Z6358,Z2897,Z2897⟩⟩,⟨⟨Z546,(R Z4027 u78 78),(R Z7339 u46 46),Z546⟩,⟨Z1568,(R Z4874 u78 78),Z1568,Z1568⟩,⟨Z2388,Z5679,Z2388,Z2388⟩,⟨Z3052,(R Z6658 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4329 u27 27) u91 91) u106 106),Z7517,(R Z780 u15 15)⟩,⟨(R u68 Z1851 68),(R (R Z5156 u86 86) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,(R Z5788 u106 106),Z2634,Z2634⟩,⟨Z3375,(R (R Z6805 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3684,(R (R Z7015 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1084,(R Z4574 u106 106),(R Z7723 u46 46),Z1084⟩,⟨Z2038,(R (R Z5443 u27 27) u91 91),Z2038,Z2038⟩,⟨(R u53 Z2759 53),Z6140,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3841,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u4 Z340 4)⟩,⟨(R u26 Z1296 26),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2228,Z5533,Z2228,Z2228⟩,⟨(R u57 Z2926 57),Z6422,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4132 u27 27) u86 86) u91 91),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u65 Z1694 65),(R Z4898 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2447 79),(R Z5715 u106 106),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3101 u128 128),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4359 u27 27) u91 91),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),(R Z5188 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2671,Z5814,Z2671,Z2671⟩,⟨Z3428,(R (R Z6852 u46 46) u95 95),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,(R Z6898 u47 47),(R u1 Z13 1)⟩,⟨(R Z942 u27 27),Z4409,(R (R Z7596 u64 64) u128 128),(R Z942 u27 27)⟩,⟨Z1959,Z5231,Z1959,Z1959⟩,⟨Z2704,Z5867,Z2704,Z2704⟩⟩,⟨⟨Z175,Z3733,(R Z7064 u46 46),Z175⟩,⟨Z1146,Z4668,(R Z7764 u46 46),Z1146⟩,⟨Z2068,(R (R (R Z5466 u27 27) u91 91) u106 106),Z2068,Z2068⟩,⟨(R u53 Z2821 53),Z6226,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,Z7197,(R u1 Z392 1)⟩,⟨Z1455,(R Z4840 u78 78),Z1455,Z1455⟩,⟨Z2254,Z5566,Z2254,Z2254⟩,⟨Z2946,Z6506,Z2946,Z2946⟩⟩,⟨⟨Z660,(R Z4187 u86 86),(R Z7453 u95 95),Z660⟩,⟨Z1787,(R (R (R Z5098 u27 27) u86 86) u91 91),Z1787,Z1787⟩,⟨(R Z2503 u128 128),Z5749,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3209,Z6738,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z6957,(R u65 Z31 65)⟩,⟨(R u4 Z986 4),Z4497,Z7641,(R u4 Z986 4)⟩,⟨Z1976,(R Z5275 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2726 53),(R Z6017 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z236,Z3780,Z7090,Z236⟩,⟨Z1186,Z4717,(R Z7799 u46 46),Z1186⟩,⟨(R u57 Z2093 57),(R (R Z5490 u27 27) u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2871,Z6306,Z2871,Z2871⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4003 u78 78),(R Z7283 u46 46),(R (R Z487 u78 78) u90 90)⟩,⟨(R u26 Z1505 26),(R (R Z4859 u78 78) u106 106),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2289 u106 106),Z5662,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3000 57),(R Z6614 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4238,(R (R Z7488 u64 64) u128 128),(R u79 Z746 79)⟩,⟨Z1818,(R Z5135 u86 86),Z1818,Z1818⟩,⟨Z2598,(R Z5776 u106 106),Z2598,Z2598⟩,⟨Z3325,Z6781,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,Z6990,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4553 u106 106),(R Z7683 u46 46),(R u53 Z1027 53)⟩,⟨Z2022,Z5312,Z2022,Z2022⟩,⟨(R u117 Z2747 117),(R Z6092 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3826,(R Z7125 u47 47),(R Z306 u15 15)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z4763 u78 78) u86 86),Z7835,(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2213,(R (R Z5506 u27 27) u91 91),Z2213,Z2213⟩,⟨(R Z2907 u128 128),Z6372,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4033 u78 78),(R Z7358 u46 46),(R u4 Z555 4)⟩,⟨(R u96 Z1644 96),(R Z4885 u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5693,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3074 u64 64),(R (R Z6670 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4334 u27 27) u91 91),(R (R Z7521 u64 64) u128 128),(R Z784 u32 32)⟩,⟨(R u68 Z1859 68),(R Z5162 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z5800,Z2649,Z2649⟩,⟨Z3385,Z6823,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3694,(R (R Z7021 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1092,(R Z4579 u106 106),(R (R (R Z7729 u46 46) u64 64) u128 128),Z1092⟩,⟨Z2047,(R (R Z5448 u27 27) u91 91),Z2047,Z2047⟩,⟨(R u53 Z2763 53),(R Z6153 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3860,Z7150,(R u4 Z347 4)⟩,⟨(R u26 Z1305 26),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2234,Z5539,Z2234,Z2234⟩,⟨(R u121 Z2930 121),(R Z6440 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4142 u86 86),(R Z7402 u95 95),(R u68 Z592 68)⟩,⟨Z1712,(R Z4902 u78 78),Z1712,Z1712⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5720,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z859,(R (R Z4366 u27 27) u91 91),(R (R Z7556 u64 64) u128 128),Z859⟩,⟨(R u117 Z1913 117),(R (R Z5208 u27 27) u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2678,Z5839,Z2678,Z2678⟩,⟨Z3451,Z6861,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,Z6910,(R u1 Z18 1)⟩,⟨(R Z964 u91 91),Z4418,(R (R Z7601 u46 46) u95 95),(R Z964 u91 91)⟩,⟨Z1964,Z5249,Z1964,Z1964⟩,⟨Z2709,Z5954,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z186 1),Z3739,Z7071,(R u1 Z186 1)⟩,⟨Z1158,Z4681,(R Z7771 u95 95),Z1158⟩,⟨Z2073,(R (R (R Z5470 u27 27) u91 91) u106 106),Z2073,Z2073⟩,⟨(R u117 Z2835 117),Z6238,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3963,Z7220,(R u65 Z421 65)⟩,⟨(R Z1470 u61 61),(R Z4845 u78 78),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2261,Z5574,Z2261,Z2261⟩,⟨(R u57 (R u26 Z2950 26) 57),(R (R Z6530 u64 64) u128 128),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨Z669,(R (R Z4195 u27 27) u91 91),(R (R Z7467 u64 64) u128 128),Z669⟩,⟨Z1796,(R Z5104 u86 86),Z1796,Z1796⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5755 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6744 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3596,(R Z6967 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),Z4503,(R Z7652 u95 95),(R u68 Z999 68)⟩,⟨Z2000,Z5281,Z2000,Z2000⟩,⟨(R u53 Z2732 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z248,Z3786,Z7095,Z248⟩,⟨Z1198,Z4726,(R (R Z7807 u64 64) u128 128),Z1198⟩,⟨(R u121 Z2125 121),(R (R Z5494 u27 27) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),Z6326,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4009 u78 78) u106 106),(R (R (R Z7291 u47 47) u64 64) u128 128),Z493⟩,⟨Z1509,(R (R Z4864 u78 78) u106 106),Z1509,Z1509⟩,⟨Z2293,(R Z5668 u106 106),Z2293,Z2293⟩,⟨(R u57 Z3011 57),Z6630,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4250,(R (R Z7500 u64 64) u128 128),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1828 4),(R Z5139 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2606,(R Z5780 u106 106),Z2606,Z2606⟩,⟨Z3341,(R Z6789 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3651,(R (R Z7000 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R Z4563 u106 106),(R Z7693 u46 46),(R u117 Z1062 117)⟩,⟨Z2027,(R (R Z5422 u27 27) u91 91),Z2027,Z2027⟩,⟨(R u117 Z2751 117),Z6102,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z317,Z3830,Z7132,Z317⟩,⟨(R u121 Z1279 121),(R (R Z4767 u78 78) u86 86),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 Z1279 121)⟩,⟨Z2219,(R Z5522 u106 106),Z2219,Z2219⟩,⟨(R Z2911 u128 128),Z6382,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4039 u78 78),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u4 Z563 4)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z4890 u78 78),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2433,Z5701,Z2433,Z2433⟩,⟨Z3087,(R Z6677 u47 47),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4346 u27 27) u91 91),(R Z7527 u46 46),(R u79 Z793 79)⟩,⟨(R u68 Z1864 68),(R Z5176 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2661,Z5806,Z2661,Z2661⟩,⟨Z3412,(R Z6835 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3710,(R (R Z7030 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1100,(R Z4586 u106 106),(R Z7735 u95 95),Z1100⟩,⟨Z2055,(R (R Z5452 u27 27) u91 91),Z2055,Z2055⟩,⟨(R u117 Z2784 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3866,(R Z7160 u47 47),(R u68 Z361 68)⟩,⟨(R u26 Z1313 26),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2238,(R Z5544 u106 106),Z2238,Z2238⟩,⟨(R u121 Z2934 121),Z6456,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u45 Z608 45),(R (R Z4151 u86 86) u106 106),(R (R Z7422 u64 64) u128 128),(R u45 Z608 45)⟩,⟨Z1735,(R (R Z5063 u86 86) u106 106),Z1735,Z1735⟩,⟨(R (R Z2479 u47 47) u64 64),Z5724,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6714,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u26 Z875 26),Z4374,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u26 Z875 26)⟩,⟨Z1937,(R (R Z5215 u27 27) u91 91),Z1937,Z1937⟩,⟨Z2684,Z5848,Z2684,Z2684⟩,⟨Z3470,(R Z6871 u47 47),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z6934,(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R Z4473 u106 106),(R (R Z7617 u64 64) u128 128),(R Z969 u91 91)⟩,⟨Z1968,Z5263,Z1968,Z1968⟩,⟨Z2715,Z5966,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z207 65),Z3759,Z7076,(R u65 Z207 65)⟩,⟨Z1174,Z4688,(R (R Z7783 u46 46) u95 95),Z1174⟩,⟨Z2079,(R (R Z5475 u27 27) u91 91),Z2079,Z2079⟩,⟨(R u117 Z2845 117),Z6270,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3982 u78 78),(R Z7244 u46 46),(R u65 Z428 65)⟩,⟨Z1479,(R Z4850 u78 78),Z1479,Z1479⟩,⟨Z2268,Z5583,Z2268,Z2268⟩,⟨(R u57 Z2954 57),Z6562,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4206,(R Z7475 u46 46),(R u79 Z732 79)⟩,⟨Z1803,(R Z5109 u86 86),Z1803,Z1803⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5759 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3258 u128 128),Z6759,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,Z6976,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4514 u106 106),Z7662,(R u68 Z1008 68)⟩,⟨Z2008,Z5296,Z2008,Z2008⟩,⟨(R u117 Z2738 117),Z6046,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3799,(R Z7109 u95 95),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1213 96),(R (R Z4751 u78 78) u86 86),(R (R Z7817 u64 64) u128 128),(R u96 Z1213 96)⟩,⟨(R Z2158 u46 46),(R (R Z5498 u27 27) u91 91),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2885 u64 64),(R (R Z6345 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z523,(R Z4021 u78 78),(R Z7304 u47 47),Z523⟩,⟨(R u26 Z1519 26),(R Z4870 u78 78),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z5675,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3028 121),(R (R Z6650 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z758,(R (R Z4322 u27 27) u91 91),(R Z7508 u46 46),Z758⟩,⟨(R u4 Z1836 4),(R (R Z5150 u86 86) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2610,(R Z5784 u106 106),Z2610,Z2610⟩,⟨Z3355,Z6798,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3677,Z7009,(R u4 Z148 4)⟩,⟨(R u117 Z1069 117),(R Z4567 u106 106),(R Z7703 u95 95),(R u117 Z1069 117)⟩,⟨Z2032,(R (R Z5427 u27 27) u91 91),Z2032,Z2032⟩,⟨(R u53 Z2755 53),Z6126,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z330,Z3835,(R Z7137 u95 95),Z330⟩,⟨(R u26 Z1290 26),(R Z4782 u78 78),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u26 Z1290 26)⟩,⟨Z2223,Z5528,Z2223,Z2223⟩,⟨(R u57 Z2918 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4047 u78 78),(R (R Z7387 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1659,(R Z4894 u78 78),Z1659,Z1659⟩,⟨(R u79 Z2437 79),(R Z5708 u106 106),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3094,(R (R Z6686 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z811,(R (R Z4352 u27 27) u91 91),(R Z7531 u95 95),Z811⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5182 u86 86),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2667,Z5810,Z2667,Z2667⟩,⟨Z3422,(R Z6844 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3716,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1130,Z4609,(R (R (R Z7740 u64 64) u95 95) u128 128),Z1130⟩,⟨Z2059,(R (R Z5457 u27 27) u91 91),Z2059,Z2059⟩,⟨(R u53 Z2807 53),Z6178,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3875,(R (R Z7167 u46 46) u47 47),(R u68 Z371 68)⟩,⟨(R u26 Z1410 26),(R Z4817 u78 78),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2242,(R Z5549 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2938 121),(R Z6482 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4165 u86 86),Z7439,(R u79 Z637 79)⟩,⟨Z1750,(R Z5072 u86 86),Z1750,Z1750⟩,⟨Z2485,Z5737,Z2485,Z2485⟩,⟨(R (R Z3183 u46 46) u61 61),Z6726,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4381 u106 106),(R Z7569 u95 95),(R Z913 u86 86)⟩,⟨(R Z1948 u46 46),(R (R Z5219 u27 27) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2693,Z5856,Z2693,Z2693⟩,⟨Z3498,(R (R Z6878 u46 46) u47 47),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3530,Z6889,(R u1 Z8 1)⟩,⟨(R Z938 u27 27),Z4400,Z7586,(R Z938 u27 27)⟩,⟨Z1954,(R Z5225 u106 106),Z1954,Z1954⟩,⟨Z2700,Z5864,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z172 68),Z3726,(R (R Z7052 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1140,Z4662,(R (R Z7758 u64 64) u128 128),Z1140⟩,⟨Z2065,(R (R Z5462 u27 27) u91 91),Z2065,Z2065⟩,⟨(R u53 Z2818 53),Z6214,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3880,(R (R Z7172 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1447,(R Z4824 u78 78),Z1447,Z1447⟩,⟨Z2248,Z5556,Z2248,Z2248⟩,⟨(R u121 Z2943 121),Z6494,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z655,(R Z4178 u86 86),(R Z7449 u46 46),Z655⟩,⟨(R Z1764 u106 106),(R (R (R Z5095 u27 27) u86 86) u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2495,Z5745,Z2495,Z2495⟩,⟨(R Z3206 u128 128),Z6734,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,Z6952,(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z4489,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z1973,(R Z5270 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2722 53),Z6002,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3775,Z7085,(R u65 Z219 65)⟩,⟨(R Z1180 u95 95),Z4702,(R (R Z7794 u47 47) u95 95),(R Z1180 u95 95)⟩,⟨(R u57 Z2086 57),(R (R Z5480 u27 27) u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2859,Z6294,Z2859,Z2859⟩⟩,⟨⟨Z453,(R Z3994 u78 78),(R Z7274 u46 46),Z453⟩,⟨Z1498,(R Z4856 u78 78),Z1498,Z1498⟩,⟨Z2278,Z5659,Z2278,Z2278⟩,⟨(R u121 Z2977 121),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4228,(R (R Z7483 u46 46) u47 47),(R u79 Z740 79)⟩,⟨Z1815,(R Z5129 u86 86),Z1815,Z1815⟩,⟨Z2582,(R Z5772 u106 106),Z2582,Z2582⟩,⟨Z3317,Z6769,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3639,Z6985,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),Z4546,(R (R Z7677 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z2016,Z5308,Z2016,Z2016⟩,⟨(R u117 Z2743 117),Z6078,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3808,(R (R Z7117 u64 64) u128 128),(R Z302 u15 15)⟩,⟨(R Z1231 u86 86),(R (R (R Z4758 u78 78) u86 86) u106 106),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z1231 u86 86)⟩,⟨Z2198,(R (R Z5503 u27 27) u91 91),Z2198,Z2198⟩,⟨Z2901,Z6362,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z548 4),(R Z4028 u78 78),(R (R Z7342 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z4875 u78 78),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2395 u106 106) u109 109),Z5687,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3062,(R Z6662 u47 47),Z3062,Z3062⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R (R Z4330 u27 27) u91 91) u106 106),(R Z7518 u46 46),(R (R Z781 u15 15) u32 32)⟩,⟨(R u68 Z1853 68),(R Z5158 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,Z5796,Z2635,Z2635⟩,⟨Z3380,Z6812,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3689,Z7017,(R u4 Z153 4)⟩,⟨Z1087,(R Z4576 u106 106),(R (R Z7726 u64 64) u128 128),Z1087⟩,⟨Z2040,(R (R (R Z5444 u27 27) u91 91) u106 106),Z2040,Z2040⟩,⟨(R u53 Z2760 53),Z6142,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3854,Z7147,(R u4 Z341 4)⟩,⟨(R u26 Z1299 26),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2230,Z5535,Z2230,Z2230⟩,⟨(R u57 Z2927 57),Z6425,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4133 u86 86),(R (R Z7397 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u65 Z1698 65),(R Z4899 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2448 u109 109),(R Z5716 u106 106),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3102,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4361 u27 27) u91 91),(R Z7542 u46 46),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),(R Z5189 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2672,Z5815,Z2672,Z2672⟩,⟨Z3430,(R Z6854 u95 95),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,Z6899,(R u1 Z14 1)⟩,⟨Z947,Z4410,(R Z7597 u95 95),Z947⟩,⟨Z1961,Z5232,Z1961,Z1961⟩,⟨Z2705,Z5868,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z176 1),Z3735,(R Z7065 u47 47),(R u1 Z176 1)⟩,⟨Z1151,Z4670,(R (R (R Z7765 u46 46) u64 64) u128 128),Z1151⟩,⟨Z2070,(R (R (R Z5467 u27 27) u91 91) u106 106),Z2070,Z2070⟩,⟨(R u53 Z2822 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R Z7198 u46 46),(R u1 Z398 1)⟩,⟨Z1459,(R Z4842 u78 78),Z1459,Z1459⟩,⟨Z2255,Z5568,Z2255,Z2255⟩,⟨(R u57 Z2947 57),Z6510,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,(R Z4188 u86 86),(R (R Z7457 u46 46) u95 95),Z663⟩,⟨Z1788,(R (R (R Z5100 u27 27) u86 86) u91 91),Z1788,Z1788⟩,⟨(R Z2504 u128 128),Z5751,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3211,(R Z6739 u95 95),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R (R Z6958 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),Z4498,(R (R Z7642 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1977,(R Z5276 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2728 53),(R Z6018 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z237,Z3782,(R Z7091 u46 46),Z237⟩,⟨Z1189,Z4718,Z7803,Z1189⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z5491 u27 27) u91 91),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z2875,Z6310,Z2875,Z2875⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4004 u78 78),(R (R Z7286 u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨(R u26 Z1506 26),(R (R Z4861 u78 78) u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2290 u106 106),(R Z5663 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3001 57),Z6622,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4242,(R Z7492 u95 95),(R u79 Z749 79)⟩,⟨(R u4 Z1822 4),(R Z5136 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2599,(R Z5777 u106 106),Z2599,Z2599⟩,⟨Z3331,Z6783,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3645,(R (R Z6991 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4554 u106 106),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u53 Z1032 53)⟩,⟨Z2024,(R (R Z5419 u27 27) u91 91),Z2024,Z2024⟩,⟨(R u117 Z2748 117),Z6094,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z310,Z3827,(R (R Z7127 u64 64) u128 128),Z310⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z4764 u78 78) u86 86),(R (R Z7836 u64 64) u128 128),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2215 u47 47),(R (R Z5507 u27 27) u91 91),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2908,Z6374,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z557 4),(R Z4034 u78 78),(R Z7359 u47 47),(R u4 Z557 4)⟩,⟨(R u96 Z1646 96),(R Z4887 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5695,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3075 u64 64),(R (R Z6672 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4335 u27 27) u91 91),(R Z7522 u95 95),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1860 68),(R Z5163 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2658,Z5802,Z2658,Z2658⟩,⟨Z3386,(R Z6825 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3696,(R Z7023 u46 46),(R u68 Z160 68)⟩,⟨Z1093,(R Z4582 u106 106),(R Z7730 u47 47),Z1093⟩,⟨Z2050,(R (R Z5449 u27 27) u91 91),Z2050,Z2050⟩,⟨(R u117 Z2780 117),(R Z6158 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3861,(R (R Z7151 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u26 Z1308 26),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2235,Z5540,Z2235,Z2235⟩,⟨(R u121 Z2931 121),Z6442,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z595,(R Z4146 u86 86),(R Z7408 u47 47),Z595⟩,⟨Z1723,(R Z4903 u78 78),Z1723,Z1723⟩,⟨(R (R Z2476 u46 46) u47 47),Z5721,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z864,(R (R Z4367 u27 27) u91 91),(R (R Z7560 u64 64) u128 128),Z864⟩,⟨Z1924,(R (R Z5211 u27 27) u91 91),Z1924,Z1924⟩,⟨Z2679,Z5842,Z2679,Z2679⟩,⟨Z3456,(R (R Z6862 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R (R Z6916 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z966,Z4419,(R Z7603 u95 95),Z966⟩,⟨Z1965,Z5251,Z1965,Z1965⟩,⟨Z2710,Z5957,Z2710,Z2710⟩⟩,⟨⟨(R u1 Z187 1),Z3741,Z7072,(R u1 Z187 1)⟩,⟨Z1161,Z4682,(R (R Z7772 u46 46) u95 95),Z1161⟩,⟨Z2076,(R (R (R Z5471 u27 27) u91 91) u106 106),Z2076,Z2076⟩,⟨(R u117 Z2836 117),Z6250,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3977 u78 78) u86 86),(R (R Z7226 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R Z1471 u61 61),(R Z4847 u78 78),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2264,Z5575,Z2264,Z2264⟩,⟨(R u57 Z2951 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4196 u27 27) u91 91),Z7468,(R Z675 u46 46)⟩,⟨Z1797,(R (R Z5105 u86 86) u106 106),Z1797,Z1797⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5756 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6745 u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3606,(R Z6968 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),Z4506,(R (R Z7656 u46 46) u95 95),(R u68 Z1002 68)⟩,⟨(R Z2001 u47 47),Z5282,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2735 53),(R (R Z6028 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z249,Z3787,(R Z7098 u95 95),Z249⟩,⟨(R Z1203 u32 32),Z4729,Z7810,(R Z1203 u32 32)⟩,⟨Z2145,(R (R Z5495 u27 27) u91 91),Z2145,Z2145⟩,⟨Z2882,Z6330,Z2882,Z2882⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4010 u78 78) u106 106),(R (R Z7292 u64 64) u128 128),(R (R Z514 u15 15) u27 27)⟩,⟨Z1510,(R (R Z4865 u78 78) u106 106),Z1510,Z1510⟩,⟨(R Z2294 u106 106),(R Z5669 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3013 57),Z6634,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R (R Z4313 u27 27) u91 91),Z7501,(R (R u79 Z755 79) u95 95)⟩,⟨(R u4 Z1831 4),(R Z5145 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,(R Z5781 u106 106),Z2607,Z2607⟩,⟨Z3351,(R Z6790 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3671,(R (R Z7005 u46 46) u95 95),(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),(R Z4564 u106 106),(R (R Z7696 u64 64) u128 128),(R u117 Z1064 117)⟩,⟨Z2028,(R (R Z5424 u27 27) u91 91),Z2028,Z2028⟩,⟨(R u117 Z2752 117),Z6106,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3831,(R Z7133 u46 46),(R u79 Z321 79)⟩,⟨(R u121 Z1280 121),(R (R (R Z4769 u27 27) u78 78) u91 91),(R (R Z7842 u64 64) u128 128),(R u121 Z1280 121)⟩,⟨Z2220,Z5523,Z2220,Z2220⟩,⟨(R u57 Z2914 57),(R Z6386 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4042 u78 78),(R Z7373 u46 46),(R u4 Z564 4)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z4891 u78 78),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u79 Z2434 79),Z5703,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3088,(R Z6678 u47 47),Z3088,Z3088⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4348 u27 27) u91 91),(R Z7528 u47 47),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1865,(R Z5177 u86 86),Z1865,Z1865⟩,⟨Z2663,Z5807,Z2663,Z2663⟩,⟨Z3413,(R Z6836 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3712,(R (R Z7031 u46 46) u47 47),(R u68 Z164 68)⟩,⟨Z1101,Z4595,(R Z7736 u95 95),Z1101⟩,⟨Z2056,(R (R Z5453 u27 27) u91 91),Z2056,Z2056⟩,⟨(R u117 Z2785 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3868,(R (R Z7162 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u26 Z1314 26),(R Z4814 u78 78),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2239,(R Z5545 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2935 121),Z6469,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4161 u86 86),Z7428,(R u45 Z609 45)⟩,⟨Z1736,(R Z5064 u86 86),Z1736,Z1736⟩,⟨Z2481,Z5732,Z2481,Z2481⟩,⟨(R (R Z3180 u61 61) u64 64),Z6716,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u26 Z879 26),Z4375,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u26 Z879 26)⟩,⟨Z1943,(R (R Z5216 u27 27) u91 91),Z1943,Z1943⟩,⟨Z2690,Z5851,Z2690,Z2690⟩,⟨Z3471,(R (R Z6873 u64 64) u128 128),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z6940,(R u65 Z24 65)⟩,⟨Z970,(R Z4474 u106 106),(R (R Z7622 u64 64) u128 128),Z970⟩,⟨Z1969,Z5264,Z1969,Z1969⟩,⟨Z2716,Z5970,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z208 65),Z3760,Z7077,(R u65 Z208 65)⟩,⟨(R Z1176 u95 95),Z4690,(R (R (R Z7786 u64 64) u95 95) u128 128),(R Z1176 u95 95)⟩,⟨Z2080,(R (R Z5476 u27 27) u91 91),Z2080,Z2080⟩,⟨(R u117 Z2846 117),Z6274,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3984 u78 78),(R (R Z7247 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1481,(R Z4852 u78 78),Z1481,Z1481⟩,⟨Z2273,Z5585,Z2273,Z2273⟩,⟨(R u57 (R u26 Z2955 26) 57),(R (R Z6565 u64 64) u128 128),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4213 u106 106),(R Z7476 u47 47),(R u79 Z733 79)⟩,⟨Z1805,(R Z5111 u86 86),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5760 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6760 u46 46),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3632,(R Z6978 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4515 u106 106),(R Z7663 u46 46),(R u68 Z1010 68)⟩,⟨Z2010,Z5302,Z2010,Z2010⟩,⟨(R u117 Z2739 117),Z6050,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3800,Z7111,(R Z277 u86 86)⟩,⟨(R u96 Z1216 96),(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),Z7821,(R u96 Z1216 96)⟩,⟨(R Z2159 u46 46),(R (R Z5499 u27 27) u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2891,(R (R Z6346 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z526 79),(R Z4022 u78 78),(R (R Z7306 u64 64) u128 128),(R u79 Z526 79)⟩,⟨Z1520,(R Z4871 u78 78),Z1520,Z1520⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z5676,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3036 121),(R (R Z6652 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z771,(R (R Z4325 u27 27) u91 91),(R Z7509 u47 47),Z771⟩,⟨(R u4 Z1837 4),(R (R Z5153 u86 86) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,(R Z5785 u106 106),Z2611,Z2611⟩,⟨Z3357,Z6800,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3680,Z7010,(R u4 Z149 4)⟩,⟨(R Z1070 u86 86),(R Z4570 u106 106),(R (R (R Z7704 u64 64) u95 95) u128 128),(R Z1070 u86 86)⟩,⟨Z2033,(R (R Z5428 u27 27) u91 91),Z2033,Z2033⟩,⟨(R u53 Z2756 53),Z6129,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z334,Z3837,(R (R Z7141 u46 46) u95 95),Z334⟩,⟨(R u26 Z1291 26),(R (R (R Z4799 u27 27) u78 78) u91 91),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u26 Z1291 26)⟩,⟨Z2224,Z5529,Z2224,Z2224⟩,⟨(R u57 Z2920 57),(R (R Z6400 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4122 u86 86),(R (R Z7391 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),(R Z4895 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,(R Z5710 u106 106),Z2444,Z2444⟩,⟨Z3098,(R (R Z6688 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4353 u27 27) u91 91),(R Z7533 u95 95),(R u1 Z814 1)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5183 u86 86),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2668,Z5811,Z2668,Z2668⟩,⟨Z3424,(R Z6845 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3719,(R (R Z7036 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1132,Z4611,Z7746,Z1132⟩,⟨Z2060,(R (R Z5458 u27 27) u91 91),Z2060,Z2060⟩,⟨(R u53 Z2808 53),Z6182,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3876,(R Z7168 u46 46),(R u68 Z372 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4819 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2243,(R Z5550 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2939 121),(R Z6484 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4166 u86 86),(R Z7440 u46 46),(R u79 Z639 79)⟩,⟨(R Z1760 u106 106),(R (R (R Z5088 u27 27) u86 86) u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2487,Z5740,Z2487,Z2487⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6727 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4382 u106 106),(R Z7574 u46 46),(R Z914 u90 90)⟩,⟨(R Z1949 u46 46),(R (R Z5220 u27 27) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2694,Z5859,Z2694,Z2694⟩,⟨Z3501,(R Z6879 u46 46),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37106 ok37106)
