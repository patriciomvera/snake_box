import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22239 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483338298) (lf 90117) (lf 90117)) (node (lf 26941189316623) (lf 139654083887216) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 1153022669609173012) (lf 119311441649815) (lf 119311441649815)) (lf 3227913)) (node (node (lf 1384593) (lf 1144046255808168048) (lf 1384593) (lf 1384593)) (node (lf 11511308765289616048152) (lf 846759199962005526) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139652943790238) (lf 1153018272636338212) (lf 139652943790238) (lf 139652943790238)) (lf 3277113)) (node (node (lf 10256632912558071889926) (lf 426028) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 918844288368394372) (lf 1022425978875985968) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927727) (lf 8191345269503022563398) (lf 7449927727) (lf 7449927727)) (lf 3457393)) (node (node (lf 14966579351) (lf 139646433280052) (lf 14966579351) (lf 14966579351)) (node (lf 52232104501263) (lf 1044917586317459468) (lf 52232104501263) (lf 52232104501263)) (lf 16712130743) (lf 1105964))) (node (node (node (lf 1138823) (lf 1135019265209892940) (lf 1138823) (lf 1138823)) (node (lf 16174686383) (lf 1022413881831981068) (lf 16174686383) (lf 16174686383)) (node (lf 14564384969) (lf 6936804516513626652694) (lf 14564384969) (lf 14564384969)) (lf 3178773)) (node (node (lf 13624270987) (lf 918829992099020846) (lf 13624270987) (lf 13624270987)) (node (lf 68723570860085) (lf 127558583795738) (lf 68723570860085) (lf 68723570860085)) (node (lf 136905372803273) (lf 1153024869840420902) (lf 136905372803273) (lf 136905372803273)) (lf 3260743)) (node (node (lf 3825475609) (lf 1144034160575987756) (lf 3825475609) (lf 3825475609)) (node (lf 5973286983) (lf 1022431476971077688) (lf 5973286983) (lf 5973286983)) (lf 141303419117745) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 12483084346) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 131955422724240) (lf 1153018271025725452) (lf 131955422724240) (lf 131955422724240)) (lf 9187586568371679461560) (lf 95666571952174))) (node (node (node (lf 1155205) (lf 139647037456462) (lf 1155205) (lf 1155205)) (node (lf 33538930286613) (lf 1022424877082640398) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675210) (lf 8191201130125690634266) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277089)) (node (node (lf 783705509597364358) (lf 918836589168787514) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 2089119) (lf 17181728800) (lf 2089119) (lf 2089119)) (node (lf 1941731) (lf 1153040263674527792) (lf 1941731) (lf 1941731)) (lf 3277145)) (node (node (lf 12550660251) (lf 9297996778346138517550) (lf 12550660251) (lf 12550660251)) (node (lf 6107553867) (lf 127558584074300) (lf 6107553867) (lf 6107553867)) (lf 2007219) (lf 95668115922990)) (node (node (lf 819750800901554310) (lf 14630469710) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14161584277) (lf 1153003977508569102) (lf 14161584277) (lf 14161584277)) (lf 9445872513900345131196) (lf 8926117940))) (node (node (node (lf 335877) (lf 16912539772) (lf 335877) (lf 335877)) (node (lf 135802102669463) (lf 846758100450377748) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353229) (lf 936856480001851424) (lf 16980353229) (lf 16980353229)) (lf 3440943)) (node (node (lf 10403094675) (lf 1080983767940464730) (lf 10403094675) (lf 10403094675)) (node (lf 17248526521) (lf 1022413883576811558) (lf 17248526521) (lf 17248526521)) (node (lf 8389501029) (lf 8191291220809935880252) (lf 8389501029) (lf 8389501029)) (lf 3539301)) (node (node (lf 14832607381) (lf 1080966172666970164) (lf 14832607381) (lf 14832607381)) (node (lf 112713566560397) (lf 1022438075651555408) (lf 112713566560397) (lf 112713566560397)) (lf 16980582645) (lf 10604290150)) (node (node (lf 15637815465) (lf 14630551642) (lf 15637815465) (lf 15637815465)) (node (lf 1761367) (lf 1153035863346249742) (lf 1761367) (lf 1761367)) (lf 141304224751857) (lf 837769595174993974)))) (node (node (node (node (lf 155655) (lf 102263641915450) (lf 155655) (lf 155655)) (node (lf 11879702695) (lf 139646433280100) (lf 11879702695) (lf 11879702695)) (node (lf 135804116066455) (lf 1153030366190682132) (lf 135804116066455) (lf 135804116066455)) (lf 3178765)) (node (node (lf 1646761) (lf 1144052852743716988) (lf 1646761) (lf 1646761)) (node (lf 1116994424628641944) (lf 1022431474689376278) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 843875) (lf 7674692301558441803812) (lf 843875) (lf 843875)) (lf 3440955)) (node (node (lf 6715326495144419672198) (lf 139646432870444) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 56630687948871) (lf 1022435874480783408) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114734831) (lf 8191345275000580702288) (lf 17114734831) (lf 17114734831)) (lf 3424627)) (node (node (lf 19327623192) (lf 12214632502) (lf 19327623192) (lf 19327623192)) (node (lf 62127843434573) (lf 936825693675978764) (lf 62127843434573) (lf 62127843434573)) (lf 2039929) (lf 131950321729580))) (node (node (node (lf 1204363) (lf 119855827861582) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 1022424876948422668) (lf 1466419) (lf 1466419)) (node (lf 136903762043033) (lf 8191201127926667378710) (lf 136903762043033) (lf 136903762043033)) (lf 3293461)) (node (node (lf 1207006482449645572) (lf 11678236718) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16980091067) (lf 124805710135328) (lf 16980091067) (lf 16980091067)) (node (lf 131957033337000) (lf 6936804530807277813808) (lf 131957033337000) (lf 131957033337000)) (lf 3440975)) (node (node (lf 12416393367) (lf 16912449580) (lf 12416393367) (lf 12416393367)) (node (lf 13490512069) (lf 140752723574840) (lf 13490512069) (lf 13490512069)) (lf 9445818464107209818288) (lf 3359103)) (node (node (lf 11074289796) (lf 139650460008506) (lf 11074289796) (lf 11074289796)) (node (lf 5839151123) (lf 8191201122429109239820) (lf 5839151123) (lf 5839151123)) (lf 1040507) (lf 95666437914670))) (node (node (node (lf 1105927) (lf 117656670486614) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 1022438071222370318) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956382669815962) (lf 1153042461221421082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260709)) (node (node (lf 11879456911) (lf 1080966175754420282) (lf 11879456911) (lf 11879456911)) (node (lf 17114292383) (lf 1022413883442593828) (lf 17114292383) (lf 17114292383)) (node (lf 1958115) (lf 140753059053616) (lf 1958115) (lf 1958115)) (lf 3440987)) (node (node (lf 12550627467) (lf 1144009971320078382) (lf 12550627467) (lf 12550627467)) (node (lf 14698504331) (lf 1022425980218163268) (lf 14698504331) (lf 14698504331)) (lf 2056419) (lf 100066162434102)) (node (node (lf 3825541159) (lf 835662) (lf 3825541159) (lf 3825541159)) (node (lf 16443449541) (lf 7305658328797149446158) (lf 16443449541) (lf 16443449541)) (lf 2089087) (lf 425991))) (node (node (node (lf 598057) (lf 6845923335) (lf 598057) (lf 598057)) (node (lf 16577388695) (lf 936830092997951508) (lf 16577388695) (lf 16577388695)) (node (lf 1826911) (lf 990906273405468704) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 14161207443) (lf 16107421808) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 1022424878693253158) (lf 1597507) (lf 1597507)) (node (lf 8389500973) (lf 8191345264005464424508) (lf 8389500973) (lf 8389500973)) (lf 3457383)) (node (node (lf 120958896783508) (lf 119852807864372) (lf 120958896783508) (lf 120958896783508)) (node (lf 121509793800333) (lf 127558584336476) (lf 121509793800333) (lf 121509793800333)) (lf 8523817079) (lf 136350046134392)) (node (node (lf 3959808043) (lf 139652607492186) (lf 3959808043) (lf 3959808043)) (node (lf 48934106488855) (lf 1153043559927758862) (lf 48934106488855) (lf 48934106488855)) (lf 1157564759124410608) (lf 963870384741597238)))) (node (node (node (node (lf 286731) (lf 1135009369739460666) (lf 286731) (lf 286731)) (node (lf 8781442908838841073806) (lf 138001326563388) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076770979996205891734) (lf 1153006177068728342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293453)) (node (node (lf 1812045835) (lf 102265185058860) (lf 1812045835) (lf 1812045835)) (node (lf 11585104750433446215706) (lf 1022407285701640218) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1859747) (lf 7674728330355460833316) (lf 1859747) (lf 1859747)) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 1144016568389681196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 98531217821735768159698950) (lf 140752723509296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856716849) (lf 140753059414108) (lf 62129856716849) (lf 62129856716849)) (lf 3408249)) (node (node (lf 1335331) (lf 139650191573046) (lf 1335331) (lf 1335331)) (node (lf 12396716465226540220488) (lf 7674584201973245181964) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 136905641238713) (lf 139646903238700))) (node (node (node (lf 1597587) (lf 9060515918) (lf 1597587) (lf 1597587)) (node (lf 12550856883) (lf 1022438071088152588) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1153030366324899862) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 13758505101) (lf 102265185058868) (lf 13758505101) (lf 13758505101)) (node (lf 1532079) (lf 124807186710560) (lf 1532079) (lf 1532079)) (node (lf 909421) (lf 1044938479454617648) (lf 909421) (lf 909421)) (lf 3211601)) (node (node (lf 14564139161) (lf 1144050653250650156) (lf 14564139161) (lf 14564139161)) (node (lf 14027399365) (lf 936852083230507068) (lf 14027399365) (lf 14027399365)) (lf 958547) (lf 3473791)) (node (node (lf 88858040197222780681601030) (lf 13691027532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728659) (lf 1153030365653811212) (lf 1728659) (lf 1728659)) (lf 2089211) (lf 1116988374025961518))) (node (node (node (lf 581639) (lf 1089636) (lf 581639) (lf 581639)) (node (lf 31339772698647) (lf 140754333843470) (lf 31339772698647) (lf 31339772698647)) (node (lf 191323345494106) (lf 127555160375328) (lf 191323345494106) (lf 191323345494106)) (lf 3227943)) (node (node (lf 14027202705) (lf 1135019266887614540) (lf 14027202705) (lf 14027202705)) (node (lf 17114194079) (lf 1022424878559035428) (lf 17114194079) (lf 17114194079)) (node (lf 2056395) (lf 8117504242315940200504) (lf 2056395) (lf 2056395)) (lf 3342685)) (node (node (lf 10403094669) (lf 131953073193006) (lf 10403094669) (lf 10403094669)) (node (lf 51132458688525) (lf 1022439174357893188) (lf 51132458688525) (lf 51132458688525)) (lf 9224480056518695862450) (lf 10604306510)) (node (node (lf 11342766245) (lf 17046683726) (lf 11342766245) (lf 11342766245)) (node (lf 16443482261) (lf 6936804512115580141582) (lf 16443482261) (lf 16443482261)) (lf 1720444884832075870) (lf 8926314548))) (node (node (node (lf 1253511) (lf 138547391594596) (lf 1253511) (lf 1253511)) (node (lf 31339772813353) (lf 140752723279892) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364418639) (lf 17181769760) (lf 69825364418639) (lf 69825364418639)) (lf 3375413)) (node (node (lf 1220629) (lf 139648580960356) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 1022435873809694758) (lf 13624713411) (lf 13624713411)) (node (lf 16980484301) (lf 1153030369411907652) (lf 16980484301) (lf 16980484301)) (lf 3441003)) (node (node (lf 87421577519247) (lf 14630469684) (lf 87421577519247) (lf 87421577519247)) (node (lf 8707854109071898132620) (lf 17181769955) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523800679) (lf 95666437472300)) (node (node (lf 26941055082509) (lf 16643981412) (lf 26941055082509) (lf 26941055082509)) (node (lf 65427317907479) (lf 1153003977911222292) (lf 65427317907479) (lf 65427317907479)) (lf 3260675) (lf 100064618659894)))) (node (node (node (node (lf 1138821) (lf 13691297868) (lf 1138821) (lf 1138821)) (node (lf 62125695672361) (lf 1022401787203895308) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882121) (lf 6936714444521079078934) (lf 66526426882121) (lf 66526426882121)) (lf 3244303)) (node (node (lf 10403029131) (lf 1294380) (lf 10403029131) (lf 10403029131)) (node (lf 12550824091) (lf 1022420479841370138) (lf 12550824091) (lf 12550824091)) (node (lf 107598678076771388835266596) (lf 1153018272770555942) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293509)) (node (node (lf 5972893719) (lf 139646433083436) (lf 5972893719) (lf 5972893719)) (node (lf 117661167575174) (lf 1022420481854636088) (lf 117661167575174) (lf 117661167575174)) (lf 13577312605488510795824) (lf 3187075)) (node (node (lf 12013854883) (lf 117660227125306) (lf 12013854883) (lf 12013854883)) (node (lf 131955422757064) (lf 6789194529629104635916) (lf 131955422757064) (lf 131955422757064)) (lf 136904835801273) (lf 819750798753185838))) (node (node (node (lf 106501) (lf 131950455947342) (lf 106501) (lf 106501)) (node (lf 12550824083) (lf 1022399588314824718) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961290) (lf 140753058840598) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244315)) (node (node (lf 1216014781350232070) (lf 138549069316148) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1499295) (lf 124809065988128) (lf 1499295) (lf 1499295)) (node (lf 909355) (lf 1044943977012838448) (lf 909355) (lf 909355)) (lf 3424599)) (node (node (lf 1270064576834265106) (lf 6863008546213539004462) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 15638077641) (lf 990895278759051324) (lf 15638077641) (lf 15638077641)) (lf 111830139851395718072385586) (lf 139646903238663)) (node (node (lf 6715398561535624495238) (lf 139651667968076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832836819) (lf 1153042460281896972) (lf 14832836819) (lf 14832836819)) (lf 14020088513050675347548) (lf 1144009971924451374))) (node (node (node (lf 1630343) (lf 1106022) (lf 1630343) (lf 1630343)) (node (lf 101717107957911) (lf 1022407285298987028) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810651) (lf 140749836845088) (lf 1810651) (lf 1810651)) (lf 3457325)) (node (node (lf 1812111379) (lf 139648580960334) (lf 1812111379) (lf 1812111379)) (node (lf 1515697) (lf 1022435873675477028) (lf 1515697) (lf 1515697)) (node (lf 7584194661) (lf 8191237177614407335996) (lf 7584194661) (lf 7584194661)) (lf 3375461)) (node (node (lf 14832328845) (lf 9372080992216517935150) (lf 14832328845) (lf 14832328845)) (node (lf 59929625468997) (lf 1022435875957178438) (lf 59929625468997) (lf 59929625468997)) (lf 8121131061) (lf 1294469)) (node (node (lf 11879653541) (lf 14362116182) (lf 11879653541) (lf 11879653541)) (node (lf 1098999269854691476) (lf 1153029266276384782) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 17249067261) (lf 136348368306228))) (node (node (node (lf 1253509) (lf 139646903238758) (lf 1253509) (lf 1253509)) (node (lf 66524279119897) (lf 1022407285433204758) (lf 66524279119897) (lf 66524279119897)) (node (lf 140202699579551) (lf 6936768495413189017636) (lf 140202699579551) (lf 140202699579551)) (lf 3424567)) (node (node (lf 10268876947) (lf 11677319212) (lf 10268876947) (lf 10268876947)) (node (lf 55530505183301) (lf 1022418282294476848) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584211023) (lf 140753059217476) (lf 7584211023) (lf 7584211023)) (lf 3285391)) (node (node (lf 122606218076303) (lf 16643981364) (lf 122606218076303) (lf 122606218076303)) (node (lf 52232238784583) (lf 6493920523659648335884) (lf 52232238784583) (lf 52232238784583)) (lf 7986798647) (lf 100064618266668)) (node (node (lf 90673421238057828838834188) (lf 16912449638) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311441748119) (lf 1044925283435839508) (lf 119311441748119) (lf 119311441748119)) (lf 3547567) (lf 1135007170716205110))))) (node (node (node (node (node (lf 155653) (lf 12483354682) (lf 155653) (lf 155653)) (node (lf 25841409253391) (lf 138555109113976) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415255) (lf 1153024868632461332) (lf 135804250415255) (lf 135804250415255)) (lf 3260681)) (node (node (lf 1646737) (lf 1135043454465704056) (lf 1646737) (lf 1646737)) (node (lf 16711622839) (lf 1022420479572934678) (lf 16711622839) (lf 16711622839)) (node (lf 139652943757470) (lf 6936804524210208047140) (lf 139652943757470) (lf 139652943757470)) (lf 3309881)) (node (node (lf 10256777027746147745798) (lf 6711312428) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1630279) (lf 936845486160740400) (lf 1630279) (lf 1630279)) (node (lf 8523735119) (lf 1153042464174211142) (lf 8523735119) (lf 8523735119)) (lf 3482023)) (node (node (lf 14966579343) (lf 1144050653250650164) (lf 14966579343) (lf 14966579343)) (node (lf 100949364644900102929465414) (lf 1153003977374351372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114783959) (lf 8926298156))) (node (node (node (lf 1204359) (lf 117656670355534) (lf 1204359) (lf 1204359)) (node (lf 16174686377) (lf 1022418279878557708) (lf 16174686377) (lf 16174686377)) (node (lf 16711885015) (lf 7674674279463350894614) (lf 16711885015) (lf 16711885015)) (lf 3195157)) (node (node (lf 7453250302387237781643) (lf 95668115456046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723570860077) (lf 140752723329050) (lf 68723570860077) (lf 68723570860077)) (node (lf 136905372803241) (lf 1153030367398641702) (lf 136905372803241) (lf 136905372803241)) (lf 3342663)) (node (node (lf 5972959257) (lf 819244) (lf 5972959257) (lf 5972959257)) (node (lf 5436416069) (lf 1022435875017654328) (lf 5436416069) (lf 5436416069)) (lf 9445818464107210014928) (lf 3441021)) (node (node (lf 88255274414891845003001860) (lf 131953878499386) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1080978823225868432) (lf 6936804511016068513804) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 9445854497302006923448) (lf 981880385204600878))) (node (node (node (lf 1220741) (lf 981902375437156438) (lf 1220741) (lf 1220741)) (node (lf 31339638464533) (lf 1022425976594284558) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 1153024869035114522) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293473)) (node (node (lf 783713206245908614) (lf 102265185222714) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12550856879) (lf 17181925408) (lf 12550856879) (lf 12550856879)) (node (lf 2056429) (lf 8191345257408394657840) (lf 2056429) (lf 2056429)) (lf 3293529)) (node (node (lf 14698143899) (lf 9371783754641110941742) (lf 14698143899) (lf 14698143899)) (node (lf 14698520779) (lf 140750105632828) (lf 14698520779) (lf 14698520779)) (lf 2023651) (lf 10604290100)) (node (node (lf 1384489) (lf 1080983764853276750) (lf 1384489) (lf 1384489)) (node (lf 14832836805) (lf 1153006176531857422) (lf 14832836805) (lf 14832836805)) (lf 9445872513900345000124) (lf 9060335668))) (node (node (node (lf 598021) (lf 17046741118) (lf 598021) (lf 598021)) (node (lf 12282388631) (lf 1022420479438716948) (lf 12282388631) (lf 12282388631)) (node (lf 1810637) (lf 140750642249760) (lf 1810637) (lf 1810637)) (lf 3457327)) (node (node (lf 12013707411) (lf 1144034162723766362) (lf 12013707411) (lf 12013707411)) (node (lf 17248526513) (lf 1022418281623388198) (lf 17248526513) (lf 17248526513)) (node (lf 7315693645) (lf 1153035866433257532) (lf 7315693645) (lf 7315693645)) (lf 3359079)) (node (node (lf 14832607373) (lf 1144016568389681204) (lf 14832607373) (lf 14832607373)) (node (lf 121510062301381) (lf 127558584238160) (lf 121510062301381) (lf 121510062301381)) (lf 2040053) (lf 10604306534)) (node (node (lf 15637881001) (lf 131956025983066) (lf 15637881001) (lf 15637881001)) (node (lf 48934106587159) (lf 1153040261392826382) (lf 48934106587159) (lf 48934106587159)) (lf 17249050873) (lf 837769595309211702)))) (node (node (node (node (lf 286727) (lf 1080966174076698682) (lf 286727) (lf 286727)) (node (lf 97318524477583) (lf 1144050653250650212) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061571270) (lf 1153035863748902932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195149)) (node (node (lf 7379454317793767374980) (lf 1144052852877934716) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1531963) (lf 1022435872735952918) (lf 1531963) (lf 1531963)) (node (lf 811075) (lf 8117414159328276348964) (lf 811075) (lf 811075)) (lf 3473723)) (node (node (lf 7895918115861830975622) (lf 12214255660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 98530627489893313900199942) (lf 1022438073504071728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194287) (lf 1153042464845299792) (lf 16175194287) (lf 16175194287)) (lf 3473779)) (node (node (lf 2359329) (lf 131953610063926) (lf 2359329) (lf 2359329)) (node (lf 62127843434569) (lf 140746883858444) (lf 62127843434569) (lf 62127843434569)) (lf 1693419988264583256) (lf 136348368306220))) (node (node (node (lf 1335435) (lf 1089614) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 1022425976460066828) (lf 3691421747) (lf 3691421747)) (node (lf 16711885001) (lf 1153024868766679062) (lf 16711885001) (lf 16711885001)) (lf 3326229)) (node (node (lf 9887797121270128132100) (lf 95668115652654) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16980091067) (lf 124806381305888) (lf 16980091067) (lf 16980091067)) (node (lf 136355079848104) (lf 1044936280431329328) (lf 136355079848104) (lf 136355079848104)) (lf 3457359)) (node (node (lf 14563877015) (lf 17046683692) (lf 14563877015) (lf 14563877015)) (node (lf 14027399367) (lf 882808887701962812) (lf 14027399367) (lf 14027399367)) (lf 9445818464106941382832) (lf 3383707)) (node (node (lf 11275640964) (lf 1144016568390025274) (lf 11275640964) (lf 11275640964)) (node (lf 1761491) (lf 1153024868095590412) (lf 1761491) (lf 1761491)) (lf 1007707) (lf 95666437931054))) (node (node (node (lf 122887) (lf 1144031962022789206) (lf 122887) (lf 122887)) (node (lf 93091568025198314593337380) (lf 127558583697422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 140753058873370) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 14026940559) (lf 1116994972773449786) (lf 14026940559) (lf 14026940559)) (node (lf 12282355871) (lf 1022418281489170468) (lf 12282355871) (lf 12282355871)) (node (lf 1958091) (lf 7231970454783723536440) (lf 1958091) (lf 1958091)) (lf 3473755)) (node (node (lf 14698111115) (lf 119858445107246) (lf 14698111115) (lf 14698111115)) (node (lf 1679437) (lf 1022431477776384068) (lf 1679437) (lf 1679437)) (lf 1859795) (lf 102265185673274)) (node (node (lf 3288670245) (lf 16107044942) (lf 3288670245) (lf 3288670245)) (node (lf 14564237461) (lf 7674593210272011567118) (lf 14564237461) (lf 14564237461)) (lf 14093884496544902529118) (lf 1105972))) (node (node (node (lf 9740205152083657146372) (lf 9060532324) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 135801968320663) (lf 1022431474555158548) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909938767) (lf 140751447654432) (lf 52232909938767) (lf 52232909938767)) (lf 3244337)) (node (node (lf 12013756563) (lf 16644292728) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 1022425978204897318) (lf 4765294659) (lf 4765294659)) (node (lf 7315497005) (lf 1153042463503122492) (lf 7315497005) (lf 7315497005)) (lf 3539303)) (node (node (lf 120958896783500) (lf 639028) (lf 120958896783500) (lf 120958896783500)) (node (lf 8707854109071898132676) (lf 140752723869788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8121147495) (lf 138549069389948)) (node (node (lf 12550758563) (lf 9372026973210245202010) (lf 12550758563) (lf 12550758563)) (node (lf 52232641470487) (lf 140753058775054) (lf 52232641470487) (lf 52232641470487)) (lf 3162371) (lf 12214902838)))) (node (node (node (node (lf 548875) (lf 1144016568860000314) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 1022395190134030348) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 828744798566613014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326221)) (node (node (lf 1812062219) (lf 10603839532) (lf 1812062219) (lf 1812062219)) (node (lf 94905178115550791936065562) (lf 1022413882771505178) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 59930162274341) (lf 1153035864822644772) (lf 59930162274341) (lf 59930162274341)) (lf 3195205)) (node (node (lf 1677910037) (lf 13690830892) (lf 1677910037) (lf 1677910037)) (node (lf 963880284776317062) (lf 140749300523056) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129722499121) (lf 140753059430494) (lf 62129722499121) (lf 62129722499121)) (lf 3424633)) (node (node (lf 2617548835) (lf 9372026953419035902006) (lf 2617548835) (lf 2617548835)) (node (lf 1513271052884099144) (lf 8191093036038052151308) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 141303956185305) (lf 139647037456428))) (node (node (node (lf 1597603) (lf 8926314574) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 127558583681036) (lf 12282388643) (lf 12282388643)) (node (lf 52233044189211) (lf 8117504223624242528278) (lf 52233044189211) (lf 52233044189211)) (lf 3277079)) (node (node (lf 918813498284261508) (lf 112160789856308) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1532063) (lf 124807723647008) (lf 1532063) (lf 1532063)) (node (lf 893027) (lf 1153024870511509552) (lf 893027) (lf 893027)) (lf 3244369)) (node (node (lf 972878684850667668) (lf 1144052852273938476) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 14564270277) (lf 1022431477239513148) (lf 14564270277) (lf 14564270277)) (lf 958515) (lf 3539327)) (node (node (lf 88859811084653856798556166) (lf 131955086458956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698602707) (lf 8191291194421656813580) (lf 14698602707) (lf 14698602707)) (lf 2056411) (lf 1135002772535476270))) (node (node (node (lf 1171591) (lf 1106020) (lf 1171591) (lf 1171591)) (node (lf 11437512781245968695334) (lf 1022399588717477908) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 191323345494092) (lf 140749299908640) (lf 191323345494092) (lf 191323345494092)) (lf 3260711)) (node (node (lf 936845489248256140) (lf 119857371365454) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1548473) (lf 1022425978070679588) (lf 1548473) (lf 1548473)) (node (lf 1663147) (lf 1153035866164822072) (lf 1663147) (lf 1663147)) (lf 3162463)) (node (node (lf 12684845205) (lf 138550143057966) (lf 12684845205) (lf 12684845205)) (node (lf 51132727140421) (lf 127558584139844) (lf 51132727140421) (lf 51132727140421)) (lf 2007157) (lf 117658348478550)) (node (node (lf 11879653543) (lf 119861129461846) (lf 11879653543) (lf 11879653543)) (node (lf 16443285653) (lf 1153022669206519822) (lf 16443285653) (lf 16443285653)) (lf 17249067231) (lf 6845530119))) (node (node (node (lf 1384583) (lf 139646903238756) (lf 1384583) (lf 1384583)) (node (lf 31339772813337) (lf 140754333892628) (lf 31339772813337) (lf 31339772813337)) (node (lf 1576312102422495310) (lf 6936723459416915230756) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3424565)) (node (node (lf 1243006692703223812) (lf 136350046027878) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 13624729795) (lf 1022438072832983078) (lf 13624729795) (lf 13624729795)) (node (lf 138554573168844) (lf 8191291225207982391364) (lf 138554573168844) (lf 138554573168844)) (lf 3457387)) (node (node (lf 10671579287) (lf 1080983764853276724) (lf 10671579287) (lf 10671579287)) (node (lf 8707854107422429315212) (lf 7674485122781442850828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523800663) (lf 8925904940)) (node (node (lf 33538393350157) (lf 16912449636) (lf 33538393350157) (lf 33538393350157)) (node (lf 65426780905495) (lf 1153006176934510612) (lf 65426780905495) (lf 65426780905495)) (lf 3416479) (lf 1080963975053443126)))) (node (node (node (node (lf 1204357) (lf 13690830855) (lf 1204357) (lf 1204357)) (node (lf 1369121227842879528) (lf 124803965255692) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1549287205854838808) (lf 1044925283570057238) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3260687)) (node (node (lf 13624254603) (lf 10604036140) (lf 13624254603) (lf 13624254603)) (node (lf 9224218816401005428890) (lf 1022424877887946778) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400242012121219142) (lf 6936804525309719674918) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342661)) (node (node (lf 2214797333) (lf 14362001452) (lf 2214797333) (lf 2214797333)) (node (lf 1646665) (lf 1022424879901212728) (lf 1646665) (lf 1646665)) (lf 141303419314385) (lf 3219847)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (node (lf 114912656949392) (lf 7674638245168773726220) (lf 114912656949392) (lf 114912656949392)) (lf 9445854497302812360920) (lf 837765197128482862))) (node (node (node (lf 172037) (lf 136348502523982) (lf 172037) (lf 172037)) (node (lf 837769598262853778) (lf 124804099473422) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357895706) (lf 140747823382554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178785)) (node (node (lf 1216014783430647814) (lf 139648580960308) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 2089143) (lf 124809334456352) (lf 2089143) (lf 2089143)) (node (lf 811083) (lf 1153030368069730352) (lf 811083) (lf 811083)) (lf 3178841)) (node (node (lf 1270064576834265098) (lf 100067235512366) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 15638143177) (lf 1022438074309378108) (lf 15638143177) (lf 15638143177)) (lf 2023669) (lf 10604290092)) (node (node (lf 783718705347707014) (lf 1135019264605716556) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564352197) (lf 140753058758668) (lf 14564352197) (lf 14564352197)) (lf 14020088513050675347516) (lf 100064484048948))) (node (node (node (lf 57349) (lf 16107217008) (lf 57349) (lf 57349)) (node (lf 12416639143) (lf 1022408384810631188) (lf 12416639143) (lf 12416639143)) (node (lf 139103053766861) (lf 999902477677985824) (lf 139103053766861) (lf 139103053766861)) (lf 3522861)) (node (node (lf 1812127763) (lf 14362591318) (lf 1812127763) (lf 1812127763)) (node (lf 2105529) (lf 1022438072698765348) (lf 2105529) (lf 2105529)) (node (lf 8389533805) (lf 1153029269363392572) (lf 8389533805) (lf 8389533805)) (lf 3391845)) (node (node (lf 14832607387) (lf 12214255668) (lf 14832607387) (lf 14832607387)) (node (lf 51132458639373) (lf 1022438074980466758) (lf 51132458639373) (lf 51132458639373)) (lf 8389566565) (lf 1294343)) (node (node (lf 12416524453) (lf 131955757547606) (lf 12416524453) (lf 12416524453)) (node (lf 1098997070428668052) (lf 8117459183229922230286) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 141304358969585) (lf 138547391594548))) (node (node (node (lf 1384581) (lf 139647037456486) (lf 1384581) (lf 1384581)) (node (lf 11511025036863824265240) (lf 1022408384944848918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139652943790294) (lf 7674638258362913259556) (lf 139652943790294) (lf 139652943790294)) (lf 3522871)) (node (node (lf 1220755) (lf 1144009971319816236) (lf 1220755) (lf 1220755)) (node (lf 11953832472922519257092) (lf 846773493613166640) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584210991) (lf 8117504250012521594950) (lf 7584210991) (lf 7584210991)) (lf 3375473)) (node (node (lf 14966579355) (lf 16912449588) (lf 14966579355) (lf 14966579355)) (node (lf 44535523106831) (lf 7231790286609372577804) (lf 44535523106831) (lf 44535523106831)) (lf 7986667575) (lf 102263507337260)) (node (node (lf 1433647) (lf 17046683750) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 7674638249566820237332) (lf 122610110881991) (lf 122610110881991)) (lf 3383707) (lf 1144014369970962486))))) (node (node (node (node (node (lf 548869) (lf 102263507681338) (lf 548869) (lf 548869)) (node (lf 11142328842871013457958) (lf 139654620758136) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 118211661586583) (lf 7674728321559367811092) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)) (node (node (lf 1384601) (lf 1135043454599921784) (lf 1384601) (lf 1384601)) (node (lf 136901614297257) (lf 1022424877619511318) (lf 136901614297257) (lf 136901614297257)) (node (lf 1859683) (lf 1044936279626022948) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 10256777044238889312262) (lf 131948911951916) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 47834058006599) (lf 1022431476434206768) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735087) (lf 1153043563685855302) (lf 8523735087) (lf 8523735087)) (lf 3359091)) (node (node (lf 999886538786652302) (lf 1144052852273938484) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1712209) (lf 1044919785340747788) (lf 1712209) (lf 1712209)) (lf 17114783927) (lf 8926314540))) (node (node (node (lf 1335431) (lf 117656804573262) (lf 1335431) (lf 1335431)) (node (lf 16174686353) (lf 846753702403866636) (lf 16174686353) (lf 16174686353)) (node (lf 14564384921) (lf 1044936278686498838) (lf 14564384921) (lf 14564384921)) (lf 3227925)) (node (node (lf 1155085) (lf 963865988372807726) (lf 1155085) (lf 1155085)) (node (lf 68723570810925) (lf 140754333941786) (lf 68723570810925) (lf 68723570810925)) (node (lf 136355549880520) (lf 8117504232420335550502) (lf 136355549880520) (lf 136355549880520)) (lf 3490125)) (node (node (lf 5973155865) (lf 16107044908) (lf 5973155865) (lf 5973155865)) (node (lf 5973286981) (lf 1022438074040942648) (lf 5973286981) (lf 5973286981)) (lf 9445818464107210014896) (lf 3473789)) (node (node (lf 92370051022980) (lf 136351925076026) (lf 92370051022980) (lf 92370051022980)) (node (lf 1728595) (lf 7674674273965792755724) (lf 1728595) (lf 1728595)) (lf 9445854496202495295672) (lf 11678031918))) (node (node (node (lf 1351813) (lf 14362386518) (lf 1351813) (lf 1351813)) (node (lf 64325255864357) (lf 936826794463068174) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029609626) (lf 1153030366593335322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326241)) (node (node (lf 783713206178758790) (lf 12483543098) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12550856863) (lf 1022408385884373028) (lf 12550856863) (lf 12550856863)) (node (lf 1941707) (lf 1153042462697816112) (lf 1941707) (lf 1941707)) (lf 3359067)) (node (node (lf 12550627475) (lf 112161863598126) (lf 12550627475) (lf 12550627475)) (node (lf 13758980235) (lf 140750105829436) (lf 13758980235) (lf 13758980235)) (lf 2023635) (lf 10604306484)) (node (node (lf 2751782949) (lf 1135026961187029070) (lf 2751782949) (lf 2751782949)) (node (lf 16443482329) (lf 140747018076174) (lf 16443482329) (lf 16443482329)) (lf 9445872513899808129212) (lf 425989))) (node (node (node (lf 335897) (lf 17046757502) (lf 335897) (lf 335897)) (node (lf 100617327796375) (lf 1022424877485293588) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072797) (lf 936857579513495584) (lf 2072797) (lf 2072797)) (lf 3522863)) (node (node (lf 10403111059) (lf 1294436) (lf 10403111059) (lf 10403111059)) (node (lf 17248493745) (lf 846767996055027750) (lf 17248493745) (lf 17248493745)) (node (lf 7315693613) (lf 8191327249606954909756) (lf 7315693613) (lf 7315693613)) (lf 3408231)) (node (node (lf 103364428988556) (lf 112155421147188) (lf 103364428988556) (lf 103364428988556)) (node (lf 114912724033677) (lf 140752723771472) (lf 114912724033677) (lf 114912724033677)) (lf 2072821) (lf 131951999623280)) (node (node (lf 3154485291) (lf 136354072559706) (lf 3154485291) (lf 3154485291)) (node (lf 52232775721031) (lf 8191345238716696985614) (lf 52232775721031) (lf 52232775721031)) (lf 17249050865) (lf 100064484245558)))) (node (node (node (node (lf 548871) (lf 1116994971095728186) (lf 548871) (lf 548871)) (node (lf 11879702671) (lf 1144052852273938532) (lf 11879702671) (lf 11879702671)) (node (lf 8191327264458147414166) (lf 140753058824212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244301)) (node (node (lf 1138699) (lf 95668115193900) (lf 1138699) (lf 1138699)) (node (lf 11585104750433446281258) (lf 127558583762966) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 811043) (lf 8191201135623248773156) (lf 811043) (lf 811043)) (lf 3522875)) (node (node (lf 7896026202252887867526) (lf 12482723884) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98531217785703672605851654) (lf 127558583975984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718383) (lf 1153043564356943952) (lf 17114718383) (lf 17114718383)) (lf 3252619)) (node (node (lf 19327623192) (lf 136351656640566) (lf 19327623192) (lf 19327623192)) (node (lf 62127843418185) (lf 6789140486433576091660) (lf 62127843418185) (lf 62127843418185)) (lf 1693419988264583224) (lf 138547391594540))) (node (node (node (lf 1597579) (lf 1105998) (lf 1597579) (lf 1597579)) (node (lf 3959857203) (lf 1022431474018287628) (lf 3959857203) (lf 3959857203)) (node (lf 16711884953) (lf 1153029266813255702) (lf 16711884953) (lf 16711884953)) (lf 3162391)) (node (node (lf 1207006484530044932) (lf 1116988375703683118) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 2072765) (lf 124806918242336) (lf 2072765) (lf 2072765)) (node (lf 1117024664621220008) (lf 1153022671488221232) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3490127)) (node (node (lf 12416393365) (lf 139646433263660) (lf 12416393365) (lf 12416393365)) (node (lf 14564270279) (lf 1022424880169648188) (lf 14564270279) (lf 14564270279)) (lf 9445818463007429755056) (lf 3408255)) (node (node (lf 30239724216359) (lf 9372062984415078187066) (lf 30239724216359) (lf 30239724216359)) (node (lf 1794259) (lf 8191237151226128269324) (lf 1794259) (lf 1794259)) (lf 1007675) (lf 95666572148782))) (node (node (node (lf 188423) (lf 14630821978) (lf 188423) (lf 188423)) (node (lf 93091568025196665124454420) (lf 140747018625038) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725718605901) (lf 140748628738080) (lf 68725718605901) (lf 68725718605901)) (lf 3162407)) (node (node (lf 11879456909) (lf 1135009371282964538) (lf 11879456909) (lf 11879456909)) (node (lf 17114259631) (lf 846766896543399972) (lf 17114259631) (lf 17114259631)) (node (lf 1859787) (lf 1153024871048380472) (lf 1859787) (lf 1859787)) (lf 3195229)) (node (node (lf 14698373275) (lf 8855419035764380090414) (lf 14698373275) (lf 14698373275)) (node (lf 44535388921925) (lf 1022435875822960708) (lf 44535388921925) (lf 44535388921925)) (lf 1859763) (lf 102265185689658)) (node (node (lf 3825541157) (lf 16643981390) (lf 3825541157) (lf 3825541157)) (node (lf 16443449493) (lf 1153012773601722382) (lf 16443449493) (lf 16443449493)) (lf 1720444884832141422) (lf 8926298164))) (node (node (node (lf 1106053) (lf 131950321729636) (lf 1106053) (lf 1106053)) (node (lf 9076626847213796245654) (lf 1022435872601735188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 999920069864292384) (lf 69825364451415) (lf 69825364451415)) (lf 3260721)) (node (node (lf 14161240211) (lf 16912728188) (lf 14161240211) (lf 14161240211)) (node (lf 5570601027) (lf 936839988602601510) (lf 5570601027) (lf 5570601027)) (node (lf 16980517101) (lf 1153043563014766652) (lf 16980517101) (lf 16980517101)) (lf 3359083)) (node (node (lf 990895282450497676) (lf 138546787237940) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8117504253868195217548) (lf 140752723886174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147479) (lf 139648581017726)) (node (node (lf 12550758539) (lf 9372081016405773746266) (lf 12550758539) (lf 12550758539)) (node (lf 47834326425623) (lf 675621310113693716) (lf 47834326425623) (lf 47834326425623)) (lf 3195139) (lf 12214919222)))) (node (node (node (node (lf 286739) (lf 1144016568994218042) (lf 286739) (lf 286739)) (node (lf 62125695688749) (lf 1022398488668962828) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 936831191234117654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162383)) (node (node (lf 2885804043) (lf 117658348077100) (lf 2885804043) (lf 2885804043)) (node (lf 11585104749883086422042) (lf 1022418280818081818) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13134604257418382426180) (lf 140753058955300) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227973)) (node (node (lf 2214797335) (lf 1117004865827602476) (lf 2214797335) (lf 2214797335)) (node (lf 109964519030918) (lf 140754334122032) (lf 109964519030918) (lf 109964519030918)) (lf 1657386792662171728) (lf 3449251)) (node (node (lf 11208532131) (lf 112162668904506) (lf 11208532131) (lf 11208532131)) (node (lf 1513271052884082760) (lf 1153011673955860492) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 141303956185273) (lf 95666437521454))) (node (node (node (lf 7158066364012550996100) (lf 9060532302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 140752723214348) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278171) (lf 1153035863883120662) (lf 51133398278171) (lf 51133398278171)) (lf 3326231)) (node (node (lf 1171471) (lf 10603839540) (lf 1171471) (lf 1171471)) (node (lf 2089147) (lf 124807857881120) (lf 2089147) (lf 2089147)) (node (lf 1007725) (lf 1044942877501194288) (lf 1007725) (lf 1007725)) (lf 3260753)) (node (node (lf 1269787) (lf 11677368366) (lf 1269787) (lf 1269787)) (node (lf 15638012101) (lf 972880880249536572) (lf 15638012101) (lf 15638012101)) (lf 974931) (lf 10604306437)) (node (node (lf 88859811120682653817520134) (lf 136353133035596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698569923) (lf 1153035863212032012) (lf 14698569923) (lf 14698569923)) (lf 2056379) (lf 1135002772669693998))) (node (node (node (lf 1237127) (lf 835589) (lf 1237127) (lf 1237127)) (node (lf 11437512780695877238806) (lf 1022401787740766228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853197) (lf 846777889042399264) (lf 14832853197) (lf 14832853197)) (lf 3309863)) (node (node (lf 1204243) (lf 1294414) (lf 1204243) (lf 1204243)) (node (lf 1548465) (lf 936838889090973732) (lf 1548465) (lf 1548465)) (node (lf 9224444023323630321834) (lf 8191345261806441168952) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3318163)) (node (node (lf 14832328853) (lf 139649654702126) (lf 14832328853) (lf 14832328853)) (node (lf 44535388872717) (lf 140752723673156) (lf 44535388872717) (lf 44535388872717)) (lf 8389599349) (lf 119857371734106)) (node (node (lf 12416524455) (lf 8855419057754612645974) (lf 12416524455) (lf 12416524455)) (node (lf 1098999269854691524) (lf 8191201123528620867598) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 17114783967) (lf 9060532276))) (node (node (node (lf 1646727) (lf 138547391594598) (lf 1646727) (lf 1646727)) (node (lf 66524279136309) (lf 1022401787874983958) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245099679) (lf 1153012775078117412) (lf 122610245099679) (lf 122610245099679)) (lf 3473717)) (node (node (lf 10182836929063844724740) (lf 138549069316198) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 14161600707) (lf 127558583894054) (lf 14161600707) (lf 14161600707)) (node (lf 7584211047) (lf 1153035866970128452) (lf 7584211047) (lf 7584211047)) (lf 3506539)) (node (node (lf 122606218076311) (lf 819252) (lf 122606218076311) (lf 122606218076311)) (node (lf 8707854109071898083468) (lf 1152999579327774732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523800631) (lf 3490021383)) (node (node (lf 33538124849165) (lf 17046683748) (lf 33538124849165) (lf 33538124849165)) (node (lf 103367511432038939215151174) (lf 828743699054985236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3482023) (lf 1116992772072472630)))) (node (node (node (node (lf 1335429) (lf 13691314252) (lf 1335429) (lf 1335429)) (node (lf 1369155862660497448) (lf 1022407284762116108) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 12691900403601495359512) (lf 6789194535126662774806) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293455)) (node (node (lf 10403045515) (lf 138549069316140) (lf 10403045515) (lf 10403045515)) (node (lf 1548349) (lf 1022431474957811738) (lf 1548349) (lf 1548349)) (node (lf 13208400242012121219110) (lf 1044936279760240678) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162439)) (node (node (lf 3825410069) (lf 14630469676) (lf 3825410069) (lf 3825410069)) (node (lf 4899528773) (lf 1022425979412856888) (lf 4899528773) (lf 4899528773)) (lf 141303419314353) (lf 3375485)) (node (node (lf 29140078338083) (lf 8855419042361449857082) (lf 29140078338083) (lf 29140078338083)) (node (lf 1080978823225868432) (lf 8191147079233580695564) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 9445854497302812360888) (lf 837765197262700590))) (node (node (node (lf 303109) (lf 138547525812302) (lf 303109) (lf 303109)) (node (lf 31339638579237) (lf 846754801915494414) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825607806998102042) (lf 6936714446720102334490) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211553)) (node (node (lf 6420178585566483398790) (lf 837769596852715574) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433759) (lf 124809468690464) (lf 1433759) (lf 1433759)) (node (lf 109412288176133264657432618) (lf 8117504237917893689392) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211609)) (node (node (lf 10671579283) (lf 102266258800686) (lf 10671579283) (lf 10671579283)) (node (lf 5302231115) (lf 999902478013808700) (lf 5302231115) (lf 5302231115)) (lf 2007267) (lf 10604306476)) (node (node (lf 819747502366670982) (lf 14362001486) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564352149) (lf 1153002877996924942) (lf 14564352149) (lf 14564352149)) (lf 114852565098911132447113276) (lf 100064618266676))) (node (node (node (lf 204807) (lf 16107233392) (lf 204807) (lf 204807)) (node (lf 12416639127) (lf 1022413882368851988) (lf 12416639127) (lf 12416639127)) (node (lf 14832853197) (lf 140750105313312) (lf 14832853197) (lf 14832853197)) (lf 3359023)) (node (node (lf 3422740499) (lf 1144031963700510806) (lf 3422740499) (lf 3422740499)) (node (lf 2105521) (lf 127558583877668) (lf 2105521) (lf 2105521)) (node (lf 7584194637) (lf 8191246184813662093372) (lf 7584194637) (lf 7584194637)) (lf 3424613)) (node (node (lf 12684796045) (lf 102259816349748) (lf 12684796045) (lf 12684796045)) (node (lf 59929625468941) (lf 127558584156230) (lf 59929625468941) (lf 59929625468941)) (lf 8389566517) (lf 1294471)) (node (node (lf 15637749925) (lf 136353804124246) (lf 15637749925) (lf 15637749925)) (node (lf 1098999269451923604) (lf 1153030365788028942) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 17249067257) (lf 138546787024903))) (node (node (node (lf 1646725) (lf 1135039056419192944) (lf 1646725) (lf 1646725)) (node (lf 94300641405253634983526424) (lf 1022413882503069718) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610177982622) (lf 8191147092427720228900) (lf 122610177982622) (lf 122610177982622)) (lf 3211577)) (node (node (lf 1253525) (lf 112155286732844) (lf 1253525) (lf 1253525)) (node (lf 11953940559313576148996) (lf 1022420481317765168) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8523735143) (lf 1153035867104346182) (lf 8523735143) (lf 8523735143)) (lf 3408241)) (node (node (lf 10671546511) (lf 17046683700) (lf 10671546511) (lf 10671546511)) (node (lf 52232238784527) (lf 7674512144379207122956) (lf 52232238784527) (lf 52232238784527)) (lf 17114800375) (lf 9060335660)) (node (node (lf 26941189349415) (lf 136355548954736) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804653084887) (lf 1153018271562596372) (lf 135804653084887) (lf 135804653084887)) (lf 3178761) (lf 102263507501114))))) (node (node (node (node (node (lf 90119) (lf 102263507697722) (lf 90119) (lf 90119)) (node (lf 11142328842320922066958) (lf 139654889193596) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122609976533143) (lf 1153029266679037972) (lf 122609976533143) (lf 122609976533143)) (lf 3326217)) (node (node (lf 1646745) (lf 1144050653720461432) (lf 1646745) (lf 1646745)) (node (lf 136901614297241) (lf 1022425977131155478) (lf 136901614297241) (lf 136901614297241)) (node (lf 827491) (lf 1153022670682914852) (lf 827491) (lf 827491)) (lf 3391803)) (node (node (lf 118209782210711) (lf 138546787024940) (lf 118209782210711) (lf 118209782210711)) (node (lf 56630687899719) (lf 936845487771353136) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449731119) (lf 140753059233862) (lf 7449731119) (lf 7449731119)) (lf 3391859)) (node (node (lf 19327623192) (lf 102266795671606) (lf 19327623192) (lf 19327623192)) (node (lf 44535523156041) (lf 738667307118886924) (lf 44535523156041) (lf 44535523156041)) (lf 16577650871) (lf 6845464583))) (node (node (node (lf 1597575) (lf 119855693643854) (lf 1597575) (lf 1597575)) (node (lf 1080961229026295952) (lf 1022420478901846028) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136903762043081) (lf 1153022669743390742) (lf 136903762043081) (lf 136903762043081)) (lf 3277077)) (node (node (lf 1206988890263601156) (lf 981880386882322478) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1548475) (lf 124805575901216) (lf 1548475) (lf 1548475)) (node (lf 136355549880488) (lf 1153035864956862502) (lf 136355549880488) (lf 136355549880488)) (lf 3408207)) (node (node (lf 10268893333) (lf 16643981356) (lf 10268893333) (lf 10268893333)) (node (lf 5973352521) (lf 127558584041528) (lf 5973352521) (lf 5973352521)) (lf 8892402629997261095088) (lf 3539325)) (node (node (lf 92370051022980) (lf 138550948364346) (lf 92370051022980) (lf 92370051022980)) (node (lf 6107619411) (lf 1153022669072302092) (lf 6107619411) (lf 6107619411)) (lf 1024123) (lf 11678048302))) (node (node (node (lf 1613957) (lf 14362402902) (lf 1613957) (lf 1613957)) (node (lf 33538661720085) (lf 1022435872199081998) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224362949183415074970) (lf 1153035864151556122) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195173)) (node (node (lf 9731956877) (lf 102265185402938) (lf 9731956877) (lf 9731956877)) (node (lf 17114292407) (lf 747687706351681572) (lf 17114292407) (lf 17114292407)) (node (lf 1941675) (lf 1153043562209460272) (lf 1941675) (lf 1941675)) (lf 3391835)) (node (node (lf 14698111123) (lf 11677581358) (lf 14698111123) (lf 14698111123)) (node (lf 14698504387) (lf 140754334220348) (lf 14698504387) (lf 14698504387)) (lf 2023603) (lf 100066162417718)) (node (node (lf 3288670247) (lf 819278) (lf 3288670247) (lf 3288670247)) (node (lf 14832836757) (lf 1153011674090078222) (lf 14832836757) (lf 14832836757)) (lf 9335178535360133824700) (lf 1089588))) (node (node (node (lf 598041) (lf 8926314596) (lf 598041) (lf 598041)) (node (lf 12282290327) (lf 1022425976996937748) (lf 12282290327) (lf 12282290327)) (node (lf 16980353229) (lf 140750776483872) (lf 16980353229) (lf 16980353229)) (lf 3178801)) (node (node (lf 12013723795) (lf 1294438) (lf 12013723795) (lf 12013723795)) (node (lf 140750106329264) (lf 1022420480646676518) (lf 140750106329264) (lf 140750106329264)) (node (lf 8389501005) (lf 1153040264479834172) (lf 8389501005) (lf 8389501005)) (lf 3424615)) (node (node (lf 120956615032972) (lf 13690830900) (lf 120956615032972) (lf 120956615032972)) (node (lf 121510062301325) (lf 127558584303704) (lf 121510062301325) (lf 121510062301325)) (lf 2023543) (lf 131951999639664)) (node (node (lf 3959791659) (lf 138553095848026) (lf 3959791659) (lf 3959791659)) (node (lf 52232775720983) (lf 1153042460416114702) (lf 52232775720983) (lf 52232775720983)) (lf 17249018097) (lf 100064618463286)))) (node (node (node (node (lf 155659) (lf 1135009369605242938) (lf 155659) (lf 155659)) (node (lf 11745419407) (lf 9372063014101892137072) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061571222) (lf 1044919786011836438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260685)) (node (node (lf 1006739467) (lf 10603626540) (lf 1006739467) (lf 1006739467)) (node (lf 11585104750433446281242) (lf 124804904779802) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1859779) (lf 1153024869706203172) (lf 1859779) (lf 1859779)) (lf 3350935)) (node (node (lf 7896026205551489900678) (lf 1080966172666970156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 98531217821732469624815622) (lf 140749300326448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974385) (lf 140753059315792) (lf 1974385) (lf 1974385)) (lf 3375481)) (node (node (lf 19327623192) (lf 138550679928886) (lf 19327623192) (lf 19327623192)) (node (lf 1513254010252525640) (lf 7231862344203410636812) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 136905641238745) (lf 138547525812268))) (node (node (node (lf 1335443) (lf 8926298190) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 1022435872064864268) (lf 3959873587) (lf 3959873587)) (node (lf 1117012018962432152) (lf 7674737329858134196246) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3211543)) (node (node (lf 13758472331) (lf 1135002774213197870) (lf 13758472331) (lf 13758472331)) (node (lf 1532087) (lf 103360737280032) (lf 1532087) (lf 1532087)) (node (lf 1117024664621220008) (lf 8191201142220318539824) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3178833)) (node (node (lf 14563877013) (lf 139646433280044) (lf 14563877013) (lf 14563877013)) (node (lf 15638012103) (lf 891816086956720188) (lf 15638012103) (lf 15638012103)) (lf 974965) (lf 3441023)) (node (node (lf 56628540203047) (lf 9372080998813587701818) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 1153029266142167052) (lf 1728707) (lf 1728707)) (lf 2072827) (lf 1080959577006932014))) (node (node (node (lf 319495) (lf 14630838362) (lf 319495) (lf 319495)) (node (lf 1499191) (lf 140752723230734) (lf 1499191) (lf 1499191)) (node (lf 191321265094732) (lf 936845484885409824) (lf 191321265094732) (lf 191321265094732)) (lf 3211559)) (node (node (lf 14026940557) (lf 13691502668) (lf 14026940557) (lf 14026940557)) (node (lf 17114259615) (lf 1022420480512458788) (lf 17114259615) (lf 17114259615)) (node (lf 1859755) (lf 1153030368606601272) (lf 1859755) (lf 1859755)) (lf 3277149)) (node (node (lf 8043618172539877081226) (lf 11677761582) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 42336231399437) (lf 1022438074846249028) (lf 42336231399437) (lf 42336231399437)) (lf 1728691) (lf 10604290126)) (node (node (lf 3825606697) (lf 16912449614) (lf 3825606697) (lf 3825606697)) (node (lf 14832672917) (lf 1153018271159943182) (lf 14832672917) (lf 14832672917)) (lf 1720444884832141406) (lf 6711312391))) (node (node (node (lf 1187975) (lf 136348368306276) (lf 1187975) (lf 1187975)) (node (lf 1515577) (lf 127558583746580) (lf 1515577) (lf 1515577)) (node (lf 69825364451407) (lf 140752253059104) (lf 69825364451407) (lf 69825364451407)) (lf 3309873)) (node (node (lf 7748434236364146507923) (lf 17046945918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 1022431475763118118) (lf 13356277955) (lf 13356277955)) (node (lf 16175177933) (lf 140753059151932) (lf 16175177933) (lf 16175177933)) (lf 3391851)) (node (node (lf 120958896734348) (lf 14362001460) (lf 120958896734348) (lf 120958896734348)) (node (lf 8707800064226900869260) (lf 140754334498910) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147447) (lf 139648581034110)) (node (node (lf 33538393350181) (lf 16107044964) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232641372183) (lf 6789077440436839301140) (lf 52232641372183) (lf 52232641372183)) (lf 3227907) (lf 100064484425782)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246368844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695688745) (lf 1022399588180606988) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 140747554947094) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 9597722763) (lf 119857371365420) (lf 9597722763) (lf 9597722763)) (node (lf 12685107379) (lf 846761398985261082) (lf 12685107379) (lf 12685107379)) (node (lf 13134604257418382426148) (lf 1044931881713664038) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260741)) (node (node (lf 3825410071) (lf 639020) (lf 3825410071) (lf 3825410071)) (node (lf 963880284776317062) (lf 846777891659677752) (lf 963880284776317062) (lf 963880284776317062)) (lf 1657386792662171696) (lf 3473785)) (node (node (lf 12013838499) (lf 12482887738) (lf 12013838499) (lf 12013838499)) (node (lf 132505178579089) (lf 7674593209172499939340) (lf 132505178579089) (lf 132505178579089)) (lf 141303956054201) (lf 819750798618968110))) (node (node (node (lf 1089541) (lf 131950321729614) (lf 1089541) (lf 1089541)) (node (lf 12550824099) (lf 1022398488803180558) (lf 12550824099) (lf 12550824099)) (node (lf 52232909905947) (lf 1153042460952985622) (lf 52232909905947) (lf 52232909905947)) (lf 3162395)) (node (node (lf 1215997189164187654) (lf 1294388) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1499311) (lf 124808529051680) (lf 1499311) (lf 1499311)) (node (lf 892971) (lf 1153029268558086192) (lf 892971) (lf 892971)) (lf 3342673)) (node (node (lf 1270064574753816586) (lf 1144009971319865390) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 14564335817) (lf 1022435875286089788) (lf 14564335817) (lf 14564335817)) (lf 974899) (lf 9060122629)) (node (node (lf 88859811120685952419553286) (lf 138552156323916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698569875) (lf 8191345237617185357836) (lf 14698569875) (lf 14698569875)) (lf 2072701) (lf 1144009971790233646))) (node (node (node (lf 1368199) (lf 1089638) (lf 1368199) (lf 1368199)) (node (lf 101717107957927) (lf 124804502126612) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 936849882931986464) (lf 16980353243) (lf 16980353243)) (lf 3440941)) (node (node (lf 1543675923) (lf 138549069316174) (lf 1543675923) (lf 1543675923)) (node (lf 2105533) (lf 1022431475628900388) (lf 2105533) (lf 2105533)) (node (lf 1941613) (lf 140753059119160) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 12684845197) (lf 1144009971320258606) (lf 12684845197) (lf 12684845197)) (node (lf 51132727140365) (lf 1022431477910601798) (lf 51132727140365) (lf 51132727140365)) (lf 8121131109) (lf 1294341)) (node (node (lf 15637749927) (lf 9298140915524447191126) (lf 15637749927) (lf 15637749927)) (node (lf 990910679371776148) (lf 1153024868229808142) (lf 990910679371776148) (lf 990910679371776148)) (lf 9445881521099734106334) (lf 131950321729588))) (node (node (node (lf 1187973) (lf 138547525812326) (lf 1187973) (lf 1187973)) (node (lf 66524279119913) (lf 124804636344342) (lf 66524279119913) (lf 66524279119913)) (node (lf 140202699612319) (lf 6789194542823244169252) (lf 140202699612319) (lf 140202699612319)) (lf 3522869)) (node (node (lf 1243022086067363844) (lf 837765192095219756) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1613893) (lf 140752723427366) (lf 1613893) (lf 1613893)) (node (lf 8523751535) (lf 1153042464039993412) (lf 8523751535) (lf 8523751535)) (lf 3539307)) (node (node (lf 10671579279) (lf 16107044916) (lf 10671579279) (lf 10671579279)) (node (lf 44535523139599) (lf 6051198665889813790732) (lf 44535523139599) (lf 44535523139599)) (lf 7986798679) (lf 100064484048940)) (node (node (lf 90673421238059478307651620) (lf 16643981414) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122610110882003) (lf 140747420729364) (lf 122610110882003) (lf 122610110882003)) (lf 3514795) (lf 1135007170581987382)))) (node (node (node (node (lf 1597573) (lf 1080976069681348684) (lf 1597573) (lf 1597573)) (node (lf 1369155862660481064) (lf 1022408384273760268) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1549304248486395928) (lf 1153018271696814102) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3326223)) (node (node (lf 11476787339) (lf 139648580960300) (lf 11476787339) (lf 11476787339)) (node (lf 33539064504365) (lf 1022435873004388378) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563297027211302) (lf 8191201136722760400934) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211591)) (node (node (lf 5972893717) (lf 1080983764853276716) (lf 5972893717) (lf 5972893717)) (node (lf 5436416071) (lf 936849884207251512) (lf 5436416071) (lf 5436416071)) (lf 132506789224625) (lf 3391869)) (node (node (lf 55528894341157) (lf 12483067962) (lf 55528894341157) (lf 55528894341157)) (node (lf 131955422757008) (lf 1044931879968833548) (lf 131955422757008) (lf 131955422757008)) (lf 9445854497302812229816) (lf 95666437734446))) (node (node (node (lf 565253) (lf 139646903238734) (lf 565253) (lf 565253)) (node (lf 33538930286629) (lf 1022420479036063758) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610379350171) (lf 1153018271965249562) (lf 122610379350171) (lf 122610379350171)) (lf 3244321)) (node (node (lf 711647915559436422) (lf 12215107638) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 2089135) (lf 15571116064) (lf 2089135) (lf 2089135)) (node (lf 1958125) (lf 1153035865627951152) (lf 1958125) (lf 1958125)) (lf 3227993)) (node (node (lf 10671579275) (lf 837765194913890350) (lf 10671579275) (lf 10671579275)) (node (lf 6107537483) (lf 127555966099516) (lf 6107537483) (lf 6107537483)) (lf 2007251) (lf 95668115906606)) (node (node (lf 819750800968704134) (lf 1135024762163740750) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14832787605) (lf 7305586271203111387150) (lf 14832787605) (lf 14832787605)) (lf 9445872513900345131228) (lf 102263507337268))) (node (node (node (lf 335879) (lf 16912523388) (lf 335879) (lf 335879)) (node (lf 101717107859607) (lf 1022418280415428628) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 891820483057057824) (lf 16980353243) (lf 16980353243)) (lf 3408175)) (node (node (lf 10134659219) (lf 14631026778) (lf 10134659219) (lf 10134659219)) (node (lf 12685090993) (lf 140752723410980) (lf 12685090993) (lf 12685090993)) (node (lf 7584194605) (lf 1153030368875036732) (lf 7584194605) (lf 7584194605)) (lf 3457381)) (node (node (lf 14832279693) (lf 12482723892) (lf 14832279693) (lf 14832279693)) (node (lf 100344827939109294114947140) (lf 1022435876628267088) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7852564533) (lf 10604290148)) (node (node (lf 12416589993) (lf 139652339056726) (lf 12416589993) (lf 12416589993)) (node (lf 1098999269854576788) (lf 8117504219226196017166) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 17249067249) (lf 139646903238708))) (node (node (node (lf 1253521) (lf 1144046255673950320) (lf 1253521) (lf 1253521)) (node (lf 11511308765289750265880) (lf 1022418280549646358) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1144036915530088606) (lf 1044931881579446308) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3227961)) (node (node (lf 1237015) (lf 5234917420) (lf 1237015) (lf 1237015)) (node (lf 13758931139) (lf 1022424879364341808) (lf 13758931139) (lf 13758931139)) (node (lf 7449927759) (lf 1153040265150922822) (lf 7449927759) (lf 7449927759)) (lf 3441009)) (node (node (lf 122606218043535) (lf 139646433263668) (lf 122606218043535) (lf 122606218043535)) (node (lf 43435743043599) (lf 1153002877862707212) (lf 43435743043599) (lf 43435743043599)) (lf 16712130775) (lf 1089580)) (node (node (lf 26941189349391) (lf 138554572243056) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110881943) (lf 6936804515414115024916) (lf 122610110881943) (lf 122610110881943)) (lf 3211529) (lf 102263641718842))))))
set_option maxRecDepth 524288 in
private def p22239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31ce39f855d0b4e1dc43bd87831a4613842fd47618b7a14e422583a50ac60f7239fc2af0566377439f873b054a1d0a39fc2b30ebe01ec00e806d055e06e4159873b0e86067c15980450e7e1d840d782a718e537862ad8ddf89c216ee2d385ba9bbb0acc3a34ddb890e376636c84969833320c60c825118e5374e33a86598e0619626e6c043008a323c60182431999321e0cf8c869a4707a46914d4d842608122e6c5bb1a9a1732355c7030d552b1e23685ca8bf717ec34248218b5a07a414647b38e663582271c871090e138c3c684e50fb6157c0cf84970db21cac34282b705621fdc40781e7053e1ca2383c24b0dbf1b7c381867489c701b400e807b0f6606ec6e987db10ea14040238871090e010c022855f1b9a1fdc2bc81af04562b1c24e86e30dca1cac39086d90e0e125c29c84e3074a20842b1846307b93736438855f090e0a0c6ec82e70f1a0a7415d82af09ca0794444880f092e16a41168dcd0dc137662af848704261e3427281e5092e1b7438a865703ee0a7c157880e9baf06bc63a4dd58dba1c5432b4dd38fb621c40cf878c8cc7198c3454da18e2a0e946d046a58d4a14e26e8c1c515e936a66d4806a9b9f01ac6d480ac9b9b35541464dcb88f235ca6e4c3ad08b20f726e3c50b044214926e2c2830b021672373c6e70e2a1aa26e1c7030dbd3706320818c9b7f13f424d46018e1a18040354dbd8d6e062434786449b1f363c0354d9380d6364c0d04dbb8dba1c543914db98252022a104c209037536de35d862d8e3218b2412c7210e0e14e2404c37b07d220923eac80905421f52301c60300d536d60c489d793ae18c2311c71b0c4536ce22689b89b630a844864daf921236b615089109b570c9420f4da9938a17fa6d3c63f031d274e06b8102937b26f44e8846b13bd26f6236846f137927064f489c108e2274a305c12b0211151e0c385470c1519e638a86789b4b157c6d1c7151b431c2429c46bf8e1a1afa6cfc63b0c2b1c6430a4d9d83121afc4ebc70d0c7d1ac635889c58e36182a4dfc9c508da26fa4e2c9d708e227126cdc2a305421dca6ccc3370b35365e305871b0c5d3656026862f0205190e337818f0daa190a6c9c6470bfd180e30180f30df2189a6a4c06b1a921b026c7cd8f0c0136461938123083e0e5435f8d8f8e1a1aca6c6c2df0b39362e065808a9b1304c404549bf88de26fa6a8c2250446022a1efc5af08ca345a1ebc3d70a7e0f7a690c5b308ae354236bc5af0aca348235cc7150d71129e1d684a68d5b1b5c3564d558d221a32374c7030dd11ca62d68d548b9b1ca434285a90b9a14dc1464d879a5e1c726b8c5d91ae136162b884fd0b95360e266854b088d3606184849a85ff150411b83d505fe00d26bfc4ed0bca17026afc335011534561a183ad08aa111a0f6c5b503da0a6c68a82370472357a31bc7190c6d35f60c483211af719041dbcd4900d507b62da84d303d607b41db4d798c7e19fe386867e8d871b0c341c6d50d0535de27b85ca9aeb142c29446f38de612f26b9c5090bad1c7e2c185d68be717cc38f46658b560cfc27386648bf717ec38e85ba8ba316a42e84d71855616d46b7c56508ca170a6b6c5030ba135ae2ba85ce882715941ec440d882615142064d698a0a359e2d485750b9935962d485b91ac717d46b0c5a90ae213f42e646ed892206ea362c5fb0dda12f229ac4bd0e3a1cac376453189ce11341cfc46f0b520e7c2dc871d0bf61b143948534873f11bc1a085030b5214bc29885cb073e10e2363c7210d8d357e1a4834700690e7e1cf86c69abb35643974d5b891e124401a4d578ae611c42e546fb8e62172a343cd190df5197626f8d570a2e197439586fa8ccb1cb42f986c70e5217ec38e844d0b7214c421c465f8b5217322facd4d0e51127e24486870d1617cc2fa865f0dca1bcc103849f06fe12f22fcc5f90cc9356638a86e69aaf079410a82048ddf1bbc25e4d55845e0a326a9c3b30b0e11d408384148b9716a42e54d518aca16fa6a7c6c51a9b1cac38e46638e06198a6a5c581050616826a4c6f90c050d8617783148137011c04d83610165069602281d10349351e31185478e3618f209dc3b3088504e609d800f02710ff62a3854f08150fde1fb83fd0aa13516021812d0115350e1978d3a834b06540d242f380b20bca62fcc5f063e0c746304c5f98ca0c8c62f4d41956a0c7c55b42f385e60c4a69dc0571a7534fe02b81d5011534f61a184d49a7706f401983169a730164197808a9a6f0ce42ca851b0959191e38d86469a6b074402b8195037906fe104805703a606fa34ec7190d3934ce19c808a896712cc25b8539051a1a9638487150d1117de35284bd0bee1bd2698c57f084e102a697c72b0d0934b62d4822f0aea0a5469485cc873f17cc39643998732020c1cf42918b5214140f485d11a520a4268fc4870abe139468f4d2b8c621c3430c45358b52140c1a085cb0a6a10e2692c5af09e20d0c2e3853f088d34762ae84e9054a16ea147c5a91a4a17ec38e828f0d0e17cc39685cf0ba214bc25885ba851f0a3c2998d1c9a531cb4693c7210d0d34962d486850e520a3c29b85ce9a4708b41464d2188ca16fa68fc19f0931347614884b70b75346e19a84ac8ddf1c843774d198e561ca268bc5650b8d3456223854f05350ede22383b5076e00d2253c457088112962528089094d) (ReplayFast.packedGroup 6 0x183e30786269bfb03940854dfb846215426fcc33b095d37de0cf855f092d37d615087029be70a0c2d14df1833e092a6f3c55d09d2379a6f7c4e7136537b604b8034941f15d42b78a0e9bd7049c0844de99aba1a126f3c2a50b79138e03e84e28e1b141c3864de58dc61c726bdcd7b030d378e095810e9bbf020c1804ddd86020f5a6c7c6230bf911761a1845d088d0e466c783909bb713842ad85b888cf119c2e34dd7875a0f522fac5f50b75373e0cb81a683db053415381ec89e713cc26a4dcd87560f526c1cc6b18ce0dec5e244398d8e10e2387c2fb0d3601aa35ac6b50e1d138e2bf84270112021c04185630756138c69c83351b05372e412872c9b7f158c215859e9b070f6c20880df021136060f184a89a9f155c2c6443b9a9e10ea6bfc09d018935ce2ff866f0439353e6a785bc9adf0ab46924d6d8bda185a286c50d1ad715f42eb4d6388aa348e1d6844093a7139c2dc473f845a368a395c0cb01851c8623384f10b891c6e27884670b7d07660ec81aa8e33078425447158bfe19bc10f46b983d20a52354c1d9034d0fd635486b907e91c4e06480c28e1b079437942ff85de0c4a11cc23905fd197601c8dce896b085432e44b3896a12ca385c5771b011276244849c8e0b16cc39f47038b5a348a380c04d13a51be62448dbe8def16c46e5420980ae082237ac5a91ad51bc619b839a892b121c24a449b8912126a0d1c03d0345068601e81a085f700fc17d42fd807e0bf2055c0390155029e01c80a6815300e405440ad807202b2081c04d0205041602681048203013408040f5807603d205bc04b016d02e602580b88177012c05d41b3809e06ca0dac04f036906c602781b081ef00ec07b41b7809e06da079c03b01e50c36028830c861f0144187430b80a20c2a188c0510621173e2d485ce8db71c8436d46e38e561bc235ac72b0dc5005e37c80168d2f1be434b46538df2194a324c6f90c91183e37c860e8cdb1be4336461b8df2186a350c6f90d691a5637c86a08bdf1c342f746918e1a1a52328c70d0ca118c638686308c4b1c34312467b8d2219ea33bc6910ced196e348865a8de71c0c37946dd8e061c0236ac7150e2519ce38a86728da31c5436e468f8d1e1b4234dc68f0d351ade34786b68d471a3c351466f8daa19ba32ac6d50ca9192e36a864a8bdb1c6c2f646cd8e361b32349c71b0d2517ae38c85ea8da71c64369464d8e32193229cc70b0a711bc63828538897b1bdc25e46078dea12f2302c6f1097901ae303806a8bff181403545fd8bfe01aa2f8c5fd00d5005e2f880168bdf17bc00b45ed8bda005a6abc5a91ad90a362d6828c852b16b414a42938b5a0a4a2dcc5a70b7116f62d385bc887716ac21d443d8b5610f221cc5ab0871125e24384968933121c24c460b80aa182a6a1c5af1afd34de2d88d728e3f16c438f4d178b5e345a692c5af1add0d8602c83609a3b140c6ab413b8b6604ea68ac1d71a8531d60f18d368373015c0dc41bb80ae06ea0dec0570379070602b81c0862b016418a431380b20c4a18cc0590631175e2d885d6888b16cc22244438b66110a224c5b3089111062d98440888f16cc22344a78b66129a22dc45b1a49170e2d785c28183014c06040c580a60312085c0550215043602a810c82230154088410f80aa043a061c053018502f602980bc817f014c05f40b3808202ca084c055021106ae02281aa834f01140d341a9808a06a2180c04706010a6e2da829a98e7169c68e45c78b5e171a2e2c5af0b8917062d785c08b7f16bc2df40a180a602823cdc5a70f352e562d98d148e13011438449ed8b66360a376c0570dd920be341827e900f07cc0f78b948bd717ac00b4317862e123c17a85508fa3154407787b3899e13340518d5a8f5705bc0b480990165127627e849c8143032c05080be83ef13940cf81f68f3716ac2d489ec8b4b016420642878ac610b42cf4285850e0a122d1c57f0ac6108c2cf459187560f6a2c7c5a30a761692099c5910b1e04ca3b0c12b0252167a39fc563075a1542142c28501151c260398025034d138e2b1842b0b3501b6271806d05623774384468d8d1a1a443d945fb8b4e17ea384c06d05620afc271870909d21cfc40287cd10ce21cc0f3855d0ec11cfe158855b09d20afc2d382bd0e96079c39f87df0fa21d8627e85cc8e7f079c0cf822d1bb51c2603682bf09c61dcc3c287910aba358c6ef87828d0b122428085791bc5127e0f48dd880db138c39f8ddd0b4e31d403687950f9a1efc3e884e103d208bc14681af0af2140424f87c080db138c39f8ddd18ea169c63984e900da1ea4402886703ca348c0d785790a02127c417406d89c61cfc6ee8c7518e613a4115855d0b4e010c023848700da1e6c3d581e7051a15e434286890e561c5438e87090ec101b6271873f1bba31d4639819f003a13a42ae806d00f6093c0dc85a7100e37346914807833e01146eb88069bc706bc24e4ddd9b361efc152877a98eb1cfc6ee84e918ea1e543e687bb0f7e07942ad82bb0fbe376628285cd8b4e173263ac4e90b4e157463a87e10fde1e5c6918487033e1a143958dd898eb169c63a87a9100a348c342872b0e3a347263ac55d09d2169c0cf8c750f3608b40f38ddb851a3736342872b1bb531d60cf801900ee01b415c80bd0506007403d81bb008a2f1c6e682d518ea08046404ddd8ee6)) (q (ReplayFast.packedGroup 6 0x3da62a380a89ecf0cb40454f1781263c5a792c039022a3c92018c0311ebd3d9606580be9ec702447aa4f61872e0c027afc40106251a5e34b841a9ebb04c42cc82888d3f0c3c34f82fc9eb70cbc18a4f5986560c4a7abc36507353d561aa80a89ea702440544f5182363cda7a7c31f06153d3621988de9e9704547a4cdb502053d1e0f1808a9e8b11647a1c3ad088d3d0604780b89af339c4085427f830e35e413f4f3f8c463ce279ec26304d2154279dc32d06253ce631e818e9e6f035c6a34f3586a60bea799c1711bf93cc61f7830a9e5f037c0be810a9e5b27143498f2c8edf0eb4221476d8ede1db40454f2d86b60bec00980a89e57065c11d4f29803200840454f1d863e0de41c7417582ea3c72734ce6901ed3c9e1ad80a89e4b01346bd42f185e20c02791c05105d61c3a790c1e309553c7e4d889e1089a27ca718c11b1c613c761ff8dfc9e3700ec0c7863d0c7e188c300800901e53c661be80b89e2f0dec05c46038076180a78ac03b023e0c9c3014f138aca170a6fec12b1bf93c461d584149e1f0cdc1d1469f8d261a7a786c5550b753c2e0ba8dfc9c6f0fa40814e05815638dc7024f0981b2090c07a4f07809e17fe2ff8f058d0609ea781c11501b636d40804f0181ca182a77fc3ab0846158c1ed4efd822638aa002c695076e00141854efb87420e6c27783729a8f06246a380f29a6703446994ef9807e0c941db4ef7812602da77ac09d1ab53bce02a80571c413bc602a80e51ab604fc0844eef9db22b2c58c824714bd395618d8e551dc93bb652b811f15713bae1aa80ac9dd3090408e80f49dcf044c06b81009dcb2d4c1918b629ba3374456e4ee3848e3812770c51d094929b6091811b14d93b7e31380f29dbb02440534edb89221aa276cced914c608fc52c4ed98482090c5674ed795ce090452d4d938326364a76aced50bf938fe30085fd0c1a188c71f4ed58c4603da769c09701813b4658681c715e93b3e0278af49d770cb475d4ecd8c66040a765c6f30d160a4a33dc4d90cf536de0818db708353b260488547014d3b1e2488e1a952b34bc3384a91952a2a441218a549d8b04540814ec380a201345434ec18a86152c247831508213afe2488ebd83ba069a75dc48f07f60c4a75cc9c5014d3ade1b18eb586620c02381cadd14de090c593468d8d1a1c0a72ac0cf1ca93ace067839a9d6312842914d998a8614f419c8d989d5f19342f84ead88e22352755caad154e090c52b4087810e02142544ea986723a9e28f8e3981a20e820a5c14b028e00d26a4c4f70ad2197a69dc46d133110260268409178129466a4841a8d8709fc361841c949f1a543604409809e2f340288bdd00aa1024135826504be293c2d18a50949f013c5e6805117ba293c2b18a5197d6075c7534a4f80a22f745288317065e2faa204c04f179a01445ee8a51149e38e40de802f03323aa42048d3b02193aa60288bdd1c72158c5f58ea7865e12aa752c24317793a8e0958401021938e60278bcd03ae2faa34bc6970d81102620284090aa134ee0438085062634ec17a826b1c713a860ea81bc9d3f1afc20d4e9d832a069a38dc5650e353a6e2ab84949d332ea464681f1195d3a5e1d3843c83b70d0c22041ab83b606aa74ac17b09010da61ed836907b13a4e2fa85ca8a5b0aa46a1452b8a5a12fc295470b89121c2a748c129021d2b1e2b98ac69bf716046fd4e8f88c2345a6fdc5b51bf51cce6aa87330cbd3a3638884968d6b162c35a849a9d17197c25c828c9d13163436a86fe9d0f142438f4e85833e14e46e184969d071bcc29c46e384561b8a740c33506011aae1848d1d08e21cc435583829cff079c1464e7d832a06e233dc4f70ad219ec32f4e7b86860d1c1804e759cea1cc236dc6db0df9385e70b872e9cf3125c388858c9cef0eac21747118db61c4273ac6dd0a2d39ce2ae82a10b751a1e1d9845c8cf71a1c28a42558d0a06bc375867b04a9068612181a09ce303a407385508d471a8c30f4e6f9cce17c26dec12b0802042a1bac0d701e90db61ba84c506d908de6de838e83d708dc0f5829a9cdb03d4735c27b1cd31a0c3144e678c5a0402732c0390be1398e03480651cc3367420d4e5f8b32397619d84aa8c6b1a8c31a469b85f61a6c30944ad895a396e042842e9cb332ec1c08bce9caf01fc2174e5586ce0e8a729c0cf0741394608080150361393e2b1859c9c9b0eb422c8e4b8286110a6b1c3431ac5392629d854507b1391e25f84cb06e118ae34d862a9c8b022404083a09c87078c19d8599095d39061dd83c90aa138660638e188c97035c079461180ce01a40d0864b0c52184471fc0f5001e029a719c067002200547194e3d88020bfa71dc26104b2154271cc2650aa138de32586109c6b18340534e33814e183c0794e3181b203ca717c407062538a61218e289c5b003c0544e2b81ae03cc310862d0e0138a60338069034603dc713c64b0c51389604780b91c4a185a31cc0db026e040c31886389c4b27140544e23812e031c05f4e218a9a150c1364e1f8cbe3876694828c9c37076c0d34d5f808e357a70cc0970165385e36a858c9c2b11b44f04e1381b60402708c0930171383e1938b62872307141c84e0d84ba043a705c5711ac2357437c4e0986520bfa703c6d50e5d38160c981a09c0729bc1238adc9acb156c6b24e0188c60f626ffc5050b95) (q (ReplayFast.packedGroup 6 0x275c773504f8666011c02980c91b11406e6f382a5033e406c391504d9f6a36ec6ed504b85ee03c41ee4da99b523b72001cdb700062942822c2a3208a16ea824c0d70c053e4e19f86f29a7b16cc69e49bb89b626ea6fbc4e51bed03a60748f929cdf013c7374f07807a3c1a383c4e51bee067c3834253845e094c8215047853e24ca1afc33d06bd41166c39043845e2082820c4a7098a345a7f0c45f1fc140f66dd85b8a0770bbc180502d89ee145278dc4590edd36de08c8db69b4304d40b544b989723c6c1508da1120106560ca8ebc897312e48168928a0630c041ee502d897215bc4e785030cbe1cb469390309b430a8c78d44b98b5a08bc2b784b91a921cbc3988dc30aca11946d0902d1245368636a8da0a05b12e47fb89750aae35243968d270e6213dc26f903a897312e469285e513de249481e902ca07f132c1b9503d8aae08bc13a819f1cfe0a7c80d86889b43121c2ab8da1207140ee7dd8fa2a07338bc81b82f7082e0f5281bc5570b1540d622b8f12a06724a4818ce7f12f540be09a8184a05b25dc810c5651a8534fe22c8fe089730a7478d8d3f055a0a7448381e709721cca78dc56f0aaa12c269fc559053a15bc1178d3f0daa3c6a25cc50312d912c611784b10b7612e4810407f810201fc144502b84de0b9a814c185204f0af47694f798a0a3de2812c0af027e05aa1a2c0af068a0dc2811c1270219408625885f489731c7425c8d2f0e5112d60d784b4a03f18ec0c5501d851a361c2de501b8ce6092a80cc90d18e6257a723c4bf1c8d405e26d85b89c8f391c1b98331074113c615288b688cf13c4233501580fe089a809c4f70a06272a808c04700820dca7fbcff71a9119e622f901084a706bc344867904a5404615685c4a01f0e244cb500d854a17d2805c1290219402619c839aa00f07a43624fc3867a3f0a802c5691aed400e2528b70a003136410a8df71bab37540fb46df833e37dc36f824c952b08b40f3819f05262a541264d75844235d270fc50503d2387a7ffc2151ce908f624b823d0b193ff626f84dd12253a162b485a9090e3a122e2c4ed0bca17127fdc2931ff334bc36c4ff78e5a349c73f4ff58c760632362c507067a1b127e9c3411fa53fce4eb81049fe3140c2748f7a9fdf17cc6394fc789123f1a6ecc2a303ce13a46ec4fed88da236a6f2c22d1bca39ca7f5c4d90de53fa62748fae9fcf05a40b78099029d3f964db89cf071227fa7f1cfe312cd3f161198fc49fc3050c7f04fe392ee0e244b54fe188ea04ea7dbc1271f6d3f7e28285f49fbb139c7d74ead9d5a236a745c5051fb934fe344872f1d150e5e1cb8d3e9fbb140c4a34fdb91de237c23788d48157023c05546e38ba606122fbc56f0dc50d7e2fb835e9b2b17b40898d949fb3122427f83410de519de33b87268d6718943594fd7899a154229fc53f088d3f560908d7a9fa7141c37946538362194c3194fd1811206ea7e7c6b1071d3f3605c8fcb9b3e06227e4c0911ed115ae2b5858c9f8f13fc3624fc5846a00d273cc4f91f8914de26f819f1cf2125c29b87069f8b0e2428a46db8db614524ddc4dd09b226ea69ec4ef1a793f0e27586f29f8303947ba4fbf868210f273cc4d91cf13ef6095810a88732b1c1d3846d08721cb27ddcdc30dba125c0f785169f7304a40854fb781be042a7dac4e10ab6125a1dac3b5068e11027d9c4d91b861b7471783530a29385e70b8d489d9716b47654e7589ee136473a8d489f63157c78d443b867e113421d4e899d12145a388c4e50abe3c6c3888df69c0f3c6c7038d488beb17d432f4faf9ce6361c6fa4e7f845a0a7c73f4f1b84ea15bc2c646c382363c6a2a7c1250d8508e62a782389e0b07347824fad82463982791c31d1e4538160e28e04800b01440024fab8236351a736c11d1cd90c5e02c83168e6715d43994f4b81b63d2a7bdc5691ef53ea608a81889a7734ec4cd4fa78242061a355c5030d55397e0f18e5e895b0cec25642558af209527d2c331073512d627d84b49f4708bc73f4d6789ee359a7c9c12b1f253e2e08e8f8a9e1304747844e37823238da771c1c51dc53e8608a8ec89f3f046c07941a1839a06827cac12b1f293e760ee83d29e5f049c7974f5d83ba346a74dc1e31eb939f60eb81bc9c5f136474d470b89fe1c2a706c32b1c5d37be0948e0c8ae3136c6f7449d8ae21272380c1130e011be62b886f88def160c37b420983a608220e8c1d11cf9102602584089da7031c7694e8f89e23a3a7cdc32906c11cce39987289eff15f47bf4f99855a350a258c4b1096e387a6c4c1df1b113e5e180802d01653e56201810c9f27097c1fc810c9f230cac18c43d3866a12aa1e0c3c107a615427c7c3e51f1e293e527841a9f1f0f941bc830a8e5705fc3954f8d809a0464300411f81b2047c0794e33807e1a44300800d05f5184671986109f17090c07b4f8984023bda7c3c34b07353dce0678f729a6707846994f8586c605ba7c1c033034d3e06065839a89ab13bc26a469786460d4c34b82fa9eff176c69b4145829205146ad435f867a0d7a471c48f0a96150c20588dd86560c5246cc8dd11b211ac4714f7d801e040272bc0831cad3dee2aa8e929ef307a46964f7786460bac1bc8f308c97044c3254f75825209740844f7386ca02ca7b8c3571edf023c0544f4f86f23d3a7b6c19303613dae01f8323076d) (ReplayFast.packedGroup 6 0x12f4379844b0e7224841a089188ad70abc28a82b705722e5c45d8d31135e11742b54d3198e60a9438e8acf1a5e067c73f89aa972f24b4499890911f624444c1c4e11f5d25fe5938add168208fc0f7890892b3150c29e85a10a36167a46cc365060113ee2478f5e850b011c24783311ec20a1227ac1450535082624882091c4112560be87b28337125424884f509f62c9c0cd81a915ba08fc1568b408337066c27d82af135e236416b8b7091b3066c27d84f5208e2d0227dc4f5033628042608ebf055e0adc27d83df0e0726bc22e89330ad70a7c56744fb853a0ab44998a0d172e256227ac4f5055a066c4c244f58336261426083de892b066c260853d05063b1c2528add092a261448484f5168217040f782e51619125614184a5092a13d61708b70892b0a0c2528ec715ba066c260853d08ba0b6c2e0445d941a067c499419b9402066c14184a508ba12541578b4105420a94488449583360a0c25282e109291176252826f09b625fc4c089830ab613d4801856b05c21c5c5a08fbb1211066e1278ef30336117427d8b2714de14543818add039a39b406a80d91ab62a8409f88ba8a2b12440d444fb808a1c0c3ef445d833613ec2a184a50a7a167c19d82b91e16152c6f98dfd0a2a117423f88d88a2b152c247853d06020f74241845911b113ee252819b0a96123c29e859307b6380474044958a7a3714801419b93ea010c7798a0109b6093c26080fb01fa356c6a584a51b163c2c2c48f0d0b263bd415c8fb707c234c415b82d709f614541c2819b0da21c8c6ed844b0e720d146d9419b89b6145c28a83850ab63ed424a81cb0646066c5918b3715722bc411f81211e0d34c66c584a5008603f42a5853d03ae12a469c8d5f1a620f5422c84809e1b3c2c2528df31e030ae47db4d4b8b6e3c040218ef301f6356c29e8d4b078e0f2c39c8b69015e36ce6d989e8815f133426080ae9adb07745f447398922123c6b6454fa07a12520cdc19b082e145c0e5854f0e713c2e71082b71bd53c062f490029deb1bf42f986ff0da2152c29e855b1bb61254225906c946b2b7c58881f114692db656f8b29048629c246cc8d916d937ae0eb86ec8e732b2c5918aad164200f40918327083e1b041db8051009e1ce458e8ae303ae34e26c5c083010212a26c3c48f1eb535b60a589ec9acf054c07d815d0f6535862a5853d1abb0ccc1ec4d21956628a454d811b1b5134260078f9e8e33167c19d87189a03039477a4be9867612a25d2c33707412e5e0f29000940b0ce42554a038236061a4fec3371b1527de2748f0c93e332fc64981f11769128e211859a89431284251808a93cb34245f2837b1a0127765f0838119f927366868d0506f62fa20edc3b303b526d603880751efe10bc41cc583075620e22dfc5e50b7d2696281905e80630cb40188ea2931b2e5c5d2825b03aa06e20d1c0f5002a068a41cc05500b2105241bc839106e00d24bccd6d0171249e2c0870491d7023c7e6473f84a206d233cc0df1bd5181602c8f668b9b134c26390108b8705cc78045b382523c2a2a9c46302dd14fe35f841e840b1404102452f8a0a14ba299c3a71f7d12766b08d5d093912f6116855d2039119e29985ba88b7119c4f2855308b623aa224c5b31fae112222dc46713ca116423389e508b612f4501445b88ce279429f89b5055a116c2a9c14311d514fe23389e50a7e176433c8a0513fa23ac7f089dd139a0cf41c486ab13ed14fe475846713ca050c22f8a0308b212f63b784770cbd12ee73f84999a52347222fc45f1a420ab4262853f0b85119e2e68a03055a119c4ee83ab0b9a280c2b28d87140a16bc83f89a50b5a3a3c6a189b513fa0cfc27b84dd08ca0f7c49384c103ce27c42438e1d097a1814398865b0da2359c4c685870aa225e4119829f0abe067c0d48c8b03f20d6c24c4467924e1734501846720b227f2233d07f134a079c6c38a0509ee2b1c3978573074e1734501907f134a16b41568feb09760cfc4da846712f2154c39f4feb9b0e281427b8ac70e6241fc4d285ad13e238762438fea9b0f0b0447540af815e0dca29ac48709c214d46f045cd8b9a249a2fdc5fb0525173632f907f134a0aec4c6822f20fe26940f382a3051a355439384e90b99197e32f84e9124d197e83f89a51b0e197a331c7251b8637da32fca050cc6281483f89a5210e14ba2e6ce7312f114be2e6852f0a663872297c65f0a5e1732844c2a31f45421e0f38926a10b17646b746638a062732102d043035e198c102508389b63eba840c5650b8141fe15988ea8133026401a4d6589c235926c3c2a112f117be6c3882080bb18942f7805d01e91ad62b6830909fe1ad283ec1f10435401e2d69006a0f7050c2415079839a3ed2839cfb3087114ae16c852a9d5f048483941b79d5e06da258c2a3096141de27286f28d4b16a411786a50e51174627b85d0a0eb15d4258507384f619fc6d349498a0611bc2e544fb89f213ec4a450718ac6167a253c4590ede129c0a9906f898a0f7a836c2f707a941ae2f18d6ea0d3108c23e5067813a053a832c5df0901418e1bd8c349e8f0ce47a34d778ae635da830c1431729417e2b485caa0bb0ab47474d378bbe34da82dc4ed0dad416627685e50dad103e1d58423081d364e0e28d929ca318c43288e50a0af023c05b5055821e04242bf8e70a0a715842df50518312)))) (q (q (ReplayFast.packedGroup 6 0x22ec09a8317145205ac49b8f03049e0b7c58d8251002a2ba4335830685bf227c16f4015849e060c00a49379f4228a245dc115017629940b0815f165a22ec5144931825e24be19b842e9223037c6ad48f182fe1042220c51b09490c5e26688f116a22d3c18b8a9b0866152c220849103522b444f08971033e247218bc0bb14ca0c5c0a88a28862f02ec532887b14822d4455983170c2a407a478c0bb14ca23c45a6815502c2057c54d8b2d156628a409188ba90f7014c43d4909891e3d62478c0bb078e299245dcec90e3307d40f98718813312442478041013119be0e9820b0dd902ee55980bb16360474337818690f3070c0e78b5315fe147c19c84a88cdf02ec58d863315a23afc5a946338c7a188c7c540bb81762d4c63a8b5485bf0b7c57f40bb81e200ec2a5854d0922123c05d8ae9009e19bc57f81c71566046c45d81fb0402290402988f10c6601040638097006a21e405e463391e202ec574866f15fe071c0278633007628a444f8d2091e319bc57f80bb15d200ec02781c71566046c45d8201148207ec0bb8d7e917722ec3198d72917722ec5aa489f892207c470d8ad08cdf2acc05d8ae9009e18cc01d811b1db62b44333c1c51af502ee31980bb169518ce18d88f0817702ec6f9825f150a044c333824f00760edc3198ee68177075437681fb0cde18cc30d889f15fe082c52080bb06f62d246c38b52913f072c44f466f8cde37ca47dc1e30b322812478cb4b064e3b945a685991e4122ee2878b530b2a129244fcec715a11c665688edb15fd19be12f824f1dce2a12333c04f009a2ba412f8a8483830c6c3818ee4802b29040e0801515d1070624881c1060e07ec333861520ad0056520808f0096005431881210072123c0e4860106363e9c31d861501720c5c5a8831503022d2454283051d8914760f0851d09510c1e24881bd038234d410381c303f61c6200aca41011e02940258491002a227c0b9817b150a2d4455980d7022a299418b86190c2e2714328830715d207040fd866e862f023c2478f1901722d2c1c088dd16910c1e01c83071636054c7638b2d15a207d405343078c62150c2a685490a7a072412881b50c02041418d83e1060e0c5c5a4489f81aa2a6c06c80db14ca2a1402180550f6519be52090570c3a19bc24881bd1a6a081c0e1871995a241f457f4643827e356a10dc64304351b665938add047e2d0225ec2670dd50a5626484c1097a0a546f5852488bb010c6b34295852a13046e38d7503ae281214ac5430a7a179c0cd859d056e1baa0cdc2831be5043e0cd810f132109ce2a1853d0e321672103c49103a606f2087c207057a22ec10386d904e611740cd8543092214f415389ab035224440cf8acb04ea0b5c15e89ad052a167c3758ac504a229e409585a3021d21ee0218491091e027407080348db3081c15e887a852b117436c829490f7227c6d988f0840f081c47d895704e60a9c4a18db3126d21e60be80ee8dd7124473e429588ba150c29e859d135a282c6d9893084e7081c14a82728dcb3f2c05b427384e624dc15e88ba84e7066c248827315ce06f40eb8b4084e7117458c8273033612441288a830dd61b940428127034e3b62375c45d1632037c76c8ebf16811b96084817302fa2a645588a3f0bf33f2c77b4295840e0a542fc46d984ea2c9a2fcc4cf0a9a17e41588d31053517e64b189af208e261214ac45d0982124429e85c10bca06a42f184a505ba1b62103c491033607ec0e0829515ee081c0d782a710f2066c0fd8dc509e9081e14a82070922066c0fd81c11c422bda14ac2070922066c0fd81c1052a06bc16e82d713522b9c57084cf0a9a0a6c2fc8a1f03e62b6a2fccae708ba2b8c24885f9035224240f78ac48bf3054476b4295840e21ec43c89a105ae13d2103c92f03d208bc248819b03f6070422e8501035e09543428af515c61b943758d270bf22aa414a820701b63e9c049863b0c2a18b405c8ec50612361c575492f941224bc6d989809c4326840d7894288bb0b6c22e4e0f9c1e2d9a700c32116cd37d62478eb69be712447504dc58ff621ec0d787b889eb133c2a684f488bb09bc0cd84c10a7a0b4c2e089f5132225f4503892b0456157c15287068337066c22e853d1f3136ce6fb8ff91cfd36be19d87029b5b078c502470383c212aa242caab03de2ac222ec48508ba078c0cd8283140a36b4157870312c63b1c6d68acf13ea25f40cf892a9b5b132426082df05c214a2381c485130a3b1c157870288bb12140cd845d1b5a24cc6d98b409b5b12140cd893316820abc4b1445d890a066c22e89338992130416f82e10a49117624284cf0a9a2d047638add1266054414d896308ba26124b1cdaf054a0a8c4b14933890a3b1c56e8b41146607d44998909055e36b26d9cec71c0626121e9c1e307a50da61b483009667289c59683551665352e6d98a069a631edc3dc8144972f286c55581f1154d2b6e3c98791028928c61008aa8941b075c0dd497f8e4631ca36cc97f161915ae041808109551216242897d0ad631cc3928dc31bee27d22b5c97d0ad612145068df70db234bc1538e7f135d24b65858adb03e228c2490caf9159607c45114919839a073c56444bd892212f2242c9090ad60a9c2428932897b088c11081ba890b169c2b5829d1de612144968791125e244427082b711f614046fa81e90d16) (q (ReplayFast.packedGroup 6 0x99c04c8145002a0cd4260848f060213341b8854b0a7a0f6407d834b01fa011c248839700aa182401a808d0152271431e82850e7a063a142c3351b020a141e94397802a011c0a28335091e0c042a5853d07b203f475f84c1099a0dc41cb826701321bb41a58ec10a9e38243958ad903e214721cbcea7038624640e581c709522b2c1cb8ac48e573b0c28e81f114f21254569451d8a8e02b2133c145002a0cd4260848f060213341b88267145d1256190831684cf005419a8ea714423afc50e81cb0dda026409180151f3628ac0288d7c828b05142a5853d07b2147413384948c1301547788109021a1ecc0bf88e2892b015400a80fb01fa1c6402386091de21254084460980aa005407d8719008e150c2a5887b0f663e6c797840b056e1caa133c015028a0cc42a5853d07b203ec2478491008e147402a803506020d2c07e8719013202d422e87b3204a3bc40d482670c123e6c43c46098dda012c5198f6f0c1a18047e0873c84cf099c6e8451d828a124444f81a9013200541988ec11c1221e42a78ec30e3228cc00a87190dda123c19883010696023c7b7860d0c12180430a851d03f602da44fc1450a9614f41ec80fd113d21ee43d8a4a913f005438c83310a9614f41ec8ec11c1221e445d8a4b013200e400a83311d823824761804700a6032c04581c3113d22ee5098a2f142e28ac43d83e901ea286244fc54f1af521e67008b5c8a9f048c08a8a8a862f0fa4528414581320c5c00a86d90a9e383c0a28a4b16ce2b74586804b024600f40e58d7a828b05141728b70905301440278aea828b005436c854f028a0c5e18b8b708db3022403980f88a9f12440d341459496026439e8e0f0a9e2a8404c873d105205140a986d88e7b048c16fc121164505164148e0f002a011c26684c1091e153c550815302a20dc4180807506521ce40a284bd098214f42e3896505be25b44b4844d16751bb601e80391439153e0258099002a17e40c481fb0c76190430a8f9b0a3a0edc01e8ad71e2e2b4a28ec1c30dda374220eca3714ce29ac11bc37b046d0d1601d803d14b10c5e00a805301f2358443d8053091e124400a804701f600d404b82d702d503e6023854b0982123c29e830107b20d1407d8d5a81eb036c6db40999582026400a854b0a7a28ec55f833501f2147418b80f51bea1cf41ec43178b2a0f4a07ac0151582026451d80f914ae2ab455f83350a9614f407a84ab0952164c2f0831707b21074225854f1d7e2a9a2a7c243120e153c48140f5955a2aac0e78ab714ae047401d848f066a0c040298047099a130424881d703ba2aa45538eab009e21e455c83c306e2025c01a80d501ea189c31483b71e0a350412884fb14ed21e60278a570076105c1938317083a364a07cc48f157e0cd41808053008e1334260849107960f3c55c8879156e0dc419380c7012e00d406a80df01f229dc6af8ebf0232070c0f181d7154e2ab4554803d04a239ba43cc48f157e0f2c55c833506020d2c38c851b1f3631d47538a1b09522ad4556841d0386014419081250cb920a62a5853d07b120260f18d448e7b1c641988ea7083a286c247830106960f2c47d8a57155a0474056860d0c4a03dc75f8eaa883b124475e8b968133005420e8098897b2d8c1bd8b5c883b3e6c55a837b07022adc55e848f06620c041a5871914363dbc30686251bea152c29e841d14ae0f640b3864b02ea29da20ec6bf0e32286c01c8331008e0f2c55c8321097a29dc1f48f8d0232070c20e858909562afa25ec0fb01fa194405a849100aa1ecc77881a9049e2a9c55f8ea7097a2aac55481cb04023db204cc01501323e6c55a4643827a190a04cc01501321cf232ac1132091187632a861c8e7b123c55b83310e320c0450d834b1c491ace12f8df28133005404c8abb157e1abe247833508c60c022dec2a30b79026618f80150d5e026216fc95d12da0a8c47f414b8a96123c29e8d5d0601026654780991436023c1ab8fcf015102662258047098214f40ab85c7029620f404c813d11ad052e33f8a7702a2295c1c28491091e2b0416f814b0e7a113432586b3071d0b7e03a807305be2afc2c984aa8e7b20a404c813d11a51abe24786af06960c0419a8abe8d5f0c7c1c786af0c2a3c5a38cc48f066223622a7c55b09c2153a33fc05501ca02621b4c59309490c5e2a5848f0a7a0cd41b442df956e2ae402a805905be29dc4048ab4827f0cb427d40bb87d23d2a00ac0bb14ca0c5c00a83e1027e2d3433f840716920c8439e815502c2057c54d8b2d156628a409187191dba3a7c306473d827e19aa33fc13f0cfd0b7e2a1854b00aa0164208413f827e01cc03a8015084612ac5a9413f956602ec532804301f6356c00a831707fe2a141f0813f1e962a6a09fc0bb14ca054c0a8813f165a28a438c8898802b02ec53280151f6e2a1416f804310f21ce44f6815302a22cb451487190e7921e618b801508f919fe54282df0cd7152c29e83d485bf02ec5328155153622ec5594015862e060454282df002a2a6a16fc17b062d005618b80bb14ca010c2a58491091e14f45598115117600540ae8b2d05be2d2c0c480fb07aa18ec75d861516923c5c520830780a637b216fcf03022a02ec5328f91169206247a5863f07d219fc5a689310b120b7c58d859916a50b7e127811504a221e457482811a6a08fc56840159566) (ReplayFast.packedGroup 6 0x214422d882b095211c442f85690b1626941ed8d3f0eb1162e2ab8043008e1cbc39686d50be6162c6ed841708960f5a2c8c85108b6155c25485690862164420b83b31056269439786d50b151646254882b0086011c1eb844b067e140c298843910be21142b2859088c31d3c16287e4803f12a430f850b08b6118442f801f10561dfc28184550c4a173429e8d3d0f8e0ecc1528f7a88ab112c22a839f1099187e03e80770082011c231805a88c301e4021804700fa1594230861e8c4b01e4021804700fa187e1eb8e7707b911c61d68043008e159423844a98952218a2f0c0770082011c03e84610e360db42f083a08c1f121c6d244fb83e631f2254c2d10eb111c622b83dc8877010c0238dc8862b139c21d42cd83ea1dca02dc3a106d9007e27084e90f050036006808b059a0ecc006808b003e016c23883151aa511c6166800d0116105641583db88e22112166c00d01160b3443143b3909a11bc41543299bee0a7c6ea42cb908611c4413405d859611b402e42cb909611bc411405d88d620fa02dc00d0eb2022a006c2cd001a0b2c3b6400d801a0b2c3a984710ea1003602c805508d2161c20a83b305961d44237875480170ca481d400980b600340058009000e091c02e8e3487a70304016802b1fa20c520d0c1a11c4e3c221c7c3bd079a15421b8c01505ee152c29e83dc86d3005417b854b0a7a0f6a183c0410922123c18342378a86152c11b8410868b005417b866a846f0cac76040bb865a0c52056c48f11b90266175830a812f194c08040158132005404b8719015a046c1a2823701763ce20a5c51b06d102ee04c801501760f2c1e180ad0236052c1a58623037a03dc51182431d7e287211bc099002a02ec1e583c3012e1c64056811b02960d2c11b43458132005405d83cb0786025c38c80ad0236052c1a588fb046f28cc103cf39037b27143118d090151025e04b801501760f0c1e5814b099a13041b88207037a2d8c5868237039e2c9a0dec4c1040e005405d83c30796052c2668371068a06f411bc23700a20c7c1c741bd812e12440e181bd1da10e3e04c80ad02361b6432a8aa10cfe2a3211bc0ad002a02ec199809916ba13ec11b434596c6081e05d8015040e16641e94207802a02ec1998345094a12a421181c303ba38241038099015a046c0c786c30c7a0c7c311838e840f02b45908ad70c66081a1a2c099015a046c01d8097002a02ec19984c9098214a42c98f9d0956070c0eb8f9b10520d143128601071e0c7c5908f8b15ad0e3e0568ad31f162c721a2c63f040f026450180ad802a3e6c00a80bb07860f2c0a5834b0132299c0568a6b063e081c1ca86b70c8a062a103c01501760f2c2878a7106d229ba056c099012e005405d83cb14ba0f0c0a5834b09221c6450a8a6f11f6297c090818f0c7a271405681f11d7a296204bc01501760f0c1e5814b06661334260809706e23a9c5378345040e02621a2c01501760ccc26083c30796052c266809706e23a9c1a58099008e28cc0778f6f1542292c0298d01046f3d4454642078236151a077ce310c1e3d4a04bc20702ae005438c80bb07860f2c0a5834b013208dc5358a55012e28dc077861f0c2a1adc31d818900ce0e3c7cd837b14cd03be00a80bb07963c5c7cd8a66812f1244354801501760f2c11b8a590e3229ac1038157068a0ccc04c80470a96153402980970cde413c6ad8a5b14be03bc02781c5024213ec5338609863e35ea11bc0150132011c11b8053012e356c06a8faa846f081c0ab80150e32026411b86af072e29d400a80bb019a011c199820702ae04ac04581e115410e5e06c8faa846f026408d805500b218247a8801501760f0c1e5814b069602645438a39063e08da103c0cd09221aa400a871901760ccc0238207072e413c6c4805500b218243578a87147229e4541837b048e1f0a357cf510131182604c8f511511107618f83b6872f005405d82070132046c24886a907963bbc104cf3f01ed081e00a80bb079612443548345019a1c641998099008e29ac1038055025613ec6c4808b14ce297c0e18051063e3f52103c099002a02ec1e584910d522964529839704123bbc52f8207039a296c1288eae872f026408a801501760f2c38c8a6b078603340a5834b0666011c8278d8900b2299c18f841c817702ec00a86af072d14762488ed10d5237421cbc3970a3a18245378ec700ca02646e88df3049e097c8288a8c8d6720a43598ec28c13182428e46d981b2180a304c1c309222c9c0e681a715b9147604c8015017637d470783cf0d8629ba24ac05114cd0e5e00a83cf01750e460e581cf15ba3b1c593428583c6357a133c49103aa06f612d81bc828b0fa420d40fd80aa244207cc55f0dbd02ee04c8015008e152c247853d028a0cd418083d901fa0d2c75f82670e32054405886d901f212ac2548d3900aa014c02480570b12143c2a780bb16be2b645ac8a4715e20c7c01e837b072102ee6c88a9d16ae02ec5444267828a152c24780151d7e14f41ec80fb01fa0cd41808099099a13041b886ed1d4e099c1cb8b091592048c14286eb092a071457042859d7e005419a84c1091e0c0426683711d4e2b2428e828510a61f2c0cf8780892b0cd47538b09008e1bac3048ae11d8229f40278e09092a2c0228ec015066a123c180809901f60d2c02384911de600d40468f68872f))) (q (ReplayFast.packedGroup 6 0x1dc202ec07b00f2093c144843b00360a7415481f700b601744448983102501762b7827503ee0174407825310e901762ef8275008a321c2708faf0ef5006e00d803783ee01b200dc04503ee016c00680790036007403d8037110e1f643c5888305760a940dc82890fea21bc0cf8461183100de02d807900f600dc3ef85df05760a243dd81f70fb6016c3ef84711b361efc02e874288e301ec006801d037201e400d8ccd1942094461584618582042201bc04503ee003403c801b003a01ec2ac819d057606e414482c1056a00dc0848805101e1dec3f082a505db067c60c419d80b6218a05ec275199900de006801d057601e400d82c1021201ec0dc81f7006e1fdc3cb8fe90eed00de00c800d00ee02f413a856f0e7608b42d68043008200dc0228047053e39fc60c8ba319962ffc58b8c9b17a23084344819d1b46013c04780d705da17ac3108f9f18a910ee02d87df05821d0a0fbd08503ed0d3e6598ba103ea3202102c1e904090b362af8df0855321bc4068db30f1507de02d88731ade178c2f2887f001a1edc03d807d095e1f7c3c8800d00ee011403d8215033e089c63f405b80b60aa40fb878b0bc610ec69241f7859607dc166846100b60aa41a7819f08b6178c23844618fae08543b942cd83ee016c1548077001a01ec1138041008a11843ec87730bc632045d081f50599118603b81f7001a01ec11382a900b6010c02284610f16178c6408bfd0486091c65682d31965118616581f700b60aa41a78077001a01ec1138045033e32042f1843b18f20a7c406805d0ed110ee156805a869f01dc006807b044e0114436878310de1f3410a85e3190214bc166c2ad19650aa602d81f70596003403c80770082011403d8589059a093c1448227069e0aa421d886d0f061f3410a8275195231dc0fa8b98887707dc16585570876118410a8e070ee5118603d80790b12093c1448041008a1f5c3c4819f04ea320c0f98b8c887707dc1658d690e5e1b542b48e750fae09d46a742cd893e016c21d82a900f607dc03e8589095e15a41658505001a01dc1138517059a1182297c043008207d41238b78859b0104022855709b231fc7448b9f196208fc166451783ee145a24fc43b03ee127c28bc7f3058a1d9224fc43b059608541578776887701ec0fb807d0b1212bc2b482cb0086011424f843b042a1e0c3bd87730aae0f6c70b823f04822fe224fc56903ee0b2c40587d707b60a7c3c4443b887639d43c1443b9cea20147fb87cc869f07dc16584b910161dec7ff880483ef07dc02dc05b10bd07de0fb834f0082179421d849f03e20ab45d5449f869e07dc2f28471887601141568c8e88770104022880683ef07dc14e902100b61f6c02d81f7053a0d3c14f880f00ba1daa0fbc05b20b207dc43843db845a387a0fbc05b20b21f6c165834f03ca07dc32b86d11bed0d3e02d90590f190b2e00687a484970a841d9405d808601040a0816480b7017440c846300b5017612584f70b92010c023805d0cbe158c77f8845059610ec426405d80b6112c1258555202e1c7468c8d4880b7092c28785b70b9201dc03d807d00b60d2c1d1805d0bd212bc2c5405d80b6010c023824b0ac63bfc1ee83ad00ba0d3c6bb8844869f1994426405b9032092c28780770082011c03e805a849711c4125800d07b60d3c24f87a30a621e7a24fc043008211640a682a702d90d3e3bf847107b60d3c3e68c730e3a34646b484618fde0b143af434f83ca141412584e70b52121c1a782a5093e1bbc3968d6908c1127e19e87c0869f0794282824b0b52378429a8725067a370c24f834f1a3e1f0224fcde10e3a34646b487250cb2092c0f284e703f2067c230c2af0f750f6e12584e708c2127c3bd83db1009127e6cd849e87b7121c28284e70b5207941ed8dd90e4a1efc6e186590de60a940cf8d1f069e07e2230c00d0f2a1dc43d484558cc631ca125c24b0efd0ece0f4852e849713a400683b30aea092c3d787d70a0a1574806424b8b6e01b400685e108b61f1c639822b04ea0a94391871d0ce634641258d69033e1ea21d9c5170bc21f1c40c8c730e3a3464274845b08c234744d2884508d20ecc22a81da88c300343cf8dd908c21ff22f0c5550aba1f6228bc85b0b6e01b62f3806c896308ac30744a98aea12c220ac4f70a2d007e6f38dbb1a3d003620a862510be003400f878288e315743e3400d803e00346f082c31b361dea006c07b00f201dc03e800d09521c7468c8d850f09007e00f804700863bfc03d807900ee01f400684a908e236144248d1d106511c639685f318e61f34274855b05860f6a20ac41510a110e60268654882b187c3f58047003e010c77f84a9108a10542258ddb10be17842388819109a0cfc21c84fd10ad1056023801f00863bfc322872d082919160238043003e158c1ee83a5095215d424385a90c8a217c2ad882504561f1a322cd270d8e011c021801f0ac60f741d6884d09523bfc02e83a50082178440c833f087a04d40b6829d05561dfc7d188008c4b41ac00f461f8c3e007c02380431dfe1c7468c84158952105425485750b96361428188328c3f007c02380431dfe1c7468c84a90fd234743f245cd89ee136c74945918aea1a921edcc730b760a8c3df42cb867e113421c405d8b920174165401f803e0f6c40c458b8082011c5dd8cf906aa343a1edc591109a) (q (ReplayFast.packedGroup 6 0xcc41b047ab867610ba3d4cc5317fa1e561cb8c3e86c3033c3ca4335866a0d82140c1cf023a39a414047a586ca3a023c4c789170207c460d47a387f60c4a3cfc04b177d0c4e704831305eb0bd41ee4797981a1e1461c47959e523dca3c8c0e502191e3623183988413046c104419d8c4606723c5c2e7057e17a23c4cb811dba303a07bc11d1cd603da37ec6fd12f91e1621783e11df91e0e19684010f0304ac217426381be09a413186788eff1304266836e84d309a47ca426384c60e3a3bdc37b1e2e1a8c04c462b8c561dec0e38c9c8ef732ac315c1c9039e325a105c25d2015074e31581ba8373082c0e981b88023080400841a187f206823bbcf4320d11dce08e860283ef0e040fb47718ee21dcc5dc8353175d1dce1aa835719ed1dc667a8bb506b6342a3b5cbcf06f632ea3b4c9cd06fa0de45ee476596ea0dec5d8453b977a0dec6044019864600621a7c34f100e14ea233c2a303ce13a4233828c8eb31c74697875913ea422425c89f30ebf41ac22d47598eb20a8c84289f28eb31c746979043057e253a399c1e705461cca3aacde91ad1191602986448ea70c7c798474f864e03d20d1c11d0486068a3a5c03b1c7d1d1e7c18e808e87033c1988f568e7b03947dc473b81ae3b1239cc5a71bc91cae0429014805300ac0144725916e231444c8db311c911b6236891c8e330c9c20f40c98192022a376c6ed11dd00a6014823a8e0f015c0eb808a832f065c0d4446d88da246a37ec97108da25ba376cfed11bd13ee74c84fb03de07d45ce44fb89f62e4a375c389122d1b9e0418089044d103e2bf840e8dbf268c80789948db300fc01e8039171d1b1675688ee8d8726f44e040c1830a0af406046b5814a3682296c5650a591abe2ae82a120e90d1e1a3834900691aa67528bc68d4b11dc72643d58aa20f5417b80148d371a6c6b8897c8d3741ac6b8892b0d3635c44fa469b88b60abc6fb8dc30e2e35c47d889908cff08b430746778846116a0a2c1190642051221dc2a1087519ae19f84f7158e41cc39841379eaa0d5434d409781b604da008c1c71ca2186405b800f0022025a332cfcb20ad197e1958f808cb3177422d45ff824a17fa19cc339074506c677b861d0361195e2d58f92873b0cc41ce46558b320b9a329c24d1ba607e2324c1c71b51190e77182470c92189c1ba43f58aee0c2427f846b06820e9c1fa8382801b003432140fd801a03f2322c00d13f918ce0068d0089eb003427a4625801a1ce2250c00d0941181600686048c3f00347e2461b801a36220f6c00d03d917de0068d328bc700343d545e1801a1f422dec00d0f6516e60068d508473003411c458b801a356a2b7c00d1a7100d60068034811700340454545822e126a29dcbab03e2323a29bce571e1d137627284dc883b014420e45358b4e14d2298c4d91cf114be2ab86b48a33157480d40f989ca03e2194c1e70651145e27485bc895f0a7c257437582260dd2285c0d91dd1026618e8098801307d400444e7838a3db2154c3ab055113762ac8e8489ab132c72344b78ab214da257c55f1529128e2d58fd2893f15642fb449b807e3c8a238c2ef1eb111867e58f1880330d54719860d0152001c009801883ef044c06b83ef03ee3b3221dc5f31a4e08b473984b7051910462b085c680db0eac211806c8597120c6b142c98fce3de43d042a980b20154211857f082109ee44d8893061222520d0c2630aa1064e0c981a081870ffc6f140bf8246063a050c1f31db9027e05080c3017e0e841cd809f0a16135212dc00d1e8d094e1f78f4a84930ccc71e41ff823a07f6319818683ef186c34a80b900260c2a0eac11d048609ea0ddc2eb063a0bf20ccc1d5033208ec15881b8833b0c8c01f81210bf901f61758f3480f7161c2a2853b1c120c6419683d480f3161c2058411020e120203bc49b0dce0e0a036c56307b101762bf85630945016e0e78047823a1b62022cc730cee08ac13a82cc808705cc7e040418232040a00ec00d011636240f0859c8037003402a8db8803300fc1aa83230e1d00360ce81f705821dac0ce82b505821d2c00684db05963ebc3e3400d803621b403b807d0742011c020800d0036207c1b6844b03ee21f43e3904d033e1e22006c82b0596016c00d806d00ee006c006807b044e01f41a5839d003203043e380410086085402e81f1003a2dca021c4eb03ca01dc00d800d00f6089c283833d00fa0d2c1ce87c703ee010c0228b0717f631ec5818249048e1bbc7e186fd0e4a14642dd887c80b7006c0fb878900b61e32036c38910b500760068043008200740228b7d17222e6c12182011319017600d81f710fa139c3e3855d00ee01f41a5839d033a0104022804715aa32445c8835b0eca274c38e90070592202a02dc38909ba01dc03e801b06960e743e38043008a011c2d3855d00b616ec2dc805d06b632441238c0480bb010c020804516fa091c5c8405b87121374283807700fa006c1a5839d0032003406087c7003a01ec392871d0dba146402d8a450d8a07f40dd8bca80b70e2426e800d00860074022807b03fe08043628aed14d22b540dc825b04862c7a01bc55d202d006e01b801b054e016c02e806d057621ca036c05d0876006c14e87ef10de003413a856f0f522014129886680bb01740ce82bb05821d1a02ec43b0abe006c14e800d045601743d882750e0e) (ReplayFast.packedGroup 6 0x12946b1836d070a14bc6644297a10a1e2c15f802905820f1c1e581f70a1e12b415a89bb0dae1c3a0fbc78b0a1e00a40fb8299052d03160628cfa853315f41e6858505b216720fbc029052e057c3c5801d1ad612fc014829702ba07dc16084cb0a1e0b9c1e58e430856348c419823a852f00a41e38029058200743c584451ad612fc2d884c90afa143482983cb079a0ef4179855105320a5a297c52f042a14da222c01d0f1635ac2658445097e414c01482c107960bcc28783991026217c685472b82a206122ebc1150dc9161606681e110e900a601482c104f514de29b88a28a5f225444d889307ea225a13dc4170a5d00a6014827b0ac30cdc067850f074109ee3c5801d00521ebc428850d05820ad4835810b1146235c4619083116907de2b085c082171da44ee89cc81cf222413d4029803a1e2c2d881f700520b046f18fbd0b0a039c2eb84c90216132472083c505e514de45388ab07ea2292014c50f00521e2c252888683ef0b040fb82bb1bc507de28781f7057e00a439541f78052143c25680290f1607dc43988530576056c42b41f78f16007415f8851058200a428781671afe14dc0fb4773983e1d4e7a88bfc8daf33e4688835b1775154e6388397189507de42f81f6887310e43b98c2683ef1f1c61a8c0b19fa34340fb8be089ab1fac65143b986f21d4a14bc50f0732203a075c11b02423002062c38117bd00a601485530a1e1e2c00e857d1ad600a42b1846309aa0b4c6c5859c805300743c580290ac635ac264857d0b620b0415a82bb018a05bc1dc845901d61542062c01d0f160aec15a8d6b097e00a416086d70a1a15f426485b10a1e0e64265815b1a4603ac720880e805316c400e878b1ad613242be856302ce0ee42a8850f073210ac216850d0582042c0b2829705760b5416980290b3a031406987070a1e0e6442f88bf111330d4653825119a5221e6388c391ea2303242bc85705cd220e4e28f268fd70944618472592a6252c2268944803b007415a872481d703ac3f5401198a62f144418c170022313200ec17b0039220e62c8c1704a2313243fc7410ec606bc3a4487d9b3e3c5a43dc8b9111e0a8c458401d803a2e5443d47ab87960db2382ca3114750d2608a8121184d02c6058816a85e712fc81f427b997e329c6698c3517c2045c008401d803a116443d401d869205a4097850f003a14dc3c587ab0582217c687423b9026344200ec2c10ac621ec4f6857d0e0a10ac7a182f30f1610b41a4816b02d203ec15a82bb04763cac012801d0a1e0e6442f8ce3197e33f464981ef04f521ee160847c90e321c465e4879903a2184226884e90eb0afc113401d819a0072407c9bb0ee21c3a367cbbb0ee23d4a1a4c6cf05821e2c28783490a6e0f1c1e5815d0ee2233a3bbc07500e210ba367c3490f16143c256887288bf3dac1a986cf08a50d2622f816105aa143c1cc83488e1f234445988c11f5e2282279c115024230721a4c45f05823edc3c5842b07961ddc43a8f4306920bcc0ae870f197e0afc16980c5101e13ca43ac7770f16342c83582c110251dde160885e8e1f31c46278b890b3200e438744f3976a1b945f044d383ba373a22fc78b058211f422f83ad0a1e10ac2b185b108b21ddc1ee84d3099613ca439cc7118960e5c6064871986633446528bdf10b7045c42d486f82e637f2436c36b02be1dfa1b5c4c1099a0daa433c4c1099a0dca431c0df2045217e467838911a9216e12880108f3f01343cf479182561e4242bc1310511042e095810a90a7022472d40c983c203223edc3ad076a358c818452f91ce239446d88d50a5e116a085c5b10216378c2c28e708f671ecc3ed4851865a0c62426c1e71d95212e26c85571d1a40da424c89105422272422c11b1af5210e28784a4907f1bac489483388c60dcc1b580b1074109fe090827e829f0144027804b179100ae015814e905700ec01f803916f5209e3f28a6e9047208c0c347898c7618f431689c50f123b1400780db01522e123cfc0510f3d1f6e3ed8bed022e2fd2387c82718be31946308c691712315c60a82eb06b6073c08b870e904f01440268c2e904b143c7f147a387920ccc1e183cb0f451fd628784a50c5513ce17b801505e213ca315c62b195618ac3fa4823822a0484612481f807600f401c8b7690332394476889908aa22da3acc92313e625d44c4899f0eb231ca409c8cf1026237a0a7c02f029d204e22688ec87630ec41d68fe68f170b6c84285dd0a1e0b5c16e878b056a0b0445b88c51152420c476480f822a0484611480d81263f32405c2bf0e571b9c395842e900f0cdc72947f3807e1fca30fc0730c3d1ece08d87b2900b04547f981869003090c07b409d813a3d92315c1cb039e18ac64246e5811e061c372863d042a3ae23fec03f0c0218341ad8f2700261c3a3fbccb5063a32e23fac62b0fe9065e0cb81a909221542315c1c31d3a18aa3fac1cd18fd1fce1918d7a8fdf00fc6bd47eb8052053a0dec35703791fa61f08e088fcb00ec76a47e1813a05dc0a747df811e3c623edc11d0236044c60947d9962a2c442a840c980a603223ebcc3f17423d8c65b47d19e5202ca3e6ccc707ce307a13ec25104f91f1e687831f1a0d1f065e78e2517411efe219844e8f77304461a8bc11e2e30c23dbc1150cc91ece090811517dd1ec602980c701151ebe15f8ed286c3))))) (q (q (q (ReplayFast.packedGroup 6 0xae424142918a760a422a9c9a9125625f425789f4829f053c4d443738ad20dcc2e582910e5a23e47f789528a8b14ec4bd895f12fa240449a84e9076514ee2a2853b054a36c22a2c97b12be0a8c480453b92520a7c4d3428d8ad20a3229bd07b08f50f66120820887630ec41ec434386860e6228fd06f1e85146e48782a512c10f6e15083da8a27146c28f82e68597418416545118b5a19fa1d7c3af07ae377c2f143399b160ce210ac2151401026e2b18dd68107158c6eb8f430136020c73d44f39a7626a2268c89911aa3fc447640eb81d6269a261c4c5099614a225fc9f5133e12e44c440eb81d6281a256c4ed0b7d125e4b389131cfe2652212c24303e223f21eec01506b60d4c51643c58e5e19cc3988dc3033e0e2668f904b0499027e065809e83ef07dc4ca414f940e25f40a7892a86e7269c4868ff1132d0bce2818f7a851b173c3968d270be60a34819843b08ce2402146d019134d098e19d83370a4d06f64be892b1fd225520c9c8ed116e231444c814f8aaa13a4116811d83ce17ea084c3371f0103be00a831d16b903ae25c898e81a7208414681e71119021e077895280b7288c50c8a15143a064c50f401185aa0b5c02d8b710022056c287801100b6021c19d8d8b0e0e35b4721816102c62ca457b8adf154629c451a8192815734ac82b405b8022056c30f80d30022016c05584630711034e287878d002102ae2018011078a016c21283c702122a94561839714e5016e008816304c60cec0088423078e016c21280ab17ee1e1460b40ab85a6098c211805b0a1e00441e1842506760f1c24b83990f660f840de818706e618ec31683dd06aa30b43c28c0680b7098c0088423078e1e0c08383c31d36016c6298c3b18ce2fdc62c8c6301b2014408e81cf063a180a02dc263020e108c74d833b00220f1c09583c30a1e1e0c1ff805502fa02ac1cc80d30e0e022c0a781c303ba016a055c34b0155016e075881f05e6016c055c0eb0e1e02ac10c82170db502ae4158409030e35ec31e89c5095a0c745ec80ab175d12b66228f53176102ae31d863d0c2a27140554497869606f63d983e103790fde7a58c3e87bb2dfc3808b82837b06f40c3863b0c7a18b44e283dd17e208ec5bf43dd8e0230447a98b8287130f8442f8373986a31ac7a58c4686db1a7418741bd97ee2e2c61d81bd182d098e30f8011078e30340ad8552847718ec31e862d138a38b408141ff81b63d220dec7011b2e3d4a0d0c0db1d8903be50389a712f61a344fc40118022187c211850f2005016e1c68d7a8023108c421805b0756187c00880ef07fe055c2218d1106da344a077c05b084a1084211861f02ba1e5a02dc0ef07fe0eac30f801100b6054c221867904c60aec7ed8b6e80b7187c02d8d11177631c4606811b031e18f40de8d0e80b703bc0088167054e0ffc30f850f00b600ac16981a918e2335c60681ff192903be30f81a100220f841568c7118720454077815306e503be5dd8c71189603bc11d43739e6e30320d0c50f0dae187c6648c3917760684638436d9e9a312a11dc23b086231c408a8c4b012218e20d0c5d717d5042673881a102110d2608d88ea833316ac7ec40e381c6066213fc04b1cc907560e681d48497014c31940038232000a03bc4ff00ed08564e883891371076e127827e81cf37ec82a401185a6004202dc1db07310046073815d01ce409c00882d7042a0d243d48409097e144c16082a7057a0ae41b6818507f6016c25685110a7624ac486820911f2092c494436d87fe10040858511122d0d26211842107560b5c07380110a1e1c6c2b283dd1f2e02046fc887285e7302c66981ff192508562b080e781ce0f2c10a80110c3e108c28784a50ee2344462582f30d9e0ffc3098d130d1e1efa179cc7118961b3c4e2863d1045085628783990a1e1b5c07383cb05e6004410a82d706da0d2c1c282bd05720acc1a483ff08021c3c33b87590cf6125a1a4c3cb06e6219c1e684230696143c1f0818507f60fdc07d85371e560d2436c8187094a1fd43c4879f0fee31442798d7a86e7130c2688372842b108c10a871a86db11e438f40e782ce00460bb81570c3e35bc160815302e6187c21084250a1e00441cc80d3110e1514383858501cd004615c82bd0f66050421184090842109428783e10dca1cac04081c31c8a0db44438f5d0e0e207c07380110a2235ec1c589168e57108c21084250a1e37e43cb470f998e39643e046e5983e2ff4629873b13ae3ea236dc187043618ec0e78615174e415c5e946d781962e9230fc423042b143c3c582ad0bd102ae055821520ad161615682a7057a0ae4288883e812f024c04b45458ee6314a288c2150a22125c4a9893d0e6624ea29bcc5918a6305c6338c63039e1512297cc530a1b0e5c5fe44bf98d6302c1cb8c46895b10243d9805b031218ec30a87bb1ea22fcc7088bbc80b7319c5fb8c5918d630ec18f805a81df0d2c5dd836d01de0f2c6064497925608544aa446d8db6125a226c46d1255111630f8dce8857276470a89f4868f0d1c5d6835317650d1e1ab835b19e50b465f28cc3176e335463681210dc90a667478e18852f07bc0f98b8684f70d1c7a141f7933611344d340299f6e0b3c431401d8a1e07dc40581f704f60a5c014801d05a20b3c76988630e550a5e01483c7079607dc3c5801d082e143c16082bf052e) (q (ReplayFast.packedGroup 6 0x3b42c98281091e108c79d8267002a2b045b28adf14e22a8c59481cd033a3c22140c19b01da164c11bc5890a86152c2a6853d0fb229c45948b6d0501066e07685990b2e2dc2076c54902d20da40aa8345033603b411b895908c60ce2141c7ef0029099e279866f105108de267854d0b420a6c1b4819b05be057c835853b0a3d07c655b8eab1fc5066e1b48545068a0da41b7815f1d8e07c42ca819b0506099c262823684cf037c1334237846e12c448484290ad9099e2a1854b00aa218c33c85bd015a0f520f8c36906de057c7638161025a005401f85430a7a166c6cc8ea91b02099c588850f03e22bdc24b804f052e13ec12d80df019602b426284291af6164214bc04f002a00fc02a8059098a10a46bd8a8f14360a5c3244591883e35ca27dc25b019616f20f8c015007e2cdc54c84d1144e2b3c57e8ae7064a07c4027864886df0da42a2854902d241ac1b48ec70b220dbc2ca8161157e133c2a6829b09e2066c172853b1d9e134427d436f802a0bdc26684c10b220dbc76385a10b7e2adc5538a1b15620d540fa89128b7f3b1c2d084c10a7a1704267854d053613c400a803f033614ec57384d1159e013c33345a182c20da22c8c3690a92057c0b4458580ea01bc1cd456d9ba2005401f8d7b157d154e00a8edd1dd62a722a7c1811bdd10a621480148a8b15240aa81688a6f005401f85fd1af6271455b8a8f1ec6286a28fc01505ee2ac45998a271f922a62288caa7038a2aa2285cadf038a2bda27dc015007e063c6bd863d092e27145108b051ec62a4a268cab102462cda265c4cb1232072c56544c58a9e131216fc4d105be2ae2279c0510096290a278c01506460c945af44d994da3bb2268c12502462ab2265c91915f1131655c811914ed12c6027804d14f512be57781c515ad125e0e581c715890e8e03a806f0745113626484c10899114e26484c108a61492236c07500e612aa22bc457155a045c53b4457822a048453f44539b5a14a2227c1811f6d11361ff82630f0110ae1b38eb288530c741928b588023004400e44278342310a205c40b197d107e3828aaa882713b4840440b99762f3c65b877b187d0f8e4a3894b08de2552001c04d00050f56478840a818b03141bc837d17b50ed6214842701150ec622d897d12b612e44af43af864e29420fcc19f09ca07e2148c47b05210dce0f385ad1f8d0d0e2af83c48637136423642ff8af612c217ac4e90e1908f636a855909b208f430742f199ce30ac1f38cec80ef0c2403b41698a8605a2168cde10b7613a449142998aba1ce2149cdff1a521ae2148c6c319d90a3622b851e8443404c7bd421d9e76382417a41bd8076363c2854193802a0bdc3bf41698a7a15342a583d4829f0bbc74040ed8a7a150c2d040e1813621ea016cf65005a3d6204dc849053e0a94466408388f6053a015c09b20d6116c01580832082345c26b844d0856155c0de80e109e61bf407881e7053e08b40cf84af0d6a194a015c09b20d6116c2e2802b03da0acc076402b8136020c0c9802b02d205ac10e8299029d0876835845b0b8a03b674788ef11b6237c47288e90cd6233a015c193013641ac22d85c5010604d4015813d1d1e3c4c28880e101e205442df900509ee1cc43968d270fc20b6c16e82d10572125c7d984be81c33a3c1d784128057064c04d80ed01c2419c0a880f1005604d4835845b0b8a020c7478f13035214442df84f7200a1cc43968d2705b60b7416882dd092e13ec7d9892281db3f9c07684128327026c28f809b20d6171409a81430aa5026e04d8193037b07b415986ec8327026c04181ed0f360ac415782b311de236c46f88a9117e15cc1d385050b961cbc47688b7023a15741158b3d1b45047647684f11131026e041809b023a1dbc361414f829e061208ec0830a76339404d816902d6310462d811d2052053e15c8862823b048c59e8fb71852036c47688ef11b6231444c88b7031615741f181e70c761644733409b813604d429d811d09e61bf4226822d03ce0a4c6aa8727029e31cc503414f98e626fa08ec53b0106316c0a7818b0c7e1afc31e86cd19ca048c674811d0696026c3cd813508a6113c0c9853b167a15540de89df135227444be83a70ada0d041168da30b0906f615e853b1d160dcc2a241939b56107c66c831b06420bfc66e414f8106047404d834b0a76316c6728123026a053c0fd81930ac60ec4070815120ce2ea43328bd4832714ec0c9845a829f14ec62d8ce5024604d46bf81bd17aa116c2b1818f076218f40a889c51ede2ea208ec09b01061b0c29d813519d2339462d8123031618fc35f811d073233840a785890e3104760c586410cda07dc6a5853b0a1e0a443928221195e08740e381cb193e0694646409b8286026c04181350a76348c6b183430d8a338436f8fe31fca0a3411685710aba04720a7c5e919da343436f8fe305423f9204dc1350106348c3628d63076a026c0a7845a8137132c26285e701360bc475a8eb0829f14ec0a7853b09a1020e04185370a3e11ea2a9c45b0aca0ec46eb80f105ee16fc2a990050e62370c71788e48b7f268c4bb8925095e27ba288c9df135227a44be89b913ea15b41d3833f0a221616364843c8ac3404c2e5428d92261bac49241bd8a76064a041c08303da11ea041c47b090614dc2b0846902d6020c22d82bd01d60a340de89a88ac3) (ReplayFast.packedGroup 6 0x43c29e80090982171c00a853b1e3e07dc3928087159e124c1d940a3801a00241b8812f01462da2056c4f50a75028e0048abb0106005401f8daf094a03bc19d80a11616143c7908707038607745928af30242013c05187151ae624b40fd8ed301d9028e0048015063a0c8c5ad80ad16c102860418e5c80d7014c02c8009002a0bdc1b5808308da2d8c5258353097a205a006c54902d20026232800900de01d4231839b09821324041800908da003403582dd0a4d01ae04185e90f162172008c06f00ea0e82006c08308da2dc2004c465001a002416e80a2801300240af80a0801b1194004816109ea004400680a10106110403540a1801205540b084f5078e14ec268851e80d700240b08272801b057c004c00905ba02845b84009801a052c0358515157e2c345a081f315ba29bc5198e030396002408d86110e9501ae28a800d00d6052c26484c102b203f429380cf06ce1bc41b440fd9dde005417b8e55161a2d0456e80fd03de1dd2035c2db00d5003603580830a7a1294220814b09ea00346a184911d7a058c29d8192801b020c00681dd09560cec1b4400d8296020c252853d1a86052c2a684cf0a7a152c006854302b21124041806b0882129422584c902c63bbc2658d37021e07c41b484630676386425581d71b0e084424b824b157a107c1f141639cbe0da20a5c2d700d503be041856a80d7066c0358b71010603bc252406b96e2066c0418dad140a07740b18b6d146a2402006c00d00d6028c290878c81473aa45b8406b88ca003405184f500d6004207ecb41157e2c9c56e8a6f15420a040e681bc80d7020c00a82f7038236bc77084a50e06143c1978267052a3b6c0ce815f0a7601aa051c00d02c2020c26484c101420b8c11b40a1810636bc1b4405b81a20cdc30d400d88ca00341e3800d02be016c27a80830922028c07e80ad0852028416f82e7052e143c0d48015007e2c342658b4103e60ce438a40a1801a016c0af84f502aa028c07e80ad0852005401f8ec70d662afc5868391168207cc3c6850f043e1c543348123138a2a7c0508a2e81fb1304264852701060a5c5b840a38106129405180ef9b5a144a051c4c102be124475e8083094a055422584c90a52028c16f84cb01de013c2ef810f093a07c44d087871b6621a2051c083099e057c0aa84cd1e420cbc359814b01de131426880fd014605fc070414b89223af40a581cb0a762bf20a5c53b159d03be278853680b70584006c4650019004629d8b40801b0da40a584c10992016c293826301de0044215800d02c9052e041829701df2dc402dc01106d23aec041833b094a12ac790844d0386077422b8ec31dde0b9c0a584970fca0a0c52b4011892206a402d836916e20b8475d80ef0106132426084cb157e0044293844d0539004604185e90022056c07789771522092c1cb849480b7020c1b48ebb002a00fc2a1854b0a9a152429e833b094a12ac790844d038607740eb84570962058c0ad84630bc2042424b85fd138a016c6bd8b96801b10fc0069064852f174c2f442738106129422984c90982144c294419d89b20672035c4f1002a0bdc59984d100d5016e2a9805a846f148c801419d802a00fc560850b1af501ae0358511031e19043508395095d01ae00a803f00d635ec35b8395156d066e04184c9098214a480141938326005417b8afd14c62b3c5138b33084a2c62076cb0b15e60804524408381060b7404185430a7a066c2ce8ea9046e03b400a82f7033a0f1c211886d16d6016400a884710b220b440e830906a62d5a0cec0831db6066c11b819d1dde1f2a11bc0ed085a020c2a1853d03361674076833b0b7209ca041c297002a0bdc041836f01da0d1411b85930c560d2c05780fd08ae0054247842309363cec5ae436f852e0dc21a2c0ed0b320a5c260859709921494041801505ee0dac4038866853b0dbc0568ec2852f118c04141f18fba1f3c6b287d28107020c14b8236810712440d480ed046e164c0ce81f116d2020c58683dd168207cc489408381da108c1b8819d098210440a88e1913da1774041881283e308dc0f882978bce0e620f8c0ed078e03b400a82f70922123c77f8f3b035207c2125c015007e0a5a0f8c01505ee03b411b85930b2e06743158ee5098213242938eef03e238640b28abf04960a04761882683e313cc0f88fe305021f9453541f383de07cc50e423796e2067432a80ec833b005417b819d053a0d1411b82e3046e03b42a1853d08ba0cdc75480d107aa0e8222ec2370a8614f46c680ed033a08dc14e815d025e0cec0648b6b07ba207422e4497802a0c741918b5687ab24cc2ce4237833a005417b829d068a067414e815d01da08dc19b801505ee133477d810900de11721b7c45705050d160ae8866853b06741b84237a0d608dc0ce801505ee0dac1b8815d07ba0a744db89b11bc2259c3318912846f08dc0ce8b68846f067400a82f706d603b426484c10b2614a45f481dd06e22dac0ae83dd146a244a0cec1610a8614f40cd819d046e3aa41a24237833a08dc2f3878c852f0a046bd42378336150c29e859d1d7e08da0cec19b052e150c29e819d068b0b8c2ce4297833a123c076819b08463cec3158abf052e0ce60288b5c852f0a0400a82f71dca1fba140c11b0242297a0cec0ed0b260a040ad819c850313242608edb03ba14a45f4419d8336))) (q (ReplayFast.packedGroup 6 0x7a465d414f864a3cb207fc123031218fc35f814519761fa40918ba1031218fc35f8145197608ec1a5814f199103f610a8cc10246331c07f8c1f07ce236c07e840d17fa05445d08fa91f5a08ec192834b1992053c65b40ff9982085410f8bfd1f6e0f847d68325064203fa10fc215043e2f3c11282379c462e82112c215198a330410f8bcf0246081c1ab809d197d087e07883d71982331c09181871f5618ec007861508c202e465f838106621d0c65d8ba105de081c1a58ddc842b08540a88bfd1ea205cc60f4215998a33040918ba1031218ec31e8615138a08540bd8cc7043e2f3c0478f411e4e0e0407fc0ff196d088e1f083e91c1232ea10fc63f0d7e05c460f814507ce32ec11d834b0cbd08566608123198a062431e89c5197e0c9c7b88fad179e05e40b887cc842718f4108c6230c9508160ac8ba083fb00cc75e41f797fa05445d041f1864e0c7c1918cc119761e8c65b41ef84122ff20f6c15b05cd07a602881d702a22e8401c8e631af907761928321196e32ec1778e0c83af2c540918121022a046c6608cad183e2ff433c8fb704c209641e683f9014506fe0f1856e80170d2c0f0800b196e0d6c70c8ba0801707841a581bf079633040f081e3195a04840ee8c81007a075c64c804f038635f40058cba837f07840f18cad0242077464081fd17f906f61e58d7d198106be0ae82e681ff3e6c65d40ed87c23eda070c3e901e9034e22c81ec817b0d5c7e4401d817a007416a82c1057e0b7415a80d301da084c7bf841301c103b647488a9113212d447340e181c203b2069c2b501a60b0416e82d5082603842ea819d05b207bc05e801d057e084c07640d3803a02f416a82c1057e0b7415a80ff045e1b9c0694133979a09445e040d38e2611f471c903501c2034c6718bd716861a2c47688a9113223541bb81bc81ff007405e822f05b20b0415f82dd056a168c474908511da136c07080d31aaa1c9c2dd855508b503b611780d31aaa1c9c076820511e623d44fb889a81db22b445789f7111902b6056860a817b0b0415d88be803b0b0415d82b5117a03b405e82d905820b7415a85a30afa232400e907081db067405e81d9056a0aec16082d505b206fc111822520d607a40768679035d03b611280bd033a0b7416c858f094215f42cf8133017a0b6415a82bb057e0b0416a89a1037e41ac07f88b104560954076894083d341ac1da8de3035f224446388b101c20bb205ec2b50582232c16e81af0b6e0b6416a88b101c202f20d7d08505820ad4466419d85820ad43a682d905aa0b0415f82bb05ba07c43a481f300de01cc0f4819d035e1ed20f4c06f00e621dc0d7c5651a86089a0cec1e9035e14040ce86611ab21a120f9c2a10e8907c616082bf042607cc0f8874083e70aec160874883e308143b141ef850e36fc2dc40ed8afa176c2d8893911ee0a9449f81d9033e30642d18563050e03b20e0c76101d906f62d382f483470a94166419d9a9a0b9a0cbc0550b49064e1928fac82cb09e41d7414b88f205940a5819313224164500897d04ea24ac14f84b713e9064e2b283ab0b5e161c4be8465055a417449584ad053e27d40cb82150732067c644414b8ad20594234814b0aca0eac0c9896b045a119448b84ad053e271c1e285608327059423489a50e621b740c9856508ca4174256896712ea14c44bb419388d2269425c816508f215941d5828b045a0ae4232890b053e0d0c25f4165829611a40b285690326273c4b582a1122e13a474984fd1391064e0b2846908ea052c0c9419b85160ae415e83b1131e0f6c49d4193851614ec28189a50e621cb42f985ad05a2279c49489f30682079c243907682cb11e40b28a0682d313fc24483410b5a13a40f3884d06e63a0c38e84350a2d059623c897d02c727d41508de10cc624aa0a5c5570ab225d2043c22d053e156427b8573033e0ca425b84dd01f2212c18d81cf010d04fe15685651a8626ca09bc5751fbd04a62bf85630756028a08cc61d20ad043e2b284a70fb503f608c8e2a801b023c00640fb8aee01da077c3211f5900260048f3c81db00246bc409f8012027a073c0091c75038e004838e8177002449340af80120f02056c0091ce1028e0048550814300241d585b50ac6168c207812901cd0236175830e810f0ea478a400d86460032035c11700d5020e12b80e280d7072413e4015839a068a006c3551eaa1ac41ca4009810600342368abf01060034236805900aa01bc02b8075001200545b48a8d16ba01ac08a839b0696147424d403586da17c2006c009002a0bdc00680af0b1603ec0048370801b028c0068009002a12442478371010e0cdc0508abf01f600d40468eb314660d6c054860d138a1a4431e818f002a019c08a82fb151a0bac09f8b5c8143021c0779008810f00340048371025e028c04180150922123c0438abf156e36bc077833b01421c1c19183531e42070c0ee8aa9155a2a9c02780fb006a02340568a1b172e1ff47028279122902b60ae84851225021e0048371002a0bdc248848f010e3b945b180fb006a02340568a33026e0bac05d8b5c815b0024260853d02ba171c0568b40810f00241b8812f010636bc25280ef067602843838f210386077407d808707ba020c00a845b103626c44898967124209e40cf87f315ad021e00486250992130429484cf02ba0c1c27a82110bbe) (q (ReplayFast.packedGroup 6 0x19e41e88008810308940404065998e002c66280fd02763d3461f400b98a601945e780a3183e002c66080e9197e02d461f8179042a331c1f380ff0cbe0d8c0c98cb681ff002c66080a3183e01945e780b5187e05e466383e718a6031e0778cba816b01945e780e9197e314c0638ba1016a27140058cc10146307c08a80db1ea60d2c32f8cbb1b6a38da074c0c7016a27140058cc10146307c0748c3f0fae088c3a740e9801633041938c530146307c0328bcf02f2331c1f38fac818f03a40328bcf001633040518c1f07ce031a074cc530146307c08a8db50146307c6298701034209cc5fe40b598a618f405181248017028c60f8065179e002c05a8cbf0c8a04bc0988bfd195a03a477382511932083c07f8701030632ec1f78cc681ff032c1e940e98c5a18ec0518c1f1f52314a05ac0a3183e087c0328bcf016a031e0c18cc6816b01945e780b502ee30fa05ac12f18a6028c60f8115016a2e847e48355012d02d60518c1f00ca2f3c629800b018e1ec43028333197632dc1f78f770c6a0682051c06502fa2f3a03fc3e51f5901960328c3f18a605cc60f811f18a6019461f8173183e01fc041c1550ea501fe6298065187e05cc60f814f18a6019461f8173183e04540c3863d138a01fc041816e812f0f2c65b408982b6055c6628ba1011e3c9c1a48cb70702099a041c15502a20f2c6628ba1196e023c79340818e022ff203fc065187e084c6298cc10246019461f8215030e18ec30a807f0fbe081203fcc531982048c0c3863f0d7e18f44e2863b0c2a019461f821508962c4c5878cbf02b22e8404780a9014e19947a084eb03ca141c1c0835f19760c94195841b07c20c62032cc5300ca307c08a8135016a061403f82c1030e11ec31d84310c6e025a03fc065183e314c08a83e103fd01962978135016a314c005805501be01940918121198232b412e820b07c202046a2842300fd01960c08cc70a5e019409a8c53010633143b78187086618ec31e86370d9a04e43df84511fba25c2041c0df024e314c58a83d1077e0f1c1e78009198232dc086832501fd01966298ef700ca307c08a8fca80cb01946298ef70c2a18ec58a8089032232b4041813d01be0f3407482690145064630a863b1f4e314a09ec0bf198102266298ef70c2a18ec09e406598a63bdc30a863b01123bdc0328191049e185431d812d18a6002c1448187022a048c60f8cc10846218a0c8c6150c76314c09eca0317f904967d48c1e81133e9c65640659932314c77b86150c76061c77b86190ca2139c640800b00ca06c40c881a6810b04547094081866e0ccc196840a801702045fe81e3001633040928085187e05cc0bd8c53183e331c1f38db50e7502060058085187e314c0aa82148017021461f81e300162e840ab902a8017002c0f1813d0802307c08b800b027a0fec6638401183e0f840428c3f18a605dc5e7808f08c232fc0408089030e3e1c11d413d90a6162409e81af183d04f60428c3f027a002c0f181c31d46076c62941af83c609bc0428c3f18a60b9c08fc1530ea5021662981bd0696078c09080851f922e82042c11f037a002c0f1826f03d2307c0d7808501122ff43c284630ac6108c10e41e9837a047c00581e304de0224200878308c6158c0d78312823f06f41a581e304de330409281f1174207a431e8623023e06bc5fe41f19f92314a0f4c0bf18a506f600581e301020224629812103d22e840de8cc703e2197c65f8fc9017a06241aa8cc50c7a32dc31183cf1c622ff20f8cc5301222f3c230824a837b06f40f48ba118a6002c0e1865f02fe32fc60f81f11e4906f662981e9174200e40f18121038610246bd8bcf18a602040448187101a18f44e2839b037a3d4a0f4c1e318a6048400581c301123acc65f81890c8238642048f6b1f3632da0dec387197d002e62981c303c632ec0fb8ba10016014413e80391fa9002e0de81e3024230fc0f48cbb01020224662800b179e09e4125c39b197d002e0fb8ba1037a078c0908c3f00163f220fbc1e90496078c09081bd187e32ec13c8cbf0e8632dc18e81f684f321f40c441f783c6048402881c30fdd06f60f1826f037a2e840ab82e6837b09e40f18cbb02e6307c08b8c5303ee331402881c300720d6c65b81bd0ea509e60b98cbb02b209e4629427d86420c7466083c3196d09e65d08213183e0fbc0bb8bcf07023d0430c86310e7605545fe41e9997607a413c8173187d09e662981e302420d2c0e18c531f9206245d0863b0c8218543508253196e1d0c65f8f171e3a2f3c0bf8cc684a7014401f831d1af507a61a58cbb183e314c0fb8c3f03d2094c66341e983c609bc1a58c1f022e314c0fb8c3f03d2060c5e741e9983e3d2c60f80db00a2070c1f48cc1093632dc0f483cb0c422ff430a8439060a38420fbcc1f03ee084e0bd8cc683ef314c0f1811707de061c109823b03ed09ce0a88c3e83c732b40f18cc884cf092465d4263813e2f3a12bc25904c2038a12ac63f04ee14fa125ce19179d08960aa83f6843f1d4c629400b801633220f4c3cb0c962ff20a7c1510ea5051619083e91f5903fe1f08fac81db33145d08123031218f40a78cb70c7e1afc31d861508d22c4c58780ff187e02f47e48ec9197e0d2c1ae835106623e045e785f91e82141c0f286ef0d4e0e0c19081451f5a03b460f40ff81fe307c7db83e1080e) (ReplayFast.packedGroup 6 0xa3202ec0ad0806378a023c5ef0b75007e40c801f118a1d6c3ab82ad20d6349422d85e50bb223a4477889911ca13dc2b48557116e0ca414f819f096e021c10c884b02ca0c6a022c6631ce5007e45b8899055e22fc115801f029a0a9c022906b11da157415284e9008e23a403680650bba01742718d810b45019645b855d003e0534477857509ee0192036c8df0b56236c15a86ed08fe0e9c2bd88ef1aee2cf46e54047916e41ac476855d003e053446f85ab029204d43ae85e7056a23940238315119e118c03688db074e0bfc364853311a901b62c485b5025219dc11c404788d20284376404591320abc45f88b708b6011c29688e511da0a940224047855e22fc45b806d008e2392036c8e9055e22fc45b845b04ea23b415284b711c901967ed8e92803f22dc00f88ed05560f7c47284c711320a6c11888bf008f41ac388845a803f22dc44c82a509d2157403288df0b560a9c15782b103d622fc454822b0102116c47281a9090e067c61e801f089610d402386750a7209342bd80f100da236a023c48703ca128c46a401f833e08ac152855d0eb6379c00f851919161c8c13884630ce6233c12682f9008d020644c82af117e07ac45b88df11ca09d411582a50b56121c0cf8519034606a43388c3d086a127a032c75d01a5010e021806517ad010e0218bc480d7074c0794043804a01cc03580551782045402c8bdd00ae2f340388073007a07140418bd9011202045de80430c4e0d8420e8be0810301645ee80551782054404083cb178603845f1408981062f6402b8bcd038a00f402a8bc1022a01645ee840916ea07d43218bbd01020f2c18b8be28107015c5e681c5007a01545e0811500b22f74204831d01062dd40fa865d0bfa190c1ad89c5177a2f9c76e81551785020e02b8bcd038a01c4037807300ea1f4402a805917ba2f0408a834b0935019603282d317a5020618e832117b20f2c5f1406b834e2f1a032cbc500ca015c02a8133100a2f02032c05700aa04cc3f6806500d601545e0805917ba0fa45f183e104de00943bb85890b02393c0408bd907963af4354406580aa2f0402c8bdd07d22f8c1f0807100c901ae02a8bc100b22f741f48be307c201c4041806500aa2f0402c8bdd07d22f8c1f0807100ea2f84035842e8107015c02a81330f790196032892e80d701645ee805500ae2f045e681c9022e162403586810e6e1072040cbe100aa015c5e0805917ba2f340e48117007e0204035841d0d0102065f0805504de015c1368231100600840138081047e11145e34081845202042698bc6810301545e0805917ba0fa45f183ed07e6015c5e681c9022e29342048243048a2ef425983c70532117c5f3406580aa2f0402c8bdd07d22f8c13780570b0209b42a0859d00de1bc402c8bdd00aa2f041f48be300e20f84497858900ae2f341a5806517a6045c0e4813301022f6418e82eb05f620bc34c408180e224bc2c48057179a01545e083cb177a192c314868300d6090c3848bc680cb0f841f48be30b3224ba021c24706e9002e629800b008633040408ba1010632fc044806508960d5c46787ab02dd019666280431982019461f815517fa020c65f80811742002c0eb83c3196e0d54103408980ca30fc0a98bfd010632fc0408ba10016075c0ad8cc506ae081a041c00b00ca30fc041809d179d020e0408ba100ca30fc0218cc10016075c0478083183e05d40728dbd198e32ec1c08fcc8107019461f80830086330419b80811742002c0eb8b15031218f44e2808917fa025c7b78262812f33140408ba1008633041ad80968113020400581d7031218f44e28065187e010c6608337162a03c40b78f51183e05d4663808904c502060058e23008633040058bcf013e026c0408cc706fa0e047ed8cbf19760cdc7298e8710a1026e04f8065187e055c659815117fa010c660800b029a051c05183371d661c8404d820881472ff40218cc1001632fc3b58dbd018d027e00588d48103019461f815117fa010c6608175018d01960218cc10016075c2868065179e024c0408cc5079632dc04f818902ba18f44418ba0813f02040058cb31e260472040c04319820f1c28640658a1a010c66083c700ca32fc00581d7198a02f411b4065808633040058b15066e027a021c06500862ff2032c065001602040748c3e8103028c032800b03ae020407680bf0c7e1afc6d58cb70e861c6465f408182be2e84040800b03ae061c31e89c51dba0d3c0d582e6814702d407e80a3187d03f60218bfd00ca002c074c15502a203b205ac08105cd028e0218bfd0b12002c0eb812d0146307c3ab81891e963c0c31f8419049e3e340e182888147037c7ba40438f2a028c02180c68147020465983d919590206032800b014602040b080ec81032ff4040845b016a031e7a88c1e816b028c5d0803900ca002c0eb875b1f56081c10480d9187e056c6628357197e07747d68d7b07c209dc39e8cac814705740ab87a88103028c0408c3f02ba1432051c081187e028c0b0850c8147019400580ed02cd020620b800b162a056c0a98bfd1ea2307c724806d0ac60702032c00b00ca0f8466383e7183e3edc20b850d187e1cf40f680fc80cb031c20b800b11b601940eb8db50102307c20280a317fa02d461f815b1966010c656824103dd02d600588db03ae36d40408c1f080a1434051c00b162a)))) (q (q (ReplayFast.packedGroup 6 0x2cd4243848b04ca09ac5088015015e2cac19282fd00e71a4c038c63d00cf014c0c38aae802b097c58b824f14c2005433e8b3f032a0754566401594c22c5c24386230c8e0054033406f8916121c17e405580aa29841278a11091a1224557806f07920eec0738b1700da03dc1218acd00e206d45728195167d01c6326901e80df09745958aaf00aa2984127848d0912121c58b806d00de2b940da864f0c461a4c71881bb152e2cbc200886e80df093c0d28801159901b60e481cd15ca019e0d28acc80b71a4c79c405785ca2d0a02ac05500b62aba02ac055162e28440e4805715c9016e127805314221234244805715ca06d402cc64d1fe9015e132826b01c50156508825680a72844557811b0246048408a8a61166a2c5c5408257155e0454540811b14c2037c0918b3500ce122c244848710c63a8c1f083cb165e1a7c595400586f2001200bc0171dbd0126159801e801b00340694047801a016a015c00d0055010e006827a806f00341424027801a096a011c00d1011008600685f6803b00346af40118116003600e884700220084427800d070a20b41a086ab10b1008600e80110b92008a00ec055003a0044029801f05660ae40c288030fda04d415e8f790f4d0076006806f00ea0e84010801d10c2009c09a8469002205340a1874d03e60a3a013c011003a172474a401d803a0044006806f00ea0acc15e82b90742008401b82a9004d00de15482b308d20044023872d08b600dc3f1843b0f7900de00884b913421d543ce40278ff2204425c888480431794010401d8022172400e868709010086006871b0aca0ab46a183a28023219401085df0021009665082511999008e006806f00ea0b2c1cd402190ca0034037807500420e8437b801e80432164006838500de01d442383a1105a008c20b89b507ea0082011c059108e2164416830900aa30c40068577070a33fc1f38d0500ee0d04010c84f08ee007a00ec58500190046008800d80da003400e88810046008401280270ece20dc2818088803b021c039806f09f2022401b801d00ae014c021800d00b20124041825110b61d2400582b7044d0126038807300de01d403684f901121db401b808108d2355c39886dd0e6a007402b80530086016402482d91b06002c08a81c70402086c6bd84df071640b2044c037003a015c036808108d2014c02180590566360c08a81870c76185415c82bd0112094404182d9001608047c480b70f721e7404a8d2c811304540c3863b0c5a3c0c40281010ff61f8c3cc857301ba0a4a043c06d10821d4415987ff05720af43f387a1097220ec835883d09b63ebc3e1408180de0164010805300aa042c420875105661ffc06082b9057a04d4164406d905a00dc02b82bf05820aec43f401d80a6010c02c805520c630c2006c037001a016402984690101003601b806d010e0224284800d107a13b400e400d806e01b404380890a120034277801d803a14a2006c07100de01d403987d1004e0c0401281a7006e01b404380890a1e003404b905b0f1d025e00e89f0801b014c021805906f61d940068cf0811300dc82d888a810f01b4038806f00e601d4043876d010e00dc044805700a6010c15f819d001608043a04089906213842ad82bb057e0ad43f387a10ffe41143be4087858201b442082bd006e015c15c8dc480af014c021805900ae328c1bd8ca680db00dc82d806d006e014c021807300ea20b46ab87310e5a1ba404380890956025c43b40899b8600dc0398075011212ac2f985030b52014c021805900ae01543e3885510d6121c6f084e120f2026c67e8c35194e0dfc12886ef0fe2080c3d682c30fa9026e029804300b2015c024805506f60ddc6188ca309aa1bbc08b8203036d022601b8053008601cc03a84ab0112382a04bc6f901130dec687408780a6010c02c808300e601d4255852a8107334c1bd8cce80db00dc02c805300da0206085882c80db172404485c9006e01c4037807300ea025c036844b0eba0eb40bd844709860b54040406d806e172404b80530086016402a82a9090605ec22c8c491a0630dc6378d0b012604541bd8fcc808f36146ab8834806f011c32c886500da020c043885d0b6e17a401b80898112025e154847a811341843ae403788d202242e8806f004200dc225875d02860b5c059816a806f1cb42f9803700ae014c02a82dd05b611644128870811311a415480890e5a35dc42340898b6e21e42f980370f95021e02385e708b5011e04185b700da162414b85df010601b4234875d05660ae415e8555008e15a42e7872d1a4e17cc40184b908ce1de2023c8150f721fec3c9822f09d2011a041c08310c21764156905d00da01bc01084650eba02cc159816b028611ec0a5880281071d7c43040818fa205aa036c82d00da020442786a5003d0206036805900aa02042358083108d020603688390102211a041c5831e2102061a080811d2e1b2c374870b10b102060298055026a1b8c00f406d80a601544168081068201b4235808310c901b64328847032e014c02c805500da1d740c281411e2219dc15488030ace12e40cd40839a3a0e9c39686c70eba40bc21e4081909e11643b781430eb901b62ec882d055a01bc02c8021004e014c03a886508ca4174036810f010202cc40e884f08de0d1a040c0c513c9011e151804680db3a3c1804065855a) (q (ReplayFast.packedGroup 6 0xbe00c8029005d008600f80190042041c167802f9c9a0a42010cc5d19ce0064676886307c200847d68cdf064a3e6c66d402d82460c9c7304023803233b41c0803119bd0066017854f0072337c0178c5d199a048401d8ce7004600f40bf8e09005a388c7db8cdb19c62eac019805f003100f601c8cdf0076339c011802f0812113c0194039807200ee0ba8c430076300c06c8fab18b900ee017844e807300bc2278ce706423174028802f180600cc2d98035872e310a019cc030066339a00dcccd039a006a019cc5d0076048c6bd8ccd18ba048c0c782550411006e00d8c8e805f31741f083ff19ce101c0778cde80470c9c0038e0d19c50086190807e803b0564675401b999a072400bcca1032a33ba00ace0919bd001e190832519be0bbc66d400180022a0400e8a6101ae001c59a802f008218bc0008a81003a08445304007803a005c0038a3d004200545958f850211001e245848d00022a0400e8a6101ae006c0268021144a023c2f6862f0c2e17ac0118b2f002e014c01987011dce415c182824f03f609fc0d68ae503a22b3400381cd15f6011c58b403380022a0400e8a6101ae006c0268021144a023c0194023804228940008a81003a298406b801b002a2cac026848d09160bbc79d83e1004628f40478d948047005459582ef0042289400b8f3b07c2032c7d2834b00022a04029823b1f522aba010c01516561d0c00b401d802a2cac1e58b35005e005459580011502014c00e8b2f066a2cfa00ec321149e008a00dc01516560004540803b00c2018c53083cb166a006c0014017802a2cac0108b35002e00ec01a401796622abc00a8b2b00022a04029848b002e2cf400e8a6101ae062431d869d0c5a0ee401c8ec4803b0054595802107962cd200bc017007a05e400f4017807a28f40258a6100022a0406b8aaf147a2cc400a8b2b00a6062431d869d0c5a3b141f0801d063e005a025caaf1662014c0a88155144a2ce42a38f70807b2cc40008a81152e036c0258a3d012600f2025caaf00022a0454b80151656012c0488a251e963c0c1f0801d16622abc029824f00422cd40008a81009a18240038afb041a3b4a025c0011502036c026848d091617b4038402180422aba01ec01516560004540804d00a6123424585ed006618bc1bd810300731fa45974033891a122c4bc402f802a2cac000801b150100865988327002a2cac00080211501008e245848907d20c3a010cfad00370f841f4801c802b005455780011502006c7a88a6080372cfc039848b090e0bf40348323063a2cc45978aaf0676014c0108a3d0196016400d4021825e008457d833b00022a0401780230e0e2c5c42d8ae4805f123424480cf144a00bc5728201023206ca017c0cf144a000454080531eb6214401983e11cfa283412781fb0156041200dc00115021234244812f00461c1c58b873f15c9005e245848906f60c32003c1cf162e3a6c59f400180022cac0038015966a0c94557805300b601ba003c12b002a001c4318a61021a03540008b2b005e014c243806a800f2abc0008b2b09120f842008b2f063a023434e863b00a900060298aaf1b82001c0008b31002a122c34a80171bc6030c1f08401167a3d3c59740178d2a0054003867914c22abc01d80011662005c57d80530916122459a832700722cbc00d830f162e0f847484039800200f2003c00703022cf2003c039165e0004003803d966a2abc598832700a6063431f86bf0fd2106a01cc0011662001c59a832700a6122c7c7400780722a5c0038034807300542e1400780762abc199812b00022cc40298039000e024c0488a3d144a1ec40e18d7b063e0924597403981b22abc01d801500a6123424581890c7617ac028802f80622cba000caaf00022cd400a8a11005e0f2402e402f80022cd4017803587962982017c02f165e000459a8053031218f4311863b0d3a04ac00a848b09123eac71880d5152e04340ba817107c22cf451e8381062100be0008b35080211c200dc1cf00a20c8400d83b707c2189c08880d51f3d0006000801e8037122c24483210069000659f8aaf002e2bec00a801b00022b9419a8b2f005e00e40e58d35159900be01e802f03fa2b3201cc051002a014c2458489076e17c4320869d061e0f844318a0314c100be01c87a5144900060e3800080370c8419a8b2e8003014c000817d14790006027848d091208040d9864d0ca217c430c8001016d005e5578017002a006c4318a6100a600bc1a58365040e2892017c01701a22d0c290839c8037005c00d8b17005e012c59a402f825600ba00dc1df0035012e00b804b07c2015c03380530835019e530848d090e07647148acc80af014c6ce404b824e00be0108b3e802f005c01783e116622cd41938b35155e014c730402f805e28f4025801510c6298401d8aaf1662005c59a832700ae2c5c0298da700a601b4300402f802a218c5308aaf1662005c59a832700ae2c5c017811100ce0072017c03b002a00bc0dc8ae5009e0724422401d9c122cba00bcb31002a014c246848b02560ccc59f81e10192007451e80cd0096289401c808f00ea043443180d5002e298203ac48b07c20ffc2008b3d165e1f7c3518f4e80cf2cd40bf807f1679005612e801480370cc4068801a802b2c5c127848d0912005457281c9036a193431d806680ab014c0c7401580aa) (ReplayFast.packedGroup 6 0x24944bb82ff12fd00564ed82b3140215cc01289ef090e003c1d3803513460a644bb400f801e0034019400f803e00cc0a1803105823c6c23489a3140200540078024806300c40124033806e00cc012403791c20b044f58037133a0ac44a68015004a25cc2ae891f09d204da01bc03713aa00e44f58973138612ec48f40398582238201bc02f13c5005600a89e2806b009427089ee802b007c4c5801508b600d415789a2806b00d401286a520c225dc2b88a010542088201ac4691c9900ce4b982a5123d00c628d82a105462412017cd3f003d000e00f82dd05660b54001400f801e1abc482402d83ce00b2001c029000500b624c872880570a8c0b4401582860052000c00101d500a6000853a804f00044f94025800227fa011c00113cd008600089f8803b0004503401b8002269a00cc001139d005e0008928802b116405d82350466010a009c1431e89003e7d18d290de9002e0cf86d10ce60e22002c46f002500060248001000a41644d140058002005c2b2875f055a41741ef813f1a86135c4f78977124a0a7c00f800b13c60cfc80980188003119415680171d1e3ff427b8565001e093c3af85690b52007400289b1124625d40f3829f0ab208b4000801f0016278419f86571d063b2c3988437200900167fe85690aae00143e4890112ce1f140f3801500361b446e186ff0e2e105481690370b1a08641c685fe803713dc2b485a9207238bc38b86dd1c3a0d348164015875a0eac4b8866b12dd00162b485a9002a244c01086d10daa006c00240218dfe14c448b401d89ee143c4af899f121a15640cf86df0635003e00b85c920d61d7c02482ad0762003c23284bf002a1c444c3401b874a40e200cc1e7045a121c2ac85690b52213474186f3086e1bea00bd0850d360ab423289a913ea24ac4be801583ce08b414f8df7002a03e4370813501e2196c0b680a503f100561168df703ce0a7c7fd401383321cc46c240119256003e22d890b09722432005c14300c9002615c801e800f0cf407d40058da208f2001c0051856000c60180d70226351c62e400398ba000c1f0800919c6001c66d83cb005a339a003c00919c6000c62e8007000a30ac08a801719ce0f1c1fd8ceb19be0d4c17580128013000c1f08c5d000e00540028c2b022a0134067800b19b600fc00b800919ce04bc2108011038617c43168151084d002e3a1801480130c9418e8ce707f6337a001c00319ce0f1c67583cb19b604bc62e8015000a30ac08a818902a218f43208c430d261a8400481c300d2002c66f807d19c6033c19b8010801701a40e180051856045419686050f6203340678bd70016338c2fc8353042e0e52004cc5d000a30ac08a81890c7618b400a8151188602140018ce70796336c129800919bd000e00a801719b6006400183270e86338a001c0051856003c001401999de005c66d801b025a070c1e78015006e033400581cb191e05440588746802f317400a8005185604541928019196603340108017199a04b467781bf004e337c67183e905d603d434b801d1885005e0e681c9002d006600c8021800a30ac62e8115009a3be46e040198396071c00bc017191d005600a8155002a0f3c66d8bab00320d5467183c719ce0c940028c2b188603d41f083e91f22337a00cc015175600146158c5d022a05547e48c42802b31745d5800708d20014615811519d60064673816b0312007c31e8179138a2f5c7b8801480332eac67583cb19b60d6c62e8007000a30ac08a816b0312007c31e8179138a3dbc5eb4015800a30ac62e8115168a00045eb87b7011e062431d863d0c2a271405c8f6f014e0cf4283835d03ca181c35681450705004e191805b05f5003e1f48014800f001c1e58cdb078e3c4c1de8ced18ba0014615800f07c20fbc1f883eb19be33ac0028c2b022a062431d863d0c5a2714009815117563c9c0048f7c802718f4366863b0c6e33ac67680011886110c21987bf12e2279c09c83590531003e62e800518563d2c00781511885003e67580051856317408a8bab1f520d6c11d4009849e00146158cef1a2a3a6c0124007800a0bc46738c5d000a30ac08a8db50342310c0aa815119d62eac7d4823b1f5a0d2c1ad8007003100165a38005001e00bc014886300560f441df8008801f001462e800f10c61e4401a8c02801f3174009826b04c2328466681c90242062c0078c0307960f1c66d825300f6337a009cc5d000a004c0c4800f1e02300a007c63d0c4618ec30a8005004231747d58e31001e310c05c8f3317ad004e62e8b470242046c6668c0304b2038a002c02319ce317409183e1000a336c1928e60800b00147cd8cde800b31740118ce702460f84010832108361aec35e869d138a02641858cdb00260014671803106960d940548baa80630f840118ce70642008462e812308361aec34e830b05d2026400cccdb1d0233ba002c3e10042008c673832118ba048c00c8ced08361aec34e809919b61b04350830307fa2d1c00283930386143c67781291a35008e011840119be0f840108c5d0236300c1e58cdb01321a7480f40238802337c1f0801f00423174011818919d618ec1e1869d0132336a011c02118ba006467681890c761b4c2398433004500be6018c5d006a05cc00f4021803e00846018c5d1f560364011c1731885008600f8021005e041c011817d17ad))) (q (ReplayFast.packedGroup 4 0x1a2473f40098062000c145800d0052009c2af8009002e24ac83a890a801b00c4004802f00060a2c014895b12fa25bc480802d12d50006018800900060a2c1d8803100120004001828b0022001e01384e10089000e0018459075a00da001c031000600344d48027002a0004270845b08d200a41798996800700340019061003d000e00f801b004a000c0098e4d1a7e003c2348385000d006e0188015130e26a42ba80270036156c00f8e4d005211a42e64015802a00d44af40379c96007a01ac0150067006c01384551219009e0048026805727444fd85790055009e018898913ea25d401380490d5e267a000c03108b600340004007932a265c4cc8007134100c6160801e801f130c00740258bce003a00ac2c5003d003e00f82c1002a00d40188a01004a25dc0078c731249003e019800e806b005422d801f058a003c0128035140225dc4d18e730ad200ce38e8d191292272a018c45b0ad2283c4c94015802a00c450084230ac637342258035001e00941cf89ca8063005400f8a01084600c41d58977001e10c401289a30d5e262c7cd8078806300c41588950806300d44bb8a01004a15741628505131615d42fa82a51249005600f89db13de005401889a3006625dc3318924806700d40128e7312ed00c64f7800f074e00942d382c71316) (q (ReplayFast.packedGroup 2 0x1abc48040038006001601880270002008c00e801703ce139401080050031000e0018007000225c41458027005224040f3896b0682140c29a4007806225f2001c0030012001c4854009856e0a840138de109c20ecc33188f8800700c40b1400180060024145800d005208b4013855f00020eb422c85630016) (ReplayFast.packedGroup 1 0x20124019895e800300c40008003000a008c4f486af12e100160188027000a00742ad8003045e00ac4954005800a009c2ad80030952))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22239 : (runProg 6 (evenMask 217) (s22239,get4 s22239 0) p22239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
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
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h15 h48 h52 h64 h78 h80 h86 h90 h95 h96 h103 h106 h112 h114 h115
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22239 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4394 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1135,(R (R Z5849 u48 48) u112 112),Z1135,Z1135⟩,⟨Z2224,(R Z7127 u64 64),Z2224,Z2224⟩,Z3353⟩,⟨⟨(R u68 Z169 68),Z4720,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1420 u32 32),Z6193,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z7511 u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3585⟩,⟨⟨(R Z514 u15 15),(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1761 u114 114),Z6466,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2819 53),Z7827,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3829⟩,⟨⟨(R u95 Z750 95),(R (R Z5411 u90 90) u115 115),(R u95 Z750 95),(R u95 Z750 95)⟩,⟨Z1995,(R Z6762 u52 52),Z1995,Z1995⟩,(R u121 Z3029 121),(R (R (R Z4164 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1217 96),Z5982,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2270 106),Z7238,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3412⟩,⟨⟨(R u65 Z214 65),(R Z4925 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1507,(R Z6286 u52 52),Z1507,Z1507⟩,⟨Z2709,(R Z7596 u64 64),Z2709,Z2709⟩,Z3647⟩,⟨⟨(R u4 Z563 4),(R Z5171 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1827 4),Z6510,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2905,Z3875⟩,⟨⟨Z885,(R (R (R Z5567 u48 48) u112 112) u115 115),Z885,Z885⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6828 u64 64),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,Z3102,(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4552 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1300,Z6070,Z1300,Z1300⟩,⟨Z2342,Z7359,Z2342,Z2342⟩,Z3472⟩,⟨⟨(R Z330 u103 103),(R Z4967 u15 15),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u96 (R u95 Z1589 95) 96),(R (R Z6346 u64 64) u80 80),(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨(R u117 Z2738 117),(R Z7681 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3729⟩,⟨⟨(R u78 Z628 78),Z5233,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u53 Z1885 53),(R Z6562 u52 52),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2934 121),(R Z4056 u15 15)⟩,⟨⟨(R Z969 u115 115),(R (R (R Z5725 u48 48) u103 103) u112 112),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u106 Z2171 106),(R Z6916 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3206,(R (R Z4270 u90 90) u103 103)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4668 u48 48) u112 112),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1377,Z6129,Z1377,Z1377⟩,⟨(R u106 Z2391 106),(R Z7462 u80 80),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3539⟩,⟨⟨(R u65 Z418 65),(R Z5032 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1645 96),Z6402,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u53 Z2758 53),Z7756,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3783⟩,⟨⟨(R u78 Z697 78),(R Z5336 u90 90),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1957,Z6658,Z1957,Z1957⟩,(R u121 Z2973 121),(R (R Z4102 u15 15) u115 115)⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5817 u48 48) u112 112) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2189,(R Z7026 u64 64),Z2189,Z2189⟩,Z3301,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4404 u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u95 Z1160 95),(R (R Z5856 u114 114) u115 115),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2235,(R Z7157 u64 64),Z2235,Z2235⟩,Z3372⟩,⟨⟨(R u68 Z173 68),Z4730,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1444 u90 90),Z6210,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7525,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩,⟨⟨Z540,(R (R Z5087 u86 86) u90 90),Z540,Z540⟩,⟨Z1782,Z6474,Z1782,Z1782⟩,⟨(R u117 Z2834 117),Z7837,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3837⟩,⟨⟨(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48),(R (R (R Z5488 u48 48) u112 112) u114 114),(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48),(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48)⟩,⟨Z2033,(R Z6787 u80 80),Z2033,Z2033⟩,Z3052,(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4524 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,Z5998,Z1235,Z1235⟩,⟨Z2278,Z7254,Z2278,Z2278⟩,Z3418⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R (R (R Z4930 u15 15) u48 48) u112 112),(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨(R u96 Z1530 96),(R Z6298 u80 80),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2715 u114 114) u115 115),Z7633,(R (R Z2715 u114 114) u115 115),(R (R Z2715 u114 114) u115 115)⟩,Z3683⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5176 u48 48) u86 86) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1848 68),(R Z6530 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2909,Z3880⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z5571 u48 48) u112 112),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u57 Z2099 57),Z6845,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4230 u114 114)⟩⟩,⟨⟨⟨Z88,(R Z4602 u115 115),Z88,Z88⟩,⟨Z1308,Z6086,Z1308,Z1308⟩,⟨Z2347,(R Z7394 u64 64),Z2347,Z2347⟩,Z3493⟩,⟨⟨(R u68 Z366 68),(R Z4975 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u95 Z1595 95),Z6354,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R u117 Z2742 117),(R (R Z7687 u52 52) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3737⟩,⟨⟨(R u78 Z633 78),(R Z5267 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u117 Z1917 117),Z6602,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2939 121),(R Z4064 u15 15)⟩,⟨⟨(R u4 Z978 4),(R (R (R (R Z5733 u48 48) u103 103) u112 112) u115 115),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2176 106),Z6964,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3211,(R (R (R Z4287 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4675 u114 114) u115 115),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u95 Z1386 95),Z6145,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2401,(R Z7475 u80 80),Z2401,Z2401⟩,Z3546⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5038 u15 15) u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,Z6418,Z1659,Z1659⟩,⟨(R u53 Z2762 53),Z7763,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3789⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z5365 u90 90) u103 103),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1968,(R Z6694 u52 52),Z1968,Z1968⟩,(R u57 Z3000 57),(R Z4110 u15 15)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5822 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2198,(R Z7035 u64 64),Z2198,Z2198⟩,(R Z3311 u112 112),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4416,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1178,Z5914,Z1178,Z1178⟩,⟨Z2239,(R Z7187 u64 64),Z2239,Z2239⟩,Z3378⟩,⟨⟨(R u1 Z180 1),(R (R Z4907 u15 15) u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1471 u31 31),Z6238,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7540,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩,⟨⟨Z545,(R Z5114 u86 86),Z545,Z545⟩,⟨Z1791,(R Z6490 u64 64),Z1791,Z1791⟩,⟨Z2869,(R (R Z7851 u52 52) u64 64),Z2869,Z2869⟩,Z3859⟩,⟨⟨Z811,(R (R Z5493 u48 48) u112 112),Z811,Z811⟩,⟨(R Z2053 u8 8),Z6800,(R Z2053 u8 8),(R Z2053 u8 8)⟩,Z3093,(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4532 u103 103) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1274 121),Z6014,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,(R Z7277 u64 64),Z2295,Z2295⟩,Z3425⟩,⟨⟨(R u78 Z269 78),(R (R Z4938 u15 15) u90 90),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z6310 u80 80),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u53 Z2721 53),(R Z7650 u52 52),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3690⟩,⟨⟨(R u68 Z592 68),(R Z5191 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1857 68),Z6545,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2917 57),Z3884⟩,⟨⟨Z938,(R (R (R Z5687 u48 48) u112 112) u114 114),Z938,Z938⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6868 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 (R u117 Z3142 117) 121),Z4242⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4650 u48 48) u112 112) u114 114),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1349,(R Z6100 u64 64),Z1349,Z1349⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R Z7432 u52 52) u80 80),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,Z3501⟩,⟨⟨(R u68 Z379 68),(R Z5000 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u95 Z1599 95),Z6370,(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u117 Z2749 117),Z7719,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3749⟩,⟨⟨(R u78 Z683 78),(R (R Z5294 u48 48) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1933,Z6618,Z1933,Z1933⟩,(R u121 Z2945 121),(R (R Z4080 u15 15) u103 103)⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5737 u48 48) u103 103) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2181 106),Z6982,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R (R Z3235 u31 31) u64 64),(R (R Z4294 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4686 u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1396,(R Z6166 u64 64),Z1396,Z1396⟩,⟨Z2418,(R (R (R Z7488 u52 52) u64 64) u80 80),Z2418,Z2418⟩,Z3563⟩,⟨⟨Z440,(R (R Z5046 u15 15) u114 114),Z440,Z440⟩,⟨(R u65 Z1692 65),Z6430,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2787 117),(R Z7802 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3805⟩,⟨⟨Z742,(R (R (R Z5390 u48 48) u90 90) u112 112),Z742,Z742⟩,⟨Z1974,(R (R Z6710 u52 52) u64 64),Z1974,Z1974⟩,(R u57 Z3010 57),(R Z4122 u86 86)⟩,⟨⟨Z1088,(R (R (R Z5840 u48 48) u112 112) u114 114),Z1088,Z1088⟩,⟨Z2208,(R Z7052 u64 64),Z2208,Z2208⟩,Z3323,(R Z4352 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4486 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1195,Z5966,Z1195,Z1195⟩,⟨Z2250,Z7205,Z2250,Z2250⟩,Z3385⟩,⟨⟨(R u65 Z206 65),(R (R (R (R Z4914 u15 15) u48 48) u86 86) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u95 Z1485 95),Z6254,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2585,(R Z7577 u64 64),Z2585,Z2585⟩,Z3639⟩,⟨⟨(R u4 Z555 4),(R (R Z5147 u86 86) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1816 u103 103) u115 115),Z6494,(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,(R Z2883 u64 64),Z3866⟩,⟨⟨(R u65 Z851 65),(R (R Z5552 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6818,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,Z3098,Z4196⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4540 u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1280 121),Z6034,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2316,(R (R Z7292 u52 52) u64 64),Z2316,Z2316⟩,Z3445⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R (R Z4950 u15 15) u90 90),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨(R u96 (R u95 Z1585 95) 96),(R Z6330 u80 80),(R u96 (R u95 Z1585 95) 96),(R u96 (R u95 Z1585 95) 96)⟩,⟨(R u53 Z2729 53),(R Z7671 u52 52),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3719⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5208,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u68 Z1863 68),Z6553,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2929 57),Z3971⟩,⟨⟨Z964,(R (R Z5692 u48 48) u112 112),Z964,Z964⟩,⟨(R u106 Z2163 106),(R Z6880 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R Z3179 u64 64),Z4252⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4656 u48 48) u112 112) u115 115),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1370,Z6114,Z1370,Z1370⟩,⟨(R u106 (R u78 Z2381 78) 106),(R (R Z7443 u64 64) u80 80),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3531⟩,⟨⟨(R u1 Z392 1),(R (R Z5011 u15 15) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z6382,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u53 Z2754 53),Z7745,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3775⟩,⟨⟨(R u78 Z687 78),Z5312,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1941,Z6634,Z1941,Z1941⟩,(R u57 Z2950 57),(R (R (R Z4094 u15 15) u48 48) u112 112)⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5796 u48 48) u112 112) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2185 106),(R Z7015 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u96 Z3294 96),(R Z4302 u90 90)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4706 u115 115),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1410,Z6178,Z1410,Z1410⟩,⟨Z2446,Z7502,Z2446,Z2446⟩,Z3575⟩,⟨⟨(R u106 Z470 106),(R (R (R Z5066 u48 48) u86 86) u112 112),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1724,Z6450,Z1724,Z1724⟩,⟨(R u53 Z2809 53),(R (R Z7817 u52 52) u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3823⟩,⟨⟨Z746,(R (R (R Z5400 u48 48) u90 90) u112 112),Z746,Z746⟩,⟨Z1982,Z6736,Z1982,Z1982⟩,(R u57 Z3014 57),(R Z4132 u86 86)⟩,⟨⟨Z1101,(R (R (R Z5845 u48 48) u112 112) u115 115),Z1101,Z1101⟩,⟨Z2219,(R Z7093 u52 52),Z2219,Z2219⟩,Z3339,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4396 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1141,(R (R Z5850 u48 48) u112 112),Z1141,Z1141⟩,⟨Z2225,(R Z7136 u64 64),Z2225,Z2225⟩,Z3355⟩,⟨⟨(R u68 Z170 68),Z4722,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1427 96),Z6194,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2452 u103 103) u112 112),Z7512,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,Z3586⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5082 u86 86) u90 90) u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1765,Z6469,Z1765,Z1765⟩,⟨(R u53 Z2820 53),(R Z7829 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3830⟩,⟨⟨(R u95 Z751 95),(R Z5416 u90 90),(R u95 Z751 95),(R u95 Z751 95)⟩,⟨Z1998,(R Z6763 u64 64),Z1998,Z1998⟩,(R u121 Z3037 121),(R (R Z4166 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4518 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1226 96),Z5986,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2271 106),Z7242,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3413⟩,⟨⟨Z225,(R (R Z4926 u15 15) u103 103),Z225,Z225⟩,⟨Z1509,(R Z6290 u64 64),Z1509,Z1509⟩,⟨Z2710,(R Z7617 u64 64),Z2710,Z2710⟩,Z3651⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z5172 u48 48) u86 86) u112 112) u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1831 4),Z6514,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2906,Z3876⟩,⟨⟨Z888,(R (R Z5568 u48 48) u112 112),Z888,Z888⟩,⟨(R Z2082 u112 112),Z6829,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3103,Z4222⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4590,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1302,Z6074,Z1302,Z1302⟩,⟨Z2344,(R Z7361 u64 64),Z2344,Z2344⟩,Z3473⟩,⟨⟨(R Z332 u103 103),(R (R Z4968 u15 15) u103 103),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u95 Z1590 95),(R (R Z6348 u64 64) u80 80),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u117 Z2739 117),Z7682,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3730⟩,⟨⟨(R u78 Z629 78),Z5234,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u117 Z1905 117),(R Z6565 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2936 121),(R (R Z4058 u15 15) u90 90)⟩,⟨⟨Z970,(R Z5728 u103 103),Z970,Z970⟩,⟨(R u106 Z2173 106),(R Z6931 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3207,(R (R Z4272 u90 90) u103 103)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4670 u48 48) u112 112),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u95 Z1379 95),Z6130,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z7467 u64 64) u80 80),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3540⟩,⟨⟨(R u65 Z421 65),(R Z5035 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1647 96),Z6406,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u53 Z2759 53),(R Z7758 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3784⟩,⟨⟨(R u78 Z698 78),(R Z5339 u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1961,(R Z6666 u52 52),Z1961,Z1961⟩,(R u121 (R u106 Z2975 106) 121),(R (R Z4104 u15 15) u115 115)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5819 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2193,(R Z7030 u64 64),Z2193,Z2193⟩,(R u96 Z3303 96),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4406,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1161,(R Z5861 u114 114),Z1161,Z1161⟩,⟨Z2236,(R Z7162 u64 64),Z2236,Z2236⟩,Z3373⟩,⟨⟨(R u68 Z174 68),Z4732,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1447,Z6214,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7527,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3594⟩,⟨⟨Z541,(R (R (R Z5095 u48 48) u86 86) u112 112),Z541,Z541⟩,⟨Z1787,Z6478,Z1787,Z1787⟩,⟨(R u117 Z2836 117),(R Z7839 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3839⟩,⟨⟨(R (R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32) u48 48),(R (R Z5490 u48 48) u112 112),(R (R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32) u48 48),(R (R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32) u48 48)⟩,⟨Z2036,(R (R Z6792 u64 64) u80 80),Z2036,Z2036⟩,(R (R Z3073 u52 52) u64 64),(R Z4178 u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4526 u48 48) u103 103) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1239 57),Z6002,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2282 106),(R Z7256 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3420⟩,⟨⟨(R Z253 u14 14),(R (R Z4932 u15 15) u115 115),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u78 Z1536 78),(R Z6302 u80 80),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2716 u114 114) u115 115),(R Z7641 u52 52),(R (R Z2716 u114 114) u115 115),(R (R Z2716 u114 114) u115 115)⟩,Z3684⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5177 u48 48) u86 86) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1851 68),Z6537,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2910,Z3881⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z5576 u114 114),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6847 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4618,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1310,(R Z6094 u52 52),Z1310,Z1310⟩,⟨Z2348,(R (R Z7397 u52 52) u64 64),Z2348,Z2348⟩,Z3495⟩,⟨⟨(R u68 Z367 68),(R Z4976 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u95 Z1596 95),Z6358,(R u95 Z1596 95),(R u95 Z1596 95)⟩,⟨(R u117 Z2744 117),Z7689,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3738⟩,⟨⟨(R u78 Z634 78),(R (R Z5285 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1924,Z6606,Z1924,Z1924⟩,(R u121 Z2942 121),(R Z4066 u15 15)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5734 u48 48) u103 103) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2177 106),Z6965,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3232 u64 64),(R (R (R Z4288 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u8 8),(R (R Z4676 u114 114) u115 115),(R (R u4 Z158 4) u8 8),(R (R u4 Z158 4) u8 8)⟩,⟨Z1387,Z6146,Z1387,Z1387⟩,⟨Z2412,(R (R Z7478 u64 64) u80 80),Z2412,Z2412⟩,Z3547⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5039 u15 15) u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),Z6422,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2763 53),(R Z7765 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3792⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R (R (R Z5366 u48 48) u90 90) u103 103) u112 112),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1971,(R Z6698 u64 64),Z1971,Z1971⟩,(R u57 Z3001 57),(R Z4114 u15 15)⟩,⟨⟨(R u117 Z1067 117),Z5834,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2202,(R (R Z7036 u52 52) u64 64),Z2202,Z2202⟩,Z3317,(R (R Z4342 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4418,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,Z5954,Z1182,Z1182⟩,⟨Z2240,(R Z7191 u80 80),Z2240,Z2240⟩,Z3380⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4910 u15 15) u86 86) u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1472,Z6246,Z1472,Z1472⟩,⟨Z2579,(R Z7556 u64 64),Z2579,Z2579⟩,Z3633⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1813 u103 103),(R Z6491 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2875,(R (R Z7852 u52 52) u64 64),Z2875,Z2875⟩,Z3860⟩,⟨⟨(R u1 Z814 1),Z5505,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2055 u8 8) u48 48),Z6803,(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,Z3095,(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4534 u103 103) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),(R Z6022 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2299,Z7279,Z2299,Z2299⟩,Z3427⟩,⟨⟨(R Z277 u86 86),(R (R Z4940 u15 15) u90 90),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u96 (R u95 Z1582 95) 96),(R Z6318 u80 80),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R u53 Z2722 53),(R Z7651 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3691⟩,⟨⟨(R Z595 u80 80),(R Z5192 u86 86),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u68 Z1859 68),Z6546,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2918 57),Z3886⟩,⟨⟨Z940,(R (R Z5689 u48 48) u112 112),Z940,Z940⟩,⟨(R u121 Z2121 121),Z6871,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3148 117) 121),Z4246⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4652 u48 48) u112 112) u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1363 u31 31),Z6102,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R Z7433 u64 64) u80 80),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,Z3503⟩,⟨⟨(R Z384 u80 80),(R (R Z5004 u15 15) u103 103),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z6374,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u117 Z2751 117),(R Z7722 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3750⟩,⟨⟨(R u78 Z684 78),(R (R Z5296 u48 48) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1935,(R Z6622 u52 52),Z1935,Z1935⟩,Z2946,(R Z4088 u15 15)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5789 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2182 106),(R Z6991 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u95 Z3247 95),(R (R Z4295 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4690 u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1397,(R Z6168 u64 64),Z1397,Z1397⟩,⟨(R (R Z2423 u15 15) u48 48),Z7491,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3566⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5048 u15 15) u115 115),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u65 Z1698 65),Z6434,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2805 u86 86) u114 114),Z7805,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,Z3806⟩,⟨⟨(R u95 Z743 95),(R Z5393 u90 90),(R u95 Z743 95),(R u95 Z743 95)⟩,⟨Z1975,Z6725,Z1975,Z1975⟩,(R u57 Z3011 57),(R (R Z4126 u86 86) u90 90)⟩,⟨⟨Z1090,(R (R (R Z5841 u48 48) u112 112) u114 114),Z1090,Z1090⟩,⟨Z2209,(R Z7067 u64 64),Z2209,Z2209⟩,Z3331,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4487 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1203 u8 8) u32 32),(R Z5970 u80 80),(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7213 u52 52),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3386⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4916 u15 15) u86 86) u115 115),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1498,Z6262,Z1498,Z1498⟩,⟨(R Z2634 u52 52),Z7578,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3641⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5158 u48 48) u86 86) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1818,Z6502,Z1818,Z1818⟩,Z2902,Z3868⟩,⟨⟨Z864,(R (R Z5559 u48 48) u112 112),Z864,Z864⟩,⟨(R (R Z2078 u103 103) u112 112),Z6823,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3099,Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4544 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1282 u90 90),(R Z6042 u80 80),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2319,(R (R Z7306 u64 64) u80 80),Z2319,Z2319⟩,Z3469⟩,⟨⟨(R (R Z306 u8 8) u15 15),(R (R Z4951 u15 15) u90 90),(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨(R u96 (R u95 Z1586 95) 96),(R Z6334 u80 80),(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R u53 Z2731 53),(R Z7672 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3725⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5215 u48 48) u112 112),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u68 Z1864 68),Z6554,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2930 121),(R (R Z4050 u15 15) u86 86)⟩,⟨⟨(R Z966 u115 115),(R Z5696 u114 114),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u106 Z2164 106),(R (R Z6883 u52 52) u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3180 u64 64),(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4658 u48 48) u112 112),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u95 Z1372 95),Z6118,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2382,(R Z7450 u80 80),Z2382,Z2382⟩,Z3534⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5022 u15 15) u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u95 Z1639 95) 96),Z6386,(R u96 (R u95 Z1639 95) 96),(R u96 (R u95 Z1639 95) 96)⟩,⟨(R u53 Z2755 53),(R Z7747 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3776⟩,⟨⟨(R u78 Z688 78),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1942,Z6638,Z1942,Z1942⟩,(R u57 Z2951 57),(R (R (R Z4095 u15 15) u48 48) u112 112)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5798 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2186 106),Z7018,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3295,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4708 u115 115),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1415 u32 32),Z6182,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2448 u103 103) u112 112),Z7506,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3579⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5072 u86 86),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1734 u42 42),Z6453,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2810 53),Z7819,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3826⟩,⟨⟨(R u95 Z747 95),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u95 Z747 95),(R u95 Z747 95)⟩,⟨Z1984,Z6740,Z1984,Z1984⟩,(R u57 Z3015 57),(R Z4134 u86 86)⟩,⟨⟨Z1129,(R (R (R Z5846 u48 48) u112 112) u115 115),Z1129,Z1129⟩,⟨Z2220,Z7112,Z2220,Z2220⟩,Z3341,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4398 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1151 u31 31),(R (R Z5851 u48 48) u112 112),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2230,Z7146,Z2230,Z2230⟩,Z3357⟩,⟨⟨(R u68 Z171 68),Z4724,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1429,Z6202,Z1429,Z1429⟩,⟨Z2507,(R Z7520 u52 52),Z2507,Z2507⟩,Z3589⟩,⟨⟨(R Z518 u15 15),(R (R Z5084 u86 86) u90 90),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1770,Z6470,Z1770,Z1770⟩,⟨(R u53 Z2821 53),(R Z7831 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3833⟩,⟨⟨(R Z753 u80 80),(R Z5417 u90 90),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z2030,(R Z6777 u52 52),Z2030,Z2030⟩,(R u121 Z3038 121),(R (R Z4170 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4520 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1228 96),Z5989,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2272 106),(R Z7246 u52 52),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3415⟩,⟨⟨Z228,(R Z4928 u15 15),Z228,Z228⟩,⟨Z1518,(R Z6292 u64 64),Z1518,Z1518⟩,⟨(R (R Z2713 u114 114) u115 115),Z7619,(R (R Z2713 u114 114) u115 115),(R (R Z2713 u114 114) u115 115)⟩,Z3677⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5174 u48 48) u86 86) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1833 4),Z6518,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2907,Z3877⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R Z5569 u48 48) u112 112),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z2083,Z6833,Z2083,Z2083⟩,Z3104,(R (R Z4226 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4594 u48 48) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1303,Z6077,Z1303,Z1303⟩,⟨Z2345,(R Z7382 u64 64),Z2345,Z2345⟩,Z3475⟩,⟨⟨(R Z333 u103 103),(R (R (R Z4972 u15 15) u48 48) u112 112),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u95 Z1591 95),Z6350,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u117 Z2740 117),(R Z7684 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3733⟩,⟨⟨(R u78 Z631 78),(R (R Z5251 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u117 Z1907 117),(R Z6567 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2937 121),(R (R Z4060 u15 15) u90 90)⟩,⟨⟨(R u4 Z973 4),(R Z5730 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2174 106),(R (R Z6945 u64 64) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3208,(R (R (R Z4285 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4672 u48 48) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1381,Z6138,Z1381,Z1381⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7468 u80 80),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3543⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5036 u15 15) u48 48) u112 112) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1650 96),Z6409,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2760 53),Z7760,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3786⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z5352 u90 90) u103 103),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1963,(R Z6670 u64 64),Z1963,Z1963⟩,(R u121 (R u106 Z2978 106) 121),(R Z4106 u15 15)⟩,⟨⟨(R u53 Z1027 53),(R (R Z5820 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2194,Z7031,Z2194,Z2194⟩,(R u96 Z3305 96),(R Z4326 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4410,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u95 Z1163 95),(R Z5862 u114 114),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2237,(R (R Z7172 u52 52) u64 64),Z2237,Z2237⟩,Z3375⟩,⟨⟨Z175,(R (R Z4904 u15 15) u86 86),Z175,Z175⟩,⟨(R Z1469 u31 31),(R Z6226 u52 52),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7528,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3596⟩,⟨⟨Z543,(R (R (R Z5108 u48 48) u86 86) u112 112),Z543,Z543⟩,⟨Z1788,(R Z6486 u52 52),Z1788,Z1788⟩,⟨(R u117 Z2847 117),(R Z7841 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3854⟩,⟨⟨(R (R (R (R Z783 u8 8) u15 15) u32 32) u48 48),(R (R Z5491 u48 48) u112 112),(R (R (R (R Z783 u8 8) u15 15) u32 32) u48 48),(R (R (R (R Z783 u8 8) u15 15) u32 32) u48 48)⟩,⟨Z2042,Z6795,Z2042,Z2042⟩,(R (R Z3074 u52 52) u64 64),(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4528 u48 48) u103 103) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1242 57),Z6006,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2284 106),(R Z7271 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3422⟩,⟨⟨(R (R Z254 u8 8) u14 14),(R Z4934 u15 15),(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z6306 u80 80),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R Z2717 u115 115),(R Z7642 u64 64),(R Z2717 u115 115),(R Z2717 u115 115)⟩,Z3686⟩,⟨⟨(R u68 Z586 68),(R (R Z5182 u86 86) u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1853 68),Z6538,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2911,Z3882⟩,⟨⟨Z922,Z5585,Z922,Z922⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6860,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4622 u48 48) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1313,(R Z6097 u64 64),Z1313,Z1313⟩,⟨Z2356,(R (R Z7422 u64 64) u80 80),Z2356,Z2356⟩,Z3498⟩,⟨⟨(R u68 Z372 68),(R Z4977 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u95 Z1597 95),Z6361,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R u117 Z2747 117),(R Z7696 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3743⟩,⟨⟨(R u78 Z635 78),Z5288,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1925,Z6610,Z1925,Z1925⟩,(R u121 Z2943 121),(R Z4068 u15 15)⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5735 u48 48) u103 103) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2178 106),(R Z6970 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R (R Z3233 u31 31) u64 64),(R (R Z4290 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4678 u114 114),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1391,Z6150,Z1391,Z1391⟩,⟨Z2413,(R Z7483 u80 80),Z2413,Z2413⟩,Z3548⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5040 u15 15) u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1668 1),Z6425,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2781 117),(R Z7767 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3801⟩,⟨⟨(R u78 Z703 78),(R (R Z5371 u90 90) u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1972,(R Z6706 u64 64),Z1972,Z1972⟩,(R u57 Z3002 57),(R Z4118 u15 15)⟩,⟨⟨(R u117 Z1069 117),Z5837,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2204,(R Z7038 u80 80),Z2204,Z2204⟩,Z3319,(R (R Z4344 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4420,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1186,Z5958,Z1186,Z1186⟩,⟨Z2241,(R Z7196 u80 80),Z2241,Z2241⟩,Z3382⟩,⟨⟨(R u1 Z187 1),(R (R Z4912 u15 15) u86 86),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1473 u31 31),Z6250,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2581 u52 52),(R (R Z7566 u52 52) u64 64),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3635⟩,⟨⟨(R u4 Z551 4),(R Z5135 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z6492 u64 64),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,(R (R Z2880 u52 52) u64 64),Z3861⟩,⟨⟨(R u65 Z840 65),(R (R Z5525 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z6805 u64 64),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,Z3096,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4536 u103 103) u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1277 121),(R Z6026 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2302,(R Z7282 u64 64),Z2302,Z2302⟩,Z3430⟩,⟨⟨Z281,(R (R (R Z4941 u15 15) u90 90) u103 103),Z281,Z281⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z6322 u80 80),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u53 Z2723 53),(R Z7665 u52 52),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3692⟩,⟨⟨Z599,(R (R (R Z5201 u48 48) u90 90) u112 112),Z599,Z599⟩,⟨(R u68 Z1860 68),Z6549,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2921 57),(R Z3898 u15 15)⟩,⟨⟨Z941,(R (R Z5690 u48 48) u112 112),Z941,Z941⟩,⟨(R u121 Z2126 121),(R Z6873 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3149 117) 121),Z4248⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4653 u48 48) u112 112) u115 115),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1367 u31 31),Z6106,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u106 Z2379 106),(R Z7434 u80 80),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3505⟩,⟨⟨Z387,(R (R (R (R Z5005 u15 15) u48 48) u103 103) u112 112),Z387,Z387⟩,⟨(R u96 (R u95 Z1634 95) 96),Z6377,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u117 Z2752 117),Z7727,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3756⟩,⟨⟨(R u78 Z685 78),(R (R Z5297 u48 48) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1937,(R Z6626 u64 64),Z1937,Z1937⟩,(R u57 Z2947 57),(R Z4092 u15 15)⟩,⟨⟨(R u68 Z1004 68),Z5792,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2183 106),Z6998,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u95 Z3256 95),(R (R Z4296 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4702 u115 115),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1398,Z6170,Z1398,Z1398⟩,⟨Z2440,(R Z7500 u64 64),Z2440,Z2440⟩,Z3568⟩,⟨⟨(R Z464 u42 42),(R (R Z5049 u15 15) u115 115),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u65 Z1700 65),(R Z6442 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2807 53),(R Z7807 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3808⟩,⟨⟨Z744,(R (R (R (R Z5397 u48 48) u90 90) u112 112) u114 114),Z744,Z744⟩,⟨Z1976,(R Z6730 u64 64),Z1976,Z1976⟩,(R u57 Z3012 57),(R (R Z4127 u86 86) u90 90)⟩,⟨⟨Z1093,(R (R (R Z5842 u48 48) u112 112) u114 114),Z1093,Z1093⟩,⟨Z2210,(R Z7071 u80 80),Z2210,Z2210⟩,Z3335,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4488 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1207 u8 8) u32 32),Z5974,(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨(R Z2266 u42 42),Z7227,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3388⟩,⟨⟨(R u65 Z212 65),(R (R Z4919 u15 15) u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1500,Z6270,Z1500,Z1500⟩,⟨(R Z2635 u52 52),(R Z7586 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3642⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1822 4),Z6506,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2903,Z3873⟩,⟨⟨Z869,Z5562,Z869,Z869⟩,⟨(R Z2079 u103 103),Z6826,(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3100,Z4200⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4548 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1290,Z6061,Z1290,Z1290⟩,⟨Z2321,Z7310,Z2321,Z2321⟩,Z3470⟩,⟨⟨Z328,(R Z4952 u15 15),Z328,Z328⟩,⟨(R u96 (R u95 Z1587 95) 96),(R Z6338 u80 80),(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,⟨(R u53 Z2736 53),Z7674,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3726⟩,⟨⟨(R u78 Z626 78),(R (R Z5228 u48 48) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u53 Z1874 53),Z6557,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2932 121),(R (R Z4052 u15 15) u86 86)⟩,⟨⟨(R Z967 u115 115),(R (R (R Z5718 u48 48) u103 103) u112 112),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u106 Z2166 106),(R Z6900 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3183,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4660 u48 48) u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u95 Z1373 95),Z6122,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u78 Z2383 78),(R (R Z7452 u64 64) u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3536⟩,⟨⟨(R u1 Z401 1),(R Z5028 u15 15),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 (R u95 Z1641 95) 96),(R Z6394 u52 52),(R u96 (R u95 Z1641 95) 96),(R u96 (R u95 Z1641 95) 96)⟩,⟨(R u53 Z2756 53),Z7751,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3778⟩,⟨⟨(R u78 Z695 78),(R (R Z5329 u90 90) u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1944,(R Z6646 u52 52),Z1944,Z1944⟩,(R u57 Z2953 57),(R (R (R Z4096 u15 15) u48 48) u112 112)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5799 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2187 106),(R Z7021 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u96 Z3297 96),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4714,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1418,Z6186,Z1418,Z1418⟩,⟨(R (R Z2449 u103 103) u112 112),Z7509,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3582⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z5076 u86 86) u90 90),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1736 u42 42),Z6454,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2817 53),(R Z7822 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3827⟩,⟨⟨(R u95 Z748 95),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u95 Z748 95),(R u95 Z748 95)⟩,⟨Z1986,Z6742,Z1986,Z1986⟩,(R u121 Z3026 121),(R (R Z4148 u86 86) u103 103)⟩,⟨⟨Z1130,(R (R Z5847 u48 48) u112 112),Z1130,Z1130⟩,⟨Z2221,(R Z7117 u64 64),Z2221,Z2221⟩,Z3351,(R Z4378 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4402 u115 115),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1155 u31 31),(R (R Z5852 u48 48) u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2233,(R Z7151 u64 64),Z2233,Z2233⟩,Z3359⟩,⟨⟨(R u68 Z172 68),Z4726,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1430,Z6206,Z1430,Z1430⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7521 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩,⟨⟨Z538,(R (R Z5086 u86 86) u90 90),Z538,Z538⟩,⟨Z1773,Z6471,Z1773,Z1773⟩,⟨(R u53 Z2822 53),(R (R Z7832 u52 52) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3835⟩,⟨⟨(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32),(R (R Z5424 u48 48) u112 112),(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32),(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32)⟩,⟨Z2031,(R Z6779 u80 80),Z2031,Z2031⟩,(R u121 Z3041 121),(R (R Z4171 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4522 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1231 u86 86),Z5990,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2276,(R Z7247 u64 64),Z2276,Z2276⟩,Z3417⟩,⟨⟨(R (R Z249 u8 8) u14 14),(R Z4929 u15 15),(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z6294 u80 80),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R (R Z2714 u114 114) u115 115),(R Z7622 u64 64),(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,Z3682⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5175 u48 48) u86 86) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1836 4),(R Z6526 u52 52),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2908,Z3879⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5570 u48 48) u112 112),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u57 Z2095 57),(R Z6838 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4228 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4596 u48 48) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1305,Z6082,Z1305,Z1305⟩,⟨Z2346,(R Z7387 u64 64),Z2346,Z2346⟩,Z3489⟩,⟨⟨(R u68 Z361 68),(R (R Z4973 u15 15) u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u95 Z1592 95),Z6351,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R u117 Z2741 117),(R Z7686 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3735⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5261 u48 48) u103 103) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u117 Z1914 117),(R Z6568 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2938 121),(R Z4062 u15 15)⟩,⟨⟨(R u4 Z976 4),(R (R (R (R Z5732 u48 48) u103 103) u112 112) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2175 106),(R Z6958 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3209,(R (R (R Z4286 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4674 u114 114) u115 115),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u95 Z1384 95),Z6142,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u78 Z2394 78),(R (R Z7473 u64 64) u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3545⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5037 u15 15) u48 48) u112 112) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z6410,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u53 Z2761 53),(R Z7762 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3787⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R (R Z5356 u48 48) u90 90) u112 112),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1965,(R Z6682 u52 52),Z1965,Z1965⟩,Z2999,(R Z4108 u15 15)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5821 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2196,(R Z7033 u64 64),Z2196,Z2196⟩,(R u96 Z3308 96),(R Z4328 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4414,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u95 Z1172 95),Z5870,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2238,(R Z7186 u52 52),Z2238,Z2238⟩,Z3376⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4905 u15 15) u86 86) u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1470 u31 31),(R Z6234 u80 80),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7530 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3613⟩,⟨⟨Z544,(R Z5111 u86 86),Z544,Z544⟩,⟨Z1789,(R Z6489 u64 64),Z1789,Z1789⟩,⟨Z2859,(R (R Z7842 u52 52) u64 64),Z2859,Z2859⟩,Z3858⟩,⟨⟨(R (R (R (R Z784 u8 8) u14 14) u32 32) u48 48),(R (R Z5492 u48 48) u112 112),(R (R (R (R Z784 u8 8) u14 14) u32 32) u48 48),(R (R (R (R Z784 u8 8) u14 14) u32 32) u48 48)⟩,⟨(R (R Z2052 u8 8) u48 48),Z6798,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,Z3092,(R Z4184 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4530 u103 103) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),Z6010,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2293 u112 112),Z7272,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3424⟩,⟨⟨(R u78 Z263 78),(R Z4935 u15 15),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 (R u95 Z1580 95) 96),(R Z6309 u80 80),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R Z2718 u114 114),Z7649,(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3689⟩,⟨⟨(R u68 Z587 68),(R (R Z5186 u86 86) u115 115),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1854 68),Z6541,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2914 57),Z3883⟩,⟨⟨Z935,Z5586,Z935,Z935⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6862 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 (R u117 Z3136 117) 121),Z4238⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4624 u48 48) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1341,(R Z6098 u64 64),Z1341,Z1341⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z7428 u80 80),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3500⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u95 Z1598 95),Z6362,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u117 Z2748 117),(R Z7717 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3746⟩,⟨⟨Z651,(R (R (R Z5292 u48 48) u112 112) u114 114),Z651,Z651⟩,⟨Z1931,Z6614,Z1931,Z1931⟩,(R u121 Z2944 121),(R (R Z4078 u15 15) u103 103)⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5736 u48 48) u103 103) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2180 106),(R Z6981 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R Z3234 u31 31) u64 64),(R (R Z4291 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4682 u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1394,(R Z6162 u52 52),Z1394,Z1394⟩,⟨Z2415,(R (R Z7485 u64 64) u80 80),Z2415,Z2415⟩,Z3550⟩,⟨⟨Z436,(R (R (R Z5041 u15 15) u48 48) u112 112),Z436,Z436⟩,⟨(R u65 Z1689 65),Z6426,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2782 117),(R (R Z7768 u52 52) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3803⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R (R Z5383 u48 48) u90 90) u112 112),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1973,(R Z6708 u64 64),Z1973,Z1973⟩,(R u57 Z3003 57),(R Z4120 u15 15)⟩,⟨⟨Z1087,(R (R (R Z5839 u48 48) u112 112) u114 114),Z1087,Z1087⟩,⟨Z2207,Z7042,Z2207,Z2207⟩,Z3321,(R Z4346 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4472 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1189,Z5962,Z1189,Z1189⟩,⟨Z2242,(R (R Z7201 u64 64) u80 80),Z2242,Z2242⟩,Z3384⟩,⟨⟨(R u65 Z202 65),(R (R Z4913 u15 15) u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u95 Z1474 95),Z6253,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R Z2582 u52 52),(R Z7576 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3637⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z5141 u48 48) u86 86) u103 103) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1815 u115 115),Z6493,(R Z1815 u115 115),(R Z1815 u115 115)⟩,(R (R Z2881 u52 52) u64 64),Z3862⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5535 u48 48) u103 103) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2072,Z6812,Z2072,Z2072⟩,Z3097,Z4194⟩⟩,⟨⟨⟨Z35,(R Z4538 u103 103),Z35,Z35⟩,⟨(R u121 Z1279 121),Z6030,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2308,(R Z7289 u64 64),Z2308,Z2308⟩,Z3441⟩,⟨⟨(R (R Z302 u8 8) u15 15),(R (R (R (R Z4945 u15 15) u48 48) u90 90) u112 112),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z6326 u80 80),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u53 Z2725 53),(R Z7666 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3696⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5207 u90 90),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u68 Z1862 68),Z6550,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2922 57),(R Z3910 u90 90)⟩,⟨⟨Z942,(R (R Z5691 u48 48) u112 112),Z942,Z942⟩,⟨(R u121 Z2128 121),Z6878,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3158,Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4654 u48 48) u112 112) u115 115),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1369,(R Z6110 u80 80),Z1369,Z1369⟩,⟨(R u106 Z2380 106),(R Z7438 u80 80),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3530⟩,⟨⟨(R u1 Z389 1),(R (R Z5010 u15 15) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u95 Z1636 95) 96),Z6378,(R u96 (R u95 Z1636 95) 96),(R u96 (R u95 Z1636 95) 96)⟩,⟨Z2753,(R (R Z7732 u52 52) u64 64),Z2753,Z2753⟩,Z3763⟩,⟨⟨(R u78 Z686 78),(R Z5302 u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1939,Z6630,Z1939,Z1939⟩,(R u57 Z2948 57),(R (R (R Z4093 u15 15) u48 48) u112 112)⟩,⟨⟨(R u68 Z1006 68),Z5794,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2184 106),(R Z7000 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3258,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4704 u115 115),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1409,(R Z6174 u80 80),Z1409,Z1409⟩,⟨Z2443,Z7501,Z2443,Z2443⟩,Z3570⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5059 u86 86),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1712,(R Z6446 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2808 53),(R Z7814 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3809⟩,⟨⟨(R u95 Z745 95),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u95 Z745 95),(R u95 Z745 95)⟩,⟨Z1981,Z6734,Z1981,Z1981⟩,(R u57 Z3013 57),(R Z4130 u86 86)⟩,⟨⟨Z1098,(R (R (R Z5844 u48 48) u112 112) u115 115),Z1098,Z1098⟩,⟨Z2216,(R (R Z7081 u64 64) u80 80),Z2216,Z2216⟩,Z3337,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1208 u8 8) u32 32),Z5978,(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7237 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3390⟩,⟨⟨(R u65 Z213 65),(R (R Z4920 u15 15) u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1505,Z6274,Z1505,Z1505⟩,⟨Z2639,Z7594,Z2639,Z2639⟩,Z3644⟩,⟨⟨(R u4 Z561 4),(R Z5168 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1825 4),Z6509,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2904,Z3874⟩,⟨⟨Z882,(R (R (R Z5566 u48 48) u112 112) u114 114),Z882,Z882⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6827 u52 52),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z3101,(R Z4210 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4550 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1299,Z6062,Z1299,Z1299⟩,⟨Z2325,(R Z7342 u64 64),Z2325,Z2325⟩,Z3471⟩,⟨⟨(R Z329 u103 103),(R (R (R Z4959 u15 15) u48 48) u112 112),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R (R Z6342 u52 52) u80 80),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u117 Z2737 117),(R Z7677 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3727⟩,⟨⟨(R u78 Z627 78),(R Z5229 u114 114),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u53 Z1879 53),(R Z6561 u52 52),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2933 121),(R Z4054 u15 15)⟩,⟨⟨(R Z968 u115 115),(R Z5723 u103 103),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u106 Z2169 106),Z6910,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3205,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4666 u48 48) u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1375,Z6126,Z1375,Z1375⟩,⟨(R u78 Z2384 78),(R Z7461 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3538⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5029 u15 15) u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1643 96),(R Z6398 u64 64),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2757 53),(R Z7753 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3780⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1945,Z6654,Z1945,Z1945⟩,(R u57 Z2955 57),(R (R Z4098 u15 15) u114 114)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5801 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2188 106),Z7023,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u96 Z3299 96),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4718,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1419 u32 32),Z6190,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2450 u112 112),(R Z7510 u52 52),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3583⟩,⟨⟨Z493,(R (R (R Z5077 u86 86) u90 90) u103 103),Z493,Z493⟩,⟨(R u106 Z1743 106),Z6462,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2818 53),(R Z7826 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3828⟩,⟨⟨Z749,(R (R Z5407 u90 90) u114 114),Z749,Z749⟩,⟨Z1990,(R Z6747 u64 64),Z1990,Z1990⟩,(R u121 Z3028 121),(R (R (R Z4162 u48 48) u86 86) u112 112)⟩,⟨⟨Z1132,(R (R Z5848 u48 48) u112 112),Z1132,Z1132⟩,⟨Z2222,Z7118,Z2222,Z2222⟩,Z3352,(R Z4380 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22239 ok22239)
