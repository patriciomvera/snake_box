import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30521 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 88255274414891845003001860) (lf 981897974504865820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 1144027563506270286) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 87970863104020) (lf 893003) (lf 893003))) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238059478307651596) (lf 8486430102297896402974) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 1022420479438716948) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 990899680496353306) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 1106004) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 14362001460) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 1022435874480783408) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056379) (lf 6936768496512700645414) (lf 2056379) (lf 2056379))) (node (node (lf 120409073901723) (lf 139646903238752) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227823600260169882) (lf 126457662455886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938719) (lf 120957017620492) (lf 52232909938719) (lf 52232909938719)) (lf 3408159))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 1035945568885194780) (lf 11745435815) (lf 11745435815)) (node (lf 5973352521) (lf 1135024762163822678) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 990895282047123476) (lf 1958059) (lf 1958059))) (node (node (lf 80999653353768227677749252) (lf 927828393583034398) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 9298140884738121613342) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967751) (lf 1022431474689376278) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056371) (lf 855780696961564720) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 927853682350473292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 125351037141044) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 972880880249536572) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902529118) (lf 855780692532379696) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279055281468375052) (lf 1035914782559158300) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 16912982188) (lf 125358687682646) (lf 16912982188) (lf 16912982188)) (node (lf 811043) (lf 720657313769357326) (lf 811043) (lf 811043)) (lf 3211569))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 7046897705) (lf 94568603549726) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 1144040757645934694) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 846764700942696470) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370651179753903570950) (lf 1144001175831429150) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 25841409253391) (lf 113261241024556) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 124806919094328) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980582645) (lf 103364831199292) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 1144027563976278094) (lf 14429659287) (lf 14429659287)) (node (lf 104465954128038) (lf 119859250413626) (lf 104465954128038) (lf 104465954128038)) (node (lf 12765696389844703002698) (lf 124809335324742) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326211) (lf 7969885255928744820796) (lf 3326211) (lf 3326211))) (node (node (lf 88521357582479) (lf 112155286732828) (lf 88521357582479) (lf 88521357582479)) (node (lf 1144019321196232862) (lf 17046683744) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8707908163813707907236) (lf 120957017636878) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440955))) (node (node (node (lf 1646727) (lf 3473785) (lf 1646727) (lf 1646727)) (node (lf 11745468587) (lf 10603888670) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 124809334849548) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 792721505682587674) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473615) (lf 112159112134708) (lf 3288473615) (lf 3288473615)) (node (lf 131404458745999) (lf 119858445107246) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 1022420480512458788) (lf 14698602707) (lf 14698602707)) (node (lf 16712114393) (lf 127558114082920) (lf 16712114393) (lf 16712114393))) (node (node (lf 14563877015) (lf 1117010364258517078) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 102262098362426) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832845004) (lf 127558584336488) (lf 14832845004) (lf 14832845004)) (node (lf 3244303) (lf 972891875030270032) (lf 3244303) (lf 3244303))) (node (node (lf 10805821584) (lf 14630469660) (lf 10805821584) (lf 10805821584)) (node (lf 918844288368394372) (lf 1026932871938179148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 855762000834707470) (lf 66527500755045) (lf 66527500755045)) (lf 3391821)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 113257214492700) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 9150621001731984375886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 7674584206371291693076) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 1089564) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511147) (lf 963857187447930910) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898083468) (lf 1022431474555158548) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 120956614590490) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1089632) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 15435874356) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 846777891659677752) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065756220) (lf 8560118003799113007142) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 981871590588432522) (lf 139646903238768) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 68723570860085) (lf 139651802185806) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418639) (lf 6936768482219049484300) (lf 69825364418639) (lf 69825364418639)) (lf 3309861))) (node (node (node (lf 172037) (lf 3506533) (lf 172037) (lf 172037)) (node (lf 15503581351) (lf 119854284357660) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 9372081014206750490710) (lf 14027399367) (lf 14027399367)) (node (lf 2056363) (lf 8560172037099036901396) (lf 2056363) (lf 2056363))) (node (node (lf 112709673787531) (lf 963857190736281630) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488486564) (lf 1144001175227203614) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 124805308432410) (lf 131405532684431) (lf 131405532684431)) (node (lf 1126034062429536434) (lf 96767761432624) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 83572884127876) (lf 112159112298572) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025196665124454420) (lf 1117010363385823284) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332377) (lf 1022424880303865918) (lf 53332287332377) (lf 53332287332377)) (node (lf 115457101795695841518534718) (lf 120958090985520) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52228882915351) (lf 1144001175226662940) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216705567) (lf 138552827412566) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 8559955861018387841038) (lf 1859747) (lf 1859747)) (lf 3424565))) (node (node (node (lf 204807) (lf 3457393) (lf 204807) (lf 204807)) (node (lf 15637749927) (lf 10603626526) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 1022395190134030348) (lf 14698520779) (lf 14698520779)) (node (lf 15906676909) (lf 87970997321750) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124972175) (lf 94566926254124) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524510351) (lf 11543511084) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 124807321747518) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 120959031050302) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429708439) (lf 125353251864660) (lf 14429708439) (lf 14429708439)) (node (lf 104465551376534) (lf 136351925076026) (lf 104465551376534) (lf 104465551376534)) (node (lf 104576584825607806998102042) (lf 120960238510160) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 8560226102284798001212) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031895) (lf 7516618780) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161584323) (lf 139653278580836) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 7305658328797149446158) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567))) (node (node (node (lf 1646725) (lf 3375485) (lf 1646725) (lf 1646725)) (node (lf 11745452195) (lf 125354929586206) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 124805308334094) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 936836693758705690) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 119855693643828) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 138550143057966) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 124809335046180) (lf 14698569875) (lf 14698569875)) (node (lf 16712016089) (lf 7231916400593078714404) (lf 16712016089) (lf 16712016089))) (node (node (lf 12416458905) (lf 119855693693018) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 117661435084876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034775) (lf 6051198665889813790732) (lf 53332690034775) (lf 53332690034775)) (lf 3178773)) (node (node (lf 2617548835) (lf 917532) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878649892996) (lf 963883576398102606) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227497) (lf 990874391325884436) (lf 62129454227497) (lf 62129454227497)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 117653516222492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1135026961187029076) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 6936768486617095995412) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 8926265372) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059277) (lf 1134993975838146590) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784527) (lf 124809334915092) (lf 52232238784527) (lf 52232238784527)) (node (lf 811059) (lf 120957286219812) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 15436128358) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 17046683700) (lf 1466515) (lf 1466515)) (node (lf 118761685926086) (lf 124809335210040) (lf 118761685926086) (lf 118761685926086)) (node (lf 16980549821) (lf 855775194974240806) (lf 16980549821) (lf 16980549821))) (node (node (lf 8043618172539877081226) (lf 10603446300) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33538661785629) (lf 15301640276) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690018385) (lf 7969840193544191967244) (lf 53332690018385) (lf 53332690018385)) (lf 3260711))) (node (node (node (lf 1220741) (lf 3457383) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 139646433230876) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 1144034160576036954) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 990910675210141716) (lf 7584194661) (lf 7584194661))) (node (node (lf 918813498284261508) (lf 86870479077406) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 1144001175227334686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416656526) (lf 1022425977399590938) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121131093) (lf 972878685319921720) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237015) (lf 963883578881130574) (lf 1237015) (lf 1237015)) (node (lf 12416606359) (lf 1117018059967332404) (lf 12416606359) (lf 12416606359)) (node (lf 136903762043081) (lf 1022425980218163268) (lf 136903762043081) (lf 136903762043081)) (node (lf 17047716088) (lf 990906279579484216) (lf 17047716088) (lf 17047716088))) (node (node (lf 34636696838159) (lf 11677319196) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 136354072559706) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 720660612304289806) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178809))) (node (node (node (lf 598033) (lf 3424627) (lf 598033) (lf 598033)) (node (lf 12416589993) (lf 86868935213086) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 124805308317708) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 6936768487716607623190) (lf 1957999) (lf 1957999))) (node (node (lf 113811198828687) (lf 918829990421299246) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155279) (lf 138550008840236) (lf 105015240155279) (lf 105015240155279)) (node (lf 941365585509941392) (lf 124809066578008) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798679) (lf 120959567921222) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410071) (lf 981902375437156438) (lf 3825410071) (lf 3825410071)) (node (lf 1405189058262794264) (lf 927843784262795322) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 120410684874907) (lf 120960775381080) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 120959030509630) (lf 3260681) (lf 3260681))) (node (node (lf 720663361889681550) (lf 102260219002908) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8338874188302428700867) (lf 16643981424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 6936768483318561112078) (lf 128108608413863) (lf 128108608413863)) (lf 3293509))) (node (node (node (lf 1384601) (lf 3473789) (lf 1384601) (lf 1384601)) (node (lf 12550758539) (lf 138549069316126) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 936826794463068174) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040714415) (lf 1044923084815794202) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026940559) (lf 918836587491065914) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688749) (lf 1135002771931267118) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623812) (lf 1022424878693253158) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1121530463204868280) (lf 990893084097576996) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 32437673631771) (lf 1117012563281772634) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399648923) (lf 13691125836) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690001999) (lf 6936651388628737638412) (lf 53332690001999) (lf 53332690001999)) (lf 3162391)) (node (node (lf 11476983971) (lf 927853678659469340) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 9298122896727891165262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 792721505279934484) (lf 136904835899593) (lf 136904835899593)) (lf 3342673)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 7516880924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 139646433362004) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 990893083023835156) (lf 1941707) (lf 1941707))) (node (node (lf 15944059559947) (lf 86870344499230) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915728511117) (lf 9371909846634584522782) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 1022413882503069718) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007251) (lf 120957420437542) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 17046683653) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 113256140750900) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211594469526) (lf 1022424880169648188) (lf 118211594469526) (lf 118211594469526)) (node (lf 139104664395965) (lf 7010609521500759752752) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 963857187447488540) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021037) (lf 16912449620) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 990899679556829196) (lf 1859683) (lf 1859683)) (lf 3440941))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 3825541157) (lf 1117019159478976540) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 139646433362016) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 720660612841160726) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 86870479208478) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 94565516607532) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 124804905287706) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 855787294031331388) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777031044749778950) (lf 113258623926350) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819259559) (lf 112162668904506) (lf 12819259559) (lf 12819259559)) (node (lf 136354006220952) (lf 124807723860036) (lf 136354006220952) (lf 136354006220952)) (node (lf 2081016) (lf 855787289602146364) (lf 2081016) (lf 2081016))) (node (node (lf 10551960982613777399822) (lf 981880382318559260) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 15435874400) (lf 12819226783) (lf 12819226783)) (node (lf 128108474179749) (lf 846764700405825550) (lf 128108474179749) (lf 128108474179749)) (lf 3309881))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 837756399626174494) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 1022424876948422668) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 7674692293861860409366) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842271574581174406) (lf 1035923580733145134) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 112161863598126) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 1022408385884373028) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 1044949473497514064) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5973155865) (lf 1035945570965700694) (lf 5973155865) (lf 5973155865)) (node (lf 136351858360472) (lf 981886979791339578) (lf 136351858360472) (lf 136351858360472)) (node (lf 9224362949183415074970) (lf 124809066037336) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 8560226106682844512324) (lf 3195149) (lf 3195149))) (node (node (lf 855771350710796430) (lf 13690830876) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681079912863791333380) (lf 139654889193596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1044962122311188646) (lf 990893082621181966) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3260743))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 918821192918990878) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 1022407285298987028) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992464) (lf 7010609509406131847194) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879587985) (lf 13691297868) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526761) (lf 102262098051124) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 846773493613166640) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 7674728330355460833316) (lf 1007675) (lf 1007675))) (node (node (lf 102815008776339) (lf 8926396512) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029098) (lf 13825114190) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332689936415) (lf 846764700271607820) (lf 53332689936415) (lf 53332689936415)) (lf 3293463)) (node (node (lf 1351717) (lf 112157702848540) (lf 1351717) (lf 1351717)) (node (lf 118210990497987) (lf 9371927887421373104206) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150634525732254580904) (lf 882793497827508244) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473749))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 88255274414894044227608580) (lf 113256140750876) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023044291) (lf 8486529207877977800782) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 1044923084413141012) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 927828392173748254) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 1022424877485293588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 990906277566218266) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 14362386518) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 14630469684) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151174) (lf 124809335144496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 990888686185218086) (lf 2072701) (lf 2072701))) (node (node (lf 120409073868947) (lf 139647037456480) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548349) (lf 13825343566) (lf 1548349) (lf 1548349)) (node (lf 69825364451407) (lf 87970326233100) (lf 69825364451407) (lf 69825364451407)) (lf 3178789))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 1135024762163740700) (lf 11745419427) (lf 11745419427)) (node (lf 7047094345) (lf 1144031961552781398) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 846758100114833428) (lf 1859787) (lf 1859787))) (node (node (lf 81000833945388945089052676) (lf 927828393717252126) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 9371927861033094037534) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 1022435872735952918) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859795) (lf 936845490254381104) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 112159112200268) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 136347495596084) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769431) (lf 120958896332860) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529086) (lf 936845485825196080) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302559) (lf 86868935032860) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 126458199326806) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 6124985643284297842702) (lf 1876195) (lf 1876195)) (lf 3244337))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 11342766245) (lf 95668115193886) (lf 11342766245) (lf 11342766245)) (node (lf 6107553867) (lf 9372081023002843512934) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 855771900197453846) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723237347941498886) (lf 11543814188) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 11543412780) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192721) (lf 103364831240252) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114405) (lf 1044938478381236284) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 1144027564110495822) (lf 10671546515) (lf 10671546515)) (node (lf 104465954128022) (lf 12483035194) (lf 104465954128022) (lf 104465954128022)) (node (lf 12765696389844703002650) (lf 124807858077766) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3416479) (lf 891816086621175868) (lf 3416479) (lf 3416479))) (node (node (lf 105014166282391) (lf 5637570588) (lf 105014166282391) (lf 105014166282391)) (node (lf 4765294659) (lf 126459138850916) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 87970460450830) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473723))) (node (node (node (lf 1187973) (lf 3506553) (lf 1187973) (lf 1187973)) (node (lf 11611234467) (lf 117658348077086) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531386380) (lf 124803965763596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735087) (lf 828750302701617178) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 113258623778868) (lf 5435957263) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 11677728814) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 1022424878559035428) (lf 14430134467) (lf 14430134467)) (node (lf 16712114361) (lf 127554087092318) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805780629) (lf 1135024762768031830) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 1135009369001164858) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16913244378) (lf 720654015100207116) (lf 16913244378) (lf 16913244378)) (node (lf 3260687) (lf 120960238469200) (lf 3260687) (lf 3260687))) (node (node (lf 88521290481808) (lf 786460) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 1144026463994773580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 936826794127523854) (lf 57731273498665) (lf 57731273498665)) (lf 3440973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 1117005965339246620) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466154191170060422) (lf 9371981930616901648462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 990882087907393556) (lf 811083) (lf 811083))) (node (node (lf 10403045515) (lf 1105948) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 86867861733406) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 972858890016981012) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1044956070164627482) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 1106016) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 917556) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 1022420481854636088) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065690684) (lf 7010609516003201613862) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 981886983952621714) (lf 139647037456496) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064438813) (lf 14362001492) (lf 33539064438813) (lf 33539064438813)) (node (lf 52232641437727) (lf 990888684440387596) (lf 52232641437727) (lf 52232641437727)) (lf 3162407))) (node (node (node (lf 303109) (lf 3359079) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 1135026961187029020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 1035947767908532314) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 7674737328758622568468) (lf 1663147) (lf 1663147))) (node (node (lf 112711552835723) (lf 981871589111578654) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 1026907583976079390) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074416656582) (lf 1022413882771505178) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007157) (lf 1044931881311469616) (lf 2007157) (lf 2007157))) (node (node (lf 83572884127876) (lf 1026932874152804428) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593222676) (lf 119853210615860) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103971162662587912732344344) (lf 936853182742134846) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114718399) (lf 1044956071641022512) (lf 17114718399) (lf 17114718399))) (node (node (lf 34636696870927) (lf 11543085084) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216607263) (lf 139652339056726) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876069) (lf 720658413281001486) (lf 1876069) (lf 1876069)) (lf 3473717))) (node (node (node (lf 204805) (lf 3482023) (lf 204805) (lf 204805)) (node (lf 11879653541) (lf 918821190502875166) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1022398488668962828) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 1044923084547358742) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938911371) (lf 94565516541959) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155303) (lf 125355869110316) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858316945) (lf 124807724400708) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121147479) (lf 104464342827070) (lf 8121147479) (lf 8121147479))) (node (node (lf 7895918115861830975622) (lf 126452763508820) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 138550948364346) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 124809335406672) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 990910677894496316) (lf 3178761) (lf 3178761))) (node (node (lf 105014032031887) (lf 136347495333916) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624729795) (lf 15435956326) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 7674593210272011567118) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178821))) (node (node (node (lf 1253521) (lf 3391869) (lf 1253521) (lf 1253521)) (node (lf 12550791339) (lf 126454441230366) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849541) (lf 1022413881966198798) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 972865490777735194) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 8926265396) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 139649654702126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 981902380672499858) (lf 1044959919126413348) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712016057) (lf 990888686051000356) (lf 16712016057) (lf 16712016057))) (node (node (lf 14563942553) (lf 119855827910746) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559987) (lf 119860458373196) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690034767) (lf 6936642381429482881036) (lf 53332690034767) (lf 53332690034767)) (lf 3277077)) (node (node (lf 11208532131) (lf 16643981340) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8412679181188222074958) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 720660612706942996) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 1026915284316102788) (lf 6443139100) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4899528773) (lf 125351037239380) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 7674638249566820237332) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 139646903238684) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511141) (lf 8043744273325080887326) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104501263) (lf 124804502634516) (lf 52232104501263) (lf 52232104501263)) (node (lf 679987) (lf 90170691665956) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 1089648) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 927853678659469364) (lf 12550824099) (lf 12550824099)) (node (lf 118761685926038) (lf 1044959920468590648) (lf 118761685926038) (lf 118761685926038)) (node (lf 16980484317) (lf 936839988267057190) (lf 16980484317) (lf 16980484317))) (node (node (lf 15944730714125) (lf 918821190502694940) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810925) (lf 15435874388) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401457315920) (lf 990895281510252556) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309863))) (node (node (node (lf 1351813) (lf 3260777) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 125351842578460) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 126451354222688) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 972858889681436692) (lf 8389533805) (lf 8389533805))) (node (node (lf 7527046280383705464964) (lf 1026907585385365534) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 1071971074416623758) (lf 1022431474957811738) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121131061) (lf 120958628397112) (lf 8121131061) (lf 8121131061))) (node (node (lf 10256524826167014998022) (lf 963883579015348302) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308711) (lf 1117019159478976564) (lf 12819308711) (lf 12819308711)) (node (lf 136903762043033) (lf 1022431477776384068) (lf 136903762043033) (lf 136903762043033)) (node (lf 17047716088) (lf 990910677626060856) (lf 17047716088) (lf 17047716088))) (node (node (lf 52228882882575) (lf 918829986595848220) (lf 52228882882575) (lf 52228882882575)) (node (lf 105015911243935) (lf 138553095848026) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076771388835266596) (lf 990876589946519566) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211577))) (node (node (node (lf 335897) (lf 3506547) (lf 335897) (lf 335897)) (node (lf 15637815465) (lf 102265185058846) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 1022413881831981068) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 990888685111476246) (lf 7584211047) (lf 7584211047))) (node (node (lf 6420178585566483398790) (lf 927837189676056622) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458762415) (lf 139649520484396) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912791199888) (lf 15235514528) (lf 114912791199888) (lf 114912791199888)) (node (lf 2039929) (lf 108862389338182) (lf 2039929) (lf 2039929))) (node (node (lf 5972893719) (lf 117656670437462) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 8412643141396086767674) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020867820241098) (lf 124809335472216) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293449) (lf 1044939574134685758) (lf 3293449) (lf 3293449))) (node (node (lf 855771900802187414) (lf 981886979388424220) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1613893) (lf 16912449648) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 7674638246268285353998) (lf 131407143297191) (lf 131407143297191)) (lf 3342661))) (node (node (node (lf 1646745) (lf 3506557) (lf 1646745) (lf 1646745)) (node (lf 6862972516324592599178) (lf 139648580960286) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 1022431474152505358) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712428351662) (lf 6936768489915630878746) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715085) (lf 102263507550266) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672337) (lf 12482723892) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486623764) (lf 936839988602601510) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1024123) (lf 8560118002699601379364) (lf 1024123) (lf 1024123))) (node (node (lf 50029859676187) (lf 1144034161046044762) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399583387) (lf 136353133035596) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701911) (lf 720660612170072076) (lf 69825498701911) (lf 69825498701911)) (lf 3211543)) (node (node (lf 12013854883) (lf 112156629106716) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 9371909873022863589454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425608) (lf 828750302298963988) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 10847144904496058220550) (lf 138546787287068) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416069) (lf 981902372954128470) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 828743701605318676) (lf 1941675) (lf 1941675))) (node (node (lf 42333143932939) (lf 10604290078) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304812916909) (lf 981871586628550686) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929432590) (lf 846759199962005526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007219) (lf 91270203293734) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 17046741118) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 113257214492724) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 891816086956720188) (lf 1777753) (lf 1777753)) (node (lf 139104127525053) (lf 7674692308155511570480) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1279055281468424212) (lf 981871586225405980) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12685099180) (lf 17046683732) (lf 12685099180) (lf 12685099180)) (node (lf 827491) (lf 990906276626694156) (lf 827491) (lf 827491)) (lf 3457325))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (node (lf 7046766629) (lf 136347495825436) (lf 7046766629) (lf 7046766629)) (node (lf 8560262142083443769540) (lf 9371981942711529554020) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693645) (lf 6936669408524805292054) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863553039) (lf 1116979577932939294) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637904994343) (lf 102266124582956) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 124805576917028) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564565) (lf 936852087324147772) (lf 7852564565) (lf 7852564565))) (node (node (lf 118207768879251) (lf 113258758144078) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819259543) (lf 113262180548666) (lf 12819259543) (lf 12819259543)) (node (lf 1117012018962432152) (lf 1044959921273897028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2064632) (lf 7674728343549600366652) (lf 2064632) (lf 2064632))) (node (node (lf 88521357615255) (lf 95663954444316) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325167) (lf 917600) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 855771899660582926) (lf 134705543946405) (lf 134705543946405)) (lf 3326265))) (node (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 9371783745845017919518) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 1022425976460066828) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 7969840199041750106134) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842271574514024582) (lf 1116988374025961518) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 113261375242286) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 1022413883442593828) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164280) (lf 120960775880792) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893333) (lf 117656670568534) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 981886980865081402) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 118755510960216) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244301) (lf 120959433162820) (lf 3244301) (lf 3244301))) (node (node (lf 88521290481808) (lf 13825064988) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115941660810297348) (lf 7896134317226884448332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071983720075411622) (lf 7010609502809062080526) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3293511))) (node (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 7896134291938117009438) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1022413882368851988) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992432) (lf 7674692296060883664922) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027071633) (lf 13825515598) (lf 14027071633) (lf 14027071633)) (node (lf 97318524526737) (lf 13690830900) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232775721031) (lf 1022424879364341808) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072827) (lf 120957285679140) (lf 2072827) (lf 2072827))) (node (node (lf 120407194820755) (lf 9060614240) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150620029082) (lf 117661569302606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 855771899526365196) (lf 69825498701855) (lf 69825498701855)) (lf 3326231)) (node (node (lf 55528894341157) (lf 1117004865827602460) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393167559) (lf 1026933971449806926) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129196200) (lf 936836693356052500) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3490133))))) (node (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 125905424130211) (lf 1026933971449659420) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023109831) (lf 9150611994532729618510) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 6493992585651732906004) (lf 909411) (lf 909411))) (node (node (lf 10403029131) (lf 86870344319004) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307602444) (lf 9298086841542593069086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 1022425976996937748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 990910675612794906) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (node (lf 97318457376912) (lf 786484) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511405016791359471638) (lf 124806381682736) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711436586065756268) (lf 792724800190939174) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 120409073868939) (lf 1144039658604183652) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064504365) (lf 136353267253326) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909873183) (lf 1044923083876270092) (lf 52232909873183) (lf 52232909873183)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 1144031961552699420) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 8486529212276024311894) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 990899680093700116) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017446539126980612) (lf 86870344761374) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 86868935573534) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 124809334931478) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859763) (lf 972874287273410608) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 963882479369502796) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 981902372551442484) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348761) (lf 103360737558588) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902398014) (lf 990910677089189936) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 17044242358287) (lf 1116979577059786780) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576082975) (lf 14362214486) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892579) (lf 7010429358823966933006) (lf 1892579) (lf 1892579)) (lf 3309873))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (node (lf 11879653543) (lf 7600842271570151194654) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 1144052852273938544) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 972865490509299734) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723245044590043142) (lf 918828890909671468) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169894) (lf 117659287601196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 124807187529788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980549861) (lf 936853186835775550) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171532435) (lf 117656670355540) (lf 118208171532435) (lf 118208171532435)) (node (lf 101167016493206) (lf 126456320278586) (lf 101167016493206) (lf 101167016493206)) (node (lf 12765696389844702937114) (lf 1044959921408114758) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3449251) (lf 7969930291925018607676) (lf 3449251) (lf 3449251))) (node (node (lf 105014166282383) (lf 125351036878876) (lf 105014166282383) (lf 105014166282383)) (node (lf 13356277955) (lf 15301738596) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 1044923084010487822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522875))) (node (node (node (lf 1253509) (lf 3187075) (lf 1253509) (lf 1253509)) (node (lf 12550774955) (lf 119857371365406) (lf 12550774955) (lf 12550774955)) (node (lf 12249124496039062568972) (lf 1044959917515800588) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449731119) (lf 846764701211131930) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 8926167092) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 11677859886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 936838889090973732) (lf 14430134419) (lf 14430134419)) (node (lf 136905641238745) (lf 6789194542823244169252) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416393365) (lf 1144031962022789206) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 113263388508236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944780) (lf 990869992742436876) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293455) (lf 120960775340120) (lf 3293455) (lf 3293455))) (node (node (lf 10805772432) (lf 15301640220) (lf 10805772432) (lf 10805772432)) (node (lf 1026930679425286276) (lf 963883575726997582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 120955809284110) (lf 66528037642343) (lf 66528037642343)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1135020364117164060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093574) (lf 1144027563506401358) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 738671709057744916) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 113258623778844) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059301) (lf 86868935475230) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 1022435872601735188) (lf 52232238784583) (lf 52232238784583)) (node (lf 974899) (lf 828752502127525924) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 15301910628) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 16643981364) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 1022424879901212728) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347516) (lf 7674692302657953431590) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 981886983952621706) (lf 1144050653720461432) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 68723570860077) (lf 14630469716) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 990893082486964236) (lf 69825364418591) (lf 69825364418591)) (lf 3211559))) (node (node (node (lf 565253) (lf 3408231) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 1144034160575987740) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 119854284406874) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 990906277163565076) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 112711552868493) (lf 981871589245796382) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 9298185920734395400222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936862535504150670) (lf 846761398985261082) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389599349) (lf 846777895753318456) (lf 8389599349) (lf 8389599349))) (node (node (lf 10000416900) (lf 1144026464464650316) (lf 10000416900) (lf 10000416900)) (node (lf 12819308723) (lf 7516979252) (lf 12819308723) (lf 12819308723)) (node (lf 103972048106303450790821912) (lf 124809335259198) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 140204511707326) (lf 7674692312553558081592) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 52228882915343) (lf 918828887084204060) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 14630518874) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 6124994650483552600078) (lf 57731139018789) (lf 57731139018789)) (lf 3506485))) (node (node (node (lf 204817) (lf 3359091) (lf 204817) (lf 204817)) (node (lf 12416524453) (lf 963857187447668766) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 1022399588180606988) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 990882088041611286) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124955787) (lf 1144008872278605868) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524477583) (lf 126455380754476) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912791199944) (lf 124807858618438) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800679) (lf 120959433703492) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 136348368306260) (lf 1253401) (lf 1253401)) (node (lf 1405154423310975000) (lf 139650460008506) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 121510733439131) (lf 124808529166416) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211529) (lf 972880879913992252) (lf 3211529) (lf 3211529))) (node (node (lf 105014031999119) (lf 12482723868) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161600707) (lf 136354877866086) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 990883187016384526) (lf 131407277777095) (lf 131407277777095)) (lf 3195205))) (node (node (node (lf 1384593) (lf 3416479) (lf 1384593) (lf 1384593)) (node (lf 11745452171) (lf 10604118046) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 846754801915494414) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 120957017735194) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715087) (lf 139646903238708) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 981880383795314734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 1022413883576811558) (lf 48933972369477) (lf 48933972369477)) (node (lf 16711884985) (lf 8560081973902582349860) (lf 16711884985) (lf 16711884985))) (node (node (lf 14564139161) (lf 1026940570734198874) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559979) (lf 13690994764) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701915) (lf 7231790286609372577804) (lf 69825498701915) (lf 69825498701915)) (lf 3293461)) (node (node (lf 11476967587) (lf 16912449564) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 8486466157483194499150) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 7674539170375017906196) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 125351037141020) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 7516979284) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 990888684977258516) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 774706006252159006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 963857188119035934) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 124805308399638) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111830139851395718072385586) (lf 792724804620124198) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 16644087928) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 112156629106740) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 855787289937690684) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980484285) (lf 990893084902883376) (lf 16980484285) (lf 16980484285))) (node (node (lf 33537051025429) (lf 927828389891653660) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810909) (lf 917588) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556818520) (lf 846753702068322316) (lf 193520556818520) (lf 193520556818520)) (lf 3326247))) (node (node (node (lf 1613957) (lf 3309929) (lf 1613957) (lf 1613957)) (node (lf 7046766631) (lf 1117018059967332380) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 1135033558256894048) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 120956211937300) (lf 7584194637) (lf 7584194637))) (node (node (lf 918828891447050372) (lf 1035914784640122910) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189349415) (lf 11543150636) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071970524325265550) (lf 1022435873004388378) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566565) (lf 101165807943736) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517438318590189256710) (lf 981897977390645326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308695) (lf 136347495825460) (lf 12819308695) (lf 12819308695)) (node (lf 136354006221000) (lf 1022435875822960708) (lf 136354006221000) (lf 136354006221000)) (node (lf 17047716088) (lf 972878680890736696) (lf 17047716088) (lf 17047716088))) (node (node (lf 52231030431767) (lf 927837185984806940) (lf 52231030431767) (lf 52231030431767)) (node (lf 140200551866543) (lf 139652607492186) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132901) (lf 747685508603494414) (lf 130307766132901) (lf 130307766132901)) (lf 3227961))) (node (node (node (lf 598041) (lf 3539315) (lf 598041) (lf 598041)) (node (lf 15637881001) (lf 837756398552432670) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 846753702403866636) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 7010609507207108591638) (lf 8523751535) (lf 8523751535))) (node (node (lf 7600770206283894702214) (lf 95666437783598) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403519221903) (lf 11677368366) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912791167120) (lf 15235022942) (lf 114912791167120) (lf 114912791167120)) (node (lf 66528440164409) (lf 120960239009872) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 3825410069) (lf 117656804655190) (lf 3825410069) (lf 3825410069)) (node (lf 16711622825) (lf 102261024522298) (lf 16711622825) (lf 16711622825)) (node (lf 1126020867820241050) (lf 120960775577688) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326217) (lf 7674737355146901635140) (lf 3326217) (lf 3326217))) (node (node (lf 855771900802187406) (lf 102261024309276) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 55531042086981) (lf 17046683760) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071984270166999238) (lf 990888684574605326) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162439))) (node (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 1417261) (lf 7600977379558972555294) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 124809334865934) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722695761) (lf 990888685379911706) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879456909) (lf 963872583764852794) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 963872580610506804) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974708232082422267924) (lf 124809335062566) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1040507) (lf 7674692301558441803812) (lf 1040507) (lf 1040507))) (node (node (lf 50031738724379) (lf 125353251864672) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 138552156323916) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001951) (lf 792721504743063564) (lf 53332690001951) (lf 53332690001951)) (lf 3227927)) (node (node (lf 12013887651) (lf 1026932871938015260) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 981897974907617358) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117020816129425576) (lf 846764700808478740) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391829)))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 981902372551442460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286981) (lf 9371927891819419615318) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 7674692292762348781588) (lf 1958115) (lf 1958115))) (node (node (lf 42333143965709) (lf 10604306462) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577741) (lf 8412697169198452523038) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 1022424877619511318) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056419) (lf 828759099197292592) (lf 2056419) (lf 2056419))) (node (node (lf 46731190509587) (lf 17046683655) (lf 46731190509587) (lf 46731190509587)) (node (lf 33538661834773) (lf 117653516222516) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348821) (lf 936852083230507068) (lf 53332287348821) (lf 53332287348821)) (node (lf 9335178535360133824700) (lf 990895283926171696) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1279055281468424204) (lf 86867861291036) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 16912982202) (lf 119861129461846) (lf 16912982202) (lf 16912982202)) (node (lf 843875) (lf 120955675066380) (lf 843875) (lf 843875)) (lf 3522861))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 3825606697) (lf 138546787516444) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 1144039658134306916) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 792721505414152214) (lf 7315693613) (lf 7315693613))) (node (node (lf 43433863667727) (lf 1134993976442454046) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189316623) (lf 837764096207568940) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 124805711134758) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852564533) (lf 972880884343177276) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671562903) (lf 1026933973664432206) (lf 10671562903) (lf 10671562903)) (node (lf 12013854871) (lf 12482936890) (lf 12013854871) (lf 12013854871)) (node (lf 136354006106264) (lf 1022431477910601798) (lf 136354006106264) (lf 136354006106264)) (node (lf 3162371) (lf 990899682778054716) (lf 3162371) (lf 3162371))) (node (node (lf 88521357615247) (lf 1035923578652311580) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 16643981408) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041039229124) (lf 936836692953399310) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359035))) (node (node (node (lf 1253511) (lf 3424633) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 112160789856286) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386436) (lf 1022431474018287628) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927759) (lf 990895282181341206) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 102263507337268) (lf 1187857) (lf 1187857)) (node (lf 131404458746023) (lf 11677630510) (lf 131404458746023) (lf 131404458746023)) (node (lf 6107603027) (lf 1022418281489170468) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466033208) (lf 118757993988184) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780631) (lf 117656804786262) (lf 10805780631) (lf 10805780631)) (node (lf 34638710399019) (lf 9371927876426256826426) (lf 34638710399019) (lf 34638710399019)) (node (lf 139103053766861) (lf 14764761182) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162383) (lf 120959567380550) (lf 3162383) (lf 3162383))) (node (node (lf 88521290481808) (lf 688156) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840311491) (lf 8412643151291691417676) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 7674692289463813898254) (lf 1908841) (lf 1908841)) (lf 3342663))) (node (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 90671650296583557193433100) (lf 8043708244528061857822) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629901) (lf 1022418280415428628) (lf 130306960629901) (lf 130306960629901)) (node (lf 111225344864161882050265136) (lf 7969840201240773361690) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14027202705) (lf 13825531982) (lf 14027202705) (lf 14027202705)) (node (lf 797232803100295312) (lf 13825065012) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 1022425978875985968) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089211) (lf 1044956070835716132) (lf 2089211) (lf 2089211))) (node (node (lf 102815008776331) (lf 138546787385349) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150619963546) (lf 119860592590926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938767) (lf 936836692819181580) (lf 52232909938767) (lf 52232909938767)) (lf 3490077)) (node (node (lf 88253503491431971867082756) (lf 113255335444508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 113257214640206) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020815994978472) (lf 972865490375082004) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539285))))) (node (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 1035941170838618140) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 9371972923417646891086) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 6936714443421567451156) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 3489890311) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 9371873817837565493278) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 936830092997951508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 972862188216320026) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 14630821978) (lf 10134659219) (lf 10134659219)) (node (lf 97318323159184) (lf 15301640244) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038389123694614) (lf 1044959919931719728) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675347516) (lf 8560081975002093977638) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 837756402512576650) (lf 1144040758115811430) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064504349) (lf 138552290541646) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451359) (lf 6493992581253686394892) (lf 69825364451359) (lf 69825364451359)) (lf 3260709))) (node (node (node (lf 106501) (lf 3457381) (lf 106501) (lf 106501)) (node (lf 15503515811) (lf 119853210615836) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 9371972927815693402198) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 882786897133862932) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017453136398098436) (lf 963857190602063902) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 6936768500368374268044) (lf 1134993975838244894) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 124804636852246) (lf 113813078204559) (lf 113813078204559)) (node (lf 1728691) (lf 120958091526192) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840616371656237060) (lf 981896877879017548) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 117654187327540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 1044938474623098940) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544365527102) (lf 972874282844225584) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 34636696870935) (lf 1134993975837704220) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705583) (lf 136353804124246) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 990873291411587086) (lf 1859779) (lf 1859779)) (lf 3375413))) (node (node (node (lf 139271) (lf 3441009) (lf 139271) (lf 139271)) (node (lf 12416524455) (lf 7895990176750040891422) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 138001326563388) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 120957017702422) (lf 15906676941) (lf 15906676941))) (node (node (lf 113809185431691) (lf 963864887183458348) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015240155307) (lf 119858310889516) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901283135817486237712) (lf 138001327063100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523817079) (lf 972881983854805054) (lf 8523817079) (lf 8523817079))) (node (node (lf 14429642899) (lf 119855693643860) (lf 14429642899) (lf 14429642899)) (node (lf 104465954029718) (lf 12483166266) (lf 104465954029718) (lf 104465954029718)) (node (lf 12765696388194831515674) (lf 1022435876628267088) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3514795) (lf 990906279847919676) (lf 3514795) (lf 3514795))) (node (node (lf 87421577519247) (lf 126450682724380) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 136354743648356) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 6936723447322287325198) (lf 57731273252903) (lf 57731273252903)) (lf 3350935))) (node (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 11611234443) (lf 10603986974) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531337228) (lf 1022399588314824718) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718439) (lf 855771900465889306) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 117656670355508) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 136351119769646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 1022435873675477028) (lf 14698569923) (lf 14698569923)) (node (lf 136905641107641) (lf 6936768495413189017636) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563877013) (lf 1144031962157006934) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 13690896460) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16913244364) (lf 720657313635139596) (lf 16913244364) (lf 16913244364)) (node (lf 3326223) (lf 127558113624158) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 15435874332) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 8043744299713359953998) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642341) (lf 720658413683654676) (lf 66528037642341) (lf 66528037642341)) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 1026913085091496068) (lf 1144027563506122780) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 9372081009808703979598) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 7010510426915794632724) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 8926167068) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 1116979577060229150) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 120956211978260) (lf 44535523106831) (lf 44535523106831)) (node (lf 811091) (lf 846766900637040676) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 15435874309) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 16912449588) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 936849884207251512) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549853) (lf 990896382766727206) (lf 16980549853) (lf 16980549853))) (node (node (lf 981886983751221386) (lf 1144052852743716988) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860061) (lf 786516) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364353055) (lf 7674692288364302270476) (lf 69825364353055) (lf 69825364353055)) (lf 3227943))) (node (node (node (lf 1155205) (lf 3424615) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 7516979228) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 1135026961187078234) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 936830092662407188) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 86870344859678) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 1134993975838375966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781587041621250719886) (lf 1022424877887946778) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131109) (lf 936849888300892216) (lf 8121131109) (lf 8121131109))) (node (node (lf 10201768068) (lf 113258623828046) (lf 10201768068) (lf 10201768068)) (node (lf 12416606375) (lf 139646433230900) (lf 12416606375) (lf 12416606375)) (node (lf 103972048137830297584074776) (lf 104460249186366) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114833145) (lf 990895284463042616) (lf 17114833145) (lf 17114833145))) (node (node (lf 52231030431771) (lf 94565516541980) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325087) (lf 14630649946) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 7010438366023221690382) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522869))) (node (node (node (lf 335889) (lf 3391859) (lf 335889) (lf 335889)) (node (lf 15637749925) (lf 981871586225586206) (lf 15637749925) (lf 15637749925)) (node (lf 14698537163) (lf 1022401787203895308) (lf 14698537163) (lf 14698537163)) (node (lf 15906480301) (lf 7010510428015306260502) (lf 15906480301) (lf 15906480301))) (node (node (lf 113811198697611) (lf 11678031918) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403519221927) (lf 11543642156) (lf 131403519221927) (lf 131403519221927)) (node (lf 941365585509941392) (lf 124808529707088) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800663) (lf 936857584882286662) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 139646903238740) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 7896134307331279798330) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 121510733373595) (lf 1044959922079203408) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 936853182406590526) (lf 3227913) (lf 3227913))) (node (node (lf 7010483411371519295630) (lf 927843783054671900) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14161633475) (lf 139653412798566) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 747675609777618958) (lf 131407277777063) (lf 131407277777063)) (lf 3227973))) (node (node (node (lf 1646737) (lf 3441021) (lf 1646737) (lf 1646737)) (node (lf 12550758563) (lf 136350046027806) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 1022424877082640398) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718383) (lf 87971265757210) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456911) (lf 12483338298) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 9298140893534214635566) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 846767996055027750) (lf 48933972254741) (lf 48933972254741)) (node (lf 136904835801273) (lf 7674674287159932289060) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 1035947769988956250) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 125358016593996) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034719) (lf 720658413146783756) (lf 53332690034719) (lf 53332690034719)) (lf 3326229)) (node (node (lf 12013838499) (lf 17046683676) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 963883577471844430) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 738678309751390228) (lf 136904835916005) (lf 136904835916005)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 10846892702916925472774) (lf 126450682986524) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286983) (lf 138546787385428) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 7674674278363839266836) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 783713205506916382) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 9150548917749667250206) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364581849158054887438) (lf 1022408384944848918) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007267) (lf 936839992696242214) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 16912523388) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286643) (lf 112157702848564) (lf 33538930286643) (lf 33538930286643)) (node (lf 118761685827734) (lf 882808887701962812) (lf 118761685827734) (lf 118761685827734)) (node (lf 16980353213) (lf 8560118009296671146032) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537051025421) (lf 86867055984668) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570745373) (lf 16643981396) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556818512) (lf 8560136003903971360780) (lf 193520556818512) (lf 193520556818512)) (lf 3375405))) (node (node (node (lf 122887) (lf 3342697) (lf 122887) (lf 122887)) (node (lf 3288670245) (lf 126451354222620) (lf 3288670245) (lf 3288670245)) (node (lf 15638077641) (lf 138546787516512) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 1044956069761974292) (lf 7584194605) (lf 7584194605))) (node (node (lf 918828891648401540) (lf 86870344990750) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994347) (lf 94564442865708) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 124809334964250) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 1044936279357980728) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777027746147745798) (lf 981897977524863054) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416508055) (lf 138546787516468) (lf 12416508055) (lf 12416508055)) (node (lf 119311374549144) (lf 124809335308356) (lf 119311374549144) (lf 119311374549144)) (node (lf 2081020) (lf 1044956072177893432) (lf 2081020) (lf 2081020))) (node (node (lf 52231030431759) (lf 963865983540641820) (lf 52231030431759) (lf 52231030431759)) (node (lf 140200551866527) (lf 15301640288) (lf 140200551866527) (lf 140200551866527)) (node (lf 134705812644005) (lf 792721504877281294) (lf 134705812644005) (lf 134705812644005)) (lf 3277113))) (node (node (node (lf 598057) (lf 3252619) (lf 598057) (lf 598057)) (node (lf 1400875) (lf 8412553054010376405022) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1022420478901846028) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 7305757412386998288406) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 963865986695086126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904807) (lf 102266258800686) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912656949392) (lf 127558583844968) (lf 114912656949392) (lf 114912656949392)) (node (lf 66527500640313) (lf 114359947477072) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893717) (lf 1026938371710943318) (lf 5972893717) (lf 5972893717)) (node (lf 16711622809) (lf 963872581281824826) (lf 16711622809) (lf 16711622809)) (node (lf 1126020867820175514) (lf 118753900347480) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3178765) (lf 990906280384790596) (lf 3178765) (lf 3178765))) (node (node (lf 855771900802154638) (lf 102262098051100) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926090784102505085681668) (lf 139654620758136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071984270166999206) (lf 792711606051405838) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211591))) (node (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055131661) (lf 918821191845249054) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 124805308383252) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454063665) (lf 990893083426488346) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940557) (lf 1116994971095728186) (lf 14026940557) (lf 14026940557)) (node (lf 91882494582086001678942224) (lf 102261024309300) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308434414017740820) (lf 1044959919260631078) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007707) (lf 990895283120865316) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 125353386082400) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 139651667968076) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 828750301762093068) (lf 69825498701903) (lf 69825498701903)) (lf 3277079)) (node (node (lf 8338730055520019054755) (lf 1035940071326973980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 981897975981359182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1049465172316979368) (lf 855771900063236116) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424597)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 117654187327516) (lf 11342766243) (lf 11342766243)) (node (lf 7047028805) (lf 117655261151318) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 7969840197942238478356) (lf 1958091) (lf 1958091))) (node (node (lf 42334217805837) (lf 918821194328277022) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 981871587702292510) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 1022425977131155478) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056403) (lf 846773497706807344) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 17046757502) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286629) (lf 6443139124) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106603593) (lf 1022431477239513148) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089087) (lf 990896383437815856) (lf 2089087) (lf 2089087))) (node (node (lf 10478020865789331144716) (lf 1026907583170199580) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 138551150198956) (lf 14362083414) (lf 138551150198956) (lf 138551150198956)) (node (lf 811075) (lf 1044956069225103372) (lf 811075) (lf 811075)) (lf 3457327))) (node (node (node (lf 1171591) (lf 3506539) (lf 1171591) (lf 1171591)) (node (lf 7046832169) (lf 139646433361948) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 9372081021903331885156) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 828750302433181718) (lf 8389501005) (lf 8389501005))) (node (node (lf 81604190059559036492267526) (lf 1144001175697211422) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994319) (lf 112161729380396) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434513) (lf 124806382223408) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852433461) (lf 120958896832572) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171548823) (lf 1117005966212005966) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819161239) (lf 117660227125306) (lf 12819161239) (lf 12819161239)) (node (lf 1794139) (lf 1022435875957178438) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 8560172059089269456956) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282395) (lf 426012) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551768223) (lf 16912449632) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041039229092) (lf 972865489972428814) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391803))) (node (node (node (lf 1384583) (lf 3449251) (lf 1384583) (lf 1384583)) (node (lf 3959775243) (lf 113260301500446) (lf 3959775243) (lf 3959775243)) (node (lf 12248998395249496195084) (lf 1022435872064864268) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449927727) (lf 846759199626461206) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 1089588) (lf 1140973581) (lf 1140973581)) (node (lf 131403384938639) (lf 117659421818926) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107619411) (lf 846766896543399972) (lf 6107619411) (lf 6107619411)) (node (lf 16712114409) (lf 14765260894) (lf 16712114409) (lf 16712114409))) (node (node (lf 12416393367) (lf 1117010363385823237) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399003) (lf 1026922976333529146) (lf 34638710399003) (lf 34638710399003)) (node (lf 138553297944780) (lf 15235514462) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211535) (lf 990910679236673616) (lf 3211535) (lf 3211535))) (node (node (lf 10805821592) (lf 14362001436) (lf 10805821592) (lf 10805821592)) (node (lf 125907840344261) (lf 963882477960216652) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243941) (lf 990896381156114446) (lf 62129454243941) (lf 62129454243941)) (lf 3375437))) (node (node (node (lf 1812062219) (lf 3473791) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 927828391100006430) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 846758100450377748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510795824) (lf 846761398649716762) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 1089620) (lf 1204243) (lf 1204243)) (node (lf 97318457409704) (lf 688180) (lf 97318457409704) (lf 97318457409704)) (node (lf 48934106488855) (lf 1022431476434206768) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056411) (lf 6789194543922755797030) (lf 2056411) (lf 2056411))) (node (node (lf 120407194820747) (lf 138547391594592) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224218816401005428890) (lf 13825212494) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 972865489838211084) (lf 69825364451415) (lf 69825364451415)) (lf 3522845)) (node (node (lf 88255274378863047984037892) (lf 963883575726948380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151171) (lf 1135020364117311566) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 120957017686036) (lf 909421) (lf 909421)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p30521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102c25a50d78082010c1a450d58d7a214642f88510d291d76432875c8eb3219c3ac50d382920d12868c16b219f03e403b50cd8082010c1a250cb81f601da864c7f309e525de4ba897700ed1fbe3a788570fdd431e22d8b6ea18b00fc17650c381e201da0c6c16d00ed062e0c680190315430612d838d06c942fe7bb86b70c021c1285ec3650f8a152285dc4e1079a101a85cc3490682043c0af814aa16f1bfc2ab861f0e591f163e287c9102542d62cb8fb59f6a2022859c0f903c5200e42f8802a16303f403b50af8f921f12418c84b106121de43b87bd0e471bd4391868d06c142b640c8594a1573eec43450a98cf60bbc17250a78c2e184c1de872ca14b137c2b48540a14703f426b90a180ea0c1a84fd0430c591f863f0909d90da206280ec59d2039426e366865b0e41426611482e6a12f188c3518558a12b0fb42e450938c86027c7d8509184a20d62847c43300ed1d463a880589edf1c04315826f04e23dba3dac8570f69423612785fa8f7320543dc47498e921e5a809d0130e41422e32a8720907b20f430850538e021a9c189831520a6156a844c4e700491d0e3a1886aa10f12ec33f5085861a409a809c6f710ee21ec3a4874310d2202c80986010e15420e135862ca1034144316507f81a212c283ec265202d0ed638083b50cde1cb283dc87910113ebe380818508aa3ebc83d47278dea1c9a83dc70104e206141bf507980de01cc0ee5077880a078240fc6610e4d1d1e3a3881e9f071c047c15041875e410280bc701061a405a29cc701061a0ebc1bd45358a6a01cc29c50758e020edc39643038292074a17fc30300da0bfa839c70107621cb2838c70103023de2837c149069141b60a48516a0d711442268024a0d310142ed84b509560b6c07880d2a0cf1bd4366865b0e45419612985f88b9716742e550638b4a19a420285daa0c3111481a505f8492090c2df505d8b4a16a411548398e9220e430848118e8e204282dc63f20b3160c37a90570e0a21a43a4880910ee3e8282bc5830886198437a86810d0a1c842698540a0ab21b4405505388a60092828c44b088e0092827c72109a7134c405504d8d52412e04983cf022e0092824c3990c9a0aa2823c2cb06094116417887ca087169c2d48024a0831c041868380a07f1b3c2c48720a07b21c43f2c84b0fc940ee31b84bb087e027c23150398cf640de435886d108940d63278fe6a067110437a887b0e86202c43b874910d21c143428540a0631954817c6f50e4540b6323862ca057168c36286450b7d40a6068826b07660ba2813c149068540968028876a0470d0c810c6a70a3120be42f882e858b0974162501f84b20bc4162483b9076184280ec3ed0b95406e07a8304a0331844407884b1079405e1d78378a02b05d47d550138dee15043428708a023180c307867f05721262807c4db0a05402e30e86132015403627081490a311c8637a8720a0171b142df47df901221e43ef500982da0d62803c809200b21e4434479f90961e7a801c0db01b20064035814aa0030d4402c87b70ea321043a84fff86221aa408983429ffb0f142044ffb8086173c167822a9d6f00cc12181eb041d3aae07c81e4815f00bc14c80ae821b13842aa410b821a042c354412f806204ba74eceb71d3a09047554eb7847a08fc75b4ff9882e10847674ff78062059403b45d38b4a174c3164ff583d6082a7f9c1eb04193fc6021826104c608aa7f7c24504860aa27f6cccd082a333a16bc2d706ee07c41394feb884e10a423f4fe9847e08ec74e82951d193f9e38082650c593f963348fe3888a18b27f0c043048e01da094c10902513f7e11e834c9fbb04240b281289fb7098432784490c593f66022842d00ed3f5e14c83069fab1bf43544fd3853e3f327e8cfcd0162193c1544fcf81e6076a7e6c02f015d1e1643387849f9705a40f147d590ca1f523dfc7bf10da1e02386c74910d21c320dcc3a5017a06e22d9c1fb072216ca7e4c43700ed3f1e428885f0f813e66083812c8e8b1bfc7cc45b387aa1aec04f859b0b6620943a287990fc63e1c30784649f8b01ac29b4fc389b614742814fc18ce212d27dfc5310a213ef60bd817f00493dee27086ff1ef6156c22984089f7721e43de4fb9838e0d227dbcf9d0b253ed643c881689a71d0c43d44cd899a01bc2694fb3829207627d8c4b9087e118a7d7c6a70ab53db67b6855a9f5b0ffc0124f878c863e1a7d5c6f5074e198c12e87271f1a0d927d4c1490a253e9e28e85928b7b168c2de4fa58eea215c3b04fa38dfe11242ac4fa18dea198422187210d1615027cfc30d0d513e767b988169f371bfc2708f99889e154a7cbc6ff1ef53e5635c864107261c1a7c9c701061a0de27c8c7170e6d3e3e37a87250e4e1a042ff87069f1315ec37a81711f121d2443487090d021a1c39283631f1b21ec7c5c86d0f7d3e2637a87bd10ee0d8c34687249f0f027c1414f8586160d827c1c30d04d60de27c0c4b90b253dfe21985fa9efb1bd4404880b0e921d0c434887b0e0a17fc39047eb8eba21943f54f7b889e3de6270855a907721b441d4f778dee13742a04f75878a109c36183e49ee721e443b4f718772077a7b7c5591edb139c274802483c3169433582290bb5077e0ef806b03c13dae1e5840e9ed315c421f83ed0929300e3298657180517d60358071060d17ce2f980750be9) (ReplayFast.packedGroup 6 0x1e943a6514982ca04aa8a3c08b01b54516085812aa2871784852c63b214945068038706a27f19043834f89a0aa1d0c7c4513d8e7e1d7a89dc1370ee21d0289cc6c50b7944de04580d4a26b043c0c3484188822102899c4f10ff620a2898c63f0e09217625c885ca25b097489650e98c7e43a4897d0070e0944b61c78707225742ac1b251298fd2203a88ac5270b25440e07d81dca1d3137c870c4410a81436611e9000a19f094c2fb50c18886150285fc7f7101942f635885270db142e62708552a14b0f542d7436984ba0da284ac2530bf541a607780d8895b187c2565033878a102a80fc5210db13dde2208f76a02319a483440a7804e029a801c6f921793fd633290109fd300fc8944fd78b4644527e8c01521b13e8686b90b89f131bcc85f4f6d8dfe3db27c2c0331fe93dee0178fd09ed31b4484a48798c6640ca436c2411fd1219e0228f7a90cb0e3c7c4485f8b063e8242ec65d1ed1215e37c8f8490ab00e487045c98b3a1722429c04321d1213612890ce90971bd488148498df24302420c6f7214920fe32c901e90670104801482b81ea3f5a1b2c6f906c916be2cd85ae824300a409041ff805607fa100c02b040107f601581fc87b300b41ec43d7805a0f5a1edc02d07b5029601380a48143009c05040a3804e028a09bc039026d04d601c8134827300e409c4133807204ca092c029024902fe01b80be818700dc06140c1806e0302062c0370189086601d8218843700ec10d42178076085a10ec03b0439049e0148126840700ac10141238052048a1f8c03d07e10fce01e83f287df00f41f743f7807a0fda1fac03d07e91c9637a87248feb21b43fa482390da208a3a9c8790ea5208643c882a8fff21e43ff479190821e423c3c8410f0d1f6642088328ec721043b147cf90821f623e4c8570f9d1e3e42b878e8eeb215c3ba47af8f921eba3cec7c90f391dfe3e4877e8ff720843fd47e790421f9a3bec8210ef920f6425883c906f212c424482590be21723d4c85f0f511fde42f87f68fa7217c41247c78f8e1f4a41ac7c7106d1fc63e387f08fbb1f1c3ee4815902a20d23d2c8150f491e4e40a87928f1320543c4473f90ce1cfa3e6c8670f991cf6432873c8f1721943c5469590aa1a523aac8530d291d4e42686948c2320fc30840598eaa01623a6c75300b11d2e3a680588e831d2c02c400b8e82002a39fc73f0015202e2c383a902ee0d8c34986f506ca183c34686090e5221ec436880b0a91207e37a881e86c31be41b043698df20da21b1c6f906c50d9e37c83668e0b1bcc382470b8de61c2a394c6f50e51151637b85448a931bdc2a445418dee15022a1c6f70a85151e37b85468b63166c2d845b38c8616ca85dc04521753fee1228ffa815f03d4057505f8b46417a7fec0451ff941261329048a05319c4814503f8cc240fa7bcc6ff1ef1043637f810c9fe7090c7f942d781220b5a7eec0311fb904a601881288457010c115440b808a102a207c045081d10260228408880f0114203440d808a10327b5c0451ed51cb637e872c841b00cc10645578dfe155a2aac6ff0aa90e0638083808ab71bfc2ad45538dfe154a2acc6ff0ab102d601780b4816300bc05841f78b5207da1e8c5a707a104b6018812c81af00fc06b40db807e036a2edc5a50bb53e660188f98829701040a540d9807e0362069c03f01a5035601f80d4816700bc05940b7805e02da095c031025516fe2d185be8b87168c2e145d98b4a17622ebc5a50bad17562d285d4841700cc10542138066084a107c033041d0846019821087c700d41f143e1806a0f821f3c03507cd0f9601a83e487d300d41f443798e020de21bdc70106f50df6380837c86ff1c041bf4f958de63e522e0c5a30b8117162d185c48e3b1bec38e511b807e446a84bc6ff212d4176021905c9eeb00d47ba473d8e7a002a894c0d3011a449e047862ca24b2f4c57482f115a1448e20585a7079a1aa288ec6a902324472890c62504e209bc354911f89c61394012511d8c4a188c04a9042a23703c424f808f01a9446631e81fb04fd445e18683af20dd444688880450a2d44562d48625041e0aaa24cc43f09721262740c3571d0142760a0909ca2273b342d68e90a1b3007422890d8a223145c28983cd0811443e0b581e4a21b1114258509d8a66145a740c35500ed36667128e8103263662802c357027a0d0a386c6f30e1921ae84e886a8f7b1bcc80247498e921ef2885c6b50c721c1e37987068f571eac3cdc84b0f3544262218f76a20f064c65447098de61c227c2c25d1f094416144862ca207137c2bf8542a00b1c1c43bd00510ed1fa642587e8a20315fc3904d799af2064c732470d8e1a1ef287fc48711f143f628486a88f33209442f8798a1f70e741574fc79f8e1a5287cc22f19ed438e8718058814f016487180a6a1ef018c03382fc9013202443c88170b251f7e3ef845ca1eb0c341a048279096209a879c6fd0e020b441e045c98cb617223a7c8570e9e0162264c4c90fdf1fbc02c50f194860e9c52950ef9d6e0d12876c82510be21ba875c15f00ed43a6165822aa1cf20143b8c8650ee1433e0b490ce909f21b44278694a1cb13fc49950e38eb21d32870c1010269437e86f85690ad615b45f950dfa1be30042be8c22a1bf15fc2c18be8a1bb2fd42c48c1aa1b730742b88bf897cf15cc2bb8be6a1b3)) (q (ReplayFast.packedGroup 6 0x4bc61d88380a5a74b4c33c52ef896e12aa8abc6570b3a17948ab52ed8cda1cb2975c871106e19e2829c55b08aa414a974c66d1f2e0dd439652e789c21442972c4050a2144063679100a5c7192415652e18bba19e296fd071030218ac1c052dd8bce1b627f2c5a51fc94b6e7b9909aa5b311247bc52d7830249023d0c0e505ea02843ac87a0a5ab40bc3048360a5a7209442352d1822e13aa967c3a31f254b36413880e90531f9c41452cb8bde1bc2964c3ed207e162443f87e909294b1e0fc85c4a58b195431a84c10cf14b0e2ee82ef0cf5208e4118844a583179c2d8885b0db54afe2f385ae90b7208c42d510382d6440a95ec6b907121c1a95dc6b70e094ae61de814a8dcb1b94354413b803e006409d9166a56f0c8c0fe41118226044435452b5810603ac7e680b1249a034c959c4450ce24a0a3b3c7dd0ecd4a869508740a5630584286814a824b040409244898c26187c24144818912186424052af88fa11bc31652ad862609bc1bf52ab82420d343b6c7b90ed94aa60b1812aa54f1e243e852a585be4a0a951c6490b7d3f8e1f283e10c8e3f8a950c7710f1604cc10b81a30566034a94fc02701ce1d0294ec61b0c56121294dc43709ad4a66375835889671f743bd44ad895a12ca3d2c6670e590bde3a687a505ed4a5e07e84d6a52b11dc26b529381ee1352948c07500e214da947d27109ad47be03891eea51b04cc00482168ebf01fc3af9232a51705a40f25289885a1032886c66d22194a1e03781e4a50b184c30f8484a507193c8e55281884a029a93fc07500da135293ec0f9060a49ee03881e4a4f303cc88750398c6640e293bc0fd09aa01d418250218292408483752758cd608a42eb52738c3218ac154527188d211e4316526f925e160c4a3526d822a1aa2091c101024549ae0f7820ea4d316dc107526786621aa2932c33d0d51498e2dc83e4a4c311c41f0525f8206064c091475f8ebe029292ec0850161496e0488188a4b31e243b6525780f60304051875f8eb21d7a92ac6490c5a0a3c2df525386220092928c4050bf5493e03d80c2a49b020c07580d48e473dcc7dd8722a4971a941a252498df21a4441e87c310fe1c8a348c6890d22491e81792459f1a0d82921c08701ee02c2920c44f0ab53eb688f91670a2205147d6523f8496083a81cd0390e0948f6126820ca11f00d4847523b8b720fa291cc4e10a25304626f84db182148de3468360a46b0384751523380fe0302918c0e31b6d48be0f4821aa45b062c08c50f381de0b448798fe8a457328427e8d4ca45314742918b96a2cf447c28950458d72459a2e4c6cd20ce41142e452278d4e144a819c42720654896412887ca44707a40fe5221852a083290fc6a30a2548761c589bea437486c1c283871355486e55d83911399486638786c507ca11fa90bc39513551efe1d2825d03721efc1b252158e4e484e7ce8596a423042c0964f9f8e023e7a907c167025d4836132837ca4171a6c1bf41a1813e06828f6c30d23d90c5618a837ea413147408f920789b613ca902c0f3016d480e33482270bb54806334862ca3ff02140c451fd8cc61ca28fdc1a51b7547e608f832697bf12e45ef51f7861a0d0a8f9c71723e547d61cb913f8d6e44fa8f9c30d07620dea8f8c51d0b2947be0358304a3db0eb4135838088cb110423251eb823e13da296d0e70a5947a608b84eb003a06228f3d12106f147961148348a3c7043c0a551e18d16181c2a051df8316399a8eec1f907a617128edc06b0255476633484050ba91af60fd86bd0b6147561d591d4a3af0e2442b51d58cc61c9a8e9c6b70e114746187822aa39f098415651cd84c20ba28e5c2610c5947260b98b1b89ba150a58bcb1709722c6a8e3c24b06091ed61b886a88f471e8c3da8352a38b0abc23d85c4a3871fd443d51c1a2420dfa8dfc44522ff19a48bf51bd8c1615028ddc7f5100146e60418024a36f1904382515d8d7245728dac5dd0bad46ce1ca86b90e1146c63a78760a35f01d48d6c0710a7946ae31582ac96c703cc2414b37a3522cdc1c38b62a3530e541c78af8a34f01b403881dca34b17742df509f830a060c1bb909ea34701bc1f1504d8e5641347f351a180d6135a8cfc17106c546761b7818a85430a84316519b872a45b28ccc57b0972165a8cbc6490b894656035853ca327191c1f251918d6e44c48038f76a31f1804382518d8ce218b28c5c4db09e14626367851d0e4a3e742ca4865875221928c3c26506f11fbe35b851d0e1221ac2ca431b8fee209442884f306361b72263c7ef098d461631c86b50e09460e04680daa303021c7e6517389ba45ca8bfc405095545f63348699080a175437285108bff1adc367851d0bfe16528bdc3c907c13df67be85410c02181c38290250e4145e635f8850a2e71adc7c48f7d0a8221ec8b945ff9032205c3a18f730e0a17fc39051779ee645d62a091738c0e1c828b8c5dd07d617528b7c8110a8545b608f819aa2d74094383516983de082a8b3c11f072a13dc38391658ff621ca8b1c3c5080d1fe63f287f8a25b05c489651618cce176c2ea82490bf9457e82a8540a2bb0e54383515b8d6e44c28accfe9095d455e7b486d9104221621efc64707be16f28aac84f10f5454e13582eca273191489c51518116034a8a7c16d0a79453612a85faa15b14747c490ac8a07140c401880ca297) (ReplayFast.packedGroup 6 0x104403a807300de168c2d482751a2633046628ccb19ae333c6668241007a3f5c91089f718a2039c22d8f990256325408481511952065c0534fd7998a330431282af19764974907831f195231dc0ca89ca98f328d421a842b0872104403a85a70b4619349a7835f0c4616a422b848318f2083c6898ccb199a4ce465d83c319ae09d443685ad04064a9c1ec4d1380e64a1a63cca350a6a10ac7cc86a30a3128d62d385a3146a0f9c2d385a30c9a1a5c51d871d146a0f9403a86250b5211ec10782ae96631a941a04a3586be193451d8a3518f2334466585a30b522cc463c8cc1198a0c8418f8c77197632069b8820e98f3187493e81df0e720efe1df872c96632cc463c8fd724f531e65988739270618942d185a9041e0abc07a81e502ba4db463c4b318b4a168c2f98cc11662335a63cc5a50b4617cc6408b3118f2335a598c5a30b4a1b5c5984c818b4631f468984ef269a2c8263cc1e516e705749254b339666320418f8c7896670c841918ce0946b0d7c326869714761c7431282ad146a4e546658cc119a2168c2d285f319ae4de436b847716662dcc1ea8bc6a72b058c07981e4a6f316942d185f31982334465f8cd7199e19dc36b8bd0a6e301c40974a358c9a189451d82a906be168c2d4820f00da01c40f28cc1198a31dc9b2832115fd0d7e2d185a50be619343128a3b146a0d7a66cc4770161272e2d185a526f2272a664c5a30b4e4e5a5a9c23b046a33624fdc423083e34ca4fbc5a30b4a331466b8c5118ee333c665819908b627ec4fb85e113e928d60b481e501f203cc156435f8c9a1a5c51d871d0c4a1a942d185a7146a4df415482af04a203d4182939502ca4e5c9b884770e7204ac1dd8109020e0d24166861d0c4612bc352862506f2168c6628cd7199a32ec6658ca918d2332466785ad06be123c5a953718c9a1a5c51d871d0c4a4df41578a35055209449ca816501ea4dc29cbc47b07cd4e562d185a727120d640b6815f272a11ec1f153958d4614546628c77199a32ec64a936519a213fc1928b1ca72703bc9c8c2d1060948b600a805b01612f9635185110c3a188c2558c77199e3334668936517ca335251ac64d1476189451a937d055128d63268a3b0d2e1c749168a3502ca42429b8d37b02554d161dd872ca45b011431285a50b4e10a42059295055e0ab4019824d01fa4d149b8807699ef020c06b4a358b4a169c51a9389081128d651a83330c3a1cb439c4a35808a28ec67b873904a21a946628cd718ee28d40cc819518a232a401780f5010a0c14821810f07760d2267bc64d0d2e28ec38e8625245a0ab217bc67705ed33b66768d07046233da676c23f046a33b2916c02f008a187431186a30d4a12c40758083208602c42ae922ca71f334466a8591199d48b639c90730e5a0cd41de922ca71b20f43e18366a71701b40358358a71301cc03a8358a70f352c33b8d02978717945e14be5891a13ec5f24fd780c63f5a9c2c1bf03760d0a9c1c163025d14ae09a90e70a552cd62ef8bcc9667168c2d28b97172217845c94b3196662cc42ef8b34946f04240964a35946e28d29c0c9d913ba0f544f2537f885e4d829bec5a30b524cea9bdc01901614de64e385e113894dde2d68cca946f169451b85e513cd4dbe75b924a947728ec9bb936f0e2e35829bbca3b26eb1b4c9b9c5a30b4a17ca9b8c15f243d4dbe9b785a30b4a2f2c2f08bc4946f168c2d28a370bc228ca9b7c5a30b4a17942f38bc281930324258536d8d4a16942d4822b07760d0a51dc71714754dae2d185a926d3093c1075367a17e13ca9b2cccb09de33429b1c56909be150a9b0c5a30b4e0f9217bc2bd05ed4d7e238842f07c54d2e1248340a19b1a94866533580624cd29a4c6a50b4a16a41a18345077208aa51dd34b269128e6031806503c928d62d185a5146a28ec2ef8a38a69316942d185f3179a2f1c9a48bd0a6974d2c031806503ca334a9a5c64d26954d760b2812e942b168c2d28a151431285e1918ce8942b285c2ef8a14a6b7168c2d289c9138e177c4e25359885e03dc23984d6a6af21ec7c58362a697334c99bd3370d2e3f5c9a581e526ab4ccc378535383820d0a9a8c5a30b4e4d3e21883e4a69b33742d68d0ca6973f5c88753498bbe358299bd337268f05a403181e4a52b03dc94a514ba2960bd29a2c16d00ee094412682aaa68708ac1a253418b1229fa99fc17f02f6410a99ec58f17d14cee126820ea1bb1c7c86f90dca673330465d832318ed329e6a18d5909fe329a99bcfd725154cd6084808520854cce2d185a5266301cc03885f69faf01b407c80f31fad4cbe03681e4a65b204c8578362a65703f426a53298d8a1c72993c6550d8e40ba296c3590da614b409b4fdf8e9a1ee47ef53259d6e3e14991c6490b794c861e283e4a63f113c258531d8a1e1aa298dc0f51f993c061618f00a6330c4c1378378a62f171412785bca62b193c157531382ce04a295fc6af257d4c4607a80fd09054c3e37186a896c703ec5b1530d9b8639240d88ecaa617010401f81d8a61306048299302a60f14d476e5305a6020dfa981c18126020e02829c6a720a54c06315826f04e23db297fc0f9221d4a6612a816925314bf61268212a5f71b3c26f8f7ca5f3220481f516ba2d61c827b4c59d1ed14bde0ae814aa5eb1c1480390c0a5e719b483a5115901243027dacfb52229))) (q (q (ReplayFast.packedGroup 6 0x1d7a09dc06502754b2633092c88d23181434850ad8ad242b2865c04121954cde0aa9336a12f11dc84b53a381c64e8a142c0e505094e6e20f939aa7d309249f453a9884e4ea299cc15326714dc60719370a83f114ca0f49f7845e27da92bc0df24ad4ade11c92b6a43b0e1490e52178726485aa33c0f528cd515e1279456a4d3093c93454158896505295fc631257d3da632e8f68a49f037c92752218496488291ac0e3246948c6074923090ab053c42a4853848a214a415c251105521660418858a8f7058c0944fc981de3f22990c427264133de0758cf6a8f30ef49765163884e458a7fec4271ff93fce0198ff2a8ef19c406882eca8eb17bc39c5473a4da024c0c8547187623e4aa37d0af10ea1c22a36c1750a8951ae2c18544a8d310e429e418d84a20632a33c24b052a0c1aa02c3e1280a0f92a32c42101d21d02a31c0f7016d518603a806f0609517e01c81530e9d51760f481fea24f1b0c2df40c381de035c7e49126800f001c061545b892206cc06254598c3212c291dc4332475515e2dc820ea8ab164424884c4a8a703d4a0c545181de4542a27c6210c5612d2a26c0fb03c9512e07b847724b94ff60b393fd0255512630986210551511e0fa8272a88b03ec887544388e64f52a20c0f101ad502e07b940a9a17094c685543f81260244316543d81f6135a9fac0f727e950ee1e28c80a87303c426754379eda060c01254358c7e110422e50cb82ba432aa19d34d286303bc7f4542f887e1172a16d0370cfd50ae214840885d71d743b880c1000604ca171c2eb0c420b8aa14c5ef24e94ca63229328a84f220c39350978dfe11e40429097010d5046a08847ea84b081c0fb5423a32612127bad0431eea0f143548313004950860769136a83f007401084e7030e1562a0ec69b0685506e0799419810a3f328abc6d10a42455a981c6a72605505e356916aa82b02aca09c267012950463278fcd0901503e7b9903ea777106c1e1848d2775048e0a78122900f1d44403852ea81b0f849ea83c70955502e23980b2a8130c4408c5407880e4e9c205526d822e49b2997c071265d501632385bea8070a3c31653cd891a4f32a00c1e9042d4ffe93880b0a7fb005c0078167086a01da9fdc42b00ed4e8e03f93a2a7f310a42518406a7ef1f7402c53f588e602c29f9d1b12465336607b8cd8a1c71b8408840a3832601f407390e3014544561919114856310e49f542a7854e186c15853f189f204da9f7c13727db12cc1f953eb82d61ffa9f4c5cf0bf54f9e0de92b4a79f064c9e753e588660f929f1c42d08154f861059323041d4f7e07993dd88f602c29edc16d0dde10e429d53d981e602c29ebc0f31f994f561e2842707c14f4e23984cea7a310c429b40a381ce116c05153cf80fa028a9e6c41507dd4f2e12a8076a793186425a53c78376478a9e2c07b01be03029e1c11102954f0619d86a8a77f10ac20353bd810603ac05853bb8a020fba196c32d0d514ee61278fd8917f230445f8076a76f09541ac53b5810a3dea9d9c00f002e01da3b6c00d002a01da093c76d024d4ec6035806f0a794ebe376938b221d4eb61e383e2a75717d413091ee8bf309542fc53a9878a40cc20393a78cd2175a043c087011218b2931c43324c54e9616180be9f0b090c7c253a3891e03029d0c1a5057a02fa9cfc06d00ea02cc00e83e0a73b070495a539b8786171c1f85399839645429cac29b05fd4de623a86dca6e301ec22d80a4a6db05848f1485981d63f323ffc02f01e601da24fc49f094a18b236ec43509ad0f5e20983c307de0f5c3e687d68a0b1b2c26d86b10dba21643ff850489530f241f344a7894e12a4316534d85920b54316533989fe04d299bc10306460482142c27b014909f613e860305094a9e2db8eb6869b1ee41a652878f26086a930c06f00da488e1f291ad8046083a88ac239069943e60b3812a9f8b01bc7e2506584aa09342df4fc9811a0b2406b4d0b81fa3f22640c42f24c131f6362820e96672edc2ef8bb89477022c821486d89ba4452261cb3319ba342c1928c7c823b193451d811d098618943c193368987193434b8a3b0c4a1c742d185a710da0abc26193971995130e4368cbb147619343128783023a0aa415780f50986335c2d68c81198a4194192935d18ed41962d18b069903335c65d85ad198a168c660831f160d130e65d802b198a1b4c2d185a50dd6433c374933304a63f646608411086e3344666831f0472333c0ac803d06a62c2c58287b709861d42436c86d26d6335a436cc81052a32fc51d8cc50c9a1a5c38e85a30b524df4660886d041e31dc03a8321252a2c2c7ebc677199d320651d864d0c4a49ec1564a1589de285263ccf9919292d4e0a7810102652c8635281c503820d224fdc9fb1a76106c6a74a3596a643e467549f7864a488a4e5c0eb0106034a436c5a30b5232023c1c033005e0aba101c62504050d7e03e80a08407168c2d48fd6823b168c2d289f7235a41941af864d147628d48d6862513ee31e493d82af01ea443c6608c7702aa4ce465d85a70b464d3c665827519ae21b42d689cb04062c8429a853d0f06047427c81610ee204dc64a527b8b4616a491f51ad8b46193451d8a3513ee18942d482a9235a083a63cc1670a7927de2d385a30c9a28ec51a934f06be18942d4807518f227dc7ebc20f055127de21a842b0872) (ReplayFast.packedGroup 6 0x56e0ad949ca09f413c7bb4fb387723eca60dc58d18355696079928aab470604a5155a18aba1c72acfc851237b41548de46918dea1a42acec449030215742ab559b8afe45caaccc87d207d4d06331902ea67b4cf42c69340a67b4cf454a55978b461b147cf4e0b8e2e382aacace110e2e3852ac8c7171bfd4b560eb80d122211a46348869510a242bc43e92d48d2318343484c0189a62c6a5fad5911802163c2c38bf4980330c42c28c00ab27075c0e9808b01ad51bea378856ab232aa454d858314fd563e03d80df0149563667b81d0ab170504a3450838dfa19bc8415589830a060c8215587a87e5462ac2c6fd0cde3f6a3dfc1710f7d555eaab8380a9ab0edc0c094d4ab070dcc3165581888a120aabfc3bd0e5955f61cc9486a9a712f432b94d2a9f750fca7d4d73833235caabdc30d07620e648c35579a762443a808d011011a12d27dac4bd0ad63ed4ab854f982d6078a282d469087253e2098c131069614128e5c6670ba93d7e326811d23953d167a287171ebd55de21883e8aaeb19142e251338a4e1ac4a8385e72266209c34588610db155ce01a80330b8944ce35883d52266541a8cac6dd086a4652ab8c56b221155be1de87a4877f19bc1df556d877a4e260a481d6a29f4e248a7556b83d60aaaab4c4490909559e2ce865d088620f2ab2c14709ca0462ab1c521203e5586a9f84f0aabf0c341d7904102fa435c0bc9042a123057c848555d8c461aa2aadc3af261155662128806aaaf09941d055558d6e1bccaa9c4db29e155460bb817114593d4e33b8f52a58704c410a8348844b0894961437d87420df2aa7c51b06961bc2aa6c6c3262d552e34c86f0aa93108c3a7554783263602aa2c11f11d9550e33884b0aa830604820553f8bba0f4c2de553d8d361bc2a9dc647224d54e62be9108aa6f199441e44ed8db213b495f5535808601142ed55338c560aaaa98c2170f231e443bb5523aa46392aa97c16f0a85172e1f585caaa5b0604a6b552b83d60d12a94c1eb0455549e32385bcaa4b191c2e0552382de535a978c265061a4bc2a6bc30d29ad4d2e1d8934aaa430994a3848219ed2208433d54f18b3a53c2a4dc30f2935547e2278556aa3b1fec3d6551b897650baa8cd26d030d545e227907eaa2b0ee48f2551382920742a88c82908c9543e3fd8754aa1b167432e883caa171384354501f8d62407aa84c671089e18b2a83c3d5257d5416042818eaa070f94240550184520d02a68c17529a153fe3bf819aa9fb06fc0ed501f8d96407aa7dd26d031d53e603885fca9ef3844a658d6aa9eb12ec33c48238cae179c31883d509764afc4118678a9e705d455154f18da221428dac21523693b8e33385d69c97137422185469b8b3b8c6e281b31c9553be30c862b055d53b6019802f054d4d163379344a9d700740108186a9d3111424254e780420642a72c09f0c860a02a71c64310790bf612882fc9b7f39140d98dbea9c336e472081b31d81537e0cc8ebea9bb370472381b31dbd35be6c18d63036635ba731c1951cc5421e32b9086a9b74c04829837ea9b319b483954d7876253561c0862120e5362e70a8e750326362aa69c8370cfd534626e94d0a58318c496054d18882151aa67c087016153361cc907ca99703d405b54c98c26187c23f43c7878e0f9a966c6bb0c62179c26e83d5088216bc9668546a98f47b417f54c58bce1af2a61c6590cf553062f785d69f070eb47c147f180b21fc426254bf8bba07e42df54bd808a100c01254bb848e08aaa5cc61f0ab552de07b9418a96b01bc88848219042210a8acc6210c4a18ac8ac54b389ba151aa58c041007e075aa57c0fd060d4fa61e784ea840b41040be8179061a0e6432286c50b461c0486b8f9f2016008c275906f044e08122acc6a706e21562844c70107021aa4936818521114196189947f0701402e32286c5262e00d4a5685a30d5249b482583c90c5a13ac83283411f0a4fa480550658d8a1914a56906504160d64805814127d20d22a56d31700ea10cca56505fa0be08aaa56c20b0b7d4d2e7c986210e59453631b82809eff1204242803520a1081618690d70b463e7c7bf84e300663e140128341069208140af83589eff16fc2e284331efe45349a554ab85da52a60778306a94f4c048298380a62f171498b820aa94b0c348f684e1030a139c7d08223004941fe338907ea94709ac1d98380a2bf440426f857f22be21eaa50c0850169527e0af814aa58719ac17292c30bad4c160c09304a93b041c0a5549b84d2088c0fb54998892155aa4bc5550aae13a4a4ac4550049524e11381f6a923139c2298552a91f193c243548d889240d2956d47f25594e3637c938ca917096488c54898c76166c0fd8259072220e43cb8f86a15319ac93a82290bba42a27d4c4e11f51521e1328f92a007161c0bb87270e4a1824303868b200552160f09275290710b42035481861a0dfa91fc64f262a48fc156547f8036007c0c4479d872609641788f9522321e7443a547da57a42ac8eb519f86160e1c8cf528f81ee4a3a8e0c7012381479e38091e6a13f1c0484f50118b4a4042a39c62728e5471632391c48407185410152ab82aa4aaa90cc64b243149562d19254a4a310b492851898ae64622890c7012241448e0229122a8ab1084a2a518b8d6e462aa0bc6c7282d4e8603f93a08a0b1484282475f81be)) (q (ReplayFast.packedGroup 6 0x42f2af5d4a1016a11547bc55e981a23f02a17c4b9285d4b4e32985e525a5579e32b84bd0cf1558632986788d63191436285270d621fdc4129560abcb0f4c2ee9138a5a74b4c85e55e39616578656a82f115695586ab090bcabbf09741b050878c6a421aaeecbbb0ada2ebaaedcb7d0ada2dfaaeac56d158d57361e283e2ab8f12f433f55bb898218d433f490b8cc2242aa9fc6ff0b4a19ac7ed452b82a614aa25fc4bf0929118633c953f08c1531637c825b0c6e20f296ec171153d1abe35792dc97bb12f42608bdc962713045894ab98df653121c5c38b15720e1c4d7438b870a0e2c4e451cd8ce24732801c5230b25202e4058f8d200556a62b690e0ab3f17947b44f818aee3e02ab1c4050a3154e62bb84bd0b25548e33085890e5153de13082e6a9cb0a1c14b862ca5c7099497146958d621a52a71c39104b20bc4a72512b871e56f40b8912aa9a3159c2a9474984ba0e2c04f82f106c21d248a654c58ce23d7a9c6c5a52a154c5e0ba8a9a864f047c1c38326a5831c341b052bfa97a176a600c58702e6300439051758c2645d28eec6330e0945d69428487085e13528b8c3ff07a1455e01a802f090d450e224855d2bae568281dc01f030d407e21f867922e21252808c4e10ab64044086422584d20892808c4490acd402e12e95a69f8f11242ae90b8921710fca7147fb8d62450a2a3c18120a64b7a276c6c72115134e3fd84f2840b13b44f1854709ba2d0c10283a3075a0ebcae68ae314ce2f04331858702e61b1caea8728840b151c5a184ed13c613743588205173e14843658b05023e13cc3f9907b1ee654e45bf84d3178215fc8ba44d3a03e4bcc0b98a668633212c2699100840b151c5a195bb2afa2b2418684ed0d622c147e386c7040a2edc0fd8bbb0caa0c6496087210696161c8138a66840b56ec484890b0a8e2d0cabe830d09da14fc37d86d30d8a44848f38381040a402a7e3c9e32b762424485854716862c1408f957d159213b426e853f0d621b4c5e08bbb25da18dc5bf9523101e203441387e50fee40ec27b8b6d07a6192c7e394c5176d3f1eabe830d0d8a448498b91e7040b08148324e4ba87e063a36ac6f70e4221f4acf887a8a8f13b426e86f72b761bec48589e3160a05d408f83871f8e1b5436386c90d96392ca68854717822ee45cf8b7f16da10f480f85a50cce1014a3c864b202218b280fce4b25da2dfa430c7171cf91e669a28ae289db4e34add88610f322eec27685e70c622f045a18b05173e55ec56486bd104e571a430d5bb0df21e642768bad17762f045cf915707762b8c12e86590bce18c42cd901f10c2209c41b883d2a0e4afc33c843d16da0f4c25b864b23b9455e8ab87998f324e3638f87c18da61ce23ccc79909da2eb45dd95bb178257343e051dd8aba11fa3ccc6f9177613b4318859b175a56ec4f18bc1268a2b8c12e8659160a0e1c18587c107460d843e18827107a541c21e87988f834bb43968b7f0c3e208c3ccd0b90aba2db23a9c79922311a5626d956289eb02149ec44eda9ee1b4c5db95a90e7256ec5d68b050616278c1c3811f0df21b144858909023a193437d86b10da6484427687c1173e14d426d85210d96322c34a87530f5e1fcc19491dd09e91f06362811d0df613843548311061e1c5ca4a44edab761bec08e86c524222c1418589e3070e047c37c8c7f09da16c45cf44ed977656ec5d693290aba2db431a89e3160a047c37d811d0d8a48441c38c7f06160d6c485864d09c24d143548ae306220c3c12e86592b623de40b78367271a1f0421f84ed16fe061c336943ea9ef53dcad4cbad2b761b4c4f18bb71686168c3629357173e14d42908b05023e1ce45a185a30d8a4d5c5cf86fb2b9a4bb49a5921116fe56a4719858b14cd53de1ad8bad177656ec37d86d313c62edc56485a30d8a19141c58b050736047c994855d0e722db404f92111ad653dc05a808705e219bc5715157a5da1e948ab55d9a23e1452ad0c64b2b412ade1c3838b156d575e34c85528b631b2c2d85247874e198c12e9246a6af13847cf50c9a87e061a36dc17107524d5c81745b18d62136c2908753219113b6add93290aba1b144f186b10f522094582811f070e0c2c19481f90b7e17142ee93d5203e40345cf43198bce18c436386b110fe21f42768827104a16c418c86daabab134c2a155d390a220342a050bf89e642fc2a044ed8bce166c36386f50d6221fc43e8827104a13b442855d1a0fe18ac17455cf8e5a187c85c55a78cca10fc41c513f871a569c89f55cd87622d0aa9bc4432a6d3f1e26e811f0d620c2c0ba83870daa151c307860b1f8e0d9aae5c0d103ad572631082acab8f218480f55c58d4e494c229855aa92b5244a4a8552ab870dec51b8e20a96715fc54a518fa0aa1d0c8c794b2ab833e0c98c822aab7f21cc8d94fdf84ba0d9a3aac23d1fbd1b5618586b1101a204c40887f70f5242bc279832706ce1b543068754ab7b0e3c38455bb8da61ceaadcc449217151be1c4946ea2af1ac45dd8b9f1772455c5bf55b78c6220f2adad55510dd52b6a56957300ed2c661d2947c962b2c6458a5253861e494aad9c7171e5956c6315845308aa1e0c01255af89c21bfc38b87110f6a0432ad4c1812b512c6659684bb163156b60c0810cab571bfc85c810d0c461154a8c55a9877a1c5c85b55a7a1562122a4ec5671f35) (ReplayFast.packedGroup 6 0x230c1c888cf00c60bf4008803312260bc470a8e111c0a1c6c0fd954d121930f61d7830d25be158a61bc063075e42140a4928b03a5306692986a8981b18fc35685e525d644c25f1c61327912ac67b18de5091e3d72557c4e12ca12aae336844509692a36030805d0a6d29e621f92c8934719849b3498b885610d4255497ba0fe592caf443cb8cd608a41e58f5e92bb52447de949691730e54a4148b780664ee22a3d64f168e268c2a38bd52cba22dc2b9897912f6556a45bc95b12ba556a2a3c8b71316262462288b9075e151a45cc9891316138445c86c1061a3e7cac4965a91732ac42709597187a30e460c8bd109c215e46068f9b231615746208be30ff71b243fd48b789c24b0c2278f9720e2060c0c28c370af62abc22790711f36157453c8f97030622dc0c288b920862a34270965917a2462c3638bcb0ff6565c5554c3792f225ec61b8c15208608145e896598d823e7a961d659258641c2b2cd659154a15dc54156598af6163c5fe49a3ac9e59644d1965eaca301040228518934759845ea8aa50aee2a0c7cb89a302de59445288873072a1df48b68a8cacc32f542bd8bbaa2fb45f49ab565facb2593c5ea965d974a1634536565b89c25572b2ccb472cb206049858913261159661d78b46a27b0f5482240c1a27a0302b2bc11f2c765956439877d0335594e18786a8ab6756cc798564f968e0ec4b2792ed177629b42bc8b829d8b16447625651a3662942b27cb470302535435392c0920323fc4808076a7f701149fd51578c56186c8ab564d8c9a1c72ae2c48b0ae212e42668f609e973de430f872c9e7b4e2c945474f9e7a38842778f4a800f01643a787dd0ec2001c1f847bd8cc61ef2905c64d07320994905871ca5b74b6c434449d888657fc894849ca1d31ae4874486790ce57d47bc84552b89592e214840a8e531b3c2c68728ac930bbc171465d8da21972aaec6ff2aba156a348c4db0d9e1a42b23c6cd0e51591626e9178ac5f114406684b4ab6f0bc484352458b3656da386c70d06cd40be12e962e88cf03dc94d445f88ce180422f47bd8f7a40bc3439244a05f40bc34087bca90718cc38343cb8bb6175c1e59482ac87093c1065641862609bc1c0501d810e02ba32ec65d2039469638a91a50cf558fe22983d09efb137c2bf86cf1ef951ae221946aac7b1afc08f8328862b04b451b8314ac7718fc8ae5639810a0092a85c6ff2a1558de0e9808b03ad032626580c8a1b7437c86d54ef80de0794ac951b5889213aa41fc6590c661c14438879f05e220fc8da9038a973179c2f08bcaa58352e439650ab871e4b02805c3bb25d92126a7784828f030e3442490ab221515262cd900b108653d20dcc579074a05dc22181b90f0241547c585490d260da2980c377260153d632b94f4905310b4204463b8c7620a4852500b8df2402a876d0ed214944b61d2912cab1718ac23f5421837a50825fcc57917f14b962ee83eb2395219e7d4900d0856219a43bc8ef119e21dc444518ba3b2558cac592e4a2cb0f548ad91652315541ea8390eda1da456aa7ac5e729e90d361a68778a2ef41ec8bb56358a4e0812912c6c709da489435756338cc61c8285ec57b23a920a641490bca40f1474903562f874a0d922c2c5852c5d58c61d38726a86b09941565203880a558c8bf9203028e41aa961c62b2a8148de39387250c1248da8c8d2c30a0d13c68c2886f0fee21c43f284dd07aa4644a1a859109e158be8a091088feb1fd440c562d8ade39bab15c4db0a3a13c281ec63107aa40f48ad47df8c620f542208f7709821f7aacdc6cf2b3558a632a8726a3e321ac8f8562789ba4bd2b12c5df1ed13e9e25e92bb10d63e9a3d0c5df1eb117a62f487a0a07b40f4a8d56238ace1d12b10d4b92afd587e31992baac3b11242ad55018d36540243bc66304ba0e9c1c788772b7958462219610ac3713047db51c98ade4722b0cc66d095544d60459134ac2f12acb0ac42b081547c62ba91f0a25f022c0c350e18c7e1a2c340912f21c1584e07c8306a79710dc9e556118cc2457ab07c65522bd583622795e8ac1712e42b88fa6aba315cc367908aa6cf1b1c390528daae2047c26e9366a2e715b48b9506f8ada1c9c7c4887aa04307c41a243fb829219c406883b91f66075c946902104460884837916720da144c04883fb0d4e0ba44268342a0df05ac03b842b086a12b2810c3b9204241bca3b83ff04da494a946c0d10ce203ec07c95d08f1f006c00f818e8eeb1dd43c7928cac1301ec05f54538532514ab03c0ef060958162188035007e03bc0c656038dce142c354551181ea0c1a3d6d0a507aa5442269c4d30f59476e00c91daac03195c81c518d84d64632affc4df0afa4302afed4632a2d57ee220883cabf340ac7c285d690170ea440555f7876e4c22adec6b72b793f6e37f8fdaa0cb09bc83255098dfe5422a2ac0e328a9516e071945aa74303849d052fb8ada4bea09dc05d0275548e3679522abeb1bfc9c64f5f8df63d7aaafc6252abd429635d90a4a9270c3ca4946bd8c7a1af2af9c1ef26754a8601d92a0a09b1c04826452d82a614b218dc6b306353dd60228f74abe318ec85e55ef845a0862267c435099d1836406881310a242bc30683668d2b1fdc4128694abdb02f42bc8dc2a85f1914ab947e18fc2164a85ec3d5285d216e43887e5285d1fee2f087fb10b6)))) (q (q (q (ReplayFast.packedGroup 6 0x31bc0a791b1274117e62d185a904ea09ec91e8ce2848f3aac66540af9a66168c2d480e901c6039c67d8c6f18b202bc91090711a32338c13a89f6818b17cc699824720ba031407480e319f60b3463745f3882217ca062c0c5066e3274080814f16e600a488b913a818b091c82e82b3066634a419b8c9d0b4616a42fc87770ec6448467d82cd18de06c4b0480c518b2122c24792211a62338c414823b1a75448611b91f8842f1dcc10b85f9866e0ccc64e8d2916a606d469c45f38b461694699842113f634d437785f8842f33c43c69121066a17cc69d8235231e085c0f491f9a6fa338a8c7cd2905660b0c15d8c6f19f60944b03518b838e45422f9c5a30b4a17ca890c773193a053c0808137222f34e4883c4f90b4a169c27e85011a6a585469850c5807608d43a54b73807600e4678833719392b2e10a8b7301f20d2c3528aca96e70d2c5b950c38bc234ea614cc291a61421614c82fea0e3020c98d40af810602ba81bc90d0d7a230a7ebc67b206e520a729ce530086187431283b3218a394e3528e529f7f32540d28c689ee300c42d485a7011604240124f5daaa253cc4d44ef79dee2f52792cf2519993cae2d185a726bd3aae0b48eaa9e4b32f42e38cd69ca705e4a514e0d8e2e0e82705c251295d38169b28c7682fb303c66b417982f205f4821482190423402688c1c51f95341e7cc8c2699d74a2c0f2815d03be01c49a44c5798ae346422d8d1e99cf314465f827b197533760dd834899b709241154c43a20e31da61fc24520b930ee23983e2985316942d3850d0815309e35285a50b520d0c429924a981f4ddc65d4a179922285c6884c0b86464aaa48ec0cd09611f4e1d6839a8be71bac2f9422184422f542d187370e7204749be86eb1792341c56987d31621208663d84ef19f51f4e0fd8cea844316942d182210be61ba441086d30bba2f542d48737023a590c5e48bcf123a24645698b110c62194c0fd86bd19ba336c67387d302b20bcc11e88472002108433c4c078d461a9434e8697038606fc88e4c0380de01b42fb482f8b46169c9f248298b4a169c41448218b4a168c11085f30bba2f5430e862305de094c8678e0500de10dc2168307095e047435185a30b4a3efc4178c3b187e301c6018c270c662082417c82f1886302c35a9600905f18c4329867b108e21144178743230a303c7b48c2884431ce45ea86970de20884683c5a30b4a2f242ef8bce8443382c5ea8e0d19ae05ac1108d071ca63bde57582f115a5394e30e86251ee20ba2110c6a505fe03e48598307077208841a04e0d99ae05ac07686a503c607149a94e0b823a1cda702c0ef060a379635282d1059a0d02674c5a30b520a4c125820c988b187431283b9269207041744c41a70e3582566ccd71fae32fa565c1db0682070c1a24a3b99d216b469b48ff8c46168c30a85a7085e12141f346e7821e28ea32fc32106463bda2e5d3b10a5b10d426a426faa8a224a0b2c26f222e0ebc84282470b960d6439a830d075e435c8429117029205b40b2817d02f214b22e5c26f0e6a557c88b83af210a091c18681490e02570447f83730cbe0d640b681690b96075c28b8715094d172e03985ca8cbf09bc39d45cb82da4442138c435218505961d7908502ca05b439a9117048e0c3486b8149070223fcab282710a5914e61028bbc8a5b089ca5e95d884df0ebc137957d0cbe1cda137d117061a0ebc86b87352abe14e43608f9f09c64484820817d09ca00941138223029240140979085048e3e1413785cb25be1c5c37686eb20560bfc2968b05156a2b545818b0b0ada0bc4794452d85fe14b44d88ae315ba2b8408f856d1c6914b627c86e70a5a2b2c5668ac90bbe57547b3452d85e238547758e531e4a3cac0fd8101084a14b408f89e4987b15b461bcae105e22b1a373cb0b172a27a45678bc52bba047c0fd8e0c8a730e84137c735061a0ebc86b9085029214e480b91e704de1a6437385148b97197c39a955f075e421418690d7222e172cabe86c11f0a44848f38f9f2082138c272817d004a088c11387170dd640ac17f8c3715d62f3c5ea8bc905e2177c7954c378b960ebcabe865f15a5172e2e5865f17b1172e32f85ca91ff528cb20822a905b555c1bd426f82f205f439a9117075e4214123837304de52f4ae0468d8c26516232fc3af210a0c34802814925e60efc3d286ed29de44422e5c3af210a05245888b9b0b961a6461e45cb861a0ebc96f8bb509ba23fc35c87352abe42141a59117042a435c0a491211f3e410427184e502de05f401289ef0446089c08f8aeb179e197c8d9918f10de20b43fb87a909e647e428d868d0b96145a47fc3830726521c569473591fe05241d7830d05fa47941df8069210a30dc96a86ed0e6930de1d79347210923fe44488df061a0ebc86b9117210a091cabe82fd1f0601941ac86c1186e23fc4614c3780ca018c0088645295923fe47f80310066047c70581fb12190bf61d79117210a091c0328359075e0bf4a4383832afa09940089117210a091c11587a5186e05bc18692df0e02241c47f88891236237c48b8c410d32311448686492ae53116b2b863911f2457432788691fca41eca3588fa98830ebc0a49117210a091c82e8f9f187b1b9c28942fd875e421417e88ff11120ebc46f811f11860e4418683a1187a570a17ec031006a23fc44488df023e) (ReplayFast.packedGroup 6 0x35121f1c34f0172000430e86230b4616941f583e3105e4dfc2578d4f0bc3281c50285df141113de3c98764898f168c2d290ce87c70fac1a780b90c3a188c25b84af07c600049a883eb0b46169c27b93e5098d13de66883eb0d46325428a84ff13fd131e2d28a070b46281434b8cd71e4a178450583370de10f8e31183eb0c3a02e425b84af069e000426383e326a2357c1f586a31aa6144427d89fe87c7168c2d3847b1a260f8a263c001069e188c1f5861d017212dc25784f726a21a8c288815d098d13de00083eb0c46187405c84b7095e1a8c2d185a707ce4d444fe84570a2227fc27b851d140513de65a8d5918be06b492b44c989b613da263c5af13fd0d3e00084c9069e131c6648cd2898f00dc05c861d0c46168c2d3869718a2009c62180df26a2334c6688f2b138e4d747fc8ccf095e33341f393e519821bc4247845719ae056436b84c6869f132405c80010c3a188c1a788ff26a23cac4e384af1662178c7cc85af0c722dea2f1c001017223fc4e387eb1662188c795861d095e178c5654b4f80ba07922f1c0011e564d445a7819318be31742f18c62969f000479593511912324c64685e3891e178a598c9c726a21a8c2884acb98b6064c64249c78b464c823f5c00111fe3cac65980b91962123c658862300023cac30e84af26a232d435185111972178e27d8b7a869f02e4000861d0c4616942f1834f09623ff21a7c4c90002271c2f180f3069e443c2d185a707ce115c6a98cb7035a35046a594550fd64e8a1a7c6a50d2e1a8caae800101e611ec1a749c78b46169c9cb8d5e8bc7168c2d3842f1875132605c80010c3a188c2d289c70992178c04293f509623ff431c85e303fa1a8c2d280010c3a188c05c808527ea12c47fe8519166200d456585a500023ff49a885ae9597187431180b9096224cc6488d5f1a9632940d9885514f61ddc0df81790ec61cb46968b4f28b60e9c11045e38002178c47fc8ff26c124765f390dc8bc702e4000861d0c46169479584b11ffa178c31cc91d1a9a123c6a145e380024d442d28ffd0d4614440ae8b7b0b5f329c2d784fb09fa327a2d7cd3f0a02328a0aec15d278d13264e380370172000430e86230d46168c2d28cd518ee00a456584b1199e3ff40718491199a3fb4669935119a24e3c288815709f62fac5f68b3118a20664662871717e218e435a918510e2209c2d785df0bc61322598c5a30b4e021423d91a327b907f6020810f03f92b2e7958cd2898f168c2d28c09180a177c2f184c693ef1c5c2b149c7800204249b080730255247624884931a79221e01f91b88f0f11dc2b3476b820e410a3b4c47728c500060008d36869f02dc08e8564800327dc00042f782c65132062c071025102be01f8f70814316942d3964a800302846998d390002320c35186a50d2e16446658d35262602ba050cd390002320c30e86230d4616942d38ccb02c602840d1907903ba03b463784b1035a06cc2048caf193a0424989851125ed02860008c8319961a8c0628caf02124c4c69a80a105ee144c5cf42f79a6634e40008c830062187431180410dce06ec63784b1092229fa062c00119061a8c352869702de02beaae86230c2a4aa42b18561003204742418b631f99028669c8001190600c430e86230b4a169c27c910709f63274698804102b6103c48e90428003332c0008c5901e633aa000c0a10002064c6578ccb015e06fc0ef40af818a028400080af032632bc6658b310d4a04849c291a68243417462281de815f332c07c8cea81430314686823d047233ec93d8ce2800327dc69980c51a1a05540008c9d020202bc62c82f7024202840748c2719f50bde0628d0d0b4616a4191832119c6346414f8210815f000464e810113ee34cc0628d0d02aa168c07380a102420c8c9b78ce28143040401c8d33018a34340aa80290b4a169c3b4876b0ee21d4420884151a624fc4205400193ee34cc0628d0d02aa00a42d28b73015e1edc3b58787000231bc01b874b0f0a028467183230242002410089c7069e4dd486141fd8b52169c0179638814327dc699878716e6000463780c524f633ec01b8d0d02aa00a42d185a91d6e4dac1088cf11a7609d417b400193ee34cc3c380af0ed62dcc02080c51a1a055401485a30b52221c67d800119c600cc3738caf020604841908eb726d6084468c8cf11a7609d414f90c518b21d640504001815e1dac4438cfb13ee34cc3c38b7300820314686815500520c8c99b8121195e000400486e70e9600bc3c28c5904f607f2443c0c51a1a49ec6719337195e071c6f294508f0f031468680dd01d2038c0738cfb18de31646658acb0106070467882cd01a502be4fb8d330f0e221c07480e3015e33ec6378cf118530914166905c910f00a44fb8d3316e6031468681550ea200ec67880c51a1a168c75b8ce30646221a5b9c411084210546148d34814301f407280a093ef332c07d8cea8bf3055488a40c5999603142f9c0fb25150b961689398848f04742b340c5818a332a10bc717073d0316945824719f6031467885f31a520aec30e862505ca085c3c280af0eb21a9407980ed18b231bc2fc807b0142064c6578cdd18de34cc30e86231a7212c40db8491148917ce08d85f300c6016c07980ed180e077a2f9c169018a33c41238cfb0462085c3c280af007617cc01494fd03b632bc0e181c5193a)) (q (ReplayFast.packedGroup 6 0x22b6456858f0af624e2456c9410af22602454c6c5285d228e130864d0f05221e9a2891a9043178403b9345120e246c2c3889a8bc34d142f0891e8f23010c02086a7069117862f0879111fa162448247cf8f9e22a42c488a28f9f16342c789328f23011402180410a321a9c270834907721e442c3858f126d1e464518583115917860228043007e19c47e0844f289e0bb41dc85e1115a15b445845e18b0e15ec4b542e581e20b92246c249085a17442fb43ef884e57321ebc42909461352172c42909461342123d2b724b24cda09bcaeb01770ea456b409d8df61c041ce404f8a72284a023c28b2301002e2b3961d0ac500260058c950012037400083d30c4618540278ca101c6319c9de885908fe07940b18046809f002c64a8009009e11dc1239204809f3294005c0dd19d6002a023c05d0d4a00bc351811d0156158c821811902f6077a005c0090d461a94172809d05ca32a4082813700120f5c6548009005e03742d185a900a231a4070807f197e48844d78cbb008e002c02280a10852281a023c5a90b46488400083d3135e05f465480511f7e00bc30e85a50b4e010c61f8853004a47b40e78a57133e0e3c0ba8cc5153a0a6484b94628017000466683c319ae011c027802d197a3c940f4800b0e7e1f743c6939b01760862172c00905ca0f8c66742e581ba0b9209bc0dd026e0fbc66782e581c603a46348cbf05ca271a1f7c009026e0f8ea258cd2826f0024026804f01ba00041e985a30b5232a4082813707c601446348fbf01c232fc91089af197605f41f7811d05fe0c1c1598245197a04cc3c8940087df32a47df85a303a22ab21f1c13700120f5e00c8cd919a504de00486a30d4a027666780e301d231a465f805102324d746134051805e16a42d38886801304dc07283e3091a487c050800919fa32640728d0109fe00041e180df18d632fc06e861d0d461a9434b8051015e058c65581dd020a068c0e287cf0bc23412028c0e501be31ac65f80dd00020f4c63d88211422064c04e8cab07ae06f424591368013309c09b80df01ba0024614928b18d10026613848d135e0f8c90f80a1009a014402780dd00020fbc5028cd1197a3c9466683c309fe0fcc9f787db00124a1a502cfcb04a2382c182811d0fd70efc39b43ef984e04dc06f80dd0d4a32541f78c66891b04dc07280df01ce03746678c7319fe309c61486a507df34441a443e3826e0f8c0738ccf01ca4bfc67f43e381ba443c09b80e501be31a465f8a05135e30a47928cd7199a325400083d30d46168c2d28cd50a321404612927b181d04de1f1813718b6314435185a50b4e2b2c28983ef085610242468c4901c24bfc629448d808a31442d485a70fd60334068802500ce1232565c61d0c461a9434e85a50b4e1a5c050840f224612c483f8075091b417459043ef98a2058c06e81e487c704dc62d8c5101ba1a8c1f194f90a250f8e352869d0b4a1a5c83c9122826f313400086a307d60f0c2468c4b0202318c280851907c62b2c09b8c490366124c3e741378a0200041e1804d00a2037489b848b07de1f743bd813695970f8c280800107861a8c3528697189e55740d487cf152a15ac54943e38a0200041e183eb18a2187435186a50d2e068c3e783e3189207140de85e18e5a55742f08220891b31345658001078631345988c5d01c631240578c4f020a318c24681a90f9d2cc65988c4901c2314c63189af18ca31241f5861d0c461a8c2d185a50926146425a8beb17da177c5f74b3198a2058c00083c307d6313406e861d0d461a9434b80af189e041459887cf18c61464aae85e103ba08840e2872c966302bc62781a918c52b2e2808c62946b4fb442a4a0b83d2013c94347cf809a01443e74a078d46144c0c68c26940b128c4fec5a50b4e50aa4d7c437098d1f3e3e7813491ff0f0c1f748cbaa6204ca3e7c7770f9e0fba417c5a30b5233b49108a348ed703bc17247658b4616942fb46e784aa423a1a7c0410ed5029e38b873a800300043b2834f0002168c2d38c6927ca4dfc66b882f197608ec0158ccf0846029c9a88cd10dce32fc07488cb28be31e2465c0af19521d6c66985a30b4e4e5c1f38c5108ae01f414246e7814e333c01f80350b52169c37380e718a2020c0128107184e029c01f85a70b5200d466786e701ce31440418025020e32549a88cd1185203bc35185a504a23fdc2138ccd1e4a145427f8ba28dcf20bc61480a7197a00ec66b8ccf084632ec11d802b0dce1d343c98cbd19ae08ec2d193211e4a48ba373d35119a2054c63c40a799ae333c2118c7711fe314407380a70dce05540ab8cc12c0a3342373c82f197630a465e81e90076335c11d802b006a168c2d3874b0eb21b9c65489fd279d1b9e6148cbd01de00fc2d485a701161b9c0128c9501fe4a82053cccf11fe31440738c7719ae108c4178cbb047600fc01a86250c2a2b3467382ab119626bc3738c95014e06646698e0d1989029e0a785a30b4e029c4fec45707cd26be6288c43135d271e61486a5069123fe9de847b19a520be66b937d19824dfc34b935119a21bc436b927b159a2f423f5c6a30d4a07040de8118869f00042d2834f09163ff49b0842f0c711d9668993608bc7122c2bb8bf48bc3122c2bb90dc87c7316c2498c62869f0d3c1f1800126fe168c2d3800127ca02e430e86230b4616944e384af0bc2) (ReplayFast.packedGroup 6 0x456c4348fbb0f051ef61d387bc90ef244c31988f1074e51f447045e1922619542f088910c8321dc4898633001e235447983a728fa23922f0c633006600d443f887b106e1d0cb0f8923098244c432086790d561782448c9130c66195400795d11122234446a88d70982456c4388873106e1d1c33c85dd11461cd444b48a3801e15ec8cc909b11a6476446c48919226574448190bd02ca226a443d47d11bd1ef612e87bc8f0723bc3c188de90ef003c43b48858706474a3c1c3a723ad1d4e35b863f22823dda33dd02523b917067dd8f730af60ea491b44ed806600d432385c48263195433d400f8dde13b4443806500c600cc01a806700d2237c35f800f1186170448688a90d86170c2e285ef122e244c317891107261954366813122d5170646181fb0ea6245c2e086ef00c600cc01a806911f20f5448484d71122244a3a9c8c30b56221c032806300ce01a41c9910b10e221a44138f73206e17740989275213624422e0c1fb0dde221c4948907121215b42e081fb006200cc4448391023e1c5c70345c180663bea007c8df0dde13b44438063006200bc007800d002200cc034826112261e0c486875311f2193c91f82ab07060bbc44289170df6170408e8929111223bc0c792b3120e242408f88fb09aa05d425e8dec910b18c432a802f006a442c43888370cfe12dc2418445089223ec82c89068f0700cc01a88848ea7244c3778031006a0f543a989171146222408f87171c491d4e37790ed0bba177c93a89108c831ad489844ed8c8221a47b984ec8c831d4c3c18641122a1ab438383831f062372276c06700ca018c0348131110e245427689128f07230c4898261110e1d4c48a806500c6019c03486550c6624b43c18383125524b63778753122a193c324890d2a0e23e2495c131282d1d4e48b875312562452494c64b005e00d4494492b80ca018c03380691202221c032806300ce01a40989635244a244a494c4490aba121a493c73512ad2496165834491bb3e54383838d11b92486220915e923f3e047ce89a291eb1cd445048ed8d16422a466c5771345208641084869193166c86a48c7a16a2102462c6330e1522fe0d681a51c9122f66e181a91b5522be74683251d5922b673391fb1c85229e9968542913f1adc3199626912b18cc3d048939bfe551c736489189823be2442c6c3232d20e68898ee09043111426a47a18ae23e9a3a9c8a912191bbe032806300ce01a448045e18bba170c4a445c18732228a098d3450bc201dc098894f0b8204c441085e100ee1bbc3a989470afe25123cbc59b10721e5c88c475381a20ee4009960d110a102a377c8210b8203441dc814903ca075a2e0c1310bc201dc377926f0bc201dc009882107721d4c0a485c104de403420492750d7a4eda3a9c6ef0262178403b892f0b122512377c1310bc201dc9a2894e8b830d0c1a386a70452102428c41318262178403b882102920ee42e080d11472075a2e0d3b30eda178403b8821026209bc0a483b9002614f435e8409201a170235ed27504521bbc1a345c18e6a05241dc818f1472074a137c1490a26444435395148263178403b882104de04c42e083b900264d143a9892d125615fc2c4892712425834068840b24ea08a42ee947705c6095c130826b05de238446286bd11e11d4e2f08077104209bc09885c1268a1d4c45687a08ea720841dc85e100ee004c0688445112917061dc8013268a24944ab85c124ea08a4a4285dd28ee034412b826104d60b8c47388c711ea0bbc35ec6bd070a1d4a2e0c0130b8211144bd45c192ca24c42bb8952826309bc41085e100ee00cc01a8131124a191cab985c10d8617ec32395730d860ee41ac95008263178403b826f10420ee400981310ae616244488013006600d429c86c30b8a1864323897b124104c60198035268a24b432395730b821b0c4c681310bf51e864a08571130104c634d83b903c254048f283eb026109be41083b90bc201dc00987a1112609bc068844f112b25ec442c229110909be0099345290a09bc4b2893112b2256c45489630c7e198401980350976456c6068871112a2582137c013080e521422b8031268a22b44a0898707da13444c484bb04de38aa449d345112622bc4b24893a68a22f444f89728f4320842f08077268a224c45387a1115e22f62b9857f12d122be4a8856d12a51e862f080771042224c009840b2c1a22bc4ab83d512b2255c4988457006a13442fb895b09761e82457d3450bc201dc4108893114e22b62c485731271229e009840b12ca261c4c283d5113e25ccb06894107da250422b803509a2262425d8f54913f15a44c048938772004c448c229290a0344442d47705c6098418348218bc201dc9a2876d2766208444888bf112622144538573115d2256361883725c2170a442c8a5110a22b445e48859f36113c2ae88a91572227c4598895110a16cc44c48ad9f2e061c0b788a51f060e0c44291d310e61df48b68898912722842bb88ae912320842f0807712024d1445688930b1a15ec4a98f971f3623ac0b788c912fe25e44488633023e0e54b2a915c9193113c2ae88a9157224a444889750b662322449d345115a113c33889810aea25947cb8f9b123e15744548ab9125a224c47689850b66233248fc16f268a08844c7891f125a3f6c466889323ea0e5c439877d04de066a48fc4570acd))) (q (q (ReplayFast.packedGroup 6 0x1eb61ea8f5683c723f40f185770f2d078e0f1893a8f431ba489c41e39162163c3ce805d00b6078a3cec045007e3b5c6e1848f1da51e5e022803f1561091e420912910b907a60f482468f071e0cb1a8bbd0a3a2a5a3c1ca8b1512148c5474735801a3ffc840473381e21352382c48b0bc62fd42b58aa28ddf00349e5428584f60a1400281fe8b6f093435485b70bf91ab601380df0e811a0e25180d48c830d1c8e883428767034433883b322a5162601480271acd11865318a6d0cae297421f84bb0c6a190453986f50b124b2481f8a6b10fe1fa441b86ef0d5a19ac52186831fea49142308a688ddf29b452e86350976195c539903f10fe20dc33c85dd0fca10fc537873329ea29a489c83d308b919065368a630dde190453346ef94c6299c40e960b14c119062b886350c811a0e5218a5304ba1be45368a5d0c6a10fc32b8a730782162481f83a710fe34bc41e44618c6a12ec21f86c30cae1bbc53986f50b124b2481f8a6b10fe21ec35687e50fd220dc3a186130c42421c7fa846105de0bc441e809714821a0c15683990706520c53846ef8c6a1cbc5338a710f422982320c7e90c82217453546ad8cae20dc3f484bb203d190626087e9106e579c9728497887e195c24a439381163f4217ec2bf057a3c3a15ccdd51b9a0aec6ef42b5898221042b4907b102e400a0dcc63704b20bc413f4095803a00840c740698c9e099c05582aa80cf0034353965122e20092032c1530269018e13680cf012900ce3268031854e0ab40f6820e805f0d0c42983448027003402090ea8023184c31082ae801f36dc1618e94801b004c48b800d11f20044461800f119e237c01785dd0f7a244c3ce890c805f244c43b800d11be004c32c891711f21ae4319801111860e4c1788fd68023003c0318067060a004c3568064801b06e447d8877122600bc31a88df0de61ae438284bb0c6a199421f806300d206e422b84d105fa003400780d711be0044033887110d21fa441b867f0cf21774018849718e20facad391cb056a08ac6e54031897618d40188033057e0ae415e95a719e634ac6438ce506660c8c687463d8c56120a318c2f12915152635c91dc837306e417e44078c662c620dcc913005e4bb446f800f119e18cc1d1947d076223ba032c39d29d900d61d890f4805f245c009c01305fa22a40078063005e00cc033872f060a0a9c03380690bfa003c467890d11be230c48a89130bce1902009c7170dde01a40098063005e00d403284d509021e0a032c00f00c6019c17e83050e2e1c5439a802f001a00cc034866d28f2034c1cd82ab0c56455c2a440138e6a1bbc17e88a9001e018c017800d002600cc03380690cce1c5438b87110bfa0c148b081b9080e51e4069863107360aac8ab891511520194031806700d224344898889120223e431e89068c63018c0348929089e152626b84b0837301a447782fd00ce22a42fe8ee322c2199c031802f006a1014abf84d5090206e4afa83390e5906e645481b910ee243448988fb11f218c42a441b9801e236c47b8bbd127e22ec0dc89708f0722a4032806300ce01a448a890d1222242448087fb11f11cd603380650dde0d6417e800f0022019c18683b106821e9411546ef8e5e0bf235ac11f0a4e38c2320c00f00c600cc033827505e207ec1808eec85fb0bf448d463d8bce18c40188035259a1eb41ea81931c51116622190192ae10bf637a800f00c600cc03388770cc60bf418289130c7a0e9c477904908b118f643b82fd1226198c37a863d08b3230c12c82f111522434007806300ce0c1401988df03f611647738391111111661c1871508b118f643b82fd1212244c007806300ce0c1401994ed2092237c1c188ef0bc2215c36786cd215e240c48888832c5242f42b685771136241c47d814909c2558a2f0c30b248d11664548275001e00bc019803521ee237c486863d03f61e5c7738d871dd210f438b845921fd0bf617e891689db047c6ff42fd90ee19042f084ed1226195439a82f12072177417e879d0d6a1e0c3de86ef12da22ccacd89268f7b00cc01a95248f071ad42f0891309da19ec8ea90bd0b0e25a235ac73512260bf43ce86330caa0bc42f084ed0c82477443888370cfe12dc33d806500c600bc01a806700d21124241861b0c8e55044bb90bd11650bf648986330caa1cd417885e109da19048ee8871106e19fc25b867b005e00d417e88e90892120c475861b217a550444c42fd91ca244c2f084ed0cf61904007959b11ce0bf435a88988e6b178432086ad11851ad62c391d48d570e243de44ed8d561adc35a84ed12911bbe472879d12911ab60078063005e00cc033864f04ca0c1415545e191f2222446f891310ee17841d586ef22b621c43cd94e311361e0c37787351186099448195412b36241a2f0c913110e1ab42f0894d0cf64c9a2f0c8870bc214e2356c6ad0d6e2532443c8f9110e21ec3a1915b11ca58ec4474887922658a481890670d161b3c4818783061a244c00782fd110e229445a888d1156416c47a91d90bba17bc87688b2911b1694380917d271a2284361903d1165221e3c185870b1e221c4a58947125e16948be4887910e25bc49a91d90bba17bc876896c910f24443c1830d0e02244c31985a522fa4e3447186c3127a44f44464877801e233a3c1c00f119e244c3198783074e221a3c1c87711e6) (ReplayFast.packedGroup 6 0xb648c148bd937222fc45e49b99b6238e40d98e6e936f3f1488742799c2e387470482791c2526d60368640901315ac29188092bfd1b562b68a1c8c0b181436a49b393b627a44f189df13ba22544f64247937226ec4d989b5136e091c4de4c07885e135a602c18f2c7e0092281c4df0a0657fa4a2c94511752fce31a88370fca1174af2867897e31afc8f546ef82d203ec3774bed84c22fae2d186490c592f9e3358f5e96e74d1439c4b5984960a4c18341f583ea1aa2598c1ed04152596b1a896482b3055c0ac8df2964300640a180d285d3022c04882e8963303dc21793d289a303f421b84d08b730b34061443383d63fec02184330b723fcca7288e727592b2e08892f6956305ac29b4aa9aa723e7446644d38616047c269963c94b757448e1920694b31474ae885731f6d213e28e95d10ae6586a394d19f1f1a1ca23a4c3a70e9120061f6884f1002403a3e2c17506ce1f144254a559b7a3a5c15e8ea2943f05d452c4a139eba296a2bfca1f0afe289a502c0ef00ed27564ea899d262e29524eaca0513aa05cc5ac4a0582e205dc5134581940a284c5548c230b0230c2556cd9d1d12064c71a4aa38082010c1a34a9da61607640e980ed00ed2a6e2e08a99902e165254bc50b06852a4e7c69628951f010c1248076951747240b98a89a9fe204a53ec56d065221ec84d4a7b90fe58a252bc74712fd28e67db9628942b06647004a139426306c54d4a138b0e52ca508cd7b1d7206646fb4a07898212e450449f3945e27cc25d8a02940b28142bd85750ade3072502ca05154615a454c4a058ae615b454949c782ea0c624d7c5790aea2fca4d1d33d0af615dc2b98a7a923b437c48e499f82ea1c922f1c5e30ada15ec53e491d923a436c618498f85b2446c31643299f1641540ba946d0a86183c19446858c021a142a0498d8bba553a4c4c3870bc1261e2bd9628930b1afc94649818a9e06224bfc4c10b2d25ee0fa862c92f313847ea436584ba0e9c1b2486b8b2e21ac3854977a832120a4bac1991aed1f9e3f3845c92e7192c326897328c61c4c7a349738e26364a348c6bf06161a424b8c073234125be31a84c12ac119ee33d95d084d308a4134427984f20c7c55a496d84c650924b5c10318150f8623983e092d3021c9ff435f81be0d7a4b2c1530a5e439c032491f8aee247a1b0c38906c109c6270827092c71104b0746078b4a1012302c6070c0a574a4b0c6190c3e11bc04393d892bb161c2a148cb8b461b0c35447758d9a1dd40b28a6a8eeb1b3c393c6cd17451c9640f856d22dd176e2b6881f0e4a1c9c40891e0800b1924893400384621dd43b080bf0006001446542698cd2176c20080d107720bb41368269125e00940a1951492b70e9c8fe481f8ada220439288810d9e15b4b14895b1796207c393866317062e9483b8ae492b7196cb23495987de12a4abb851092af51f45244953977a08145454935848654a234fd637125d17f67d293c4880b19a4a9a9063080a4764113824912a609c434f88f908a245fc25a843701e201dc7f4929b213a191c2fe4271a3b2418c1248227080a19a4a9a89350a22558c0a3816111d209c425a4953829258bc47c851892a30bc4a61494f8dee57ea1e8c44707a125363de86bf09b6543a22fc027005a117a4a5c085030d0c0607a83008f57042c87c445f8982117a194c69306cd0a0e19487ab0505252638590072bfd251e3759138869f054c0ab8de8801b00341a74271801a09c24a2c00d1ca505e6006817892830034603493f801a4fea49ec00d183124ee00694a690cf00344334939801a257249bc00d260124d600692029267003495f4931801a536a497c00d24a524b60068fbc92570034a4a4929801a57da493c00d2abd248e00694a4923700349844917801a422248ac00d2609244e00690ca92230034a1b418d801a0632486c00d1ee9242e0069302921300346854907801a4cfa481c00d20a524060068fac91ff00348e048fd801a459a47dc00d23cd23e6006911e91ef003482648f5801a427a479c00d223923c6006904a91df0034740484d801a2132475c00d1edd23a6006906a91cf003482848e5801a410a471c00d1ed923860068fe091bf00347ec4025801a009203bc00d00ed237638086ff0315236e156826704ca061a46cc36f07390fee00683fa91af139c270840e91ab19bc333822a91a7003421a90b0841301d4239939f04120fa235dc4572b8913c635d84f091a31adc89548cf8dee5912142c237050912762be849c8b0b1adc2c248c38d6e589a451c6b7225918a631488a29183285400044978976125a45dc701231902ee1d580ba8ecb10dc3b245e38e3e178a45cc5a92ca522d635c88b88193111406443278d7e0c9a2ffc5730bfd1a0e07886829167104c47f406388a2018a458c4e322e122ae06f960891530c44ab246c98d924b4a452c61f22e9228e30d915891434d847f144bf8cae12fa44dc6f512150c9e185832691331ae4a3748978c3256c2448c6f72a6d223e3119472911b18d4a8d4889801a10e412990d0910f1744891438d94e2294c1c68a409107220c53985791711220e2bd857714bd21de5de8205171d0d863a18f8b06164af4301836090bb0d241a08113293d1fee3258fe48f7b1afc90441e3807e011425681e28f2f05c4817471d8d821c720f1c1e31306250c46085790f2d)) (q (ReplayFast.packedGroup 6 0x353e2f38d609a9b0a8408e8c4d25223f142d293510c461a9430a85a9221e351424184350a6e058469d4d458ace334a69dd34526853406337872b0cda564a676c4390bf601c429d42a19f8a14d437486e10e5e33b4150829f05220a9492e8d3b0c3e19b42968d011a7a34142a685629a7b10c41e494049a771bf4396862d08922fea150c2a119da19bc396853519931cbc46c42a18dfa14d46768fc50dc249b439786e91a76193c664866d25da1114a1f9399054218b4555800504c601149908025194e0f346988562999334ec7e2853519da1b84397852d1a7a1cb41b7864f0dfa332269ed2850ac615346984d3b8a6a33b439788d91a7532bea488cae9a773f149488535060a1bf437086ed0dd21cb43d286130c420aac6a284312aee14dc103905f02c20d1a676c5350dc23f1469d910f1a7a19bc39586670cda33dc0ea8ced252214d437686409a7b14d437e8d3d02c2438c6724d3d8a6a1cbc3768be09a774a4429a86e10dda1ba47e286fd1a76184c310866f0e560c141558d3d1a8b30c45e386a70682350e0f588d49a7b3f1429a866f0cda14b4395861f0e5e3094218853700ba05840e980d9036234f24ccc995132e26644ce8895134d34f62308cbf0ac624ec1ce4d3ba52214d43978fc50dfa34ec69e84350dba14b429b864f1a224acc222805d060a0a84316806904c634fe47185629a7b14d469d872f1a7a193c24084830892158a69ec5350dd24a443978fc5221e34f469f4d41a5e60e7269fcd3f05360a2418283b521f534fe2b38c9e9a7b3f1429a910f0e5e159c3748293193d329e653848099270a6c8824c8d991a324c772823b1e2d34063708d00814737fc6c08eb31daa39b47668ed102aa00f40514c9f993e3b5269dc5350e5e1bb4218853702c22f8269ccca103aa1904676c16119d934de7f394fa9a6b1874699c8d90e5928766fd81991af926f64de8a1d1ae637aa698c39d1a5b34b4352861d2aba34be1b7872c9a5b1bf43548c9d06e24b02621cc4318a134ae2d38623081534a61298a049a333afc6c081971cd90bf617e82b89a231114a474d0f85760afc6da4d0d94d6177c5344d0b870e0e545a54d05815602b4a084d018e5e3e7c1ce4cff8c2a18941574cfd9afa065c7344cfba4d643ba679c24b24d63adc1a04bfba4da0dbc7254be199120e725eecbdd17f62f7425d8be099e3185431282ac99db1bf49e14ce7a82202c2672d57f0295338e74f86771d75337630c91aa999f184cae44ccd9bfe537c6c04a07876e075a4f9cec31c0606646c249f193e6281c25e89f0999710ac20642a1851a0a82627c161189d3326a1f926d077a061a003cc0d193e001a65fc64f090932e6187873499130ec48fb42a38546500a52ac6192a6516b677a8f490b5a3cea457d345077a19022e3c6e91911001e65c8c831db229547578ecf1b7a33246298e970052055420c85c7000d0c7e4578def1be60c7c6fa4325997e0c9470e83231de9332676b8dbd09263b3a65fc32506420c7c7044cbd8c664bac35c9482864b3bbc70b83251e5932e601e803b006e372265bc24b29560bfa65ac29305fd322621c908c98df00a401680271ad92f1e9f0926b19112f0e6378de702a237ca53bca7514ed2c4e58a84bd1625179e2f38bc3178d32ce93f94ae8817102cb0c4c8d99263232658c0290056009c6b44caf803a539a655ca4305e22902653c43510412d9625e84c116c931e663c823904823bf2652c61b2b15239608c88e4966b0ef40eb45e78bce2cd2651d345194251e44e54ca181d6020c625924c993f3a9c33b8ee098f700e463d49bb8cda22b625884ad089a102a0d8c8ad137636c40d88e389907320c6fd4c5ba69a0bfa629cc5318b5327637e8c9986d61aa2629c0e918a5324e11f8237047a321c7794c91a7c2008c0f59406991b321c6424c898b521aa2643c22d264a3032642c23904823bb2641cdf10cee380a093c2390646049a583cb070bbe2c223aec6ad0eba493a63dc03b006e36b263ccef104763cda639c785040131c601c8c70848b010c1228076915f22bc19083231d1d31c601b8daa98df05540a78e3e940b00fc5024c6b8dd21cea633d2ed0e6d31964748fc098c736dc06f8d7498bf318c62f4a75898212f453a4c6381ce038c6b14c5f9afa037c6de4c5d807e03ac03b4c5ba46a48c46e9476d885e1db262ccdb71c7a06cc754446188c2297a3b6c0f70ed9208641084d686a719aca9a412782aa049c1a947a389762dfa17ac7a305e9314e0708dbc884f01142138076989f1bf408892b881cb03840728d62989b1bb439d4c4b877e035a624c157029e39123b6c76d2815311656482f115c5301e0788c06987f0aec15f8da2987703dc26b4c318c9216f636185bc985319349ec82aa984f15cc2b48a2c8d431a841a14c2582d64f4260ec6fd0df61cda5fcc56f17f1306e6548cc118ee33141908195137d028e20d80a29167185431184828ecf123c9d18767116530666bf81971cd5303e6078f15046e3bc2607c239047a3baa606cc0d181e08fc1188f08981f303477f82351e2d30361198241047a3c1a259c2412a910fd627f933909660fd25a9c0eb10b2098c7bd434d829e0d345a94c0b89ba1c92604d21b137d28760ca81971acd26f66bc8df4937722b40d581a71b55000e15e80029373142c9e048bf939a26440bb89e085b3) (ReplayFast.packedGroup 6 0x1ab632782ac80070384001455f8f462db223ecdd11ce6069472843779cb237740d28e7a85fb0b4483442d7849a45a215cc299299504663378f5e81b30bf415c81191e3d02867168d9b03263a0a003d20f1366036433680070dfa1ab40b7855f086a028423e8fc5252214d46358c4d09ae4de4370872d08e2549c1d18377042e084cac384c315e62ad416b913f161d0dde222866d0dfa0ed41ba837722a23f9489184b481431ab44d980d9136e26ec05042d7967a2e6456187811721028606c866d0abe26cc35689b70e5a10d47e284d7088a001c23e8c6b156232bc37e84b50142501c16b928f073e33346048ebe8abf26cc35680d90cda1bf423e8fc51332157c29a8c6b00e61b8439694d9111e022c8a882db1dc634aca8c49998d5a26cc06c89b7133226ee045818b030e045c3a249998cda4c7c0c5488fa63e223c25846ad800e3f1406c866d08fa1cb44d994f90d5a53649a289cb073e26f44dd46ad81b219b44cc8435000e3f1426b89b30dfa2aac05090730d5a3f14336847d0e5a53e41cf89bd268a26ee1d189ba93334d1406c8007136611f46358fc529f24a441838c4f29b2159c88689cb1331313e23e80071f8a4a4418389b329f231ac64f4c1b8ba20d125a9c6a7068926dea6c80d88d5b460494742eb98e23b847598e471b82360412082eb0d5926cea3c80d893173a7c6ba81991be125de33681cb076e12c4228818e8abf14dc4c5844f088a157a23ec72f0a690e36240929d088a10c445083c509550c7e222864b09090a2e0e8803f019a239435494470c59036690780d88007054400140d99f8a001c06c831f136e50647e280d9063e11f429a86e10e5e1ba4296800725220c1c37e8977226e26cc1458ccd0ac615345668c8308c21aa40cc83751ade0e324bbc3bd063d0df62409351086249b4225818f2ad252448c9431f86fa03647e2852d25222a34003872d0c26187c18f816100ee10c44bb49b783924db223ec1bf29f10df600385350e5e306a18fc5350e5a1bb433792910f4a190206cc5350e5e1b841be8c9101b2313c351800a81b3324400385350e5e2d4c1be872b1f8a1bf406c847d1f9a002c351808681b314d400386e90e5e0df439589b71f8a4a44183852d2afe0c7c06c83b513330e7c4de8c0908c10c7e00385350e5e0df439589b72afe22f418f463d8c3618f218fc999063e26f2665d35114fd324600385350dd226dc7e29291060e14b464f4c4b98960742225c481003a112ca11437da52214d437086ed0e5a1e9430e866f136e34e47e2852d16a614d4396872f000e26dc3378621091210c429b816103a603640d8837d13320e7c4de4b53800e3f1429a872f221e02dc18f8b5298373f1488780b707422d4e2b38ccd136529fe30a862308fd29d630a8623090d11866718ec2863f535c1cf42a193c612f44ed428b86de0e7a101c9ab05e226c208cc2c31e05001e29a920f063e1184056910f151a4a4439786e10dda1ba408c86fd000e19b422292ed131614dc0b0828b054211dc53a820301424e445554a75888a193c830926d0c5a34dc4a5826312710a8633686fd088a495494880ad221a4e44665428b8cda1bf4222864f01562394316828b14ea328c15048e58d4a1a8c47242a188ee4d642229255096a32441504a758cda1bf4222925501564434b0c9321192234145a98d3e800f0c7c23092910dc2046453f80070e56306c53a8ccba522193c37e820324da339c9398fe7077a252a60dc007063e328423080ad221e1cbc37086ed0232306c62781d1117a299c5318a7114be22545304007863e328453f8461015a14b4948872f0dc21bb437481190dfa1cb43d2861f0cde406ca248d43000e332c23d85630a9a2f1a665cd050862488a003d291203602b48878ccb0a5a001c00586a706810a8675f8dff054233b60ca8e6c99cf083c93582a30046007c8da86a894ff0c7c2308a8d0dc21bb437480ab0dfa168c618800507ba11b41039255004a1cac7ff446188c214d253bd273096129d69a2901a88c33f1436e86e9063e4ef4058801d0112118433391cb09624efa230c31f1f8a02c400e8019277a497488786dd2c2a12b453a816103a2118253aca7503a24ae40ea4a758296118645e8460863f483c18f483994ea29dc25d8a7e863f4a447e281190dfa20e421a86dd0a5a14dc18f830527564acc93d9314863f04647e288390dba193c1568267252214d418f852d088a33c481a86fd086a2ac43708ce724da55fc0c34ce78dba0c7c296844519e240d437e92830e5a0e8c39789bd137727344d889bf113227b241cc53502323f14948831f0dc21bf441c864f13761124241935108624a0c3168537060a099c131805d11c649b4abf88da937720e47e28535221e04643978563199a32fc22289b290733f1429a910f02324a4418f872d0e5e1b8437686e91072351462748399f8a443c2b38ccd0a6a4a4418f872d107230c44d989bb274e411c67649bb863e1cb4673842b186226ec9c88ced99f60a9a673c4ad2c324e4466e4839886250344d9431f8cde0c1466742a1863e20e44e241198542353408e93510c461a8c7e292910232059c989812b27fa002c00c8ce682330a8408e861d0e5a16946768d4d0b4e585431186a30d4a34c421a92930a6e12d40b0805111b20462698c299023a1a8c34b8d310ac63102676c6e919d9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b741508fe911762aec1cd41118e5e02340ef8893013a2cd425b87a103c613347cd81f50daa264408881b083eb188c30e81f50f451e86397809d011a077c59a84b705421e847cd86d5132206c402081118a16143408886a9144a499406c89b08dab146c1d186d5137222f236ac99b133a26a42b686d48f430a2c5018ede8dab267451c89a8811b0234376914e8b0705940c7452d83aa0cd40e8428b9f3656e426641f390b20a4424f41cd97822dfc2c18bac811b023414581cd03e63504650428b811a49e429641f58a1a12d20f9c737039b483c0e687110e2a1bec046927903e607d41df86d5277a328466584452c324bcc336888f0a1a142414546d583ea023493c956c83eb07340469279187a1ce20e6c08d24f202349ac8435187611a494988b10e221c5437d81f30f420104285850d028a07340ea808300a200940fa849e839b073436a84b50c3a1aa23d0c08d241e07cc0e884352526129401f8c3b08d21bec4d98858871b3e640e8408da41e0232150d35114e902360f9808d054226d41c68977095a14340ec438d811a26d460e82a1071a05ac59a81f3038a070c2568045085614249ea853d11e60dac1ce81c5095a011460e8b35038623cc1b587a107361c544f8910f00da49aa4f8c2ab14aa188425849b5a88a0232150c08d054225de076910e8543052415081f303b10a8615087370e5641d41ce48e5a69e4c84271851885430234150872f2af10a860d181f3011a0e8c08682a0892345ec9ea8518854305ac13988e505422ab469c80a1092233ea472c435060703ec26a408d83e6023418145fd9ec63ca433b8f6684e71ba4a34408d811a0ef439b408d8a5a07340f98715011a034406683bd04e50db6218940c84e700fc47287150df61ce43748c9f007e128c24f851906da1a9c47c826304e5023637d81cd074600fc449810d051a0a84395872f2762312c00d8019011a023c7bf862d13e2352a150c51b14060a82296c1f32a250df66e08dff1c8e36042fe8854851b03c429641f3851a022c0e381cb03e64bb41df87a5136a035a0f9c28d038e00fc69587390e6e14c437486fb0e2a07cc29881c706fa25da4d3c6fb0732269a4bbc1bd193d0df637d808b007e03c429684d71ada128c653851926c234f447c81ed093d07ce0bd84e11f3642e4a48890712561aa428c84090c3e07cc2eb428d851a443c02d8b35037e0df40bd817f09c242e4ad695b92b9e241c495862b0e6e542c0f78c2907350df6146816b221e01bc29e81bb06fa1cbc5f0437d851a05ac887806f0a7a1ba4a228c1d00da2cd493c81bb0e6e1c544bb86a50d4e0dc4a7d851906fa18849ea85bd178e0aac1cd4c87895a313c87e4977837e409a146d31312ee0a3485c8623292213840bf86ff0dc2283e557893c92ef55b439c428da7122cd41468c1d141e313c9368c3d12ee1ce2627c6230c3a12c261ec6e9193d2cd638886e10e75283e9c48c1d03920dbc50787390e761cac38a809517f616943518519085610224d3c9a7031d283e374828d193d1ed66438c8c8ebb1c043da428d886a1d74146938903921d7421a86e10dd22cd40368a0f094233241b787370df61c546b6882126c253ea507c43500da135c2228a0f0c2612d259ac75d0dc24e240e48c3d09422cd41b787370df61c54a7d811d073530f63ae938903921ba48ec85190d4e13940e4836f07720d14115801b031d05e63808178851b14f49d887390e7601c44b887110e2a2aac1ff850924a20a346b68820851b19b437e88a126c250147ea828d22d1283e21a806d00be146435383450486087c69e88f9010a20820bcc37102f21aa2455cd690ad615dc5da4763988a30f477b475d8b961ba42668457086a4a4c0d184f91d3a37fc6c08dc11d663a9c7708155006e1d8c42a8e47039214347648ed1189e0afc20c875c8ec71dcc3bb87590ec6563c17888aa9407280c6b98a0f0ada28026b9c56b0aee28b26b7c9ef13b615dc4f14d69abb62e22501ca311406160c51342a1854235a21c6d4e9250a185c1c642eb9dc20394768841905d535b6a5b811d0df649b404294190732063a6b4c9e3147227ba6b2c88f1f99357e31581f711d135667b18d9d08b63d6a0f4ce6f1d6a380474981e91d35354e92689cb277a21642228ab89a9b169c2d286230c3a585a6a2cf4f1ea63c82698cd311d0534fe6cd86771b3d319675480e91dad309e17d82f900ed2896338944f18ca07cc17346d583aa0cec0e8457f8afe28c46138a248aff15fc61386d49a734bfc887944524f2037469f8d3919f534fe69880a09a7300dc9198761014234fc0c98d391b1934fe70a86771c6d34e6014819302aa12cc6cf4ced9bfe33b475f41e380b61b740f14d319cea19dc7454b65957e2b145648841158d157e5b2855e9a571c44370873084e740841394d1193b213044f14cfb9b4e35940c98db299e3006c0f88f7a99cf39b472381a91dbd338e0789150995f4dec9544c9188724252627cc4f1dbd320e10385c48cbf197c1a64c71931e3fa2631cf3f08b6365a072c0e518c5313e76884931b8112ee25d89da95a3130c4df4abba5664d4468849bb95662b4455d947d156926de1898024934f0474936489f934e266c4cb889f132926ce05588e5111d26665218a5314e22264524488f8c9e0a4431647a38d2e1a9435188f28f0300fc95a808311c9) (ReplayFast.packedGroup 6 0x13c97f81910596111c0c6829b05320e6490787390cde1cb41df8b35051605b4a7d8953112626944cd85fd132d0b2e0c8804f25fe017c002855f1da9001629985310146017c027864b04e60b2c14c8293000a030a165c05f009e028c29982730df614c432582d12056519c94282cb073609ac7c283ad196d0b46061931b203a00749a794c8859732d417f80050532030a0c8c717014506368f794610a79030e0c684848147028c63381910146017c02787370e560b2c59a84ad0a12030a165d0f305a24e520c8c0a31a821cda061c09d19320e72051c05f009e030c05184e107420a6c1498299166a1cdc63585bf1a5a404436a94eb0ace153c9a7848281471cdc39d920f18d6313459a8563009e030c469805f0706146c0c882b9059605b4396866f196a0bfc8348cb118f20014a6e95770a16143423c80a282db0bf48ce816c83231cdc9078b350ac6013c06188d300be172c0c8872d05fa05b422587a28b9719bc84292848897467444982990b964212165c2ef0896194432b8659118a1cb452282cb1dc5112e41c87ea83231cec29887370dfa017c027945308960642469c16b216505b60b688bc918b194c32b8a808fd707a454881e9150a2a844368aa6888f17d49d890a10a79030e3f584470ace013c15c805f23de32d4a3082ff24fa0a6c59a8737189a31ac95186fd2aee483c63788c5018603bc06b8a051a02022c116850d01452316027873724fa55b2223c05f009e111c3f580ef28c233dc06b808b0a0a112a223c04f0e6e4bfcab6418d888e540a02fc04f086a4a5c9958445118a1bec325805f094a324c62d405f809e10d49959297088a0634462864b13721bec07e805f1212234c125902b0e2e23942438299203a1284513405f80be01147e08304858f0b1c169862c937317d455c91ee918b013c21a932b18ce013c21a92972656111439b89b905fe172e1da839e83d318cca1688c4831b013c21a92972656111407e80410a160584286818d11a6091412589f10df6192c2e592ed144a05248818a2704ea0a6490787171f3611e4449846d03d1289e17f8c5b1f812896360853c8b97172c17f8399137205241e049f193e2013c21a8c67265527c6286804f086a4a5c99584450b960bfc39b89b98dfa1cac64945cb85a23f02053c1ad1b75013e02787170e6e029c30e8d330b9526d67bc8562932b052454e4627882a28d230bc6170c4e120a1e1c3c308260fca4bdc4a112f6019a447cb530a3121b62b5886c8e0b1c5c2b345fd9f6a2652053c5fd014e013a11dc23b0482303475b8ee48bfb1b8402787170ace158c27092d90eba0e722fdc71711b1172e02787170a0b158c96c856688db11b444743638c8e53a2088c10f23fd02362708fa2809f0d8c0278111011a0a2e2708739166a56ac64e95ce843f24bc1a1416d8dfa26e2027c04f0e0a1bf410f808d03be172c088920f051614140c58c9f28d205b40b08c888a0b327c4499469256a26d2145c6fd241e4ec43958b350e761c545fd8c9f11260a2c282404f8e0a0444027843928d201c42fd87a50e0a013c088843928d201c42fd866702c21bf410f808d03be2cd439d871517f6339a027c111043e172c02785fd0ade27824dac161036111b62368a310b0e289a236c56f0af628b210fc705043e10e4046811128d21414038805d0bf6199c37e920f2762077c59a873b0e2a2644145889328fe50fc4da428b810e533c1458fd308da1712382c1110e71087e046821f0b9727c404681110b9610d429e81612762077c39c8b350e761bf4976866d0e2a2fec63888bc8bc71c145fa85e3150d27c621a81110a7a4ec42e5816712e2111404681df02221ce459a873b0dfa19b4976864b05162fec4498990936b23e423c485d8d4e21724a0c1c5128126ce37b9566935f15ec4d749518c6e25424d4c6332bcd2686117922e824b053c092499d81e632ba4c9c23d19090f8621783e092c3189c4b04977845e5172491c24d041522c61218d42889b1134458473595461cd247bc37511ed243636291a491e70eb4491489f8e022432447c99b135215b44ce41e38752078a088c6ed241e04423d1c995133626742b5889e8f4306c44c846d589c2524455785530aaa024c31186ff166a24f223cc75d03150e965fa85e317f10a364d4899b133a15b44c989a9132e266c4d086550d9a413a10fc1df193d044604681df0221064659a873724da34bc0c84111822214cc1398c9e826f087c1a240bb826e02ec1d28b4c82232cd4298808d022203dc9498f9b051a35b48ce8c66851b0a341b1c08d05d7077c669428d8a6204449498f9b26b230ec23488b108f203dc04e828b0ce21284146866d0e6d0a36046809d256a2cd40ef872f1d4e3b7c3b18399282a0a34150c0410a1624f2146c3c120450a2e0438d6483eb22f44c84111811a077c298811103ea135c26680f119a602347cd818b0a6609cc24581df166a1d7428585091786537417541f58222027459a808d054249b40fa828d01163e6c0c441f58542044459a81f5073a23643ae8371152d07d61508111011a077c59a871503ea3e6c222818b0eba0e6445d850b29ba32ac75341f58e2a0a840888b350a6609cc298808d09aa49fc02d828b031651fc3ae839911e2082c69e848683c72a4c1b1411182220e74a6b87368223027404687150222446c14680f1094a)) (q (ReplayFast.packedGroup 6 0x1b041e595a107361bec08e953f25662dfcacc86f9171e2c145dc84db06161afc42843cb87962e3c39b86c10f8a1bec1cd8ab7160a047c5b68ac90b66027c5db85a3285248442af95fd1ad50f2e39b864d023a1f1413095090796157e5dd8b6d16fe2ee42af8a788f8b2e7c57186cf13122c1218cc1750f8a182418c460d8df21832150c6b705412c76496924095f3002c2aa4af58d864b2a55ecc2f0afa2ffa55dce71032a380a553c3b92b952a965dd8655175a2e7c4e38b42819f0e9c06788569547224c38b89bc953f195454f4aa18732483254fcbad173e24845b642f5847a0bd254ecc4517752a6e1cc964c952f157c5dd43699f1a0da2549c55d29312a46351890695173b7c38b8a15942a3b021b2d3411f1a0d9250aca151b050b36a5882cc90a3167442894f10d9a308a483c6a5120e5572543c2bf05863c124c9cc631e9108ee4c9823b1de608dc78b4a858dfe186430f8449299d2a0e73281a91c8122be4578eca92a7254c73381b51c712a0657a8177164929d66dc81ad1cc928be51784cc948b31246fe4a3d8abe2e0c25c8b70847708fc11d48b380020f4c4594a3b9d6637fc1918e908bcf179c5e294b917a128965d28a2517a528d601480271ad528c65ba8bb310822ea21e8cb990a3a2ea210fcaa30686087c35383d09373289c25e89b8945f32ccac29276945b01cc03584d484a7094c3784a27972a14745d24a2596e22c2c8748bae8a4f2894293851d1651289658e85231645283e5d48b3f07122c024f8c6fb19ba333c08e8f5f1fd1275e34b86f0939310bc8bd49b996f214745bd436387ca0d8c8bd48e191c2501a4dac0831396088c0124925924a0d0a4d2c30f068504de3538136933f0b1c1e0499b807600dc6e749978cb61cda4a9c1a9035e390a472c6e302be4f0a2bbc577175615c45c446498c92320a1f3c3e907ce01d48d648d38d720c2c38648c581ee518c8c09270915f39bc0d38e48911f333c69b4369874e0da2442cc31041d0e2e1c58abd07222be241cc449089e1332410c6df0d511fd610782a68fd72cdc4e48a3d0712275a3e9cf8313611e8e5db8b8f07aa2db2342c6851616204444095d08ea7195418c470ba4522e2c2938ba68e13486c90e8ab48dab2bec4278b0a8d7b149c48f469f870e2bf2342cb0310822bea32dc71d0e7119463fa85928c2f2cfc28e8b3c8c0b2efc4f185fd872a2c122e5cedb1dbe164476a45778aee15cc5bd45bf84c60092284d2670de114165df8b4307122c12267c0f1099d022642c80b528c6022425844ed8c2e1224a7d4485aafe052433388ae88ff2d1c0ba8bae88f338046c181931cdd112e7918f1305763d3a223cc3f1c1e0af46d2418d8ada063217ec14907720d1a0c6c4dd0c0905b60c6862302da0bf485c43bb972a2f141ea8b7085d7188c4838f7882db0bac0c685a5000a1cbc1108bcb0d9a196c0b683bb182a30b45528c01145d0eee0ef822100be33520b6c2eb0e5e05940b642fd8e2e0bae1ce82fd073a063430e85630e6e41d4175405f8af6017a1d6d0af284d0df601f804509590db626e90be85fb0db439b42cd8d3e0d0a0c6c18d000a2eea0c6c18d0e5e0b340c6800506da0bf45ca436d89c22cd469642fd859a0634002816506da2cd400283830a362f4c5d782fd1f121d4c976866d10322dc464e8593088a1424977436da9b20b4217ecbd3175e2e0c884900711090b46168856f0af22fda168ca9f0ad62a0a166c18d0e5e0e72165c11f1c010b2638586850e110a8635c8b1e85371bd4366915521350a3682b870910d241ec144cf7310bd063600287370e2e483c0c6816503be2e544f484ed1615063639b8717000a0e0c28d818d05123e6c5ea8b47177629b44418a9a85130634002828917a9063639b86fb0e2e2cd40b684e1217211542298a0e82db00141c18b95168e2ebc4f48bbb17aa05b453e818c85132e545a38baf13d22eec53683a902d909ce2f78c3083231914963418d979605241d186bd168e0e9c572417d823e2a2a0b6c4dd133d033e7c6895a8147006c81d405f8ada2a7a027c56d0b25001602780050b4a017c648873b0e2e168c2d28d4e80bf013c002805f0a62028c067811d05fe168c2d290cf25fe33a4376871702da3794627416d80020f4c2d18d4b02fa2f72067c00107a6188c30a871708fd028e00285a3009e169429890cf00be00041e98ce901460ae42b38d611a96318451d90c6814700041e986230c2a22cc23f94531369017e002804f00be028c08e872f088d028e02780fd086a0014995805f25da00041e9861511b2141441082990741017e02784352656001407e800107a6187431186250c2a1cdc08e89b905fe091438b882110b21f4c176400582da028c02780050e5e4bb41dd818c800b1ce400280a30d8205b437d805f009e0644338836d089a09cc01f80ef05920b3406880cf16b21c54a1982a1094e146435384e51abd09ce3388c87095a12c4353804508a224f20c8c04f000a0ae40518533241e05b40c88f9b25fe017c65a82ff073209cc81595770512062c449846d1ab22762144c5310a66013c02f80a30df605b497f8191241e001415c82ff07320a6c13986ed051a03bc1228289094e0524447428da3b23e6c256850d0596062c44988bd05190b2e256850d091613e40d1837c800b0644002428b85a60f020b6c0a30df6) (ReplayFast.packedGroup 6 0x2c043ec86330d56404c59f87750e0209947f2409f85060f2c068819101121cdc3258445056e25141948baf16162d1c1c5809e865315cc32a95d106522c0c4e38af2865321f43fb887b24361ef459e832917190ade2b986cf056e2ebc58584df22ee1fcc3de8b94856f15ccae888810e8e0adc2ca83198a3a2bfa15bd5d110fa1fdc43f88370f36192c36087bd15860e440dccadd158618c40dc8951297e2e42141c3cb01a206440448737088a2ae42b986cf299a13ec2af8b0316161b3c2b984df22ee1fcc2228ab90caa271c57987bd09f509f63de8b988323022413e819101121114068873722862a4c2698ab9120a0e0c0b78401167e2b7c3938364832302240c8827d8e6e450c5498181073506461e580d10ae61b3c04484450e6e450c54984d315720e0c0b784fb0abe2bcc7d58ad48263342c579838f161d027e1858318811303441e58089013e2e745b48ba50ada18d432a81310bb6422c84d868b0d122e8cad48269101e2b7c41b894f056e56ea098ca571101027e04480d107961a1404f86cf02622d1c5d7847f09be212c3068b94826315cc32a95d10e1a22044e3874712fe2daa04fc0d107960a0c04486850d8253340988baf159e2dc41c888410c86027c220880f0fca1e6c23283d303222b9481483b305de3e1413e81fb2aea2f120c8c3910dea198c12c94891f0e06445e2413187961954ae8887f10f61e6c41b905516ca18dc1c884f3026256ec2ee8b6b22be183c13f911903f240ac5b744f385de40a44284327870e4052141c089079603441418b9d17522da45d2856d10f24384845428381120f2c06885730d0a2894ae8887b20aa1d0c45a8a30811303441e583270e6e1b04485839b01122da45d28b0109822b1404f8b3f04b618dc5c5921b0616047c35f85b30e920a0c4b98ba115be07e4134960d20661712044c39b0ae617c4338960d2a2e02242148971287a04bc50a4327889e03441e587370d822ae426985f1167e2c045b48ba515be2e2c1c38655074e09742f0811f0d7e1c8c34587a70fe6210c19384f3131a4b122f8c6cf0ae613ec36a855f8ae61b3c08f87bd0d7e1fcc52d8f73168e256c57244fb8e0e2cf2269c26503024b5c1cc86a706fd03461e58bab01a22ed42b48b11173614743de87f7103616521efc6c30be20f7a0d0c4fb0a02396a068cb1107962eac06884d317361ef43fe877f023e2b4c1c8890b0736450c0d08b7689a72b4c5888bd90ea63e521b3c59d129a2e6a068c55f12922d34588830b070e2eac37d822107962f542698bb509be15a40ba88a706524d8c1d18845101e204c3f290af06ce3f7c30186090c1e2bac06892b3239a2ddc17784c108ba19f41e985dd18622f242ef8269179d134e4a48bd50abe2d34588830b070e2eac36086fb04420f2c2278b9b1572147426d86bf09a61ef408f8aeb03f21fcc3fe825d1f761ebc1b3832702de0d2c908951f15262ddc26087171c3e0c947e286dc85431ae4150497d819a50524b1c263040e4712200c64f02fe05ec22786ff0cd23f941318939125a15342008c0508e212aa4a4cb1107962f645d58921a3661d4e43787f70f7a2e6a2afc2650ea6157a401c80317b1157e1e5855f04ca2f645888bab176a2f5445a886920f62456820816f26c5240e05a91db016d21464818663122a30dc1788850922b2e9448a8bae9237224c1b78ec8922b24845b8490395d62b9456f8ae112c62b62428cad3158a248455f4803872a2c423ecc39516010b061f68871058221ba05fc7d917122c4405f8baa8fb30a3457e885116f51d860c0890312290b8ea4d822305263ee4171470d968e2d044b18b388e0f2b740678afe8d27025496846758c6e0bc412c82808c1b0e1c18586bf0c19148629085b1191e483c6a8429b8b3a0a6a302c207293515f612e83a7249107560eb81d5028654122a2c78f04550d4e367898884d30d4c134451f8d9e1b445e7449d86161272283cf431e8213f472b40cf870e033a25fc7d90bd9127608f85b08797278c040c3cb040a0202160c83110061512102c72f10ed02fe26f857d12364302040cbbb07960814a9692f303461a4c3028c2112fa30bc60b8c1114f22ffc61a86572212110c36883ed101e2034281849d0fd220c4401851f092a12fc32e8f690a0e19d411a945f13661d8404082c1017d181630282048d270f2c1db87a48c0b0f2c319952d25e618144a44545a3221972150c70710d241ec0ba85450a86183c349870c840b0f2c28283bd28f2429c3d28bbf040a307c5b08b2d182a30cc18595b52b79081631982a10e0e21c44188a9f16ae2bdc5aa8b51168a081426d8f692c4a2ef482285dd16be0f4c2de4a9f854218cc383886f160a2e7c1858b8f2aaa2ee24a4cb9f175a25245bf4a79957a30821b2c3a706c90f2e1e589e292372044adf43cb87962f02467c3dd00491d4e1cc90168c5721f443d91bd119d14e6a5d834887972e7c5dd85390e6e0f2c48d8b050ea6195454f8bad09be440443f887d0f3620dc3fb8ac9072218dc325865523da410454e82570c5604c433f914d223209fc2ee84b7012e07e4241902b07a62fc4609475382de1d4c5d6491b8e6e53341e548eb91d6410229cc3cb0e6e2e3c29c890b875e249cb2c87918f22242a428c6b91ef91f160c0930b1235157e132954087972d0c5e08aa517822e7c43b87c50e6e))) (q (q (ReplayFast.packedGroup 6 0x27c0dc8ba70d8215dc5d581e92b42242c1c184bd0cae2c0459f839b06160d4c56f953f1746484c84d41e9879602e45d28bab011215dc5808b8b023e2dec25e86570372027c26681e90e2e02e45808b8b023e0f2c04f8ba70d821bec146838707222cfc562818115420e8c90a428d9a3e484470e41e99c5a4e0c76a41b98da602e404f808916022dec4828ba5097a14d43858b8b03722aa47a28bab070e24a459f41b9945a1334097855d0d69033e0678bdb09822fba067c4bd17bd02e61e581e9013e02e40dc80cf160657fc83d88170e5e2c3458582698ae20a320dcc0b9013e1cbc06783cb03d215c491481b904d257fc4c2907b172a205c146c4bd200509a62b88baf171a12f414641b9972e26145d840cf81720f2c0f4809f01121cbc2b885352452033c2668a3d1ec1033e91485710aba3d9205cc0b9162207a41e58aff161602fe25e8a58817307a41e5809f037202e429a870b019e15c43de87f31ee609a436788cd2a4602fc5a483a707d60fb457381e1179909a608f86fb04422d345eb86f906160e1c2d885211a42322c38c9210819f1c2c2b88b9b172e2cf436788cd0d661c1c43f887d1062209436c85dd24ea2e4cacf8b94817306e41e581e90172033c28e87bd130a1fcca078bb4819f2e6c5c68b3d0cc2271a05cc3cb03d215c405c87bd0fe63dcc81f828d097a2f5205cc0b9079607a45cd8b95207e22043a395388173027c36081b9079607a42b880890a3a185c5cd86cf0cc21c1c06782692b420e6c51389b9207e54fc43f8b930fd220c441b83ed2592197424d8601042a02e41dc832884d32d9c1938b9483730f2c0f48571013e06e436985230a6a09a46ad8d57054257fc4c2881125f22e6a150c5230d962ed45c6903f09b60a82134d59d0a4653341c7903f123e21f41348b6683730f2c0f481b92bfe203440887f711021ef481f8b9a837307a41e581b917ae0d9c5cb41b9879607a404f808903720d945da8b8d0d7e047c52d8bae86cb0604ace836486cf0d9c81f43658ae228f41c58364871f2e6c5bb8ad30f7a1fe484943658ae20a345b3836515850e2e55083a3051a2e6c51c8b9483731b0428e8b9b171a0604330851d144e26e4ae8887f0fca1e6c41b838b16ce192c224855d2b42482c1c185592b4606e21c5c43f212618d4add846315860bbc04b864d073250d21b6ca37025a13a47d141e9879602241d68b7d0ad21bdc1c58b850a462bf435986cb03d2027c37d8b790a6a0e3c3de811f16761fcc1b683b720f6182c9b1894d02de0c241bd892723e61c4490886b4875b0f2c044838b03d2027ca968b3b071f2bf4185869f0df22e1429186fb16f214d408f8521093a322c69087190b3248421c5c1e90e5e027a0f4c089079607a457e4319830223aa0f4cb8916f21afc08f8a5b1705027e0f48b0103d2027c587427d897a202204fc3cb04fa15c40f4838b16121b441f6809f16060c64281409f83d2027c044952d073a2bcc1c78f43081a01bc03981e51d810e2eab7809e84fb022457e81e984fa2ea404483cb16f607a45ce8ba50ad60e541d641e984fa2ea41ca86b901120f2c04f8b7b2a5a0efc1ce8b3f15be2e94185866504ba18cc25e88d3215607a40b783a305de0bc4b10872d158a13a4a248ccf025a2e2c4588ca3023e111a146c51d051909f61d983cb0716027c13e839d1a162f4c1e58571000e0f447a6427daa5a2eccaff827d10190ece1e591b310de1fdc3de8b9507160f2c1ca8571075b18cc25e886a871702245c38089079646cc43787f70f7a2de204fc09f1602027c587809f01120f2c57e8b0b112a2bfa1b3d1c30f790d9625c87e121250d4e1d383ad2bbd0ca6b24867e864f5744440874710fe20dc3f487e50cc215cc22f92c5111a125c24c90871f02424c20f803d047e0384292914a851b19443de40bf8f7a46ec7e1409f81120f2c05f809f0aee0c9c146832910fa21ec3fb87430f7a46cc5cc4329a13640fc5c0428d8aee0c9c28f8bd9169a2f3c379830b06cd027e05f8d0b013e02241e5828d16f62eac5d4866124ea2e942ee84bd19790a3604483cb06520a345c3903f10fa09f63fb827c86530f2c4908bd8817f027c13580892a8202fa146c6b9236619ec434940f170502fe05f828d06522e1cb088bb286531ae48d98f7d10d2503c5be40bf817e2ed2193cbab17522e8c96d91b2817f200c05f8bd8813f02241e5809f06522eac56f8b3f074e0c9a194c57706a60ca48d9435397b22ba41a98b4a865321bc43487f71ee61ef41948b9a813f02241e5830d075e20b40b78181013e0a365bd8bab17522e743ec828c813f027c9b1881110e622048d98b87207e2f62194c6cf207e1c843318ada813f2ed404f8bb2811351e4044432797522cfc44c8ade856f486c3848af285430c6c43e4283986e2eba134c7f70f7906465ad898915d9034626d831a8113022439c409f8ae61b3c8d986b910d24bec7b9963315c1022604f81910112111406883cb174a2e74580856d05062b141c882a10e6e192c4a28b3f14fa09a45d142a1813e2c040688089174a06445ce83cb0ada0a0c562839105fe2b7c17887370542405459f42a185062b1458083910d821bec5808b8b023e249c908959485072c04222864f05062ae44a28ba9167e283c31982a085072c040d18adf05062ea4a668327167d0a0e56f864f0caa) (ReplayFast.packedGroup 6 0xe6c1498333196231ec76d8e99069e08d4403413f811201cc017825102920edc39b87112c6e075c4d394a8805f02241db80730e7205b439b87150df6094c0e4836f0a261e3c1a586a70d4650fc09f802e84a70edc39c808902da147a058c2991056094ca884073806201cc0588ccd146e3462058c38b01620edc04e873703db1b0424d40b1876e0224253807300620e2c3698ea71daa02c43758ee10cee1212058c5cb011213e476a8edb014a224c0d18401100a07b46ff8771038e21547234073876e00c423f83cb19da1cdc096812f0042007c00c807300e201ac0588fcd26525934107832a88ff0edc044847f094f05b439c447f876e027439b87390d82126c1db8739006211fc3758c9f090b172c5dd447f876e00c439c86d30b9611fc42c829f14762c1223fc08909f207b21e5c031076e0f2c226c737132e193432594a08797022404283b70e6e05941a541ed814a314c7598dff1daa3a9c76d8dc1047a00a421081ec87170edc39c434b8e22269c1cd432ba4e64862194c1971b050c9e2c88ea485fb312452281531bcd07b601b8806832312e4730415988fe3aea052c15901490516a248a768277052404440c982ca0222018c0310ac1029675881551bf902564039559083a3d62021c029005a389a018c3b70e7200c404487370df61c3c0218095010a02949368582814b187408e80c92831025602183b70e6e1c5c38787130df61ce4018808902920644553860701120edc39c87370e2e103401886fb0e261c3c0218191142a05943c780950292111422b84f9034604ec13a811d111e49b4a7d818f002201e4045963703f2092c429830518f603742659311051a0f4c93189f3028a2f0c05284b3160a2c442b68b02828b022420683b70e6e0a340b286ed039a2c1414686ed039a1bec19684d9069605141958b8e839b285415085911afe06646fe413b85fe04ec4c5419182ca1e3c04a8149088a0a249978d13037e0ca41fd82fd080a223c320820b25324a2ca028b62827f145c2e6954a826f17bc2de4043876e1cdc38787130df61ce40188089029205940218085031e139493684850a31010e1db80890e721cdc38b840d00621bec389870f00862854028c8ab0399010e0b2878f012a05249978d13037e0ca418182fd29f613b466783e50416449c37486eb0bde0f2a018c089006213cc38b840d0e1e1c4c37d8445029222a409f847b08ee11341be91bf20fe010c0e880cd10b2014449e802504c6129c836909d0dda14c409b8c5c80870524194927901e649f4289928b0d4e552c86980430036336a09fc08902ca0edc4de828906520fec202927d027e0adc1c58327027704ec3b18b0a827f0a244be82ad199e098c064910f120104ee54e87631dee2f2c2b686cd032100c604480310e2e05941ce40318112103401889bd0292137c0e9403189e61c4c09d92ff221e49e40768089081a05946898303265e0a24044813f056e22a4018413f9a260c0c9978289064e0e2c1db808911523ecc01887632bba3bda018c2ad00623374a098263119e18f209dc4f30e1e1c4c37d808902760594689830303da04fc137cb05028b0e1c5a1413f9a260c0c0f68089081a14946898303265e0a240448145064e09bc54e413b9a264cbc14480f30ffe4a2c09d813f0de2144c28b91111052138c2e68087255e16fc9eb41ed81120594044840d09f6344c9978289056e14940a2c2ad00620a9c13381ed0c7a0f7447e814500491496137927c8a430e1c5a384bd1675147e0a49227204d140e689932f02d2265227dc4d30716164473e8d910326387a279c3b70e6d137e0a483b92b190a3650e828c80073cb472c8f1b00063772259c58909be0c842598d671b421d6cac744df92ea37ca052cbc3146a0a347568423048212cc3a8875b0eee029409c8d70857f0afc6e344d39cf638740c98d8e890b169424244b9832a37c224eccfd05190bf61948d13265e0a240a4927d109a584c49282fd04c20b3c65c4043a1a61aa402188f903d633c224dd35d025e483c9aa921089332de45ca8b8f172212f42d643b3823a0eca195c6bf023e2fc4a8e832a892f1ba42e88510890b011404a86fb081201bc24280852832047449e4485812a10242148ffd09da27f4459400380063c3223fce69032a37ea23acabb1d85119633692ed1f2e113c0e481cb096248e4232872f1f8e4652232cf9b25da3e5c0e5866d089e12c40e49239096a05fc0bd8aaf05d6138437e873b2c461b8423a847112f625e222fcf99241e144a223ca3d152d1036097812d241e04ea200c4210a5d0fb62c88eba87a3192c05c868c86cf0d9c58a43cb8a2e4444289842d2a950ede0449479077a05241df83cb076e564a1e5c3bd0f4a51e40a4806f00da444424286ed20110ede1de87a528f2052499784851e7a1bb4a5a928a876709943268ccf19ba18b21d6cf4d09fe397a1c7cf011ba10e2e73f8e23032636521b3cb13162d011e07a8047255d0d96601933103c90ca630a8623000233ac1e98b62864f38446c481931ce500c6327803085430a3425b85cb0e2e3b042c88ebc851b3b5438b8eba8513016c5a741e98ad2130446341b9897a165c40c881720aa0a2205cc9712899027e8bb8a988113020405c8ba501122dec25e809f173a15ac5c590b52ae1027e05c809f079606e45d3872f01720f2c0448b7b174a)) (q (ReplayFast.packedGroup 6 0x4ed413c824d02a240046604095801a18746a6809503da334c6218cd5134608842fd872c812b00346a686ed012a07f4057822125220312066d5210315031635285a50b5234ea057c9a319a902560068d4d249a16942d396150d461a9434b955d18d218e466a8581000e0b445fe40838dd2003615f8095001a02bc04189d7019a03143b240cd8d464e3c62788290a2202040ad85af17d218e46344083812a3f74006c00d0d46334c12887170015003604a8289012a0b344eb800d05ca334a006c6a3271e020c04085110a2620a400680cd189d020e3518303001a056c0418511189e20a2181d38f0c3a188c35185a50b4e144c9f184ab0b5e493445e8a9485d74ccc09442e588ee119a166d35d012b025415fc00303bd0256669809503da0afc38b861d1a661cda04ac2bf0da61a8c2d285a7023a07f49c7851305fa020416693e3081e122c6278d5313964ef422b873725da0b6c4178094859b00041e98be4857f1a8c35286972aba094c4fb8cd2823b1e1c08e8768854b188c2d485a7030a2442144c12b2669025613c800900020f4c4fd802d0fe2351c915809484f300ec01c8c9684a73314654819518ed09466628c51032e32a211dc06100b6135a109c10f129504ae00b805d025506666d081991ac505466608151192907de0b98171168107ce537963514c107c66558a6c83db3144662819918ed079e29c834282eb05d453241cd888e05620e5c69b264657ca0e4c477099906460c88e9e838b169437f844f240100160028006837f306475e413f9fd6102209ccb31205a084a044c089071d027604e8eac81eb3e64907923881931bec08e80c381ea011ca6740b983e255aa050c0f712d102767318df281130aec15f40739e163c6415e8dda80a33af41f68ec0805f1c04ac14003805e022400190b908aa188ca4884e10dfe0edc39b8739155e1b0449e4003805e022403983b700060a2439b870f10cd000e0398003076e0224028920f154626f40b6873080e7022401784e100e606ec04e92ff0a25027603981bb28f600bc0c0817f0006022427086ff076e068c14487370e724cbc68982eb1f8e1c5c387943d0922144c28c93af0dd21ed489c8033178e0adc49e83ff088e09e4ad98325069a3962039c02f02fe000c04484e10dfe13cc7e3870f146e2abc483809d0392146449e83ff099a01ca04ec02f09e602241c580510dda28dc7e3800302920b3480681d707fe0b94039c447051900c60e6828c800700bc044800301e600c47bc8623150900c6001802f076e00c427a4003805e0edc00193bd0063157439b4003805e02240188aaf00a21b844338089005e00c4557805102da1d8417586e12a1614c494a86e90dda138422f83b703464e241d181c9067214641f584f31f8e1c4caf5925d27aa16f403680f524d60514a2485d7000601cc1928b0916222c2c58385c880e709bc29083668007111c0014031811200bc1db87311f8e48b41758051276249740184051805e3ea40444031950a3de2017c02f270600bc01883b701121cdc1448051132e185403983d107f6101407681c5221e0272039c38b076e1cdc360803100a2593401789970c96481405c808902ca0adc039844709a501ce1c583b70e6e1b0401880512c9a00bc4cb864b017202240b282b7265e584c689932907d2084c0df80730dda4a643a7849880e702240b282b70292068c28f86e9047604fa028c38b076e1cdc36086fb005e344c144808902ca052401884f9034605b438a839b04ea0474028848b07f61014836851324fa0ffc353809d037e071403992992516569407d831f06c6251c0508d8b19f636643d183bb098234c43af8d3e80e749f424582751a264cbc14486d30de20d14246822b1fe216ac32481e7040e228415584a10ffe0534607807306a21ec43d987710f0a04e40ff8e4c813b052428986a7265e059428f83490a8a140a028c089076e1cdc1c5816d0d8200bc6898149006202740df85130a2e444435380c32b4a014455640c398361bc204ec02f1a260c0c044816507360edc39b871507164cbc14481490062072c454809d2b4a21340648cbf01863dfc1038a54813b22a439b871502da1b041a389a506861bc435384970a2a17dc7fe85c5013a0a7c06441cb8e2a05b437d8d130696024428985172222024c35385d3069104fe7108f2f0cbe397209dc517008a23f2064c4470141027624088e71a0901ce7988e771c323ccc6ec802902ae108401b80e327e500be01883b7011200bc039809d0192346490780f71f32145c1eb81d08193129c7cc838d01e20f5c28b409d80e600c41db808919da129c017803100e6224c07b8ced076e0224064803f07ae216404193bd05220a9414f8469013a1cdc08e81f30a22510435388f9254a07da064c0732a260222039c02f00620edc39b87390df61b040398997089a18543258ccd12e24512039c089076e1ce40b687370e2a1bec017803101920e6c1a5811d287e04ec03980511dbd01ce2508516805f00c41db802f00e633b439b873901631bec0f64073805e01cc01883b70e6e1ce44cb844d0df61b0430a864d199a17d48a2402f80e60edc04487370df61c4439c816d016200bc24d8aa2805f0edc39c87370e221bec24d8073076e1cdc3888739011205b405886d3006213e476a802f0dd63b842118149027e072c1b785cb18be) (ReplayFast.packedGroup 6 0x4c41c485aa8b5b4a9c1a545ab826226fa2d4c7c310fe48da2a0c56d101e21fc4768540835306bc0d48e5480c7021c03145a7811653822d2c80f10fe217a2d1cb4310162f02299c8bd1f3214ca2ccc0c509e9165e2a6818884db41dc3034225a15208a40f0866b044a09b42018933125e051c8f2435986b222144914589871e0d222c1d3b102da3f122bec003136115de21b8a8e87130e244e644b5a4c6008ca2b44ab84aa237a1d2c3a50bc50c8679a83211c6511e600189be88bb0cc4289417988f2467450a40c39eba2d72023c0c3008e05e2085c10b22910b5e46586c30b864c8c16b953c887b115c1e993d508ba10f425a8c070955159628e855e86c315ec1d483890b820d84434887b1f1d027e2b6809e8abf1d1c2ca4559897a21b22a2c1f9121914e613385be801f343c00745339c0236840d68dea8a634c7c25686692c29141e0b98a1e875b022ca2041a18a0e06841d6452fa9d60be2170ca1105c22852050c165139d000600080a08273000409c402f800200ba023c001008d030e00080c28a4b00044cf4521800228ba28fc00111c9142600088208a07000446244fb80024c3a27ac0012cb113ce00090c8858f000416344ed80021d7226fc001299d134e00095868547000415144c7800253ea261c001197112e6000898e8967000456544a7800225e2250c0010b7110ce0008432893f00044b0449980021eaa24bc00127cd124600088ba891b000439a448580025392241c0010b6d1206000926688ff000449e44698002542a233c0012c05117e000906088a70004908444d800256ba202c001287d1006000908287eb00047ed43ed800256121f1c00128610f5e000891687a3000495943cb800254221ddc0012919021e0008086876f000424f43ab80024d321d3c00127390e7e000926c865b0004196438f80024c721c6c00125690e2e000928286f30004957436780021b921b2c00111ed0d8e0008fe882170004085435380023ffa1a7c00120690d36000862c86970004354432b828e04ea192c17312b90c4e390909b0d9e2882181c68123b90be600e802308a6238a175c39d03550b860da8e40835706ac508414b821e4b9c0a541f780024f0a0bac1f702ea294a168d4a1277a02d405b88bd003201ac0a542cd82e6284a152cf99025e04b451b806b003213a492080d5117908ae6df8edc817302e411541ab8356285214ecb97023e2c32129cebb04a627ca144c44f2a8509e60008508832300044de815908ea030c33b819084a719dc4c54251a68a2662123c953115d06ae0db8199833236e2053c0a7035606bc0db8db08357029c73781ab1b85029e76580a71ccd019e2278faf0626019a110c99107522732108c00127810836000935683fb00047cf41fb85c20f020f6c0010a9a1d720bcc29d2995056e4d88151874e2732093c38911a50486331857c823b198c1a940eb807e26d2062c4e911e502be20b83f4812b0ea43944083847225aa004cb7305fd000600480010c3a077cabf87388013002400085a30b4a179c66b4009a6e6000600080090dda4332004c083012a51140044095812a00244eb876500e251340414095810617cc004c00101064bfc07580010106002431285a30c2a16a493c81df265e0ab41068095241e02ba000c00113ae020c2d185a506c90006041800107a6188c30a928b16c60312057c0eb0106002431286a512820de405740eb81060474a2280ea823b03ac041811d24f222cc382808324f222cc2d2816d0012187431186a30c4a443c97f932f01da154c0908c4f05ce049c123411d8dda03ae041869701d603ec08e928b0de1047604180eb265e1d92075c0eb0d2e04743788eab0105047607580831a26131a075c0eb0d2e1bc408e808302a2002400083d314fe056a0a8c6250d4a185438b95a503be1cdc15588b302a20e7a093cd0319ea0af463a40eb8dd6020c9b580eb270600041e98a7f0012285c09340eb8d461a5c38b839d03be05e40054083810603aa093c0010b4627144e183d5138103ae07581ed024e002493d8ad08107483c04141ed99a6020c90780eb0b52049c3128615018a07ec23b82ad0b46084426180830dd207b20fdc00913d2020c3748acc83db00249ad8cd6824f049c669415b988200042d18a1914660f544fc4151a9aa1592093c08302da00247c8800713d103ae37680838106049c07582eb13ad049e66980eb024e341c041412782a2331431286a506fe002460480eb02a2275c312861526d60aa2041c0eb13ae4dac00486d318ee020c66081271975054635286970d461c5caae856281d74d74075411d80020f4c351869d0b461a5c1268bc6818b002406240eb8dd6335c6688c7700122302062c0010b464e02057c6250c2a0aa4604409599fe00041e986230c2a120c2d18c5719c227d44e081fb1359020e00083d31c0900361d5899080130afc0068095015e020c004811d19a502be006809502ce002421a816d0a6d0256004809503da0f8c129409599a61c5c2b1800d02da1a5c04a8a8d1521025604a8cd5188616942d3800d02da585430e86231a6a08844d184b5007e0a941ce4095823a0022041d31304a10026004920f00190026001800107a6020c4fd800d0da600b435186250c2a16942d3809502da14c429981ed04a607f400485190812313c4e580eb10b2317417c822d1fde)))) (q (q (q (ReplayFast.packedGroup 6 0x568432686fb209249cca2482a7098e0e2c056847719ee07940c88a03136205446a281d107810326ad0864d1d5604fc05680ab019211dc23d901b008a0b5416982cf1f0610ec1a483110be6063c1fc81cf036224744c88a671c0201440ca8e6e827f3aacad0864d0df60abc008826504c23f242639461027e2a8c1f283c9065a073c3d0428d8ce60b4c1678346827f49dc80d884881870da430e406993de000c061855d00660a34166941f0c9a112409f86fb03be1ce42ab86c10e3a028c1cf894b030e13ccab484870ce6229407e82b301ba01a47688ea728ae3b842c18419047e507c224813f03be3b4401e8275178224645cd914b0a523b6a061c033051a0b344f7818b01860e940ef8e6e859b0e64132830d06fe3e0c83e8673069e0eec956823b09ea1ce2146c03313de1bec1468003059a0e940ef832507320994abe830d06fe28dc0bc80ab03120e7c1a0c70f1dbd0c960ef818b018639ba166cb4d0732450a146cb11006627bc001838703be2f044418a7317120a343df953f15d50a361ad83a503163d74737426789b61674368880081771124a0f84e1027e084428a4033852200cc4f7800301762f02069c3c123bd02ee4f78a730df60f440ef873901a60f0405d864883331b0437d95a11d72126c0c5865081a71b0437d83d10c9a0e64132957d061a0dfc27a95a128fe47a41be80ab01160ecc15791ef28c2092c09780450332132c1468179190e12b40d98591071e3912019c291088a1bec1e8803304ca1fec39c830d073209941bf816f2afa0e8c80b864d0df61b04ad0839f031202ac1d982af23de5184125804526220f4c069863914cd034e27a84d90746031c0698b8f04ce58a483385871855099e43e887b0fee41545f883251655034e26c83a30e4a261c5c6887d0fee2fc458140c793c61c944f0403385221bec1e887390d82190c0ef83c10642197c4d889e3132242f42bd82cd07065684019818b0dd6031c05380d301de132c6a240338df60f441e086c106a6077c222864d2c9a56840c580c70682099c31085390cc211c41ee83c50c5212bc03683e300651986ac08363014d099e22286fb07a219343fd826686830e340534267855e0ab4125893519e60c141a0931107ba17ca063c6fb07a21934055941504ce031c15789f10496581a32fc1df0c9319242ae8ec88c93077c36086fb0316192424d865d9d72194673381951bed192638b8ec88c870a4400186fb07a226c40a887390d8227344df864313c215747cd95a113ba277c1c186908c870c2c4f186f50ada277435f84dd031a190614d86cf13ce09b44ef42cd90f63e2c4e68857137d030e16680c289bf158454d42b9873e252a148c9d90e721b0432686fb0c8215844cb8a9b0006114c0c581df11260ae49de8291053e190c33894f72936000426f8229081201bc45488ac8c870f041908ec88c832d9c4ec87390d822db45bb86fb089e2ae4001845303be2bec08f86bf14b62da47cd8f97041a1c5c1cf894b07820c84508463dabae5932228c26708a20d32204c077157109e6204842d04f118e65328c0b14c118462cd83d50fce1842316c8370fca18d4231867f012e0bbc8e74321817643c4539430f86423d32131c263061e54ac154457f8e2e3a9a261c0030afd0d0e22084c117e50b7e1dc8347039e0d0c35082df098518960a495148c37534c43845d18a1210b436f85d10a1e448a1b1c6210c3603c41b14623844a26c230ec6632c61185e132839929010186030838a822b192c2798a92802b005408a4225802a08922ccc0150b310c6600a83188a73005429c452f802a14ba17cc01505f1185600a86ee8c1f005458e460d802a309a261c0150985182e00a86e68c1300549f54607802a222223fc01508fd180e00a893a8c03005449c45fb802a24da1fdc01507f517de00a89308be7005449745f1802a225a2f3c0151259178e00a892a818b005406243d7802a0f5a158c0150561178600a89088ba700548474537802a23fa26ac01511f50df600a88f886cb00541b24327802a23d211dc01511e1076e00a88ee825700544264077802a23a2030c01511cd017600a88e280b700547fb4025802a0092022c01500ed0106385822a807f000c5388003007e4d1452192ed0c660e8ca6c895714a500fe0018a5e802f3aa41938ea2802b178444e8017002a0df40d1805d00b600fc02081dd117a04ac2e9944b0bc5005e00a80450082076c28b823b002e16342ba8982802f25542bd8966802b011402081db0a2e068c02e805b002e005401f81dd117a061c29b805b00c2135402e81a303ba011402081db0a2e179a2e9c041007e537229bc5d30be1076e0ed805d00c22abc29b45f1834617c20edc1a300ba016c00b8015007e01040c481db117917c63e789430b16259a2f3c04500823b4c7248edd0f3a43922f1c88b002e00540d18187007e010450a836f261902060408a668bc3000c44545db87320dfa1e5c3cb0781174e1d8830d21ad173613082a9055e0b4c02345c98c7e216c95d45c58cae571a2e1c56b2181170627086ff1195045608a89b7030d16fe32385bc8b731c4c38a8ccc856b27644f589df056a27822dbc70f0aba13ac1a545b1888a16c22d9c64f04c60d3211dc03f008a0df4555823a8b63193c1a645afa3b2001c378440f808a0be420745ab8d7e554a1c4c13113da) (ReplayFast.packedGroup 6 0x144c0b6850529c1073e0dc81b100d2028c29781df0f320acc8a384e114ce278c7cc810f0426061c2f180910ace074c0e782ea83a7138437e82110f4a06ac0b6827925cd073e4f186c301ea236491f8a9d05fe262a0dcc205177e2eec31987990362299c4f18b8f11462d0ca6c8bbb0362299c31989e3171e2eb45bf85fd0b0906c600189e2811f023c2ad4191840627a2090c87110fe0c0c84540cb8196115c2b380cb13da032c4ed84bb08ae13344ee86f3087e195c31a903d22b6352443887e5106e20f444684630cf219fc13b83d30bba1cec4f28c311355032e4ed84bb019604840c889e513c610fc32b863517e620744ee96350d92164c2bc8991033355bc4f340cb81961ce20c8c82313b904864f580cb93c61b044ed843f0cae12ec06589e50e5e27bc6b78bf3037221fc4e6909b0c3a279ca1489b081971cbc0cc86c113b610fc32b84bb13de35bc0c889cd0242096c12e825f019606c41ae8a7a82431bd431a861113b9032e4f7843f0c6a273409089b104ae096c12f81b110fe16a481f909b074608844ef80cb13cd06c621f86350fca20dc23192c50bd217120c8c6f50b3610fc32b863503721f9441b92450322118c2e2839904ee26aa0c8c191036226aa0dcc87f0a8240fc4f0820d13bd06c621f86570fd220dc3168ff5136106460c882590fa506664ed864d0c8a26ac4f2859b0e5e27bc6b7819104b609644e689b103321c6c7c1419993c6115c266864513ca184c4ed84bb13ba18ec3d685dd0bbe0fbc2ea89e683231bd421f86570c6a226c41d887f108a40fcb14909b2b6e277c1d1862313cd032e335822903c218941768403019617ca0c7c64b0df6111431b83830e2e0c7c04b82810cea095c4d88671069905fe336845e82f71bdc22c415b8d82137a06bc1d903a603b406b415183fa1364a978536827f2e5409f83992a4204fc32683990cb6050e0118560827f27740018b8d171e077c5618aff14c215bc1c88edf027b1c5c76040e58caa11041a185408193000c4ee40c7888a124205dd383146e14ca02fc0ad00be30b2056c56d0b0e299a055c4c30b0102967cb8f9b0e1e1c4c269409da3e2587a034c4e10e5e2be2021c91b1b8206dc76f402388ae01a401980430046027450189e313b606e44f0409daafa193437d855d089218f4549809d03be0884764409da92202ac0bf85e70be60b8a011c457006601a400181df008655f4011818b0aba11242a995b906da13a44d1894b1515008e22b80330006077c54983a51dbe1c5c38780228087115c01980690086027400181df014a0e940568341004502b600181df00060e947c88ede814b000c1e081df0c9a1bec2ae84490e7254fc1fa865b0aae1b041cf894b114a160c05d89a31dbd027602184570066193437d809d0aba196c05283c101571124a4c94910c0205ec29c85b30ce6524c14f8207090e498445240a58c9a115c0198069013a11244f180430df609841fa83b913220b1c0fd82dd03be15ec4cd855d06da11242ab80a308ae193413a86fb0e72154cadc86c109d2252cab48487114a03941558a2d28ae3f140fb8dc51d4e0bf41158d83047e4a0204ec457006602b403440438732008c36087388047115c01980690df6568439c849b00460e8c0218265061a0dfc0fe907d02de0e7c26c81df074a0624b1480ab10f605e482a854313c1010e01186fb08ae00cc034873909361b4cb2695a10c9a09d4056800303be062c1d283c115460acc13085cd08de11dc23d838d06f2519c5f3815900860b747548c65133619dc23a85c70dd6027405282f521b2108418740ad8746031a011c45700665684a4380690e72008c05680c7940658a443d9055018e278a056c00303be0662011d4870df6115c019873909365684011800303be062c1d28e6f1c0201860ca8ec08047521c22b803300d21ce4b268151044226c401180ad015611bc23d8be700c2344c99781e50c124a2c09e90050de2087c353851325110186b26802308de2f9c13095a108ae00cc50189e3290e01a432a864d0df601841a9950505be0524189887b20aa031e4ed89dd2ae22782030d64d004611ec23b80ad04c21ce432686fb06aa0d5c37586ed03b616fc21d80610552072c5e383591d6e16241e6801f0b6d0186b26802308de521cad0864d0df60eac0ea402384c2521c22b80330e72593432686fb055a4c540308eab004501861a98cf307be258ca14860d00c204f4146402384c21934156845700d21ce4ad086fb0046050c0a484810d264fa41d5852c80470324375835706aa193438e86c12b421bec22b803309360bbc755813f050e008c1ef89630b7e1834502846b07ba0d3433980c7290e063c190800302b5063ea4386551422280c4d8962910fe21ec3cf9055031e0b1410a8349061217cc061816f2829063e4e989cf22122742063c6eb0d82568437d84570066126c1d1832d066613642ec916306fa50540b7818f20fa0e940bc80c6831f0e8c1e08003018d008e09f8eab01921bb437583550d82568437d84570066126c99d8eb72be6008c00f834b069213ac9c9818f28c249dc0c885d707ca12220c8d4612221063e32686fb1f060b4c1dc84c7154607d2064c6ed0dd60d5c1aa86fb0d82115c019849b0c9a1c74a9d80c8827f1bb4375835706aa1bec36084570066126c326871d08f6519c89c80c98192)) (q (ReplayFast.packedGroup 6 0x1f1c3b78013193631fc091859f005a1f2c01c85a102021cf40928003007a32b40248c47092e506c6368fcf02d234241918cdf052a33e411e80e100b100f663f8013188e05bc0c9807f18aa1e0463640378f961dc40168013193600e40248c470b42167c95480ff02121cf401b8cac80771f2c3b88013193600e40248c470b42167c082873d006f01fc03e8c6d18aa0e340d18132802700f4677805502be012c68b8013045a08d41188d2719f2174c07c8cc280273e6463f80290096345c02a815f007a33bc01d80371a4201242d0859f0b3a086c3ca878b0f261f74029824d010633e40098d1d08424a7c3a68c5501ba038c2138cc318da346c0e0924d09160fc2009c42f01fa004a041c05500a609342d0859d007a33bc10d878b1f3231fc014804b1a2e00ec01b8d210092519468e842f0105014e2d0859d007a33bc10d878d0f0a012c68b805502be00dc690859b19be25dc13a80530842109468e8d270bc2095467c876d04f63152029c5a10b3a00f4677821b0f1a1e142cd8cdf12ee01547cc8795106a1e4c63f80290096345c0af803b00921d3406e860b1a4e17b42f586d305e6424467c404b80a600dc690841d00aa0cd468a815f007a33bc02485a10b3e1674277804b0fa21f2c3e387930faa1dbc10d821d046a08c415982c31a4e33e46368d2901de10b48c58d1b195a0fc492f848b19ee315202ac03d19de00dc69085a10b3a3424119821b0f1a1f347cc8c7f00aa345c075c41d00950156684803d19de08cc2d0859d04361e3401b8d210f2a20d402a8d271f3231fc3c28077096a337a03bc5a10b360c8c10040558b3a166c36b8241084a17b201ec3371a1200dc69080490b3a166c01e8d270dae090421285ed106a1eec1a8404b8b3e166c27783da807b0cdc684833d188e16842cd804b02260cf4623869901d6053403b8cf90096092419b8d09006e3484024803d082e040c68e80e900aa345c1e4926319be3e640158c7f06461d52083c4711a4503ae03b8cf90096092401b8d210092167c2ce84f90a1e346c01e841707e61f547cc8c7f005251946618d1d086e244a03bc107028e05240a085e11a3a053c28784e31a3601dc07180e718da03ac62a414f80960cdc684833d188e16842cd8112820f012c19b8d09067a311c2d0859b020e044e1a592a71f32337c63f832304021e143d985f8820f0cf462386990226041c03b814d9a3610b44434107988e041c68e80e3198631b40e084b2820f0924081c4370107244c6614077806e348420b803d00960cdc6848049188e16842cd80551a2e10cc66f8f99005631fc3a5832318e5015601b8d21082e00f4024859f0b3600b402c87c707b613bc029cf9918fd012e19b8d09188e015411c823d0226337c67c81eb1ff6014c03b804b1f0901de01b8d21028234942f08d1d0b2221da029c3371a1208e466f80550226311c11e8cf90866345c0f58ffb0d320cfc68a833d0ba2346c7c28297050e1214025848d047601dc27c8cad09a2128469281af1a3a1d9c636404b890a17c49f44037988e058401b804b19de0cdc6848055048208e411e86990226142c6938cdf19f210e45478eb71f0a07ac219853b05f616d409b905e809700dc6238233045e08d40258d0919be349c285833108ce10e4241404b846608d468493db1a4d00de66185a10b3a00dc677821b0f2a1f742cf804b09f214340298d251a36349c9e683f70872347424584930e6631b2025c5a10b3a00dc677821b0f1a00ec7cc8c7f0052311c2cf815d195a040c025873e806f3e6463f8337067a34246618107184a057465681030052311c2d0859f029a1a6425980030382020c6368cdf006e01fc7c281eb04864f8439e827505621d5c1af8c54829b0124623859d0b3614d455886d306ce10441a88d27097e1eda083ccc3066e342419e8f9918fe00a4024859f0b3a13e40a4850d1a3600f40838d1708260fcc3ea874101ba53e2083c50b02c2311c21881071a4e0d9ca3441078052058402981070fb603743dc80450bf2090c66f41078a1a346c01e804900a610649fb4055988e08cc120823919de349c66f833d0b59014e2cf859d09f2143468d841907e50136118823519f2181c69340498092330a025c07f00fa31b41d38c5480930124690815702a631fc7cc8c9a8093012464d814f0095012602680530b42167402481a30376070c0e08cad1a2a31b403f805519de086c27b93a480ab0cdc68481550097483c63f40498096012402985a10b3e16740a68c6d00aa03fc0878107195a31fc03f81550e7e34243c68337039f086c677405580aa014c2d0859f0b3a4bdc95884f91a360fcc3ed87930436074a0a6c05500a6167c2ce80ed029a4bdc95884f91a360fcc3ed8793039e074e67783371a123e640aa8c7e829b0154029814d0b42167c2ce80210032051c590810701aa0acc63f848b02aa342419b8cef04321e543ee83f11a3610ac25588e0839f16842ce821a83732e7c2c68bc080d321dc397806925da0e8c3cc8bbf03722d0c44c8b04837306e45dd81b125da077c7cb82710e5e138437e89e325d20dbc2e0850903a62ccc761406983621e640dc806913c6073c07a83b109c20acc8a38b8f14ce1cb43d2862128e234b436186df17762dfc5828b33017a047c6d441d38bfa2efa0e7c1b103be1e6415981b900d2451c2708a67039e) (ReplayFast.packedGroup 6 0x536452f404794c22994533803f14c614742b48a6d008e29bc29a827d14be1ce40bf83b505fe32ac793404794ce2994531851d09ba011c53986cf013d011e5338a6514c61cbc8568a70807f29b45338a61007e29cc0238a632ba221f43fb89910f7a2922023c03f14e619545298a6714c2292435f830b0096299426e80ad005a0a6c023868914d629c40118a410c6e096c1c2817b023a297c83b8a42809700fc025805914e1012e01f864b0aba018c32d40478caa18cc090906f22e620dc1d1804b0d9a0894535403f94ce298401f8047015e029453240af94e218cc52984491ef205bc0578127149102be12d825d14820fb452140a594e2587c434907b09ba170c52f92ed07460942023ca61007e3f1c532864b0dfa294c533899103be01340c5872f14de07cc7da80a514be4ec4002920f088a19b46768aa3069a011c23b8d5323020a3c0a240a59d0a21844c88387149100fe01f8a6714c6147400380a514ca01340c585691d0d029637e8a67089215747b285711526154c52f81170cda045201fca6714c629c444a803f1321026e84c83c0806b41cc46a803481331a9c22e4083834200a428b8a4680ff033c60f405f9872151c02f407da2a2451c671806f081501ee73780610a6501e67638ec51d9501de0c591e903f9019600c801f0655018e011839a80b740341ff860e80b31c0c39b40578cda1bf423280a480ab3c4479082bd1bc1014e46e84f2809b05d445f404b8e3e0c82024c40500c501164858598807b071c89a403b8622007c08781e680731b44160403789ba18aa016c6f7031900ae34c86a709aa0dec2a691e8805300a472f8e7f034e3ce2014c1a91cf206d471d4027894a12e41b183b6803b141c96e8b5a8027330c0ef81a30026326c0148c7f02020074690805500ca1dcc0168d17006e1674013848b015e346c692803b28863152013c59f0b42004c64d802918fe040401380390e7e00b468b8037085e2c6462a807b1a4631b42389438803b00dc00e802b18da00b468b8107099d007601b802b18da03c401e8d1b003a31540098c9b005231fc0808027005a345c21780390b42167c2ce848b1a4a14041fb87d70fb61f7439f87930ef601f442a8cad034606d46618ce31a2a05ac15982db008a57bc677402b8026326c013802918fe040400e8c55007a346c69280df092600aa01ec02d1a2e00dca1d8d22805700e4015403b8026326c0148c7f0202009c01b80390916128c63680df005701ec0d9804c803b00b468b803707c2007401b802d27ea345a014c03d006d009e0168d17006e00a463f802b19be009c62a803b1a4203dc239859d121e10bc0098c9b288608244e483e92476346c02d85151a4e13fc6848af50dae257a01dc0f7085e059c1048044806f330c0168d17007634842188d1d0026326c01c80490b42167c0b5804b195a041402b8c55004e039c03e873f0e7a1d5c0298c6d01da011411680370e9631fc20a8077279d014e0098c9b020a069402940378b3e16840098c9b009632b4082805718aa009c01c807d0e7e1e3468e80e7005a345c01d8d2108620124036822d0e9600dc2118d2680af00ec93c8d20809700b468b803b1a4210c402584f91561012e0098c9b005a345c01d8d2128f631fc08080291a3a00e42d0859f00b221543b987770e7e012c03c8d1b26424f54323805700fe3154a74807b284231b203fc02d1a2e00ec690947b18fe00a42188d1d0026326c01c8049188e182424b822d18da038c3a84057805a345c0098c9b1a3a00ec690947b18fe016403c8d1b27aa115c1e288550ee61d643bc87890b42166c02b84231a4e181c9318cf919be07fc14282752836315203cc59f0b3a189a025c16b009631b407681bd03b900ee6618059007501de22b93d51a3501660d181de80773474661803b270631fa02ac013193613f4692405381c600b468b8013193600e402485a10b3e1cfc02687730916123c09a8d1b09f2458a01dc03b1a4901362d0859f0181012e0168d1700f201ec9ef8c548077004c64d8101084213f42c889650a5500b62cf859b005a00ec690841d01d60f6463f84570096347422d8c55133a330a025c03b1a4200b40758c7f007b0bdc661403b805a167c2cd803b1a3a10d4661803d07b2115ca1e403d8076347421a8cc302d603ec022822d241e31fc20f84130096349c68d878d0c2a22dc3c28d0900ee337a01dc59f0b3600b420d83d908b6315493c8cc2805b00b466140378b4216740b38a8f039d00b63e88793005a012c01b803d1a4213bc63f8163025200ec656403d8fa21e4c02587c90eb61f1c0168013193600e4024803d1a3a014c06e80f901da03cc02c8cf918da3154026823726e233bc66f82751f09014e01e8d1d02d61f443c9804b0f961f5401680131936014c68d93bb1a49014e3e387d10026326c01c80490b3a10ac49f822d00b203a467c8245049633bc5058cde807b05ac3e8879300961f2c3ea88150b3a166c07d8435008a14f4558822d0da613e42f683c31a4e346c547803c8097167420e841b083e104c6908d1d1a4e346c0b580fb0aee00f645b8cef1342337a01bc7c70ede1f343f687cb0faa00b40098c9b007216842cf859d006e31fc08081230e7a01e4001803d195a012c62a807b01360264636942101da122c1f88d1b0d06349468e84c50b2253e4690404b806e))) (q (q (ReplayFast.packedGroup 6 0x2ec00389eb03be0a7415281011bfd02ee102805703be00bc00380bb0ade1cbc4f581732c5a28dc14e8e0081771cbc5d84057800e000c39789ea800f001c00187c100ae06c44f489cd2a5a51e44f089db1f6a04fa02bc0070006278c35980070f820c2c06486f9000651e402b800313b627a407a8fb51f8e278202bd4792c6a276c4ef857104ce0662003c6d310ee1f0400380d10176015c07c85790206011c4ed410381a2015c4f040f983be278406fcfc7008e13342238ed681a31b4c05d80570f8214fc2b781df01ee4d14abd800903223aa2003c0f90f82001c05d805713be148c365857501be040c6889003103627746ab8d5b01a1040e365852301f2015c3e0855d020635446aa89db13ba09a426d831b1035040e37d866d0e8a13a4839811481bf02ec02b89df0aea1f0436980f90d660ad432589e10d96148c37d855f04fa218c4ed86af0db219b422289e50bba17941a686c513ce2774afc80df04ca013207cc05713d102ee4c88057805e015c07c85750af215bc3e094d926962df42268b7a808f011c7cd870f094d015e07c85750af215bc0ef87c10176015cb1a811f1db6483c6ff40bb81f215d42bc856f0f82015c38b811f2c6a077c37d8103017628dc907838d037d015e5c68b7900ae2e2a081c6d32c6a047c6fe8df50a6a0e1c59d8057168103e60ef87c101f23b7c0808b3d070e04f2080c717269503fe2a38bae81f756446fa40f9823e58d4700920f1db903de0c5804d1cdd032e50c80cb16cd03d606589d881e7181420440f18c6e0e0c3cd88370a8a09fa02ec01f00320e7c02e40ef8342277a076c295060103ae33791c70021022600181df00a20a841ce4073811201ca04fc633024d015604f805481d3000c4ed40e79d423aa40db8db681cb0bfc0c88c58819f22f40e88990814b01440ac80a5032a39ac2c88e6e8083172c38b870f0df6039402080cf071a039c03c872b078219c4017807b117a26bc1d2833b08d1039e37d85cb0e2e039402080cf071a0e8c053802e81cb18842e5871701ce01e4072948081cf18842e58717259d010607280790b961c5c0c5914301ce1cbc02040e7864219c422388831dad010607285cb0e2e010451b80308083188438b8f930df60e344a5821300ca0102072c72b0e72172c38786fb073e03944a580850b2e13d2072c6fb0b961c4c38b870f0e5601440188f9902124d7437880e5068a0dd415b828b11b5039619c82dd0b9e0d2c66d854d28fd033e0df849d0b22033a071c40513020d32070d3830549037e9b18695101903762b2888080270e1400994c4819f01441948e6e818326f423b8158815f115401240498ce20122056c1df260d029670085911bf90106020803e813f2a1c6e782bb1bad018e99d944880b302f4504404f861a062a017ca67007e29c40178a5d14c229b4b0f88710fca013c28e8a6300b2018c53484f12be229941388a5e80c701640318a6114ce013c28e8a630a3600fc5388a6d2c3e21a483d802f0bde476439b8a5f0dfa472cab893d507fa299485d82d680b300fc04f8736809f298401f8a7114ce29b4b0f88730e8e21a47b9802f14ba13042c980a514e6220cae8804f00b2298a052ca61007e29c45338a6d2c3e21cc3a3802f14ba21a483d88710fca018c04f80a514be1724ab895f12c160f4c5328a6914c604dc270861929a10296530803f14e2299c536802f14ba027c3d280a514d213c48b28a6504e2298a052c66700c61b0c2f794c1066616ba04fc06314c200fc5388a6714da587c43888370fca00bc52e84c10c7e29ac4b786530bba3434add809f14be19b421e8c31268a32aa04fca67005e2974530803f14e2587c438883714d6194cadd896f1a1a17743f280630c7e1bcc2e4843f1f6254341e9827718622902031c03f0e750166a4e8a64809703140fe403f94ce298401f8a630a3a136c0178a5d14da18d4260884f14e6001c35d8a5f0cda1cbc53786cb226629a435887e3108e10f489c85dd0cf24d1432c8a42807f077c0178a5d14c2264453684c11492047c01f840d009615846ff404b9bf6133441c80570cda3e6c7cb92ed0e260c9a023d2e900ad00fe53089911492047c0178a5d14da13040ef86fb14e600fc53280f5008e1914362804b11061334717404b93223e5c138844f14d60e7c0258a43092219c4029404b8d9a26241068a52808f298408f802f14ba29a41ea89591bf100fe0178a5d14c2039405687df14d100be5308a67008e00bc539803f0aba26441b68a49023e56e471a857314c500fe39b802f809629c4530803f008e00bc52f8a6700b218bc3278a6d076a587c655861a80b3299c530804b14e200fc023802f14be11242008a430cca016453686332c3e225425e887110e6298c41b877d2b723de44d4867f02de26441778cab14920e541dd811f0cce067c68680970d8607b497140598e76012e530803f008e00bc52f8a671f8e15743978a630f0614d42b88f64805f1124336804b0c96450c0178a92809729c435b817f148219b422487010e5a0ed453683a30bf6290c32c8cab107e0d3481c86471a19011e01f8a61008e018c0258a6114ce2994ab8881110e60164538961f14d90166530804700b21cbc031ca6514e602b44c881df081a0b2c524405994c2299426e8a67007e29bc0f9805914e61b1c04f405994ce29bc5368fb50097) (ReplayFast.packedGroup 6 0x17a01bc00113c628a43928a3e805b077c00083a502f2370c4c880591361005600180f48003011c0018001005a005401b8883088e13340ef8ed6806f003458240158e5e00fc43b8037007e21dc016800d0002011400a8afd161a2bec35e8afe808b077c06f403f90ee00bc00680010af22bf2016c02d10ee1574017800d00022bf42bc95b9006f1c2c056402d801a26fc2ae872f005e56e4046402b9a3233b4b268902802b00345884001802a1c5c0168739016200ac00a80331aa600dc36080010aba113c37d805d007e14bc4a58f971f8a1b74298402b808e00cc0ef8044800300344df8037005600cc0ef8001008b011450a4001802a1c4c2ae844f0df61da4a25935919b2490c172929500022ae492091390036552ca308062808b00cc016800d005e2c142bd8b10805700b439c802b1f2e138400a803303be00b42ae844f0df61b04234851300ba4b9c9ea8067007a252c1088289064201e450889e2805700cc0ef802d001a00ac6a98047142a01145338b2f0b1a2c9a022c03303be00c2015c03303be113c0158877008a011e00689be808b0104258402b851200cc0168015001a26fc01583c1007f13d42a685f680571b040ef86fb00560c8432e82b9142100ae01584f4806f1ce4016d479008e0054397853510ee19b4006844f0df6077c29394d90a5e1c4c3878717069a017475e8539056d005600a8f9b089e155c0168181007e077c05d8ede805b00b4019c00d08f100b67cd802f017600b419083c11ea100b6338844f1572154c27485571f361bec0c3802d022a0244045868d17c6428c21482e901360e4a016c5570aa613a40294015a8f253643a284e9089e155c33681df00a6193438a82b71d7d004e006802f16220ea4579400d80ae1ce400a805713de003400989e913c600b44ed80f52b72277c05f89dc805b005402b89ef001a004c4f489e30d821bec7cd89df2ba221fc43e879b0fee00b4019868706120c2c1a589cd13ba031454d8a59109e481c0c882ff1356276425b831d031e3c72019c01513ba00544f189e900ae27bc00680131f36277cae8887d0fee1bd435f8a590b5658ac25b8d1113ce0f4c652864b038900b600a89e313d2015c4f7800d00263e6c4ef95d110fa1b3c2b986f506321d144e689dd1aba13641859178802727a44f186c10df61c4c2ae89d901ea2774427844f13be11a402e83091f2e05bc27089e30df6083445c89cd002600bc029857b0ce2030c4d8401389c2016a006c01500ae27bc4f189e10ada00344e6830b0026277435f84dd0c8200b2009c015001a2734019871713c2015c4f789e90caa276c07a84430b4a004c01189aa801b00cc38b801513c6015c4f789e10ada27a432a800d13b6110c25e85a52c221fa44ef89dd092a55c443683eb1022146c40f8511008a0e8c015400d80661c4c38b801513c6015c4f789e10ada27a436089dd0ac2031c4d8830d008a003440f881102a246244ef4033806600544f1805713de27842b689e90caa02544e6830b0192277c3679101006e2772064c057002a27a44f189ef0ada3574064830b07f609b44d889e713ba18743668036819327bc32a89db01ea110c2d28023298a26aa04ac033002a278c02b89ef13c227a4022c56d0caa05944ef910101ba2772019c1df002a278c02b89ef13c215b476f401580ae000c01781df006600540228edf0e2e015c001802f0066005402281df1d820e4404a8ac702862eba04ac05700660054001802f03be011407b81732c5a04fc51b82ca808b15bc2bd8bb4802b000c01781df0d82015c37d8045002a02ec04a871708a63b047008387023e2cf204ac01500ae000c017808d8176000c064401580ae1b04019804508d200547cd800303be02540468447099a3b5204ac0570d8200cc0228469002a000c27086fb01460e7c2f140158006077c01786fb0e2e1c4c229809529d60e7c00a894b0122022c54581ab0796220a022c0330d82015c1068044812b15747cb84cd03990116001802f01761b0402280950193077c76f409580061b0437d849b0aba077c1688a8a808b000c0ef86fb0c9a2a6c1cc82650aba0c5454585f724ba512c0c180e31f8a0102019c003005e015c5e08bbb0dea195404a803307060e445648265004601145c78315023e032405d8b9f0d9e136c390887d0fee2fc41e987a3227209cc3758bb90b560c5c70d404580ae2eec01983911592008c0ad80948067015c5dd80951782000c0178033175a161c0b9813f023e2a2458d403380ae2eec04a86c1041a03445c7805717822ee4001802f0176426c43f88310f36209c5cf8bbb012a195436086fb023e01140fe845315c600cc0808ac9188a0bfc12c80f11c2100ce5dc8bb7166618c4b1290a5159200cc5bf40d180ae2eec04a8bc10caa000c01786c10df6034405d8b9f0d9e1c8443f887d0f361fdc5c786bf023e136c07c83090696031457180fb176e18c456481019536153430b40fb8c8a04dc1e984c881f31ea45e086f52c7a07e44648bb728ea40aa068c05717760254064c6c1041902565e08655000600bc13785a316862eb418581710db602540f186cd173e163c5dc827116fd02ee0dc85750af62eaa02bc72f0176015c0038bbd176227ac0018175005e077c0c5962c8177001c02b872f13d62d24001802f03be0e1c14e82a501f5015e3978057005e)) (q (ReplayFast.packedGroup 6 0x61a003c001000e1cda004d3f90341001e00086ff0dc6001c1cf824d00660e2437686eb001215347ee84fb22d2072c197832d09024d1404c92ed275206844ef8003057e252c8a381ab005d00260008007049a00cc1c486ff0dc61bb4375800922d2248c7c284fb08d20092004c033000e1bfc371839f0dda1bac00485510be207bc27d400980020e2485c855300123adc99d80259dc6028c001947913be235c75f81bb034100262a986a72172524429c824d0dfe081c5f5860111aa1cac7d0400780021cdc00080072a3e155c08686eb0c3e155401381eb0bae3dac274914908aa1864353949900660e2437690b710720cd41de81a1001225b41f3874f1715002612692fd0b7a45ec0378fcb060e03540599345137a039400440078002093401983890dfe1b8c37686eb0e6e001c8b484fb08d2152c012851f00521cac09c8566805300041c48029005d00964918f8500364bf417c800328f20efc17f83bd0e5a035c30985bd190200d40e08030800f000439b80330dc61bb437580370e5655fc00083890e6e0cd4395800705f21bfc0129241089e13a42428539007d0096000824d004a4e4c16c803f8d5a159a012c001066a48e417c83890dfe00fc02e855b090a504c29c80250d5a2fac0f584cd09523b8c46b81a116d2264c017847d06ee19dc03f403f8dfe152c19640078dfe0a8c2278839093e3284a708051000d00de0008737049a00cc1c486ff0dda3d2c97687a50e5a103c30986210c3e19bc458855b006e328407680730afa147c04140379e960ab4a30812b0a42217401ac051036100260048a66806700049a58736806301cc4d8402d8002159a015c83301b613840474027879e13a4057402380021cea010c001074100768ee8871106e1fa4319856b097a4bd47fa868f1121005e5f687f4801b000439b400983e2005a003c1d114cd000602380070002000c0ef8009001a0adc1cd8022801b003400494d70e71003601080470006077c00480b115450026003801d0e5e002400e9345000e0034023800303be15fc02380030042077c51b898a803b1ce40238003000251fc01081df000e009c094840d00e217d4055820b1d52360c749827b0039009e3608001008e000c0c5802103be001c37d8a8b074a0e7c0c4808b004e012417f802b0e2e262c0f88ef70af62a72015c00705fe0084023800303be196c753804303e1009e01080470006077c2dc4021808e000c00086fb004202140c480270e721b041cf4027800e011c010941900da000c000947f0e5e4e2c01a80268043009c02380070006077c37d802d0a0600c439c86c1006601ac18691ed025e00840158717014a14dc7e2402b800e011c01580b50c9600c439c86fb005a140c00181df0002196c2e5816d01563b7a015c02d006600c439c86c1008e000c0ef86fb010e02a438a8713005500ce00386fb016e3f343258086806300b48398026805b188401391ed005a009c023800303be001c186837f0e2e3a9c006c00d2bc500b60138007298d009e023800303be001c00082b70736062c0ba8e64804701347324021808e000c533800710b2077c0008a9d05fe3aa46db8c59035a0444730401d800e003455a4013899a172a003c021000e533401740078002004c0d18007003a1b0403b402180020074019818a803b007401981de803b00340168021002600044df80ab1cde009c00e89bf004e046c00080210026000c0558e6f0df63b040cb8d83071a14cc5338a4f149a29440f4802314950076001800100420e0c1cc89d5011204bc4b880230039009e0008021002602ac013402d808e001c01086c10026000437d80ab0932009e76f8e011cde1c5c03040218e5e001a00cc66d0b61001e003800d1619001e0038019000e11e40ef801310ee14d429387171db5006623c81df0026000443b85350a4e3b742c0952108f2077c0098001031600bc73585751501004e01980470026000402780130d3600640ef8021137a00bc6a980130d36077c35386fb014e084445e40218df6114a00cc3990e2e077c000801880270004023800303be004c38b8399031600660268e6c8027004c0238019081a000c0ef864d00021bec01091af229e4ec40138aa319da354c2b0870f282a11bc1a581190a160df41828262804f1934000818b28fe0ed41329187060a0d9463e82a88043004c023840d0006077c034864d00021bec01384b7004219b4228802d003e1584676402da8fe0624087813a804f077c32680010082172c052872d0e1e062ca3f83648043077c00084b7099a033400fc0c119d9006639780138026139400f8019008d007e37d803e8033000c00984e50032007c01080010df601940a3847f081a14648d7914f276224fca048c7d283a062c824919d1f0647ba009c033005a00dc0188027000215840ef80131d91009e018802d006e04b41e08261000215840ef864d0df6196c0228ab90ce203cc20483c72936088c14f829305ce224c013846d1ab20a444fc404583be00041d28ede806300b401b8030807f1b041a5403784ca176a018c6fb00620f4401b403183be0004018403783be0004190804d01a500c61d280f6805b04b432680010df605bc0c5947f24b60624049835b0732461c042808b11b60e8c16382af049631f41a58a9b09b21584182802301fa00dc0ef80010df600b464381790062) (q (ReplayFast.packedGroup 6 0x467a007d3450019002e003804d0026000400a810f001e00246668003001600b4001800129d6043c29c818b0a9e028c46e864f262a48fc29280e300a608442dd9310801f000c00094eb0a72062c0038009199a153c05188dd00b60064008800f04a601d403684d6802b00640048001000e0134001818b002600bca70876b054e333c8978ccd0a9e028c46e8015002e338c1299269073d005646e807500da093c89b915108c20f4426b4013946e0002007cccf001e0a9a008cccf054e2fac9b4400f97d6083a005c18b11ba1a642a6800a800300240088001198e0044000800f002200047604011857e001a007c007000600bc5418a751f320e344de4007803200cc4df8003005e27344f1836113de26fc4e68003005e101c9a289b08007000c4e6805708f200cc00384e1001a0efc4d8825d2c4200640b7809e800f000c4f0800d08f2000c01986b9077e26c4019801928f2276c00e89e2800b0ec40078019000a51e400a4005801e4d2c0168019000a001c0ef83b525da004c571400f876a006c00389b10022003ca968019005e2b74b0f809d10e62b7c3be92d902de466c56a4011800e0044a3c866d08be077c17f801f008a00bc01380470ade3aa200fc0110cda117c17f947903be008c00f82830041008e0089479005d00860148ea6803f006c008947903be001c4d8856f02e62acc1cb80590efe06740cd8097023605e4976401b800e2b8a008c007001e2b8c0038ae1003218cc0038adb0ad6230c56e400f8086001e00382b305fe4bc400382ef05660bfc132800f28f254b40d88019006a06c4001952d28f20042007c3b1000e0acc93e82ff23de008c00c800f000a0a64976872d0f4a49dc030803b23c601a42e5802d005215342448185113e052a007c0070566548417f4007800e00640ef94792a5a006a003c3b125da001c00c80210566003c3e28603005600bc0b7801f26960e0c1b8803115fa276c5bc8025023e5952018c02f0e5a184c3d292ed003200c403489e3160a01045cf8bb9171e22d42c584db007100c605e82b3003212f42bc8de300aa3b7c0e4927f0171007e00c82f105662a74af68ac0801f4bb400c802105e20acc0078a9d008e2b1c560801d0d72578a007d2ed0032003c00dc00308f206c4074803300ba2782007c0070e5a188430992ed05660c34a6b804f02220aac458802901b1001e00c800f2632001400d800705664bb4017952d140e51040d880290b95003e003800f0e5a4bb400c82b3005e54b4b1b9593288201b40d880e911aa12f4225856b00062782007c007140e00ba003c00f000e47dc15987a52975001e01181a320ca001c8fb400f8062003c018802100be007c02a40318566068c12392ed228d008601081a30566077c0d183b1061a536402780e6804300c401781b12a5a51e400c84790042099401ac479000618cc1ad854910e221a441b907b0b8a2804050891513fd008690b802900423c72018c02f000600ca008c165003200c401f8037002200d2012c0252c3e2de2015d1470055007e0da805080332e5400c802f000627a200cc01f00ca2d1c00c804b175e05dc58d881110e656f44f4404b803201945a381a3003e2eec4f481df10ca46a4ade8bd510d23eec76f8ec10f2e00b410b83ed15c900660328b4700962e9400f8bbb0ade15ec2bc8baf17aa2e0c37f8f9b1f2e4bb40b783a3227e2b3c4f4802d11a2095c00c406597760d6c032856f01fd01965dd81a303be27a400f8b0b072a047c0be8065175d012e033801f17762f5428e85750d6e1fbc2ca838310321d0c8db8acf2a42012a033cbbb0bfe007a032ce0103460382031ceb91b7206dc7604061861a32240f3800720c9017e72782bd1b5d017635c801c80b714e43564059902621d4164405793be00344f489e300b2402c019805713b5016601989cd00b226444d88407137d0166a3c89db13c600cc4f48057912a2772029c0eb199d013e0279147070101460d98dba809f09ac8c140118a3a1562003c011000e013c1d78790809f004437181fc800300041c4404d800204c2025c0010fd5012600089ba808f0004892404580022bba021c00115d101060008bbe807f000451540378002288a01ac001143500ce00089ec8063000450640298002158a013c00115e100960008b86803f00045e940078dfe0044003801f06d613ec19a802f03be00041b783a1117a00942b383bb0e563e42012c5572a3e115406280da803f1bfc00880070dc6180c27684e10a3e0dcc1b883d703da52442a8802f00962174113801f03be537200fc00100fa1cda008c001073a001a004c0010739001e00086ff0dc61bb437580330712001c006810b001200440ef82bf292251e468994050e9e00a406540118002002401983891d7d002e67682b919990026000800d000e00cc1c486e30dda1bac2b3953b00120afc68981df005250147d4932105f20574077400986ae00040198389001a1b8c37f810b004e159c00386ed0016138427484e70a9a014425b8787003e277c9a28009066a4bb467292770022064474f40098012033a005c00100660e2400686e30dfe042c01386ed00020e2437f832d09024bb401880010712002c012802e80630efcb1081d7075a0142014c4492516077c8538b62804f1bfc371806913c606c428f8081004a26f4541838d00f5009637f839f0b4e) (ReplayFast.packedGroup 2 0x2001400640018006077c0008003000e0024005804d11ba00bc031912f007a0e3408482e080170024001800111ba001c017804d0016084c1c694e080170e8c0048007000600bc009800b0032003c17f898b2bc2011c319804922ba0bc44348ad71f76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30521 : (runProg 6 (evenMask 217) (s30521,get4 s30521 0) p30521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h90 h91 h96 h106 h111 h112 h120 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30521 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z888,(R Z4851 u78 78),Z888,Z888⟩,⟨Z1803,(R Z5737 u112 112),Z1803,Z1803⟩,⟨(R u53 Z2724 53),(R (R Z7079 u16 16) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3885,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1100,Z5007,Z1100,Z1100⟩,⟨Z1972,Z6130,Z1972,Z1972⟩,⟨(R u57 Z2914 57),(R Z7373 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1231 u120 120),(R (R (R Z5343 u32 32) u90 90) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2207,Z6474,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7568,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z641,(R Z4670 u112 112),Z641,Z641⟩,⟨Z1499,(R (R Z5603 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2414,(R (R Z6789 u16 16) u46 46),Z2414,Z2414⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z948 91),(R Z4871 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1836 4),(R Z5800 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),(R Z7133 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z249,Z4078,Z249,Z249⟩,⟨Z1120,Z5034,Z1120,Z1120⟩,⟨Z2009,Z6210,Z2009,Z2009⟩,⟨(R u121 Z2941 121),(R Z7425 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z461,Z4470,Z461,Z461⟩,⟨Z1300,(R (R Z5376 u90 90) u106 106),Z1300,Z1300⟩,⟨Z2245,Z6549,Z2245,Z2245⟩,⟨(R Z3232 u64 64),(R Z7657 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4746 u78 78),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5619 u32 32) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6886 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4908 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),(R Z5865 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),(R Z7192 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z303,Z4120,Z303,Z303⟩,⟨Z1141,(R (R Z5116 u32 32) u96 96),Z1141,Z1141⟩,⟨Z2044,(R Z6306 u16 16),Z2044,Z2044⟩,⟨(R u121 Z2973 121),(R (R Z7450 u16 16) u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4550,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5513 u32 32) u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2316 u46 46),(R Z6638 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3327,Z7749,Z3327,Z3327⟩⟩,⟨⟨Z736,(R (R Z4787 u78 78) u90 90),Z736,Z736⟩,⟨(R Z1603 u96 96),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2609,(R (R Z6942 u16 16) u46 46),Z2609,Z2609⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3862,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1947,(R Z6014 u46 46),Z1947,Z1947⟩,⟨(R u53 Z2820 53),(R Z7295 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4266 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1175,(R (R Z5239 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u121 Z2121 121),Z6362,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z3090 128),(R (R Z7484 u16 16) u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4610,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,(R (R Z5568 u112 112) u120 120),Z1469,Z1469⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6694 u46 46),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3385,(R Z7834 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z4830 u32 32) u78 78) u96 96),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R Z1760 u106 106),(R Z5687 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2668,(R Z7006 u111 111),Z2668,Z2668⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,(R (R Z4855 u78 78) u120 120),Z903,Z903⟩,⟨Z1814,Z5744,Z1814,Z1814⟩,⟨(R u53 Z2729 53),Z7089,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1104,(R Z5012 u106 106),Z1104,Z1104⟩,⟨Z1976,Z6146,Z1976,Z1976⟩,⟨(R u57 Z2920 57),(R (R Z7392 u46 46) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1235,Z1235⟩,⟨Z2217,Z6493,Z2217,Z2217⟩,⟨(R (R Z3181 u46 46) u64 64),Z7586,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4718 u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1507,(R (R Z5607 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2418,Z6819,Z2418,Z2418⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3782,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z961 91),(R (R Z4879 u78 78) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1851 68),Z5816,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2750 117),Z7150,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z258,Z4088,Z258,Z258⟩,⟨Z1124,(R Z5041 u112 112),Z1124,Z1124⟩,⟨Z2022,(R Z6234 u16 16),Z2022,Z2022⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7431 u16 16) u111 111),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4486 u112 112),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1313,(R Z5387 u90 90),Z1313,Z1313⟩,⟨Z2255,Z6570,Z2255,Z2255⟩,⟨Z3237,(R (R Z7682 u46 46) u111 111),Z3237,Z3237⟩⟩,⟨⟨Z718,(R Z4750 u78 78),Z718,Z718⟩,⟨Z1569,(R (R Z5623 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6899,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3829,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),Z5954,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2786 117),(R (R Z7199 u16 16) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z316,(R Z4162 u112 112),Z316,Z316⟩,⟨Z1158,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1158,Z1158⟩,⟨Z2055,(R Z6314 u16 16),Z2055,Z2055⟩,⟨(R u57 Z3001 57),(R (R Z7457 u16 16) u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4566 u106 106),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5518 u32 32) u96 96),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2321,(R Z6657 u46 46),Z2321,Z2321⟩,⟨Z3341,Z7757,Z3341,Z3341⟩⟩,⟨⟨Z743,(R (R (R Z4795 u78 78) u90 90) u120 120),Z743,Z743⟩,⟨(R u65 Z1694 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6964,Z2634,Z2634⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),(R (R Z4985 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,(R Z6042 u16 16),Z1954,Z1954⟩,⟨(R u117 Z2844 117),(R Z7301 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4282 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1179,(R (R Z5245 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u121 Z2128 121),(R Z6386 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z3095 128),Z7504,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4622 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,(R (R Z5589 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2402,Z6734,Z2402,Z2402⟩,Z3412⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u106 106),(R Z5718 u112 112),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2679,(R Z7049 u46 46),Z2679,Z2679⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R (R Z4859 u78 78) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,(R Z5766 u106 106),Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z7108,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4022 u78 78) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1110,(R Z5019 u106 106),Z1110,Z1110⟩,⟨Z1986,(R Z6154 u46 46),Z1986,Z1986⟩,⟨(R u57 Z2927 57),(R (R Z7407 u16 16) u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4450 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6518 u46 46),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u128 Z3197 128),(R Z7602 u111 111),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z651,(R (R (R Z4738 u32 32) u78 78) u96 96),Z651,Z651⟩,⟨Z1517,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1517,Z1517⟩,⟨Z2459,Z6843,Z2459,Z2459⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3789,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4888 u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),(R Z5822 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R Z7163 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4096 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1128,(R Z5053 u120 120),Z1128,Z1128⟩,⟨(R Z2027 u111 111),Z6266,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2949 57),(R Z7439 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z493,Z4518,Z493,Z493⟩,⟨(R u91 Z1370 91),(R Z5405 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2276,Z6602,Z2276,Z2276⟩,⟨(R u128 (R (R Z3311 u112 112) u120 120) 128),(R Z7719 u46 46),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩⟩,⟨⟨Z722,(R (R (R Z4771 u32 32) u78 78) u96 96),Z722,Z722⟩,⟨(R u91 Z1592 91),(R (R Z5629 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2582,(R Z6917 u16 16),Z2582,Z2582⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R (R Z4948 u90 90) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R Z5970 u16 16),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,Z7228,Z2806,Z2806⟩⟩,⟨⟨Z327,Z4206,Z327,Z327⟩,⟨Z1163,(R (R Z5125 u32 32) u96 96),Z1163,Z1163⟩,⟨(R Z2079 u120 120),(R Z6330 u16 16),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3013 57),(R (R Z7470 u16 16) u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4590,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5535 u112 112),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2339,(R Z6673 u46 46),Z2339,Z2339⟩,⟨Z3355,(R (R Z7791 u46 46) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4816 u78 78) u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1706,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1706,Z1706⟩,⟨Z2649,Z6972,Z2649,Z2649⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3877,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R (R Z4989 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,Z6077,Z1961,Z1961⟩,⟨(R u117 Z2848 117),(R Z7305 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4374,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1186,(R Z5296 u112 112),Z1186,Z1186⟩,⟨(R Z2157 u46 46),Z6418,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3102 u123 123),(R Z7518 u46 46),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z602,Z4638,Z602,Z602⟩,⟨Z1479,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1479,Z1479⟩,⟨Z2406,Z6754,Z2406,Z2406⟩,Z3422⟩,⟨⟨(R u65 Z849 65),(R Z4838 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5723,Z1788,Z1788⟩,⟨Z2706,(R Z7070 u16 16),Z2706,Z2706⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R (R (R Z4864 u78 78) u106 106) u120 120),Z940,Z940⟩,⟨(R u4 Z1828 4),(R (R Z5785 u106 106) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R Z7124 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z230,(R Z4058 u90 90),Z230,Z230⟩,⟨Z1116,Z5028,Z1116,Z1116⟩,⟨Z2001,Z6186,Z2001,Z2001⟩,⟨(R u121 Z2933 121),(R (R Z7419 u16 16) u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z436,(R (R Z4465 u32 32) u96 96),Z436,Z436⟩,⟨Z1290,(R (R Z5366 u90 90) u112 112),Z1290,Z1290⟩,⟨(R (R Z2241 u111 111) u123 123),Z6538,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3203,Z7643,Z3203,Z3203⟩⟩,⟨⟨Z669,(R Z4742 u78 78),Z669,Z669⟩,⟨Z1535,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1535,Z1535⟩,⟨Z2507,(R Z6859 u46 46),Z2507,Z2507⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3801,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R Z4895 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),(R (R Z5849 u112 112) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),(R Z7173 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,(R Z4108 u120 120),Z281,Z281⟩,⟨Z1132,(R (R Z5084 u90 90) u120 120),Z1132,Z1132⟩,⟨Z2032,(R Z6282 u111 111),Z2032,Z2032⟩,⟨(R u57 Z2953 57),(R Z7444 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4526 u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1378 91),(R (R Z5509 u32 32) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6618 u111 111),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R Z7738 u111 111),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨(R Z729 u16 16),(R Z4776 u78 78),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R u91 Z1596 91),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2602,(R Z6936 u16 16),Z2602,Z2602⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R Z4975 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨(R u53 Z2810 53),Z7251,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z332,Z4234,Z332,Z332⟩,⟨Z1169,(R (R Z5235 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨(R Z3073 u64 64),(R Z7477 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4602,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5559 u112 112),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2346,(R Z6678 u111 111),Z2346,Z2346⟩,⟨Z3373,Z7806,Z3373,Z3373⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1735,(R (R Z5652 u32 32) u96 96),Z1735,Z1735⟩,⟨(R Z2663 u123 123),(R Z6988 u46 46),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3647⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1087,(R Z4998 u120 120),Z1087,Z1087⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨(R Z2880 u64 64),Z7353,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4422 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1209,(R (R Z5336 u90 90) u120 120),Z1209,Z1209⟩,⟨Z2189,Z6453,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7540,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z637,(R (R Z4658 u112 112) u120 120),Z637,Z637⟩,⟨Z1495,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1495,Z1495⟩,⟨Z2410,(R Z6783 u16 16),Z2410,Z2410⟩,Z3428⟩,⟨⟨Z864,(R (R Z4845 u78 78) u120 120),Z864,Z864⟩,⟨Z1793,Z5731,Z1793,Z1793⟩,⟨Z2716,(R Z7074 u16 16),Z2716,Z2716⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z890,(R (R Z4852 u78 78) u112 112),Z890,Z890⟩,⟨Z1805,Z5738,Z1805,Z1805⟩,⟨(R u53 Z2725 53),(R Z7080 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3886,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1101,(R Z5008 u120 120),Z1101,Z1101⟩,⟨Z1973,Z6138,Z1973,Z1973⟩,⟨(R u57 Z2916 57),(R Z7384 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4434 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5344 u32 32) u90 90) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2210,(R Z6478 u46 46),Z2210,Z2210⟩,⟨Z3158,(R Z7574 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z644,(R Z4672 u112 112),Z644,Z644⟩,⟨Z1500,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1500,Z1500⟩,⟨Z2415,(R (R Z6790 u16 16) u111 111),Z2415,Z2415⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z954 91),(R Z4874 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1837 4),(R Z5801 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),(R Z7134 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z250,Z4080,Z250,Z250⟩,⟨Z1121,Z5035,Z1121,Z1121⟩,⟨Z2010,Z6214,Z2010,Z2010⟩,⟨(R u121 Z2942 121),(R Z7428 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z462,(R Z4474 u106 106),Z462,Z462⟩,⟨Z1302,(R (R Z5379 u90 90) u106 106),Z1302,Z1302⟩,⟨Z2248,(R Z6553 u46 46),Z2248,Z2248⟩,⟨(R Z3233 u64 64),(R Z7675 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z705,(R (R Z4747 u78 78) u120 120),Z705,Z705⟩,⟨Z1553,(R (R Z5620 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6888,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3826,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4924 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),Z5868,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),(R Z7193 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z304,(R (R Z4138 u32 32) u96 96),Z304,Z304⟩,⟨Z1146,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1146,Z1146⟩,⟨Z2050,(R Z6309 u16 16),Z2050,Z2050⟩,⟨(R u121 Z2974 121),(R Z7451 u16 16),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4552,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R Z5514 u32 32) u96 96) u112 112),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2318 u46 46),(R Z6642 u111 111),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3331,(R Z7751 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z737,(R (R (R Z4789 u78 78) u90 90) u106 106),Z737,Z737⟩,⟨(R u1 Z1663 1),(R (R Z5638 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R (R Z6943 u16 16) u111 111),Z2610,Z2610⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3863,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R (R Z4982 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1948 u46 46),(R Z6018 u111 111),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2821 53),(R Z7296 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4270 u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1176,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1176,Z1176⟩,⟨(R u121 Z2123 121),Z6370,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z3091 128),(R (R Z7486 u16 16) u111 111),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4614,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1470,(R Z5582 u120 120),Z1470,Z1470⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6716 u16 16),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3386,(R (R Z7837 u46 46) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1761,(R Z5704 u120 120),Z1761,Z1761⟩,⟨Z2670,(R Z7024 u111 111),Z2670,Z2670⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z911 u90 90),(R Z4856 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1815,Z5746,Z1815,Z1815⟩,⟨(R u53 Z2731 53),(R Z7091 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1105,(R (R Z5014 u106 106) u112 112),Z1105,Z1105⟩,⟨Z1977,Z6149,Z1977,Z1977⟩,⟨(R u57 Z2921 57),(R Z7393 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6494,Z2219,Z2219⟩,⟨(R (R Z3182 u46 46) u64 64),Z7588,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4720 u120 120),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1508,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1508,Z1508⟩,⟨Z2419,(R Z6825 u46 46),Z2419,Z2419⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3784,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,(R Z4881 u78 78),Z966,Z966⟩,⟨(R u68 Z1853 68),(R Z5818 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z7152,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z264,Z4090,Z264,Z264⟩,⟨Z1125,(R Z5043 u120 120),Z1125,Z1125⟩,⟨(R Z2024 u111 111),Z6246,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2946,(R Z7432 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4490,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1314,(R (R Z5390 u90 90) u112 112),Z1314,Z1314⟩,⟨Z2264,Z6577,Z2264,Z2264⟩,⟨(R u128 Z3246 128),(R Z7683 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z719,(R (R (R Z4755 u32 32) u78 78) u96 96),Z719,Z719⟩,⟨Z1573,(R (R Z5624 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2560,(R Z6902 u16 16),Z2560,Z2560⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3830,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),(R Z4940 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z5958,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),(R Z7200 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z321,(R Z4175 u120 120),Z321,Z321⟩,⟨Z1160,(R (R Z5121 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2060,(R Z6318 u16 16),Z2060,Z2060⟩,⟨(R u57 Z3002 57),(R (R Z7458 u16 16) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z541,(R Z4570 u106 106),Z541,Z541⟩,⟨Z1394,(R (R Z5519 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2326,(R Z6658 u46 46),Z2326,Z2326⟩,⟨Z3351,(R Z7759 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z745,(R (R Z4796 u78 78) u90 90),Z745,Z745⟩,⟨(R u65 Z1698 65),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6965,Z2639,Z2639⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3874,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),(R (R Z4986 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1955,Z6054,Z1955,Z1955⟩,⟨(R u117 Z2845 117),(R Z7302 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4286 u90 90) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1180,(R (R Z5246 u32 32) u96 96),Z1180,Z1180⟩,⟨(R Z2131 u106 106),Z6394,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z3096 128),(R Z7508 u46 46),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4624 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1474,(R (R Z5590 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2403,Z6738,Z2403,Z2403⟩,Z3417⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨Z2689,(R Z7053 u16 16),Z2689,Z2689⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z916 u90 90),(R (R (R Z4861 u78 78) u106 106) u112 112),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1822 4),(R (R Z5768 u106 106) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z7112,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4046 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1113,Z5021,Z1113,Z1113⟩,⟨Z1995,(R Z6158 u111 111),Z1995,Z1995⟩,⟨(R u57 Z2928 57),(R (R Z7408 u16 16) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5352 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6526,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u128 Z3198 128),(R Z7620 u111 111),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z657,(R Z4739 u78 78),Z657,Z657⟩,⟨Z1518,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1518,Z1518⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6844 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3797,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4890 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R (R Z5843 u112 112) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R Z7164 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z277,Z4098,Z277,Z277⟩,⟨Z1129,(R (R Z5060 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2028 u111 111),Z6270,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2950 57),(R (R Z7440 u16 16) u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4520,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1372 91),(R Z5409 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2278,Z6606,Z2278,Z2278⟩,⟨(R u128 (R (R Z3312 u96 96) u120 120) 128),(R Z7723 u46 46),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩,⟨⟨Z723,(R Z4772 u78 78),Z723,Z723⟩,⟨Z1593,(R (R Z5630 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2585,(R Z6928 u46 46),Z2585,Z2585⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3840,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R (R Z4966 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),Z5982,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),(R Z7234 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z328,Z4210,Z328,Z328⟩,⟨Z1164,(R (R Z5126 u32 32) u96 96),Z1164,Z1164⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z6334 u16 16) u46 46),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3052,(R (R Z7471 u16 16) u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z555 4),(R Z4594 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),Z5536,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2342 u111 111),(R Z6674 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3357,(R Z7794 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R Z754 u111 111),(R Z4818 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1712,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1712,Z1712⟩,⟨Z2658,Z6976,Z2658,Z2658⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3878,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1070,(R (R Z4990 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1963,Z6078,Z1963,Z1963⟩,⟨(R Z2857 u120 120),Z7333,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4382 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1198,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1198,Z1198⟩,⟨(R Z2159 u46 46),Z6425,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7520,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z603,Z4646,Z603,Z603⟩,⟨Z1481,(R (R Z5595 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2407,(R Z6764 u16 16),Z2407,Z2407⟩,Z3424⟩,⟨⟨(R u65 Z851 65),(R (R Z4842 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z5724,Z1789,Z1789⟩,⟨(R Z2713 u120 120),(R Z7071 u16 16),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u27 27),(R (R Z4866 u78 78) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1831 4),(R Z5789 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z7125 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z237,(R (R Z4070 u32 32) u96 96),Z237,Z237⟩,⟨Z1117,(R Z5029 u112 112),Z1117,Z1117⟩,⟨Z2002,Z6193,Z2002,Z2002⟩,⟨(R u121 Z2934 121),(R (R Z7420 u16 16) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z440,(R (R Z4466 u32 32) u96 96),Z440,Z440⟩,⟨Z1291,(R (R Z5369 u90 90) u120 120),Z1291,Z1291⟩,⟨Z2242,Z6541,Z2242,Z2242⟩,⟨Z3204,Z7646,Z3204,Z3204⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4743 u78 78),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5616 u32 32) u96 96) u106 106),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6870 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3803,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4898 u78 78) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1865,Z5856,Z1865,Z1865⟩,⟨(R u53 Z2759 53),Z7178,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z291,Z4110,Z291,Z291⟩,⟨Z1134,(R (R Z5102 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2033,(R Z6294 u16 16),Z2033,Z2033⟩,⟨(R u57 Z2954 57),(R Z7447 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z523,(R Z4528 u112 112),Z523,Z523⟩,⟨(R u91 Z1379 91),(R (R Z5510 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2292 u106 106),Z6622,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z7742,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨Z732,(R (R Z4777 u78 78) u112 112),Z732,Z732⟩,⟨(R u91 Z1597 91),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2606,(R Z6937 u16 16),Z2606,Z2606⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z4978,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z7252,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z333,Z4242,Z333,Z333⟩,⟨Z1172,(R (R Z5236 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u57 Z2086 57),Z6354,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3074 u64 64),(R (R Z7479 u16 16) u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4606 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,(R Z5562 u120 120),Z1447,Z1447⟩,⟨(R Z2347 u111 111),(R Z6679 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3375,(R (R Z7812 u46 46) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4827 u32 32) u78 78) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1736,Z5654,Z1736,Z1736⟩,⟨(R Z2665 u123 123),Z6992,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,Z5003,Z1088,Z1088⟩,⟨Z1968,Z6122,Z1968,Z1968⟩,⟨(R Z2881 u64 64),Z7356,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4426 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1211,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1211,Z1211⟩,⟨Z2194,Z6462,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7561 u46 46) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z638,(R (R Z4660 u112 112) u120 120),Z638,Z638⟩,⟨Z1496,(R (R Z5599 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2411,(R Z6784 u16 16),Z2411,Z2411⟩,Z3430⟩,⟨⟨Z882,(R Z4846 u78 78),Z882,Z882⟩,⟨Z1796,(R Z5732 u112 112),Z1796,Z1796⟩,⟨(R Z2717 u120 120),(R Z7076 u16 16),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z894,(R Z4853 u78 78),Z894,Z894⟩,⟨Z1808,Z5740,Z1808,Z1808⟩,⟨(R u53 Z2726 53),Z7083,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3974 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1102,Z5010,Z1102,Z1102⟩,⟨Z1974,Z6142,Z1974,Z1974⟩,⟨(R u57 Z2917 57),(R Z7388 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4436 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2213,(R Z6482 u111 111),Z2213,Z2213⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7575 u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z645,Z4690,Z645,Z645⟩,⟨Z1505,(R (R Z5605 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2416,(R Z6791 u16 16),Z2416,Z2416⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z956,(R Z4875 u78 78),Z956,Z956⟩,⟨(R u4 Z1838 4),Z5802,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),(R Z7148 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z251,(R Z4082 u106 106),Z251,Z251⟩,⟨Z1122,(R (R Z5038 u112 112) u120 120),Z1122,Z1122⟩,⟨Z2013,(R Z6218 u46 46),Z2013,Z2013⟩,⟨(R u121 Z2943 121),(R Z7429 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z464,Z4478,Z464,Z464⟩,⟨Z1305,(R Z5382 u90 90),Z1305,Z1305⟩,⟨Z2249,(R Z6557 u111 111),Z2249,Z2249⟩,⟨(R Z3234 u64 64),(R Z7678 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z716,(R Z4748 u78 78),Z716,Z716⟩,⟨Z1567,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6892,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3827,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z4926,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R Z5871 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),(R Z7197 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z306,Z4142,Z306,Z306⟩,⟨Z1151,(R (R Z5118 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2052,(R Z6310 u16 16),Z2052,Z2052⟩,⟨(R u121 Z2977 121),(R Z7455 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z532,(R Z4554 u106 106),Z532,Z532⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5516 u32 32) u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2319 u46 46),Z6646,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3333,Z7754,Z3333,Z3333⟩⟩,⟨⟨Z739,(R (R Z4793 u78 78) u90 90),Z739,Z739⟩,⟨(R u65 Z1689 65),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R Z6944 u16 16),Z2611,Z2611⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R (R Z4983 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1949 u46 46),Z6022,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2822 53),(R Z7297 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4274 u90 90) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z6377,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3092,Z7501,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z586 68),Z4618,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1471,(R (R Z5587 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6727 u46 46),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3388,(R (R Z7843 u46 46) u111 111),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z4832 u32 32) u78 78) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1762 u106 106),(R Z5708 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2671,(R (R Z7031 u46 46) u111 111),Z2671,Z2671⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z913,(R Z4857 u78 78),Z913,Z913⟩,⟨Z1816,(R Z5749 u120 120),Z1816,Z1816⟩,⟨(R u53 Z2732 53),(R Z7092 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4006 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1107,(R (R Z5017 u106 106) u120 120),Z1107,Z1107⟩,⟨Z1982,Z6150,Z1982,Z1982⟩,⟨(R u57 Z2922 57),(R Z7400 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4446 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,Z6502,Z2224,Z2224⟩,⟨(R Z3183 u46 46),Z7591,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z649 u78 78),Z4726,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1509,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1509,Z1509⟩,⟨Z2420,(R Z6835 u46 46),Z2420,Z2420⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3786,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R Z4882 u78 78),Z970,Z970⟩,⟨(R u68 Z1854 68),(R (R Z5819 u112 112) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z7159 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z270,Z4092,Z270,Z270⟩,⟨Z1126,Z5045,Z1126,Z1126⟩,⟨(R Z2025 u111 111),Z6253,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2947 57),(R Z7434 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4510,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u91 Z1368 91),(R (R (R Z5399 u90 90) u112 112) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2266,(R Z6586 u46 46),Z2266,Z2266⟩,⟨(R (R Z3263 u111 111) u123 123),Z7691,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z720,(R Z4756 u78 78),Z720,Z720⟩,⟨(R u91 Z1590 91),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2576,Z6904,Z2576,Z2576⟩,Z3569⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z4943 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),Z5962,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),(R Z7211 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z322,Z4186,Z322,Z322⟩,⟨Z1161,(R (R Z5122 u32 32) u96 96),Z1161,Z1161⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6322 u16 16),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3010 57),(R (R Z7464 u16 16) u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z546,(R Z4578 u106 106),Z546,Z546⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5520 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2328,(R Z6662 u111 111),Z2328,Z2328⟩,⟨Z3352,(R Z7760 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z748,(R (R (R Z4813 u32 32) u78 78) u96 96),Z748,Z748⟩,⟨(R u65 Z1700 65),(R (R Z5644 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6967 u46 46),Z2645,Z2645⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,Z6061,Z1957,Z1957⟩,⟨(R u117 Z2846 117),(R (R Z7303 u16 16) u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4310 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1181,(R Z5288 u120 120),Z1181,Z1181⟩,⟨Z2138,Z6402,Z2138,Z2138⟩,⟨(R u128 Z3097 128),Z7510,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4626,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1475,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1475,Z1475⟩,⟨Z2404,Z6740,Z2404,Z2404⟩,Z3418⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z5720,Z1782,Z1782⟩,⟨Z2690,Z7062,Z2690,Z2690⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R (R Z4862 u78 78) u106 106),Z917,Z917⟩,⟨(R u4 Z1825 4),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R Z7114 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z4050,Z225,Z225⟩,⟨Z1114,(R Z5022 u112 112),Z1114,Z1114⟩,⟨Z1998,(R Z6174 u16 16),Z1998,Z1998⟩,⟨(R u57 Z2929 57),(R Z7411 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4458 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z5356 u90 90) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2239 u123 123),Z6533,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u128 Z3199 128),(R Z7639 u46 46),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z658,(R Z4740 u78 78),Z658,Z658⟩,⟨Z1519,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1519,Z1519⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6845 u111 111),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3799,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R Z4891 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),(R Z5845 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),(R (R Z7167 u46 46) u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4102,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1130,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1130,Z1130⟩,⟨(R Z2029 u111 111),Z6274,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2951 57),(R (R Z7441 u16 16) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z515,Z4522,Z515,Z515⟩,⟨(R u91 Z1373 91),(R (R Z5412 u90 90) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6610,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),(R Z7724 u111 111),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨Z724,(R Z4773 u78 78),Z724,Z724⟩,⟨Z1594,(R (R Z5631 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2599,(R Z6933 u16 16),Z2599,Z2599⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3841,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z4972 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),Z5989,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),Z7248,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z329,(R Z4214 u106 106),Z329,Z329⟩,⟨Z1165,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1165,Z1165⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z6338 u16 16) u111 111),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3062,(R (R Z7475 u16 16) u46 46),Z3062,Z3062⟩⟩,⟨⟨(R u4 Z560 4),(R Z4596 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1429 91),(R (R Z5544 u106 106) u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2344 u111 111),(R Z6675 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3359,Z7797,Z3359,Z3359⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4819 u78 78) u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1729,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1729,Z1729⟩,⟨(R Z2660 u123 123),(R Z6978 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1076,Z4991,Z1076,Z1076⟩,⟨Z1964,(R Z6086 u46 46),Z1964,Z1964⟩,⟨Z2871,(R Z7339 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z372 68),Z4386,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1203 u32 32),(R Z5331 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2160,(R Z6434 u46 46),Z2160,Z2160⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7525,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z609,(R Z4650 u112 112),Z609,Z609⟩,⟨Z1485,(R (R Z5596 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2408,(R Z6781 u16 16),Z2408,Z2408⟩,Z3425⟩,⟨⟨(R u65 Z854 65),(R Z4843 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z5725 u112 112),Z1790,Z1790⟩,⟨(R Z2714 u120 120),(R Z7072 u16 16),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z943 u27 27),(R Z4868 u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1833 4),Z5795,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z7131,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z243,(R (R Z4072 u32 32) u96 96),Z243,Z243⟩,⟨Z1118,Z5030,Z1118,Z1118⟩,⟨Z2003,Z6202,Z2003,Z2003⟩,⟨(R u121 Z2939 121),(R Z7423 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z447,(R (R Z4467 u32 32) u96 96),Z447,Z447⟩,⟨Z1294,(R (R Z5373 u90 90) u106 106),Z1294,Z1294⟩,⟨Z2243,Z6545,Z2243,Z2243⟩,⟨Z3209,(R Z7648 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4744 u78 78) u112 112),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5617 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6878 u46 46) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4899 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,(R Z5859 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2760 53),(R Z7190 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z301,Z4114,Z301,Z301⟩,⟨Z1135,(R Z5111 u120 120),Z1135,Z1135⟩,⟨Z2038,(R Z6298 u16 16),Z2038,Z2038⟩,⟨(R u57 Z2955 57),(R Z7448 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z525 91),Z4530,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1381 91),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6630,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3317,(R Z7744 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z733,(R Z4779 u78 78),Z733,Z733⟩,⟨(R u91 Z1598 91),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2607,(R Z6940 u16 16),Z2607,Z2607⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R (R Z4979 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u46 46),Z6006,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2818 53),(R Z7253 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,(R Z4258 u90 90),Z334,Z334⟩,⟨Z1173,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1173,Z1173⟩,⟨(R u57 Z2089 57),Z6358,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3075 u64 64),(R (R Z7480 u16 16) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4608 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1449,Z5565,Z1449,Z1449⟩,⟨Z2382,(R (R Z6689 u46 46) u111 111),Z2382,Z2382⟩,⟨Z3382,(R (R Z7827 u46 46) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1744,Z5657,Z1744,Z1744⟩,⟨Z2666,Z6995,Z2666,Z2666⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3883,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1097,Z5004,Z1097,Z1097⟩,⟨Z1970,Z6126,Z1970,Z1970⟩,⟨Z2882,Z7357,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4428 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5341 u32 32) u90 90) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,Z6466,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7562 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z639,(R Z4665 u112 112),Z639,Z639⟩,⟨Z1497,(R (R Z5600 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2412,(R Z6787 u16 16),Z2412,Z2412⟩,Z3456⟩,⟨⟨Z885,(R (R Z4849 u78 78) u106 106),Z885,Z885⟩,⟨Z1799,(R (R Z5734 u112 112) u120 120),Z1799,Z1799⟩,⟨(R Z2718 u120 120),(R Z7077 u16 16),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R Z4854 u78 78),Z897,Z897⟩,⟨Z1813,Z5742,Z1813,Z1813⟩,⟨(R u53 Z2728 53),Z7085,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3987 u78 78) u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1103,Z5011,Z1103,Z1103⟩,⟨Z1975,Z6145,Z1975,Z1975⟩,⟨(R u57 Z2918 57),(R Z7389 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4438 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5346 u32 32) u90 90) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2215,Z6486,Z2215,Z2215⟩,⟨(R Z3180 u64 64),Z7576,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4706,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1506,(R (R Z5606 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2417,Z6794,Z2417,Z2417⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z958 91),(R (R Z4876 u78 78) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1848 68),Z5806,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),(R Z7149 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z254,Z4086,Z254,Z254⟩,⟨Z1123,(R Z5040 u112 112),Z1123,Z1123⟩,⟨Z2016,(R Z6222 u111 111),Z2016,Z2016⟩,⟨(R u121 Z2944 121),(R (R Z7430 u16 16) u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z466,Z4482,Z466,Z466⟩,⟨Z1311,(R (R Z5383 u90 90) u112 112),Z1311,Z1311⟩,⟨Z2254,Z6561,Z2254,Z2254⟩,⟨(R Z3235 u64 64),(R Z7679 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z717,(R Z4749 u78 78),Z717,Z717⟩,⟨Z1568,(R (R Z5622 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3828,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),Z4928,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),Z5914,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R (R Z7198 u16 16) u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z311,Z4154,Z311,Z311⟩,⟨Z1157,(R (R Z5119 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2053,(R Z6312 u16 16),Z2053,Z2053⟩,⟨(R u57 Z3000 57),(R Z7456 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4558 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R (R Z5517 u32 32) u96 96) u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2320 u46 46),Z6654,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3337,(R Z7755 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z742,(R (R Z4794 u78 78) u90 90),Z742,Z742⟩,⟨(R u65 Z1692 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6961,Z2623,Z2623⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1950 u46 46),Z6034,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2843 117),(R Z7298 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4278 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,(R (R Z5244 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u121 Z2126 121),Z6382,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3094,Z7502,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z587 68),Z4620,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1472,Z1472⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6733 u16 16),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3390,(R (R Z7849 u46 46) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z811,(R (R (R Z4833 u32 32) u78 78) u96 96),Z811,Z811⟩,⟨(R Z1763 u106 106),Z5717,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2677,(R Z7038 u16 16),Z2677,Z2677⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z914 u90 90),(R Z4858 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1817,Z5752,Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z7098,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4010 u78 78) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1108,(R Z5018 u106 106),Z1108,Z1108⟩,⟨Z1984,(R Z6153 u46 46),Z1984,Z1984⟩,⟨(R u57 Z2926 57),(R Z7401 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4449 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2230,Z6509,Z2230,Z2230⟩,⟨(R u128 Z3196 128),(R Z7601 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4730,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1510,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1510,Z1510⟩,⟨Z2421,Z6842,Z2421,Z2421⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3787,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),(R Z5821 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,(R Z7160 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R Z275 u78 78),(R Z4094 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1127,(R Z5052 u120 120),Z1127,Z1127⟩,⟨Z2026,Z6262,Z2026,Z2026⟩,⟨(R u57 Z2948 57),(R Z7438 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4514 u106 106),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u91 Z1369 91),(R (R Z5402 u90 90) u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2267,(R Z6589 u111 111),Z2267,Z2267⟩,⟨(R u128 Z3291 128),(R Z7693 u46 46),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z721,(R (R Z4764 u78 78) u120 120),Z721,Z721⟩,⟨(R u91 Z1591 91),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2581,Z6908,Z2581,Z2581⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R Z4944 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1911 117),Z5966,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2789 117),Z7218,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z323,(R (R Z4202 u32 32) u96 96),Z323,Z323⟩,⟨Z1162,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1162,Z1162⟩,⟨(R Z2078 u112 112),(R Z6326 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3011 57),(R Z7468 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4586 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1418 u27 27),Z5533,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2330,Z6666,Z2330,Z2330⟩,⟨Z3353,(R Z7784 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z752,(R Z4815 u78 78),Z752,Z752⟩,⟨(R u65 Z1703 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z6968 u111 111),Z2646,Z2646⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3876,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R (R Z4988 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,Z6070,Z1959,Z1959⟩,⟨(R u117 Z2847 117),(R (R Z7304 u16 16) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4370 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1182,Z5290,Z1182,Z1182⟩,⟨Z2151,Z6409,Z2151,Z2151⟩,⟨Z3098,Z7516,Z3098,Z3098⟩⟩,⟨⟨Z599,Z4630,Z599,Z599⟩,⟨Z1476,(R (R Z5592 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2405,(R Z6749 u16 16),Z2405,Z2405⟩,Z3420⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R Z5721 u120 120),Z1787,Z1787⟩,⟨Z2694,(R Z7068 u16 16),Z2694,Z2694⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u27 27),(R (R Z4863 u78 78) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1827 4),(R (R Z5772 u106 106) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z7122,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z4054,Z228,Z228⟩,⟨Z1115,Z5026,Z1115,Z1115⟩,⟨Z2000,Z6182,Z2000,Z2000⟩,⟨(R u121 Z2932 121),(R Z7417 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4462 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1289,(R (R Z5359 u90 90) u120 120),Z1289,Z1289⟩,⟨(R (R Z2240 u111 111) u123 123),Z6537,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u128 Z3200 128),Z7641,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z660,(R (R Z4741 u78 78) u106 106),Z660,Z660⟩,⟨Z1520,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1520,Z1520⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6846,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3800,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4894 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),(R (R Z5848 u112 112) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),(R Z7168 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4106 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1131,(R (R Z5081 u90 90) u112 112),Z1131,Z1131⟩,⟨Z2030,(R Z6278 u46 46),Z2030,Z2030⟩,⟨(R u57 Z2952 57),(R Z7442 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4524,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1375 91),(R (R Z5413 u90 90) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6614 u46 46),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R Z7728 u46 46),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨Z725,(R Z4775 u78 78),Z725,Z725⟩,⟨Z1595,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1595,Z1595⟩,⟨Z2601,(R Z6934 u16 16),Z2601,Z2601⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3854,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1023,Z4973,Z1023,Z1023⟩,⟨Z1924,Z5990,Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z7250,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z330,Z4218,Z330,Z330⟩,⟨Z1166,(R (R Z5222 u32 32) u96 96),Z1166,Z1166⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6342 u16 16),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3072,(R (R Z7476 u16 16) u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z561 4),Z4598,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1430 91),(R Z5552 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2345 u111 111),(R Z6677 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3372,(R Z7804 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4822 u78 78) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1734,(R (R Z5651 u32 32) u96 96),Z1734,Z1734⟩,⟨(R Z2661 u123 123),(R Z6979 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1079,(R Z4995 u112 112),Z1079,Z1079⟩,⟨Z1965,(R Z6110 u16 16),Z1965,Z1965⟩,⟨Z2878,(R Z7349 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z373 68),Z4410,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1205,(R (R Z5333 u90 90) u112 112),Z1205,Z1205⟩,⟨(R Z2161 u46 46),Z6442,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7527 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z615,(R Z4652 u112 112),Z615,Z615⟩,⟨Z1487,(R (R Z5597 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2409,(R Z6782 u16 16),Z2409,Z2409⟩,Z3427⟩,⟨⟨Z859,(R Z4844 u78 78),Z859,Z859⟩,⟨Z1791,(R Z5728 u120 120),Z1791,Z1791⟩,⟨(R Z2715 u120 120),(R Z7073 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z945 91),(R (R Z4869 u78 78) u112 112),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1834 4),(R (R Z5798 u112 112) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z7132,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z248,Z4074,Z248,Z248⟩,⟨Z1119,(R Z5032 u120 120),Z1119,Z1119⟩,⟨Z2007,Z6206,Z2007,Z2007⟩,⟨(R u121 Z2940 121),(R Z7424 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z459,(R (R Z4468 u32 32) u96 96),Z459,Z459⟩,⟨Z1299,(R (R (R Z5375 u90 90) u106 106) u112 112),Z1299,Z1299⟩,⟨Z2244,Z6546,Z2244,Z2244⟩,⟨Z3211,(R Z7656 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R Z677 u46 46),(R Z4745 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6879 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3808,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4900 u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),Z5862,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R Z7191 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z302,Z4118,Z302,Z302⟩,⟨Z1137,(R (R Z5115 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2040,(R Z6302 u16 16),Z2040,Z2040⟩,⟨(R u57 Z2956 57),(R (R Z7449 u16 16) u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z526,Z4542,Z526,Z526⟩,⟨(R u91 Z1384 91),(R (R Z5512 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2295,Z6634,Z2295,Z2295⟩,⟨Z3319,Z7746,Z3319,Z3319⟩⟩,⟨⟨Z734,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z734,Z734⟩,⟨Z1599,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1599,Z1599⟩,⟨Z2608,(R Z6941 u16 16),Z2608,Z2608⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),(R (R Z4980 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1946 u46 46),Z6010,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2819 53),(R Z7254 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1174,(R (R Z5238 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u57 Z2095 57),Z6361,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z3089 128),(R (R (R Z7483 u16 16) u46 46) u111 111),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4609,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1450,(R Z5566 u112 112),Z1450,Z1450⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6690 u46 46) u111 111),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3384,(R Z7833 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z4829 u32 32) u78 78) u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1750,(R Z5676 u120 120),Z1750,Z1750⟩,⟨Z2667,(R Z7005 u46 46),Z2667,Z2667⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3884,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1098,(R Z5005 u112 112),Z1098,Z1098⟩,⟨Z1971,Z6129,Z1971,Z1971⟩,⟨(R Z2883 u64 64),(R Z7359 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z387,(R (R (R Z4430 u32 32) u96 96) u106 106),Z387,Z387⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2198,Z6470,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7567,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z640,(R Z4666 u112 112),Z640,Z640⟩,⟨Z1498,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1498,Z1498⟩,⟨Z2413,(R Z6788 u16 16),Z2413,Z2413⟩,Z3458⟩,⟨⟨Z887,(R Z4850 u78 78),Z887,Z887⟩,⟨Z1802,(R Z5736 u112 112),Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R (R Z7078 u16 16) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30521 ok30521)
