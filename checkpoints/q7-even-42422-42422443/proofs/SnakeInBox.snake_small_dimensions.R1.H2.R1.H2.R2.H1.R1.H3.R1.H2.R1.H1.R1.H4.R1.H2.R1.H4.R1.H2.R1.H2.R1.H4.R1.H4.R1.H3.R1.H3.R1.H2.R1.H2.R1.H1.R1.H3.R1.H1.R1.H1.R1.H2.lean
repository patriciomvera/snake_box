import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32003 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 8191201142220318539824) (lf 90117)) (node (lf 7046766629) (lf 113258624057422) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 837768494254080052) (lf 7047028805) (lf 7047028805)) (node (lf 1859779) (lf 140752723230734) (lf 1859779) (lf 1859779))) (node (node (lf 2885787659) (lf 3408215) (lf 17181474884) (lf 2885787659)) (node (lf 11476983951) (lf 126451354222599) (lf 11476983951) (lf 11476983951)) (node (lf 131406606508239) (lf 102262098264122) (lf 131406606508239) (lf 131406606508239)) (node (lf 109412288176133264657432618) (lf 12348842040) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 16577454265) (lf 13691191372) (lf 16577454265) (lf 16577454265)) (node (lf 1531272257522401300) (lf 1144026463994773580) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023603) (lf 7969669057857863204878) (lf 2023603) (lf 2023603))) (node (node (lf 12684894357) (lf 1035922481221517356) (lf 12684894357) (lf 12684894357)) (node (lf 8523341883) (lf 8264952087519248678956) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967331868826) (lf 9298194958719975735382) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358953183) (lf 7674638256163890004000) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597575) (lf 3277107) (lf 1153024871048380472) (lf 1597575)) (node (lf 3959791659) (lf 7516880903) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 963869282075836468) (lf 6107537483) (lf 6107537483)) (node (lf 1892455) (lf 1044959918186889238) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3244383) (lf 127557845188696) (lf 42334217707533)) (node (lf 11216124826914660876304) (lf 1144052852877934716) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523155985) (lf 8486511182484352008250) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584194637) (lf 1022425980218163268) (lf 7584194637) (lf 7584194637))) (node (node (lf 10256777027746147745798) (lf 11543830572) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279119913) (lf 15301640276) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610110881991) (lf 1026933972792016974) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800679) (lf 1153035863346249742) (lf 8523800679) (lf 8523800679))) (node (node (lf 1335331) (lf 981883683873701940) (lf 1335331) (lf 1335331)) (node (lf 1441185969646010400) (lf 8412634126500250615852) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 12913288357932668993614) (lf 9371972933313251541088) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3187075) (lf 7969840204539308245024) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3408193) (lf 7969849227131725791292) (lf 1105927)) (node (lf 24741897609229) (lf 1035945571099918422) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 9371954894725486215220) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755045) (lf 15235022880) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 112162266251316) (lf 1466531) (lf 1466531)) (node (lf 123709085573325) (lf 8412643151291691417676) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523751535) (lf 1044959922616074328) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972959257) (lf 1106004) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 126458467762266) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 1035947767908483156) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 103364025614356) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 55528894308389) (lf 102262098051077) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 8043744281021662281772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 1144040757645934694) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 1153043561135718432) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253511) (lf 3457357) (lf 8560181067388035842110) (lf 1253511)) (node (lf 103915728511117) (lf 123154228707424) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027697804) (lf 8412634134196832010298) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 128108541542568) (lf 1022424878693253158) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14026940557) (lf 3506545) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 119859250413626) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151123) (lf 8412697194487219961932) (lf 5839151123) (lf 5839151123)) (node (lf 13577312605488242360368) (lf 7010591487311040937996) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1270064574753816586) (lf 16912523388) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8389107765) (lf 15435956326) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905540248) (lf 139646433427540) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 208915598770236) (lf 7969822184643240591382) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 56627600613411) (lf 1035940073541779532) (lf 56627600613411) (lf 56627600613411)) (node (lf 98531217821735768226848774) (lf 9371972904725949218860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345441489) (lf 1022435872064864268) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227927) (lf 104464745218086) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 1153029268558086192) (lf 286731)) (node (lf 11342766245) (lf 1144027563506122759) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 8043699249423435006004) (lf 13490512069) (lf 13490512069)) (node (lf 57731139018789) (lf 1022407285298987028) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2885902347) (lf 3178841) (lf 1153040265150922822) (lf 2885902347)) (node (lf 855780697633505422) (lf 1135033558995271782) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122609439694991) (lf 8265105217603160948794) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941675) (lf 140749837197368) (lf 1941675) (lf 1941675))) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (node (lf 12819259543) (lf 117661569302606) (lf 12819259543) (lf 12819259543)) (node (lf 52232775720983) (lf 113257751412814) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 7969786151448175050766) (lf 1859795) (lf 1859795))) (node (node (lf 87971266199692) (lf 1135001673023848492) (lf 87971266199692) (lf 87971266199692)) (node (lf 2089151) (lf 7527109346167288709164) (lf 2089151) (lf 2089151)) (node (lf 1826911) (lf 9371954915616207143002) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 1153018272367902752) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3473717) (lf 107764488110136) (lf 1335443)) (node (lf 11611234467) (lf 9060679764) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 1144013269855010868) (lf 6107521091) (lf 6107521091)) (node (lf 65427989127207) (lf 1022431474957811738) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9887797121270329483268) (lf 3375457) (lf 17181769832) (lf 9887797121270329483268)) (node (lf 1466419) (lf 113261241024556) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 8486529196882861523002) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315693613) (lf 1022435875957178438) (lf 7315693613) (lf 7315693613))) (node (node (lf 14429659287) (lf 12080701492) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 16912449620) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 9298194954321929224270) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783959) (lf 1153043559927758862) (lf 17114783959) (lf 17114783959))) (node (node (lf 2886000675) (lf 1035926879402246196) (lf 2886000675) (lf 2886000675)) (node (lf 97322144410151951708749891) (lf 9371864818334892130348) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025162959) (lf 123153356292192) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293443) (lf 7674701306558673305632) (lf 3293443) (lf 3293443)))) (node (node (node (lf 581639) (lf 3359043) (lf 107764756545596) (lf 581639)) (node (lf 33538124849165) (lf 1135024762902249558) (lf 33538124849165) (lf 33538124849165)) (node (lf 12248998395249496195084) (lf 9371972909123995729972) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528037642341) (lf 1022408385884373028) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957263) (lf 3178857) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 963882476215369804) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735119) (lf 16846143582) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877015) (lf 14630838362) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 139652607492186) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526426882121) (lf 123152819290196) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007707) (lf 7969885233938512265236) (lf 1007707) (lf 1007707))) (node (node (lf 125905424130211) (lf 102263642062906) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840344261) (lf 9298122878036193493036) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332287299617) (lf 1144052852273938552) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 96768029491236) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253509) (lf 3490127) (lf 8560262132181328658494) (lf 1253509)) (node (lf 8707709976289488486564) (lf 1144037459715145824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784583) (lf 927843783457488954) (lf 52232238784583) (lf 52232238784583)) (node (lf 128108407095464) (lf 140752723427366) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 12483166266) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134467) (lf 1008918474234003532) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 7010609501709550452748) (lf 974899) (lf 974899))) (node (node (lf 14698111123) (lf 17046741118) (lf 14698111123) (lf 14698111123)) (node (lf 103916399665325) (lf 983152) (lf 103916399665325) (lf 103916399665325)) (node (lf 123159866572952) (lf 8412724221582542372950) (lf 123159866572952) (lf 123159866572952)) (node (lf 9445872513900345131196) (lf 7969930271034297679894) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1384615) (lf 112159112495180) (lf 1384615) (lf 1384615)) (node (lf 127007486173379) (lf 9371981911925203976236) (lf 127007486173379) (lf 127007486173379)) (node (lf 1153045214564909264) (lf 140746884407308) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162395) (lf 17181229094) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 122057602613296) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 125353251864660) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 918833287546896436) (lf 14027399365) (lf 14027399365)) (node (lf 13134568224772871192612) (lf 1022431474555158548) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 11476770955) (lf 3342681) (lf 118761215164496) (lf 11476770955)) (node (lf 1071961176731336846) (lf 138547391594608) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8191291231262545068174) (lf 9371909862027747311674) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859787) (lf 1022431477239513148) (lf 1859787) (lf 1859787))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287270038) (lf 126457662455886) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232641372183) (lf 9371909873022863589454) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 101164599672846) (lf 16980549861) (lf 16980549861))) (node (node (lf 103364831641740) (lf 837768495663366196) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228325425) (lf 8264979109117012951084) (lf 4228325425) (lf 4228325425)) (node (lf 53332690001999) (lf 9371972930014716657754) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304359002337) (lf 7674674284960909033504) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 106501) (lf 3391803) (lf 118759604551736) (lf 106501)) (node (lf 1532075) (lf 139646903238740) (lf 1532075) (lf 1532075)) (node (lf 14698520779) (lf 8412697181293080428596) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563297027211302) (lf 1022408385615937568) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7527046280383705464964) (lf 3490145) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 123156845821996) (lf 3959840803) (lf 3959840803)) (node (lf 62127843418129) (lf 9371972912422530613306) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484325) (lf 140752723689542) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910037) (lf 12483354682) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 125358687682646) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976533143) (lf 981902372551442516) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 1153012774004375572) (lf 2023639) (lf 2023639))) (node (node (lf 11208532131) (lf 1135006071070359604) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 9371873825534146887724) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612375) (lf 9372081019704308629600) (lf 140202699612375) (lf 140202699612375)) (node (lf 3383707) (lf 8560181050895361425440) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3162439) (lf 118759872987196) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 119855693824090) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 9371981916323250487348) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738601) (lf 1022421580024102948) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288604689) (lf 3391851) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 12080513076) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008921229322158224) (lf 112158239785036) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114718415) (lf 2097403) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416458905) (lf 15301927012) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 15033368672) (lf 1548349) (lf 1548349)) (node (lf 66526426865689) (lf 125351842578516) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056411) (lf 17181081620) (lf 2056411) (lf 2056411))) (node (node (lf 125906229469349) (lf 1144016568389681157) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878448541828) (lf 8486484153190006341676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944728738332016672) (lf 1022399588180606988) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326223) (lf 103365099356196) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384593) (lf 3342673) (lf 8560181070686570725444) (lf 1384593)) (node (lf 8707709976289488437388) (lf 125353251962980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 8412643141396086767674) (lf 52232104501263) (lf 52232104501263)) (node (lf 892971) (lf 1022431476434206768) (lf 892971) (lf 892971))) (node (node (lf 5570207763) (lf 3375481) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 113263388508236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 981902380672499858) (lf 1026932872743518284) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13651140118577370775602) (lf 7969885229540465754124) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 981886983751221386) (lf 810742499852582956) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021037) (lf 17046683768) (lf 139100906021037) (lf 139100906021037)) (node (lf 12765696389844703002698) (lf 9298167937122211463254) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089087) (lf 7969930273233320935450) (lf 2089087) (lf 2089087))) (node (node (lf 1892519) (lf 1144026463994478597) (lf 1892519) (lf 1892519)) (node (lf 8486430125394151096454) (lf 7527109350565335220276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214162190496) (lf 1022407284896333838) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3178785) (lf 7674674293757002055728) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 7674692312553558081592) (lf 1597573)) (node (lf 15637815465) (lf 126450682986503) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 8265069185507607035956) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229092) (lf 1022405086409916438) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476885643) (lf 3473755) (lf 127557308317776) (lf 11476885643)) (node (lf 3288702993) (lf 138547525812344) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 981886980865081402) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023323630321834) (lf 1044959920737026108) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147957909) (lf 3473791) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 139651802185806) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 9298167932724164952142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 7969885230639977381902) (lf 2023543) (lf 2023543))) (node (node (lf 1297089471455625232) (lf 927840488345157684) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4094107681) (lf 9371783753541599313964) (lf 4094107681) (lf 4094107681)) (node (lf 69825364451415) (lf 1144034160576168026) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304291885280) (lf 8560118000500578123808) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1155205) (lf 3522875) (lf 17181376568) (lf 1155205)) (node (lf 1417261) (lf 1008923973335646294) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 8412724202890844700724) (lf 13893197963) (lf 13893197963)) (node (lf 9076843046387410583718) (lf 1022424878290599968) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1216014781417381894) (lf 3424613) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12550840499) (lf 11543707692) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 1135009369001164858) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484269) (lf 1022439175163199568) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797333) (lf 13825531982) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 138552827412566) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571222) (lf 117655261069396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 7969786154746709934100) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1351717) (lf 102263507550266) (lf 1351717) (lf 1351717)) (node (lf 55530505150531) (lf 1035922479140995116) (lf 55530505150531) (lf 55530505150531)) (node (lf 1144037465621479638) (lf 1144039658134306916) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260681) (lf 1153040262600785952) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335889) (lf 3293511) (lf 127555966140476) (lf 335889)) (node (lf 95119232770189) (lf 1135026961925505114) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 9372080995515052818484) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751456828358694338600) (lf 1044959919126413348) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10805715087) (lf 3408241) (lf 10805715087) (lf 10805715087)) (node (lf 11363464596172608782372) (lf 112162668904506) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6107603027) (lf 8486466156383682871372) (lf 6107603027) (lf 6107603027)) (node (lf 62129454063665) (lf 81373255860236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 1106032) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 15301738596) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048137830297584074776) (lf 126451891093588) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436586065690684) (lf 7969714098252183502870) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8412526037914533249156) (lf 963882479369502796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 8412724198492798189612) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025179297) (lf 1022420478901846028) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277077) (lf 118758262374436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646761) (lf 3473749) (lf 118760409858116) (lf 1646761)) (node (lf 11879637135) (lf 125353386246244) (lf 11879637135) (lf 11879637135)) (node (lf 122609573945547) (lf 9371873833230728282170) (lf 122609573945547) (lf 122609573945547)) (node (lf 811083) (lf 140752723509296) (lf 811083) (lf 811083))) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 123158993305676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 1035940072535146572) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 122055186694156) (lf 2007251) (lf 2007251))) (node (node (lf 10403094669) (lf 927836090298646572) (lf 10403094669) (lf 10403094669)) (node (lf 16980091061) (lf 7600869300864496861228) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825607806998102042) (lf 1026938370838528086) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529086) (lf 7969741125347505913888) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825541159) (lf 1008919575289135182) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 8043618184630142189620) (lf 5436416071) (lf 5436416071)) (node (lf 811075) (lf 1022431474152505358) (lf 811075) (lf 811075)) (node (lf 3359011) (lf 1153022671488221232) (lf 3359011) (lf 3359011)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 1153024870511509552) (lf 155653)) (node (lf 3825606697) (lf 113258758275150) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 9297996781644673400884) (lf 5973352521) (lf 5973352521)) (node (lf 1859747) (lf 140754333843470) (lf 1859747) (lf 1859747))) (node (node (lf 5033271307) (lf 3424599) (lf 114362497499206) (lf 5033271307)) (node (lf 12819193999) (lf 126452897808486) (lf 12819193999) (lf 12819193999)) (node (lf 122609573945487) (lf 102262635135034) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958125) (lf 15235219512) (lf 1958125) (lf 1958125))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 12416508055) (lf 138552156323916) (lf 12416508055) (lf 12416508055)) (node (lf 1761367) (lf 1144026463994839116) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 6789122473134578204686) (lf 2056419) (lf 2056419))) (node (node (lf 12684894349) (lf 94566926385196) (lf 12684894349) (lf 12684894349)) (node (lf 1564859) (lf 810742498443296812) (lf 1564859) (lf 1564859)) (node (lf 1126021967331803290) (lf 9371981935014948159574) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304358887647) (lf 7969786161343779700768) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1204363) (lf 3375413) (lf 7674701319752812838968) (lf 1204363)) (node (lf 3959775267) (lf 9060614228) (lf 3959775267) (lf 3959775267)) (node (lf 5302214723) (lf 1008905279020630068) (lf 5302214723) (lf 5302214723)) (node (lf 65428391796839) (lf 1022407285701640218) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 9887652990688889487364) (lf 3277151) (lf 17181638744) (lf 9887652990688889487364)) (node (lf 11879686313) (lf 98967589650476) (lf 11879686313) (lf 11879686313)) (node (lf 62127843434569) (lf 1008908578629353530) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194605) (lf 15235317828) (lf 7584194605) (lf 7584194605))) (node (node (lf 1252047977019793414) (lf 12080021509) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 8120639529) (lf 15435874388) (lf 8120639529) (lf 8120639529)) (node (lf 135804653084887) (lf 9298185947122674466894) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 8191327224318187470862) (lf 8523800663) (lf 8523800663))) (node (node (lf 2617548835) (lf 1026919677798285317) (lf 2617548835) (lf 2617548835)) (node (lf 1441185969645944864) (lf 8486421102795223040044) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123710025195735) (lf 1035951067114553440) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195139) (lf 103364830920736) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3473729) (lf 104466221613116) (lf 122887)) (node (lf 33538393350181) (lf 117656670568534) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 8486529193584326639668) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642343) (lf 1022439171941974048) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140973581) (lf 3408231) (lf 1140973581) (lf 1140973581)) (node (lf 1466515) (lf 113261777895476) (lf 1466515) (lf 1466515)) (node (lf 123709085573321) (lf 8486430127586663841868) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211023) (lf 140751984681048) (lf 7584211023) (lf 7584211023))) (node (node (lf 5973155865) (lf 14362386518) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 14630649946) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287348821) (lf 1135026961187029076) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419987324829752) (lf 104463537258516) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 55528894341157) (lf 102263507779642) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 8265105209906579554348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 1135033558257041510) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 6789194542823244169252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384583) (lf 3490125) (lf 7969930293024530235454) (lf 1384583)) (node (lf 130304812916909) (lf 123154362925152) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062962225558880396) (lf 918836586081779770) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1049465172316979368) (lf 15235072038) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879587985) (lf 3539313) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586627) (lf 981896877006602316) (lf 6107586627) (lf 6107586627)) (node (lf 13577312604388730732592) (lf 7305739392490930634764) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1270064576834265106) (lf 16912449543) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8389107757) (lf 15436021862) (lf 8389107757) (lf 8389107757)) (node (lf 123159866687640) (lf 1144052852273938516) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304224719037) (lf 101165136543766) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1324080283297005574) (lf 112159112429644) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 118211393167559) (lf 1035922479812231212) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709622460577) (lf 15234859020) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277079) (lf 8191237165519779430438) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 114361021104176) (lf 548875)) (node (lf 11879653543) (lf 1144027564110495822) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 8265060178308352278580) (lf 14027399367) (lf 14027399367)) (node (lf 13134568226422340206660) (lf 1022418280415428628) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 5033385995) (lf 3211609) (lf 122059079008326) (lf 5033385995)) (node (lf 1071961176731369638) (lf 1144040758115811430) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609439662223) (lf 8412679170193105797178) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958115) (lf 140752723574840) (lf 1958115) (lf 1958115))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819161239) (lf 119860592590926) (lf 12819161239) (lf 12819161239)) (node (lf 48934106488855) (lf 8043744299713359953998) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 6936804512115580141582) (lf 1859763) (lf 1859763))) (node (node (lf 103364831690900) (lf 1135001673158066220) (lf 103364831690900) (lf 103364831690900)) (node (lf 4228358201) (lf 7600896322462261133356) (lf 4228358201) (lf 4228358201)) (node (lf 53332690034775) (lf 8486529214475047567450) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445881521099734106302) (lf 6936804522011184791584) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597587) (lf 3522869) (lf 1153029269094957112) (lf 1597587)) (node (lf 12550774955) (lf 138547391594580) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 8043744285419708792884) (lf 6107521035) (lf 6107521035)) (node (lf 57731273252903) (lf 15234973722) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11610988683) (lf 3408225) (lf 11610988683) (lf 11610988683)) (node (lf 3959857203) (lf 11543412780) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 1026922977138868282) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389501005) (lf 15235334214) (lf 8389501005) (lf 8389501005))) (node (node (lf 14429642899) (lf 12482723845) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 17046683732) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 9371981930616901648462) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089207) (lf 7305631310497920057364) (lf 2089207) (lf 2089207))) (node (node (lf 3422871587) (lf 98964972896308) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 8265069181109560524844) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862871) (lf 1135030259722092640) (lf 140202833862871) (lf 140202833862871)) (node (lf 3416479) (lf 7969849211738563002400) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171591) (lf 3490115) (lf 1153029269363392572) (lf 1171591)) (node (lf 90671650296583557193433100) (lf 1144031961552699399) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386380) (lf 1035926877858742324) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454227529) (lf 1022413883442593828) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 3309929) (lf 2214731789) (lf 2214731789)) (node (lf 31339638579237) (lf 123157382692916) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229322191048) (lf 1008918473160163404) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718439) (lf 15571116136) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 15033475168) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 125359358771296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426882073) (lf 123153356161108) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007675) (lf 114359142055956) (lf 1007675) (lf 1007675))) (node (node (lf 99517413499043) (lf 1135009369000722437) (lf 99517413499043) (lf 99517413499043)) (node (lf 918844288368394372) (lf 9371909854331165917228) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1585320401457315920) (lf 127558583541864) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211535) (lf 1153018272636338212) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384581) (lf 3178833) (lf 122058542137406) (lf 1384581)) (node (lf 8707655931444491223180) (lf 1035953267547095140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 7896134307331279798330) (lf 44535523106831) (lf 44535523106831)) (node (lf 909421) (lf 1022418282294476848) (lf 909421) (lf 909421))) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 12483231802) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 9298167931624653324364) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 7969840193544191967244) (lf 811091) (lf 811091))) (node (node (lf 12550627467) (lf 17046683655) (lf 12550627467) (lf 12550627467)) (node (lf 12685107381) (lf 16912449648) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 8486511197877514797142) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975676) (lf 122055857782806) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1368227) (lf 112158239719431) (lf 1368227) (lf 1368227)) (node (lf 127008023044291) (lf 1144008871808729132) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976446263456) (lf 140754333827084) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195163) (lf 1153043561538371622) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 127555160834096) (lf 1138821)) (node (lf 12416524453) (lf 125351037140999) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 9371864822732938641460) (lf 14564270277) (lf 14564270277)) (node (lf 134705812644005) (lf 1022435872601735188) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624254603) (lf 3359067) (lf 8191327260602071187536) (lf 13624254603)) (node (lf 1071961176328683662) (lf 139646433361925) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781587041621250719886) (lf 8265123232001670463546) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859755) (lf 972880880249536572) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 3383707) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986675349635222) (lf 13825343566) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511432038939215151174) (lf 8412724217184495861838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549813) (lf 7969840194643703595022) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 918833288956182580) (lf 1318945) (lf 1318945)) (node (lf 4228325409) (lf 837764096207568940) (lf 4228325409) (lf 4228325409)) (node (lf 69825498701911) (lf 1035947768579670106) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304291885280) (lf 7969822190140798730272) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 172037) (lf 3440955) (lf 1153040264211398712) (lf 172037)) (node (lf 1400971) (lf 139646433132551) (lf 1400971) (lf 1400971)) (node (lf 13758980235) (lf 8486484157588052852788) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394310) (lf 1022413883174158368) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 125355869110316) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192777) (lf 1035930176930496570) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676941) (lf 972891875365814352) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797335) (lf 13691297868) (lf 2214797335) (lf 2214797335)) (node (lf 33539064487963) (lf 126458199326806) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804116066455) (lf 1008923970718318676) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295513) (lf 6789194534027151147028) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11476967587) (lf 1144013270325116980) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 963864884029325356) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612367) (lf 1035953266674679908) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178761) (lf 114359947362336) (lf 3178761) (lf 3178761)))) (node (node (node (lf 139271) (lf 3211591) (lf 8560262131081817030716) (lf 139271)) (node (lf 90673421238059478307602444) (lf 119855693889626) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 98964100481076) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642313) (lf 1022425978070679588) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436088337) (lf 3457387) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 12080578612) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008921229187940496) (lf 1144026463994544204) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089199) (lf 1044959923018727518) (lf 2089199) (lf 2089199))) (node (node (lf 14563942553) (lf 15436128358) (lf 14563942553) (lf 14563942553)) (node (lf 4094124085) (lf 138553498501216) (lf 4094124085) (lf 4094124085)) (node (lf 66526963769417) (lf 125352379449428) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056379) (lf 6789122477532624715798) (lf 2056379) (lf 2056379))) (node (node (lf 125906229502117) (lf 1144016568389681159) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 981879284283686956) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1585320401054597152) (lf 1022401787203895308) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 1153024869706203172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646737) (lf 3375445) (lf 7969930296323065118788) (lf 1646737)) (node (lf 12819243179) (lf 125353386180708) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465414) (lf 8486430117691059191866) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909411) (lf 1022435874480783408) (lf 909411) (lf 909411))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 13690896460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 1026932873280389196) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023669) (lf 1153030365653811212) (lf 2023669) (lf 2023669))) (node (node (lf 10805797013) (lf 810742499986800684) (lf 10805797013) (lf 10805797013)) (node (lf 16980091067) (lf 139654889193596) (lf 16980091067) (lf 16980091067)) (node (lf 12765696389844703002650) (lf 9371954913417183887446) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 69826975096895) (lf 8560262112390119358490) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1384489) (lf 1144026463994478599) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 7600896326860307644468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859683) (lf 1022413881966198798) (lf 1859683) (lf 1859683)) (node (lf 3211553) (lf 7969822198936891752496) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 7969840217733447778360) (lf 1138823)) (node (lf 15637881001) (lf 126452897726548) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 927840486801653812) (lf 15638143177) (lf 15638143177)) (node (lf 8707908163813707907236) (lf 1022431474689376278) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624369291) (lf 3490139) (lf 17181573200) (lf 13624369291)) (node (lf 7583703085) (lf 139646903238776) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 981886981401952314) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 140752723607612) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 3506559) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639465) (lf 14362001492) (lf 3825639465) (lf 3825639465)) (node (lf 122610110882003) (lf 9371954909019137376334) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523817079) (lf 108861181181966) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813465) (lf 98964972666932) (lf 15100813465) (lf 15100813465)) (node (lf 4094042145) (lf 7600977387255553949740) (lf 4094042145) (lf 4094042145)) (node (lf 69825364451407) (lf 8486529217773582450784) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249059040) (lf 1153022670414479392) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 1220741) (lf 3244349) (lf 1153043562746331192) (lf 1220741)) (node (lf 26941055131685) (lf 1026938371710943318) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 8486511179185817124916) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 1022425977802244128) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13892722831) (lf 3457381) (lf 13892722831) (lf 13892722831)) (node (lf 12148170915) (lf 138550008840236) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 1144016568390123578) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906480301) (lf 1044959922079203408) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 688133) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 139652339056726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076770979996205891734) (lf 117655797940308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264484952) (lf 1153018271562596372) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 55528894275619) (lf 102263641767994) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 94565516869676) (lf 55531042021443) (lf 55531042021443)) (node (lf 1144037465621479630) (lf 1135032458745413732) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293449) (lf 122056528871456) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598033) (lf 3342663) (lf 17181409340) (lf 598033)) (node (lf 103915460059277) (lf 1144034161180262490) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062963875027697860) (lf 7600977394952135344186) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 108807751488355205353373736) (lf 140752723410980) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11879456911) (lf 3441009) (lf 11879456911) (lf 11879456911)) (node (lf 11363464596172608782356) (lf 113262180548666) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5704933443) (lf 963882478497087564) (lf 5704933443) (lf 5704933443)) (node (lf 13577312605488510992464) (lf 1153011673955860492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 50031738707987) (lf 1089656) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570860085) (lf 15301804132) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622509769) (lf 1144040757645852756) (lf 123709622509769) (lf 123709622509769)) (node (lf 208915598884924) (lf 91269531746326) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 8412526040113556504708) (lf 1026932874152804428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 1008900882047959084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345490641) (lf 1022421578413490188) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326229) (lf 122056797306916) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7379454317793767374980) (lf 3490133) (lf 8560262135479863541828) (lf 7379454317793767374980)) (node (lf 12819243151) (lf 1135032459349426276) (lf 12819243151) (lf 12819243151)) (node (lf 114912858300559) (lf 963872580610719802) (lf 114912858300559) (lf 114912858300559)) (node (lf 811051) (lf 1022420481854636088) (lf 811051) (lf 811051))) (node (node (lf 10403094675) (lf 3506553) (lf 10403094675) (lf 10403094675)) (node (lf 12416606359) (lf 125358016593996) (lf 12416606359) (lf 12416606359)) (node (lf 1531272257522516036) (lf 9371981929517390020684) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007219) (lf 17181016076) (lf 2007219) (lf 2007219))) (node (node (lf 12684845205) (lf 94566926155820) (lf 12684845205) (lf 12684845205)) (node (lf 16980091053) (lf 810742496564248620) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 9371972927815693402198) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902398014) (lf 6789194540624220913696) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7046766631) (lf 1026933973798649934) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 8264979113515059462196) (lf 7047028807) (lf 7047028807)) (node (lf 811043) (lf 1022435872199081998) (lf 811043) (lf 811043)) (node (lf 3424547) (lf 7674692308155511570480) (lf 3424547) (lf 3424547)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 7674701315354766327856) (lf 155655)) (node (lf 7046832169) (lf 113258758340686) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 9371783757939645825076) (lf 7047094345) (lf 7047094345)) (node (lf 1876069) (lf 1022401787740766228) (lf 1876069) (lf 1876069))) (node (node (lf 1812062219) (lf 3473751) (lf 1153035867104346182) (lf 1812062219)) (node (lf 12819161231) (lf 126452897874022) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967695) (lf 1144016568389894202) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941731) (lf 12349038648) (lf 1941731) (lf 1941731))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 16577405079) (lf 139651667968076) (lf 16577405079) (lf 16577405079)) (node (lf 52232775721031) (lf 9372081008709192351820) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 7969714093854136991758) (lf 2056403) (lf 2056403))) (node (node (lf 12684796045) (lf 94566926450732) (lf 12684796045) (lf 12684796045)) (node (lf 17114325179) (lf 9297969755648862617644) (lf 17114325179) (lf 17114325179)) (node (lf 1126020317460381850) (lf 117655798153302) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358887615) (lf 96767761055776) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335435) (lf 3391797) (lf 104465953177656) (lf 1335435)) (node (lf 3959775243) (lf 8926462036) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 1026919677798547508) (lf 6107553867) (lf 6107553867)) (node (lf 61029942616103) (lf 1022418280818081818) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 127558247841886) (lf 9887797105876965343236)) (node (lf 11879686289) (lf 102266124582956) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192783) (lf 9298167921729048674362) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501029) (lf 140752723673156) (lf 8389501029) (lf 8389501029))) (node (node (lf 1252047976952643590) (lf 12080685108) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8120639513) (lf 917588) (lf 8120639513) (lf 8120639513)) (node (lf 122610110881943) (lf 9371972923417646891086) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 122055320911886) (lf 7986798679) (lf 7986798679))) (node (node (lf 2885984291) (lf 1026919680013271092) (lf 2885984291) (lf 2885984291)) (node (lf 1441184869865881632) (lf 918828889500385324) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 123710025195727) (lf 1035951067651424352) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227907) (lf 8191201133424225517600) (lf 3227907) (lf 3227907)))) (node (node (node (lf 188423) (lf 3522881) (lf 1153025970828460092) (lf 188423)) (node (lf 26941055082509) (lf 117656804851798) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1026919678603984948) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755017) (lf 1044959918857977888) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214731791) (lf 3424615) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 12080283700) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573265) (lf 927853681478058060) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735143) (lf 140752723837016) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268893333) (lf 14362402902) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 14630715482) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882133) (lf 1144034160575987796) (lf 66526426882133) (lf 66526426882133)) (node (lf 1024123) (lf 107762072190996) (lf 1024123) (lf 1024123))) (node (node (lf 88253503491431971867082756) (lf 102263641997370) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907571876035) (lf 8412679162496524402732) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018337) (lf 1144040757646000230) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260685) (lf 6936768495413189017636) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646727) (lf 3539277) (lf 114361960628286) (lf 1646727)) (node (lf 130304812884133) (lf 1144037459580928096) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027648652) (lf 918836586618650682) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1049465172316979368) (lf 1022439172344627238) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (node (lf 134702859493557) (lf 125356808634426) (lf 134702859493557) (lf 134702859493557)) (node (lf 6107586579) (lf 9371927886321861476428) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 101164465455116) (lf 974947) (lf 974947))) (node (node (lf 1270064576834265098) (lf 16912539772) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 68723570810925) (lf 138553901154406) (lf 68723570810925) (lf 68723570810925)) (node (lf 119311374549144) (lf 8412697199984778100822) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224653501) (lf 8560172038198548529174) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10847144904496058220550) (lf 112157702848519) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127007486189767) (lf 1035922480349102124) (lf 127007486189767) (lf 127007486189767)) (node (lf 141302345441441) (lf 1022439170599796748) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293463) (lf 1153035864956862502) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 118759067680816) (lf 286739)) (node (lf 12416524455) (lf 123154228576340) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 8412634130898297126964) (lf 14564270279) (lf 14564270279)) (node (lf 13134568226422340206628) (lf 1022420479438716948) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 9597722763) (lf 3227993) (lf 17181491270) (lf 9597722763)) (node (lf 1071953479747289230) (lf 1144040757645852679) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131406606491791) (lf 963872582355566650) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958091) (lf 1022421581634715708) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 855785096216887446) (lf 123159127523406) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232641470535) (lf 8265105228598277226574) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 7010591488410552565774) (lf 1728691) (lf 1728691))) (node (node (lf 103364831690892) (lf 1144008872278605868) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228358193) (lf 837764094328520748) (lf 4228358193) (lf 4228358193)) (node (lf 53332690034767) (lf 1026940569324912730) (lf 53332690034767) (lf 53332690034767)) (node (lf 9445881521099733975230) (lf 7010591498306157215776) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597603) (lf 3326265) (lf 114361557975096) (lf 1597603)) (node (lf 11611234443) (lf 138547525812308) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 8265105214304626065460) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798918) (lf 1044959918455324698) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13758472331) (lf 3440993) (lf 13758472331) (lf 13758472331)) (node (lf 3557187619) (lf 117659287601196) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192781) (lf 1026922977675739194) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389500973) (lf 1022439174492110918) (lf 8389500973) (lf 8389500973))) (node (node (lf 963853893275631750) (lf 12483338298) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 119861129461846) (lf 101716906541208) (lf 101716906541208)) (node (lf 118211661586583) (lf 113257751642190) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 7674566191972782178324) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422904355) (lf 98965107114036) (lf 3422904355) (lf 3422904355)) (node (lf 13624713411) (lf 8412643133699505373228) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862863) (lf 1144037459111051360) (lf 140202833862863) (lf 140202833862863)) (node (lf 3514795) (lf 104464342564896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3195205) (lf 7969930291925018607676) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 1026940570734198874) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124496039062568972) (lf 1035926878395613236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129454227497) (lf 1022418281489170468) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473613) (lf 3342697) (lf 3288473613) (lf 3288473613)) (node (lf 33538661834773) (lf 125356405981236) (lf 33538661834773) (lf 33538661834773)) (node (lf 941365585509941392) (lf 1026932871938080844) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040911055) (lf 2097251) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393365) (lf 15033491552) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 126458870415456) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769429) (lf 1144037459110920276) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072827) (lf 8560262109091584475156) (lf 2072827) (lf 2072827))) (node (node (lf 125905692565667) (lf 1135009369605242938) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 8265123224305089069100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315872) (lf 1022395190134030348) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244303) (lf 101166076067876) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646725) (lf 3244369) (lf 17181425726) (lf 1646725)) (node (lf 8707709976289488486540) (lf 1035953265466703879) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61029271347279) (lf 8043708259921224646714) (lf 61029271347279) (lf 61029271347279)) (node (lf 893027) (lf 1022420481317765168) (lf 893027) (lf 893027))) (node (node (lf 1812111379) (lf 3539315) (lf 1812111379) (lf 1812111379)) (node (lf 134702859460757) (lf 138550948364346) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698569923) (lf 9371954907919625748556) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 1153024868095590412) (lf 811059) (lf 811059))) (node (node (lf 14698111115) (lf 17046757502) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021045) (lf 17046683760) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909905947) (lf 1008923971792142422) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153060609606910140) (lf 17181098006) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 15503515811) (lf 1135019265209892940) (lf 15503515811) (lf 15503515811)) (node (lf 127008023109831) (lf 1144008871808794668) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214564909216) (lf 1022398488803180558) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244315) (lf 6936804530807277813808) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 17181311024) (lf 1204357)) (node (lf 15637749925) (lf 126450682986501) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 927840484922605620) (lf 15638012101) (lf 15638012101)) (node (lf 128108474179749) (lf 15234924564) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403045515) (lf 3391835) (lf 1153040265822011472) (lf 10403045515)) (node (lf 1450033) (lf 139646433361927) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 8412697184591615311930) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056395) (lf 12617277500) (lf 2056395) (lf 2056395))) (node (node (lf 10182981044251920580612) (lf 3408255) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107989974287171734) (lf 13825409102) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103367511432038939215151126) (lf 1008919573745631310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 1153024868229808142) (lf 16443547829) (lf 16443547829))) (node (node (lf 6509830169) (lf 927840488210939956) (lf 6509830169) (lf 6509830169)) (node (lf 4228259873) (lf 837764096744439852) (lf 4228259873) (lf 4228259873)) (node (lf 69825498701903) (lf 1035947769116541018) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249059068) (lf 101165807632416) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 303109) (lf 3473723) (lf 122058139484216) (lf 303109)) (node (lf 12550758563) (lf 139647037456468) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 981883682330198068) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266394278) (lf 1022418281220735008) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1215980696489771014) (lf 3375461) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11289668610479358230546) (lf 126455380754476) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 62128917192721) (lf 9371981919621785370682) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676909) (lf 1022435876628267088) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410071) (lf 13691314252) (lf 3825410071) (lf 3825410071)) (node (lf 34638576115739) (lf 14362214486) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061571270) (lf 1026938369496236116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 6936768486617095995412) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013838499) (lf 918836587491065914) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 981879282807242796) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 9298194966416557129828) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211529) (lf 118757993938976) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335879) (lf 3227975) (lf 1153040264479834172) (lf 335879)) (node (lf 103915728511147) (lf 119855828107354) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 1144013269855240244) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642281) (lf 15235055652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5436219409) (lf 3285391) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 138550545711156) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 1958095) (lf 140753059471464) (lf 1958095) (lf 1958095))) (node (node (lf 14564139161) (lf 15436144742) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 139653010145376) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769369) (lf 1144039658134208596) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072701) (lf 7305631311597431685142) (lf 2072701) (lf 2072701))) (node (node (lf 6641602578041397330052) (lf 927853682484691020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 981879284820557868) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 1022407284762116108) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195157) (lf 107763145932836) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384601) (lf 3391829) (lf 114362363281476) (lf 1384601)) (node (lf 11879669903) (lf 125353252028516) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465358) (lf 927843785336537146) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909387) (lf 15235153968) (lf 909387) (lf 909387))) (node (node (lf 3422740499) (lf 3424633) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 117661435084876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369429) (lf 9371972922318135263308) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056437) (lf 1153035863212032012) (lf 2056437) (lf 2056437))) (node (node (lf 10805797005) (lf 837764097616855084) (lf 10805797005) (lf 10805797005)) (node (lf 12685058221) (lf 6862999537914772619308) (lf 12685058221) (lf 12685058221)) (node (lf 12765696389844702937114) (lf 8486529212276024311894) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 69826438225983) (lf 17181130778) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2751782949) (lf 963883578881130574) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 837768492375031860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827491) (lf 1022418280012775438) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 101166881374256) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 103366441533496) (lf 1204359)) (node (lf 1400875) (lf 7516880901) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9298086853637220974644) (lf 1663051) (lf 1663051)) (node (lf 9003056068993060733092) (lf 1022435872735952918) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 1153043564356943952) (lf 7453250302387237781643)) (node (lf 7583703081) (lf 139646433427463) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412365) (lf 9298140900131284402234) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194661) (lf 1022431477373730878) (lf 7584194661) (lf 7584194661))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 14630469716) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 8486529207877977800782) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 1153030365788028942) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813457) (lf 963869285364187188) (lf 15100813457) (lf 15100813457)) (node (lf 3825606689) (lf 918828887621337132) (lf 3825606689) (lf 3825606689)) (node (lf 69825364418639) (lf 1026943867859796064) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249042656) (lf 7010609512704666730528) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1351813) (lf 3350935) (lf 1153049060304551992) (lf 1351813)) (node (lf 26941055131661) (lf 1026938371845161046) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504331) (lf 1008905280094470196) (lf 14698504331) (lf 14698504331)) (node (lf 1908841) (lf 1022431475360464928) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 3506533) (lf 13892706443) (lf 13892706443)) (node (lf 12148170899) (lf 139649520484396) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 1144016568390189114) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 140752723771472) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 1089620) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 123159932829786) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061472918) (lf 1135024762163740756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264484920) (lf 101165002326036) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 29140078370853) (lf 981886982274367546) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 94566053740588) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144037465621446862) (lf 1144039658134372452) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326217) (lf 127554087092256) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3375437) (lf 1153043563014766652) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 1026943869269082208) (lf 103915728511141) (lf 103915728511141)) (node (lf 936861435992506508) (lf 8043699252721969889338) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 128108608659657) (lf 1022420480646676518) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14026940559) (lf 3457393) (lf 14026940559) (lf 14026940559)) (node (lf 11363464594523139899412) (lf 12482936890) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5704933395) (lf 9298122895628379537484) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510992432) (lf 1153018271025725452) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738707979) (lf 1106040) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570860077) (lf 138553766936676) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709622509721) (lf 8053981268) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436586065690684) (lf 7674638250666331865110) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8412526040113757855876) (lf 1026932871938015239) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 9298167914032467279916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025113761) (lf 1022425976460066828) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 17181212708) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006739467) (lf 3539285) (lf 122058944790596) (lf 1006739467)) (node (lf 16040583345) (lf 1135032458745249799) (lf 16040583345) (lf 16040583345)) (node (lf 122609573945543) (lf 1008908577555513402) (lf 122609573945543) (lf 122609573945543)) (node (lf 1007659) (lf 1022421581366280248) (lf 1007659) (lf 1007659))) (node (node (lf 12013707411) (lf 3539321) (lf 12013707411) (lf 12013707411)) (node (lf 12819308711) (lf 126457528238156) (lf 12819308711) (lf 12819308711)) (node (lf 1531272257522515988) (lf 112158240014412) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023651) (lf 5903624714399380570126) (lf 2023651) (lf 2023651))) (node (node (lf 12684845197) (lf 963864887317676076) (lf 12684845197) (lf 12684845197)) (node (lf 1135011022429913260) (lf 7896017206044386557996) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610245066907) (lf 1035945569556414550) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544365527102) (lf 6936768493214165762080) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288670245) (lf 1035941172919189582) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 8412553066105004310580) (lf 5436416069) (lf 5436416069)) (node (lf 1876195) (lf 15234875406) (lf 1876195) (lf 1876195)) (node (lf 3457315) (lf 7969840213335401267248) (lf 3457315) (lf 3457315)))))) (node (node (node (node (node (lf 155659) (lf 3326245) (lf 104465416306736) (lf 155659)) (node (lf 7046897705) (lf 1135020364855738446) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 7600977391653600460852) (lf 7047159881) (lf 7047159881)) (node (lf 59930430971941) (lf 1022405086275698708) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 2885804043) (lf 3490135) (lf 8191327255104513048646) (lf 2885804043)) (node (lf 16040386703) (lf 1135033558861054054) (lf 16040386703) (lf 16040386703)) (node (lf 122609439695047) (lf 8043744288718243676218) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941707) (lf 1044959920468590648) (lf 1941707) (lf 1941707))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 12819259559) (lf 13825114190) (lf 12819259559) (lf 12819259559)) (node (lf 65427317923927) (lf 1026933971449708622) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056371) (lf 7674593210272011567118) (lf 2056371) (lf 2056371))) (node (node (lf 846764701211852940) (lf 94567060668460) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 17114325179) (lf 9371756731943835041836) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 1008926170815397978) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358756543) (lf 8191147090228696973344) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597579) (lf 3424565) (lf 8560145035292481929272) (lf 1597579)) (node (lf 1417387) (lf 8053751815) (lf 1417387) (lf 1417387)) (node (lf 5302214667) (lf 98963563380788) (lf 5302214667) (lf 5302214667)) (node (lf 65427989127239) (lf 1022425977399590938) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 9887797121270128132100) (lf 3342687) (lf 17181687902) (lf 9887797121270128132100)) (node (lf 97318323159184) (lf 112161729380396) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412305) (lf 9371954898024021098554) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315693645) (lf 1022431477910601798) (lf 7315693645) (lf 7315693645))) (node (node (lf 118207768879251) (lf 12080021511) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511308765289616048152) (lf 983124) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441649815) (lf 1035941172046774350) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 17181032462) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422855203) (lf 1035926879268028468) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 918828890037256236) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 9371981940512506298464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260675) (lf 1153024869437767712) (lf 3260675) (lf 3260675)))) (node (node (node (lf 319495) (lf 3547567) (lf 7674728343549600366652) (lf 319495)) (node (lf 33538393350157) (lf 1135024762768031830) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386436) (lf 1026919679140855860) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500754985) (lf 140752723378208) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288473615) (lf 3457383) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 117659824472116) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 9298086866831360507980) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927759) (lf 15235530846) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393367) (lf 14630821978) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 138553095848026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769431) (lf 1026943867054456916) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040507) (lf 1153029266679037972) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414891845003001860) (lf 102263507845178) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 963864886311043116) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 1144052852273938544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326221) (lf 7674638258362913259556) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187973) (lf 3457359) (lf 118760007204926) (lf 1187973)) (node (lf 6936768500368374268044) (lf 1144037459110920199) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 9371864826031473524794) (lf 1695823) (lf 1695823)) (node (lf 128108541313192) (lf 1044959919260631078) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 126456320278586) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 8412724216084984234060) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 8560117989505461846028) (lf 974931) (lf 974931))) (node (node (lf 12550627475) (lf 17046683653) (lf 12550627475) (lf 12550627475)) (node (lf 11658900734477227950124) (lf 139653412798566) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1008925627905540248) (lf 8486484176279750525014) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153060609606975724) (lf 7969885235038023893014) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1324114368224616454) (lf 112159246647372) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 118211393151171) (lf 9298194935630231552044) (lf 118211393151171) (lf 118211393151171)) (node (lf 141302345375905) (lf 1044959917515800588) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326231) (lf 122056931524646) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 1153040263674527792) (lf 548883)) (node (lf 15637749927) (lf 125351037140997) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 8486421107193269551156) (lf 15638012103) (lf 15638012103)) (node (lf 13134550210374361710628) (lf 1022425976996937748) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10403029131) (lf 3277145) (lf 1153043563685855302) (lf 10403029131)) (node (lf 1071961176731369614) (lf 1144040758250029158) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125297862) (lf 963872582892437562) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958059) (lf 1022425979681292348) (lf 1958059) (lf 1958059))) (node (node (lf 46732801122323) (lf 3539325) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974287270054) (lf 125358150811726) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 65427317907527) (lf 8412679181188222074958) (lf 65427317907527) (lf 65427317907527)) (node (lf 9224480056518695862450) (lf 7674674275065304383502) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103364428988556) (lf 1144008872412823596) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228358177) (lf 8043618180232095678508) (lf 4228358177) (lf 4228358177)) (node (lf 69825498701915) (lf 1026940569861783642) (lf 69825498701915) (lf 69825498701915)) (node (lf 9408965512754617893054) (lf 7305739403486046912544) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 1153035866164822072) (lf 7158066364012550996100)) (node (lf 1400995) (lf 139646433132549) (lf 1400995) (lf 1400995)) (node (lf 13758980291) (lf 9371909858729212428340) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 1022407286104293408) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758734477) (lf 3473761) (lf 13758734477) (lf 13758734477)) (node (lf 3557187603) (lf 119858310889516) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395921) (lf 9298185936127558189114) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315497005) (lf 1044959921408114758) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 12482723847) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 1144027563506401358) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023655) (lf 6493992585651732906004) (lf 2023655) (lf 2023655))) (node (node (lf 87650737709102135901454371) (lf 98964972961844) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161584323) (lf 8486430109994477797420) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099727) (lf 1144037459111116896) (lf 122610245099727) (lf 122610245099727)) (node (lf 3547567) (lf 7969885240535582031904) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3342661) (lf 114361826410556) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 1035947770123173978) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531337228) (lf 9298194940028278063156) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66527500738633) (lf 1022420480512458788) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957261) (lf 3359083) (lf 5435957261) (lf 5435957261)) (node (lf 29140480991253) (lf 126455917625396) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322190992) (lf 1035940071327039564) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1958119) (lf 2097379) (lf 1958119) (lf 1958119))) (node (node (lf 14563877013) (lf 15301910628) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 15033303136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426865737) (lf 1035953265466703956) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089211) (lf 122055723565076) (lf 2089211) (lf 2089211))) (node (node (lf 99517413531813) (lf 1135009369000722439) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 8412697176895033917484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585320401457250336) (lf 1022398488668962828) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260687) (lf 1153022670682914852) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253521) (lf 3260753) (lf 7969885260326791331908) (lf 1253521)) (node (lf 8707709974640019669132) (lf 1035953267681312868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784527) (lf 8265069188806141919290) (lf 52232238784527) (lf 52232238784527)) (node (lf 893003) (lf 1022425978875985968) (lf 893003) (lf 893003))) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 139650460008506) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569875) (lf 8486529206778466173004) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 104463000387596) (lf 679987) (lf 679987))) (node (node (lf 14698373275) (lf 810742494416699397) (lf 14698373275) (lf 14698373275)) (node (lf 12685107373) (lf 16912449656) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 1008923972329013334) (lf 52232909840411) (lf 52232909840411)) (node (lf 1139548161054703804) (lf 7969786158045244817434) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15503515811) (lf 1135019265344110668) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 9372080991117006307372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153045214564843680) (lf 1022405085873045518) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3277083) (lf 7010591507102250238000) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 7010609525898806263864) (lf 1335429)) (node (lf 12416589993) (lf 126452763508820) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 8043708256622689763380) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229124) (lf 1044959918052671508) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624270987) (lf 3440987) (lf 122059750096976) (lf 13624270987)) (node (lf 3288703017) (lf 138547391594616) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 8486484160886587736122) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1663147) (lf 15235252284) (lf 1663147) (lf 1663147))) (node (node (lf 12147925139) (lf 3441023) (lf 12147925139) (lf 12147925139)) (node (lf 1107989973884518550) (lf 138552290541646) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511405016791359471638) (lf 1008919574282502222) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 138554908639412) (lf 104463134605326) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 6509830161) (lf 927840484519739399) (lf 6509830161) (lf 6509830161)) (node (lf 4094107697) (lf 9297996777246626889772) (lf 4094107697) (lf 4094107697)) (node (lf 52232909938767) (lf 9298194960918998990938) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304291885280) (lf 8191183119025716002848) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 565253) (lf 3506491) (lf 127555697705016) (lf 565253)) (node (lf 12550758539) (lf 1008923973201428566) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 9371927873127721943092) (lf 14698537163) (lf 14698537163)) (node (lf 8781695141208057757862) (lf 1022420480244023328) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9961593089371192508422) (lf 3391845) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482931) (lf 11543642156) (lf 1482931) (lf 1482931)) (node (lf 101553310987325458780586000) (lf 102262635364410) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484301) (lf 15235416144) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893719) (lf 13825515598) (lf 5972893719) (lf 5972893719)) (node (lf 34638576050203) (lf 14362280022) (lf 34638576050203) (lf 34638576050203)) (node (lf 8191327264458147414166) (lf 1035945568885194836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440164409) (lf 7674638249566820237332) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 8338730055520019054755) (lf 927843783054671879) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128323) (lf 1008900880974118956) (lf 46734412128323) (lf 46734412128323)) (node (lf 9371954918371161194702) (lf 9371981942711529554020) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227913) (lf 8560262115688654241824) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204817) (lf 3260743) (lf 122058407919676) (lf 204817)) (node (lf 103915460059301) (lf 1135026961791287386) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 1144013269855305780) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807456308923179341512744) (lf 1022439172210409508) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956877) (lf 3375473) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 139650057355316) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 8412679180088710447180) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 1152999579327774732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7969822190145161576596) (lf 1089648) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107771) (lf 126459138850916) (lf 8389107771) (lf 8389107771)) (node (lf 103971162662587912732344344) (lf 126451354222676) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 208915598884972) (lf 7674566193072293806102) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 8412490009117514285188) (lf 112155823800327) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630151012419) (lf 9371927868729675431980) (lf 56630151012419) (lf 56630151012419)) (node (lf 141302345490649) (lf 1022408384273760268) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227925) (lf 7969885242734605287460) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646745) (lf 3424597) (lf 8560226106682844512324) (lf 1646745)) (node (lf 12819243175) (lf 125352379449351) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929432590) (lf 927843785873408058) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909355) (lf 1044959919931719728) (lf 909355) (lf 909355))) (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 9002857884217955877012) (lf 119860458373196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 1035940071998275660) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 118756651761676) (lf 2007267) (lf 2007267))) (node (node (lf 12684894363) (lf 837764097751072812) (lf 12684894363) (lf 12684894363)) (node (lf 139100905971885) (lf 7527082324569524437036) (lf 139100905971885) (lf 139100905971885)) (node (lf 12765696388194831515674) (lf 1026938370301657174) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529118) (lf 7305649331493499338784) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288670247) (lf 1008919575154917454) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 7896044232040197341236) (lf 4899528773) (lf 4899528773)) (node (lf 843875) (lf 1022425976594284558) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 8191183127821809025072) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 8191201146618365050936) (lf 1335431)) (node (lf 3020251171) (lf 8926396500) (lf 3020251171) (lf 3020251171)) (node (lf 5302231115) (lf 9371873829932193398836) (lf 5302231115) (lf 5302231115)) (node (lf 9003074083391570215076) (lf 15234940950) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3162463) (lf 122060286967896) (lf 1155085)) (node (lf 7583703057) (lf 1144052852273938439) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434573) (lf 8412724206189379584058) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389533805) (lf 1044959920871243838) (lf 8389533805) (lf 8389533805))) (node (node (lf 1252013892092182534) (lf 9060614149) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 8120639541) (lf 15033172052) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 1026933972255146062) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 114358739402766) (lf 8121147479) (lf 8121147479))) (node (node (lf 123156108083344) (lf 981883683739484212) (lf 123156108083344) (lf 123156108083344)) (node (lf 1441185969646010416) (lf 8265060173910305767468) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 12913288357932669026390) (lf 9298185957018279116896) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3162371) (lf 7674692299359418548256) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3375425) (lf 7674701321951836094524) (lf 1613957)) (node (lf 33538124898341) (lf 1035945570965700694) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 9298167918430513791028) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 1022435873407041568) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 927820697673220230) (lf 3539301) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1532083) (lf 102266661453876) (lf 1532083) (lf 1532083)) (node (lf 114912858317001) (lf 9372080998813587701818) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584211047) (lf 15235481688) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825475609) (lf 688135) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 125358956118106) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798001593970114710) (lf 1008926169741606996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264353848) (lf 1153022669609173012) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 55528357437477) (lf 1026922978548154426) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 1144008871808499756) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144036915530088654) (lf 1135033558256975974) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178765) (lf 17181179936) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187975) (lf 3440973) (lf 1153049060572987452) (lf 1187975)) (node (lf 97318390243469) (lf 1035951068523839584) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 8265060181606887161914) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541542600) (lf 1022421580158320678) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879456909) (lf 3482023) (lf 11879456909) (lf 11879456909)) (node (lf 11363464596172608667668) (lf 117660227125306) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 6107619411) (lf 9371909871923351961676) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 6936804511016068513804) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1270046982567772170) (lf 16912449541) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4094074925) (lf 139653278580836) (lf 4094074925) (lf 4094074925)) (node (lf 123159866687688) (lf 139646433362004) (lf 123159866687688) (lf 123159866687688)) (node (lf 1711436586065690684) (lf 7969786155846221561878) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1368103) (lf 1035940073407561804) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9371954890327439704108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345490593) (lf 1022431474018287628) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211543) (lf 101166210285606) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1812045835) (lf 3359063) (lf 127556503011396) (lf 1812045835)) (node (lf 16040468623) (lf 126452763590758) (lf 16040468623) (lf 16040468623)) (node (lf 114912858267791) (lf 1026922976333430842) (lf 114912858267791) (lf 114912858267791)) (node (lf 614443) (lf 1022435875017654328) (lf 614443) (lf 614443))) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 12819308695) (lf 13691125836) (lf 12819308695) (lf 12819308695)) (node (lf 1531270608053633044) (lf 1135019264605814860) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 5903633721598635327502) (lf 2023635) (lf 2023635))) (node (node (lf 10805747853) (lf 1026915281966759980) (lf 10805747853) (lf 10805747853)) (node (lf 1564735) (lf 8043591158634331406380) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868874) (lf 1035945570093285462) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457101795695841518534718) (lf 7010555469509138186272) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825541157) (lf 1035941173053407310) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 8486340042399976734772) (lf 5973286981) (lf 5973286981)) (node (lf 1892579) (lf 1044959917650018318) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 103365904662576) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p32003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219a904c5990eed462e8c5882ea40f1d148b48758a40b1474387520385560b62900c2d9117722ec46f8828a3ff22e447b8816a3fb07d473351fba1da20fa449c893122622a42e551f9a246111a8fbc8df11751e8602187a08173010c05c51f58d8a18b23dbc8ef0f6e01728f9c4bb23b7476c02e51f1917223dc48451ef828e01ea8f6c8890fbb23fc3ee48e7920e239c37851eb86b60d744b947b98f7201728f1c19923c61f823eac9010fa947a602e80a323c21ed23e0c0eb024105960b287c0a3cf012c027828c91d323dc47486f0904b241c412488d91de22328f2c7f10f9323fc3e451e391de1fd2442c7250a26221431651e192021f028efc15301c601ea8eec3b509f51ee63dc811511aa1f6288dc05d2236223a8edc7b711de21b28ecc0dd00f542de85b839ea3af055403d51d584420d7419f516da2da42e28e9c4e707660fba8e8c317061e04040a3812ca39f1d4436884370f1e1bfc2bf51cda352161434c84ef09da08b48e5c229005d0d2e1b7834aa3930b1c1629154a2c31d3c3699160907320e4423889ca38f1d3c39386cb0f1543a687488928efb1d242c7877ca38b038c0cf5199a3321e2a441c8f7110521a64598868a387211c41c48c791be231a8e0c1f105251df61c0877c9223244441787798e8e1de4374833aa37f22ac2e651bda1da240a8ddc6dd052a0a2a8dcc4df0b1615c28dbc0e709a646d603c82a6a3671d4c3b486fb068d46c648388aaa25317dc89451af8e421b143bb51ad83e20a328d5c0db017d46a634887090b09469e1ec862ca29722c48a551a58cc2468e10b832ca34314c418b519f885a116a8cec41500f5455e3a98237069a42cc16282c722ad43963a9876b0eda1bec87247e991fe1fa2858d11b00b908de3a98697046a08dc858519b89be14523d8c7b110254666380834691a71b043bb468191a61a028cbc76b0df215fa8cac7290f11464e3a287230ef5463e3a9918f0b0146463a9816f0b06160434b918f8e1a0d3a3d5c7ab1209463624f86dea2731d243559138a3171ec48c4c9030eb1461e1188698a30b05648c05183a2aa1a628c0c75304620e1c369878f0e020d3a8bfc7550f2945f63a98231070e1b4c1a387010f1d45ee35d80af04d945e64898892a2971d242ba85730cea452a8bbc7470ef945d61f690aca2e71b243be5171874645be4828907108122c63a28911122a1ec43d58903112a45ba3d6c7ad116145be2ba916d8cde1d5a2b1c5430a29157e2af80770ac514f639883168a6f204c12744398a7a1bfc29b4435887210d4017516b8e8e1d5c8b4d12b22c9459e1f6872d0c760a1424c51658e8e1c8436287788c6317dc31851638bfe1b341f6872d0c751d863558760a2c30e1c3c5515f87121e2a467c7b1119e1a0244dc7ad11354576355915b8b361d1c3ab89030f62224c48890d8a2b3241c44a5157887a10ec0175155886610bc01751538eee133e2678894a2a30a6c36e514f8c7e18ba8a6c8c5122d452e3738776a2931804301802ea28f1c8c2ce8776a28b242c430c8df10c1450e35b876ca2831b7489fc905120e23623d0c7a10f9202da89ed0b511ad44ee35d9104a27324443d889030ead44de36091358e8e1de2899c29b0dbd44c63598698a25f17f438886b10c3144b6118828ea257447c48848c591ee2312468c8d10d0144a61ec8630910b231c46f8884a24f1a0444c88df11a54496057826e8eef1d1c3bb51239126244c42e48c990a22322890c893223f244c481511d81f2046a88dc8d50f714466161870f020a0c4288bc3ab07e10be601e820903620762177c2ef0df60be288ac7d502cb24043f9416389ce160207fc165000e058a07ec0ff01fa1c3a889c2b9068d4446398812ca21f0adc18850ad8e5e42b2886c51b0a461c3a0a6c03b029a01ea885c1b103ae075438a82f2a21306c40eb510780a20ec421683ee890f121c1d883eea20b1d4c1158698a1ff089c87f5103809e083403d452f844e1aec21886988a5314bc294870ea203102c23e84d0a1ff1b3c14650fd84c20a9a87dc17f03060bda400c901100100060048001038a1aa40e350f982a2067a428c8ff10a143de263807aa1eb1d3435887110ed143ce20c807a8ebf43cc3af89030f6220bc472833b0cf61bc2879c66d0ce21bc419d88e911ee20ca878c4d70a86144a877c6d5093143b6489882ea1d7435c2e550e9922622a2267c7ab1229132e2658073099d439e24e841f089542be8578586a19317d435490c8a1cb1a241a350e3912613641df87b110e613ea870c5430b95185e2fe8616a1bf1f8447787cca1bb1cc438750db8ea210c42c250d98e8e1b2421287770dce15c2422c91d07461ebe3d78844a1af42d445450d58ea2139c2d784370afd434e3a884e70b5e10dc2c350d18d5a0d943ac50cb8e8e4342418c74721961ec448190c510621eac48a90d18efa19ac3ac50cf922a43364838830a1971d1c4178911067a1ba43bd50c983861842863c49d0b95431619f86710eb1430e20a8666a1831d1c44988950f621eac48189150eae19ac3bb434b84560d2a85fc63d0e7942f6340891511a3241c46850bb863e1cfa85cc74909b215c285bc83f216b244c488475d8d5a0d8c3ae50b38b0a1c341a650b18b0a42be27684ef005d42b62ff86cf03e218ea855c72b0f1d19860378075054d197e32f80790cc1) (ReplayFast.packedGroup 6 0xfba90dd22b093a486c48652938eb24a468de833ca51f1a9c2a184d7251b0efc27d844724f7218443c525b8e3e496c2a290b907aa225c93d8632a517137c2a29272a22304048885289a2b215c2943c3c1109e0172942c5450a254a0e35887110ecd4a0647a927f8e7649f643f88f0a4f7229431e873aa4f31eac44052778d660f2430b527586320bc2920c6b1248149ce1df91a6a4e31eac479526f82aa15a2936c6410e7949ae115834ca4d3086c33352678a8646fe92591bea4cb1cfc4528896a4c70dac1a652618a9a492c479873ea4bf1ed492ec81103c5496e26f85452172144c4418896a4b307ec3db525784620d1a7dbd24f0ae93de67bc862b1f6d495632091678d4e459a8d3d1a72189494e0e982f0a4a324548ac90c4a49f44843ac524d8d5a1d62925d1590f56241a924c3bf248f150c922c4d709f5490e09087dd0f4d49063888616a47f0dcc3b5523d812a46aa91dc095017d48e63438766a46f1304216848ea46b108446051958da64652919d0e90b9948c6305922f89f648b643d88bca4571aac3ab52298d5647d4913d1210ead489621b857ea4471b448ca521d8a9a172a90dc7ad0b95486635b8766a3eb137c8eac4210ae1474636885ad0f11473610881dca37310942b851a789f6466643b8896a32f153439d516d8b46139c2bf5167877e182a8afc5470e75449610c8666a23f1b443c444918d1a1242885c3ab07e543f6320873aa1b3151439d50c5884242e2859c6cd22cd42be3a891cc8ebf1d143af48858bee2212489d1b123a1241e3a2916c92031d4485748ff807a442a47bc745218923d639291a691df1d448cb48ed8e9e4662475c753216523962cd90d891bf17dc90e48dd8e9e457a3e0c0450f8123562fb91f4919b1d1c88f48cb8e964752460c74923711d763a2875c91731aec89248b781be43f219fc74b067d182e2fa860a822700cc089462d8bee18b20e3c035038d071601a81c4878700dc1e143c1806e0f02053c031014d028e01880a2814b00c405240a9806202a2090c04502410496022812482470114091411f808a047a05ac043016902de02180b683cb011c0f241e3808e078a0f3c04703cd0456019811487bb01241ee43df80920f7a1edc04907b50f8602483e08ef71d1c3bd462f8bee18ba40ac907102921d648388749167241c45b47fb92261fea3fcc9130ff11eee48987ba90ff244c460486f922621fa008c8d50021203e46a880e9007235440147c591aa1f123e7c8d50f9d215e46a886e90ab235442b47a591de1e92406c8ef10191f8647787e08faf23bc3eb484791de2152415c84710552076423881c875322cc1d448879166221a43dc8b310f5218e45988628d03237c34041af91be06ba453c8df11b91ef647b87bc914b23dc47a482791ee209a43bc8f710ed227e47b88b8907b20f4453484f907a213a448c83d119921c641e889090b720f4438484d907a216a425c8a51195207e452881e902322944084805914a20123d1c9010f452126480884c8fd724043f5479f91fe1e7a410c8ff113d202647f88088de323b437847fd91d61bc23fdc8e50de10ea642583a88ff321241d442b590420ad20d7c7fd035d1ef63fd81ae8f771fe40d7405d8f7a01723dac7bb00b91ece3da805c8f4f1ecc02e40118f4e00423d4c7a900211e963d280108f471e8c008514f8d7e17dc8a74895922a241c44a8578a2e71d1c8b9433b8e960cea19ec74b06790d063a583408eaf1d143ab477f8e8e1dfa2bac7490ae915e63a485788ae31d242b845738e9215ca2bbc7490aed18362fa860c8c1f17d430746118bea184290bc051243148460259216a357012c8d551d380a2474a1a5c7530695473e2d991cea32b1d3c8ca5111809a444288ec03b2239445e0289116a2871d348a151478d92451a0b1c75102c5444e3a99112890f01442435109841244221f9c05107e50fd602883f487e301441f843ef80a20fba3c6c74f0f191e2e3a7878a8f131d3c3c4478f8e9e1e3a855c74f2155075e01e81d68b071d442c145818ea216021a7c753069d161e3a885868aff1d442bf45858ea216123b5c74d0ed506de30181b68c7717fc31d412d809a04b205fc04b017d02c601c80b0823700ec08d46198bfa186230ec5fd0c3918e62ff86388c6f17fc31b46358bfe18d2319c5ff0c65075601e81d483bb00f40ee41d9807a07620edc03d03b50f3601f83cc879700fc1e543d1807e0f421e7c03f079d0f4e01f83d2868f1d4c1a343498ea60d221a6c753069943463a290d08c3717f430d461f8bfa187a3b7c74d0edd1db63a6876c8ed31d343b447678e9a1d9a8d4c04b243532763a28c9c9db700f490842478ea246a2121c24704863b6a3cfc79f0021025e04b869887670fcc30083b30e1d488627484eb005d02763498691013a45227d3cfa720420e74801521f8322062c04780b0a43b1b14317521b81ba11ec90b521987620fc290bc097017d32763a4874b1939485635481c30499484e5a9858f168d3cb602884389e57107c24e84749dfb3cb477e846b1e554846031801f03b146c6026804f062d462e3a2918a922342d445a4905a3622412417c74512211ec63d8882ea3131a943a29188a41f1a943acc7450eb14836414881991be2062905c42521711d6e3a2875a84ab095434c511f89be16642b949118eb2447c488486791be)) (q (ReplayFast.packedGroup 6 0x44848dc543ba1d24872a1cc75d227e4542a1bc71f0a8e50d63ab92710e7550ce2d8878ea863502c36d542f9f023ea41c88f90a85b0f5424d848ea5031b0c2fb8643250150ae43f8902a853242c45386daa84f139c29a542587da1cb429a52098e464822a11c41f08e55086324873aa4f349e428a541f922e229439d541d8b46058a9eec6a9063e070c9ee541ba7ae1832a0cc63f0d7e4542a0bc5a3256d50569eb873aa82744d4a08c677067513d641388a511d20b6c27a873ea81f4544a06c73d2817229446d540985360932901c31f24050d1e15f8346a2a31a8c8a843398cf60ce447354078e7213eaa02c6810ff9500e9b19134a80347dc44c53ffa7f611329fec60b088e4fee43188bca7f310541e953f78d820e049c353f5876a111a8fdd1fb073d4fce3a7872b27e30adc38753ef90c623829f6c29b073d4fae36086a1095a1b6a9f4c22106754f9e31e82950db94d36360871b0c924d3489a53e58982467a93ac919122e47dc452860d0e7a06e493a53c3852a4f0a9e5d3cb12314f8e2d18534a7c322cc46c5379a6f2245a9efc64927bb18349edd3d70e794f66324860aa7af22cc47952a5a54a23e2990d1f726414f560a993d381ca067a9e8d0b522694f3e15e811705e54f3631f860aa797229c36e53c9823a443a9e3c35b0eb14f1689e8776a78706e413453c18c5642a29dfc4e721b54bde35a92f6a69b44f436d510787e60fbc883934c82070414081870e8fa310b436a93ac801f003c003846b016e0f6c42687d0a77b1b3c145446588ca1a1c22e53ab87ee0e9c08a93ab07811fd606987f503314eee3ee811ea5fb157c2b4807525fa199a9dcc031019e1e9a9dbc6890d2e11823f3c7150c3d125e42687e68923124424b481f8d961e3a150c7b5103e0a829dac0e709a54ece07084d0a76301e403a8560a753047c00681e2a5cb054c97293a8a75f1a0c3468460a75b1aec98953ab909e1f6a9d4c1530acd4e9e31f8d7ea74b20fc1d053a380f201c426847a1810a1e828a0c69f22814e861fd87b6a73f1a7c1b08758a73b1cbc36781f10c694e6e35c93998e261dba18ac45108ae1a62186c3150e020c329cbc13d01d64e562858120a6fb1b5424a40d781ae4df2182c1070e1d0bee18282fb0e1d4e4e3ef87d502291ffe40487fea71f01f49c747cba3c21f2a9a7c113269e04829c8c3ed0ccd4e3e05b938f0f951fb6079816102421f843f6538fa3c202929c6c08d01ae02fa3bcd0b521da1de29c5c841107e433485a8778a7131c2c37e8312a70f1d2c9c28681106a24643bc53858dca1bb49c1d135219e0cea9c0c21103b145068a08756a6ff0bcc17b821303ad4676099936b01e61f343f08120980700fc8ce4b8598060d545c24b9786be0d4c5cb537d811a02c29bdc42d255d4de6452873c9a87137c26b8d42a6ef2e441b18ca4a6eb1c7c2a3858b0a254dce3359134a6e31fec478536f8dd20cea9b6c0f3023d4dae04280b69097100c75d465b8f6a212c32d4daf9b5e19046d04d4589be135c6a253699f0a40342e4900aa6cf488429c53658e4245948a688d4a21710248855363914a245a9b0c1a303894d7e12f81d6a6bb0f3c22d4bc58d4a1ab45e2535b86c60d5c1b08b74a6b300fc01c845e8a330f5428c533384564ccc37d834ca67b0afc99e535789ae13f29aac6cd26a707bc31d535182264d3e3ea87dea69b1b3434c534b904e0b6a9a4c68906994d1e15f8310a68b08c49835343840242c21a4c2bf070a0d229a0c6a726154cfe155835306794cf61c1933b84620d3a99cc42108994cde61e8d9d03862f6a99ac71b0ef523b61c388eca6671ae41b88768a66307c418b532f820204b2996c6e70cea15c2995c22b06de0d1a994c91b121a45dc3358756a64f1cac1c2878a91ef0d5c47b53258d721da2991c71b26094c860dc860ca63f1b3439683ed0c654c7620d8668a637070c306531989b21c6c95348dd8e561b4c46e53178e3a23a2979d2f306814c5638a870ea627089c34c40a9819602a2988c1c305b14c3e26c8572a61b1b4c1c3878ea6170efc308530983a60bda961c36b05724b0a983c36b22254bd61b592f4a4a71c5492953058eae44ac3bd5303898210b495ac6cd25694c0633c8570a5ff023401752fd8e5a18ea97dc54509f54be6355924ea5ef074c30c52c1880a4b0297ac2b906914bce33f8574a5e31fec48152ef80f24bb603a85688ac7135c2b152eb8d2e09b2974c63d0c3123b6369823111d94b9e0a9856925cb01cc0cf52e38ce61dda970c06f09a54b7e15c82f2a4d70dbc935426584ca1a62942c4d725094b760e986b50c3d4b6e0378568a5b31acc1e752d7a456448486252d58cde1d5a8abc16f22ad4b4e21892aea5a305bc86d52cf8d724b361bd876ea5970d54110833ea5931b5434c52c7914a20ca962c5430eb624142e652c384620d32960d1db09714afe3d58756a57b1a943ab52bb8456444a95cc4d9254d4ade218857ea56b0fb424752aba5561732959c3af07954ac639386cb0f114abe35d80af08c1430686085710cde19d43ab912b0eed4a9e92590c10ae2245495352ad908e21b2955c8ab11521eac85a87570cd61dda954d0b50ae24a9e33a8776a54b47dc30552a38c7a0f5431952a1913615ca94fc63d253b150439d529ba2561d6294cc6cf0c6506d60da81d4a52f21ec48652958756) (ReplayFast.packedGroup 6 0xdc499953558e5e4d529afc21126bd55062d2922491bf1c8446f47c182621f0246ac72111a922de10b88b6a8af1024a2b553f882651ba40fc727103d4b7638a92dca52b102494a51178812445a884c03d221142f62fb90bd22c9026e182809b02e1059e8aa91c902ce0d328e5c71f11d142be05785fd086242bc231869902d205b41e391caaa7b0dec3b642bda1da0cea116c71503a622e4a27822d045200bc15e811705ed54ee1bd945caa73166c2ba483990720d02267c4cf0efd4e0e3358671270554de397863aaa6b106c2b455338d96207c298863aa34342b40f891a0a3af085c8eb55318d9e18da12fc21104be0a9aa97c21103a954b620c952b843219a2a74c3cb29d20f3aa94c40301aa1e9aa93c6b70edd549636a938c8c731cb431c400b87b6002c05b428784660a1c04b5523809e07bc017552181ba120c91d551f8daa124aa8ec68f0d2e1262879c21921e5546e3558421088d546615d82bd0869545e935910502d705ac0b39148aa2b107c223551385361d74a88d13f0dbd537620583f0a6d72cec58c859716910a469b580f329b90a26148868f0511543e2fb86bf119d54368568dc4aa1742b46d34cb5a15a32d2a84cb0d2a0f16ac2d68b08aa0b1be43b7545d8d625172a81d32b0d721bec3b75501a2261c4ca7fc6890edd53f62c1858509ce16f296cd2d908c1117622e84610d66515aa7dc90b29f347dc30854f7857e495a9e6c69d279953d606c923aa9e752c49978584a503139c2d8857ea1271c942a29280a10f1a7c9e34f239e46424c2359086a72703ac9c954f18a6204b2a77d0b1111e1562a76d1e129a10c160848304a9d701f406180a4a4bb49743f254e98d661862a73c1a303c5467601b83fd21611fb604280c5026646743f6858d29995396206807a82cb059405254e38bbe067a426c3e1109a01723fbd0b10fee0662138c5250abd099e133868904e1538609094df892e0f7aa6ed0df023d536e2688ffaa9b310541e754d7881e0fcaa6ac07d01694c5615b9314a9a70eac20483caa9a301fc052511582724452a67c7290b6a52faa66c13323c60482a4dc21b00f54e4e09893932935532e03e80c3016d040e081812ca22b03ac88a496992da25a403d54c984360cb29d0c0492741531e00a801d00f55316009801b00f54a1e03780730ad1024e02483a7250d024604880930d3106c610481b08f7300cc3dc54c3874e18ac1ee447b88f6121434c54c1882e178426954bf8da21e3aa5ec6d5091d4e6e2da930c8ef30e041108778a44716d4911427f86ee4e6a13ac3af07a1094e13a827f0d31092e125867104a5497e0d1804724bd52ee40881e4a97301d403c83cf0056046aa5bc07300e20f3ca5ac02d03b152ce09980f323c6047aa58c52b020a04b2a57c4892421071e0fa81a3038d52b610d82130c3144560cc9115022943ce07390f29dd3021405a4ee19dc20e641c98ee89dc33b7c1c78ee09d1b39f41c98e8ca957142c7104e6d84ee0c42735ce6b1cda0e7473d4e6b87320e6c7354e7d87320e3c73e54a9812a4522a53c0c52339522e026804f2711393655f838115ad382ea458e4d1cf60b5c70554a5818a37e2a51d0b50ef54b3635c86f7259952863218d4ea93f01940308568a93b04c4a4dc0eb023d522620b8568a8ff229c44c4cfd8bfe5224a3f83bf19fa526631f8cf8a91319243208cf7077e355a623c5fd0bfe310c6238643188947f6a4491fd1cb1384e0a081391c25525e3ec8114a92b00f401c826ea92701fc05154918bfa180c9c0548f829e15a29d3c0d5018e37e2629c5fd0bfe36149d38d78989b314c626548d85ae3092a45d48b1c1a0b44704548b85a60b547275489840207ec7244ddf8196034c6ef4d379a6e34eaa32c2e728c951b6206946ca90f1f8c090548580e201bc196548380ee01e41964d7d8bfa17fc6ba8d7f0c9235f29a6c69d269952062f38766a8ff17f42ff8d5d199f354c31f8d58999b33446678641199947b609091ed0aad4ab628292ac996f31346238c538c7e314a659ccb3195a18fc65b547d818642c20b2c165033151962fe860328c9368e74187391d7d36766ce8d9b0c92368a6cec6410c863672a3dd0ed104538167128e2305aa381271cc6091c7151e609981209a6f17f42ff8d370c8234d2a3bc6fd0e1217fc300853b0a7211f41f84ec59daa3b1439c8e8aa8eb1e1c3cd54739c8251c675b85c91d7d48c635383bf246151be2fe8601079d51b62ff86010a420fcaa35d0cd06753a1e72c8e1705aa3a1aa34c411079d115620880e108aa134a73bcd5f0c7e356a530c915219a0cf252ec5fd0bfe01b4035866314b9297e743839d1ced29762fe85ff14be2974530863f1d95519e2ce8b0ca8cb084c0ec54638832518607384d0a8bf0deca2ec7110edd516e0b68169005d5166360871b22694bde38a92f6820f026c0838170a237446c2ab52ad8806170c23483db255a12daa2bc3ab079d51560a48527081a1592299c437092914b629685330e1d514e3ea8112a23b051488e41b1836207529bac4df26e9514630f82150c2d513e35983c70c3d513635d826ea89710c42c15449870a42aa9fec3bf27f94a9e26c859b254d511e2a691bea88b23c439f52f987321cfa860c72309be43028fad2f923e9510e94d8776a8830e4c39f48f58bee23d2a1fc70d0afa08dc1a7543d8eae))) (q (q (ReplayFast.packedGroup 6 0x1b6ab05c69d09b210841df95c127b2056445e886310f6113427f809f021a063ab04c22722f5581e15b92dd25ee0ebc92994ad0e5e430a41cc8391fdd47ee1aa91fb294108361068288ac0b09fc3ca4be797ce350c57756038e4a23a2af8c1df06320c3aaadc5f70e3a563215dc2bb2ab5574e36587270c693a4e2a284fc9a871e445f395f12ba60df45768b6b16de2b5455d95e50e960aac35182212156175c2d685ab0b4e2c5c59c8b470d86350c38f8545084a3a4ca0255ff81f6046aae9c791044e1b4c85583890b5a16acaff95d2ac0313e43a155ff83e2551401395a2abfb0ed4aae55f18f2257c2afdc22d075d57e61ba86bb015e22e4a4a818d031e074c0e585e7022e4abc232842f22aa01941e755db86ea066c08c95daabef10942bb55f58b5a52faaadc2292ab557ce343869704dd575621695d4abe30e2439582b7215616b42d5802b2ba557be232840908b9026e04d83050d3208cc0b844f189e205c2af5c03d0072099a855c6d3071242aa220c4410dbd0ebe96e92f7262a0ebcaf544c7898e0f3aaf6d2dd25ee57ae20a83caabd313042168460abcf433496555e595da0d5455d55e3a55e179caed53098e2a4c22af0c3bf2ba157260bc826ea60f072c1374be797ce572498395df870e577615f932aabb702bc0c855d396d62dbc59c8b1721262d9295dc36925754c1e3c895d3267a0e1c11886d3260e576c33091a5057e1cac85583110b564cbaaedc387200d57662128578a31b1b0c8c655d78c861b72aeac4c10929574e5b5829b1575572e3248dc288b31bfc2c3445388a6116434c533b870e4cea9efc3bf2b963fbe26c8feea02f1a749ef4fef884215da7c6d0171fde0e6c7c655d18d3a19249ec95cfa7c21b72ae6c7fb1169572ea008610ab9356fc5b955c78d061a3422d43ad875a0f42ae2c413079d570e35b93e4ab831a7432484d9077e108430594010aed56fe1b994f6a9ff53fc1a654f7870653da9fad3f50c2d56f614d8abcab775604ace83caab730eb41e555b780ba216c25b55b396e20c7c56b55998e3e151439f52658d721dba5f3cbe72b313a160a7811a9b7f1924ad54d9780a20fac0174d819a8a1c7c2a2873f189f3a144784be79b2e0dccad9836f06fe0afc395836b267a4c342d685ab005649946da8dc31b7e2f9c6278d810c921c7c9ee55b58c8655f2ad9c3730f2956c634e863f28324f8498d55af893611929dec1f1277956b610c82a6a6631cbc9985559aab215fa742ce851d021feaad5c6431b6d56a68188f3d09f240a26cbd5a71b2d561626c8576a31f039c1534d11a31e1a5c2c14cdfab0a30bc5e58cdf1a220c7c14d849f1fe1561635f86430a8a424c39d95851761569e1b9945cab4b17f434c8437086210f421d95a3079606c430f55a3851646ac14955a183d206c4acfc6670c31562e0d8958aa8a351443338616ab3b560403c841503aa18626cbcd972b31566e1a3868f215556661bf94f69b2f0dbc6cb55978e3a1afc321862f24fa1cf2acac5a72321564e351824eab231194230803f22a9563e0a3832ca4cb244c0ef958e9b2f1e541bf86d3057e1caca24933d0b1216b42d585a702b200ac48981df06d6563c6e18d971a52313c6c084d9084a0c7c2a2871f24ca15e2ac7cb6b0d7e2dbc321871d0c5e231446388db11f2454439d8545179113c601384f0ab1b1d2426c88e6ab171864861861eab13502c39d558781b60a9aac2d40b22a1560e0dc861cab03187ca2881d4aaff1c6c3918d3aa513482426f859925122452abed151119e235aabdc6490d3a47dc40c88a727b2093c22286e2a643192434e93cb28b20a5448c932104d155e6367872d0c6a18ecabbc21b081e19a2abac2b7039606da015c1f12a8a0c5c187802b2ae7051c096557183e21cbc9ce830f0c7a0c6439e53e78d9e0a2c9f38634aadf08c4889556d81f204b2ab5c5ab232906de11781eb036d474e9ce90ad081e474c2438584aad3483c48190ed216a1a94949833f0dd219dc89a55678d4a1832ab2c71b108220fc3d590b526e61d62ab1d55f28b616042c184ef087a00baab0c1ef036d557e276843b0afd557621880af0d76118aaadc1cb036d55663848698aaaf0ae493550f7899243daaaad3cb0e360e5caa9c6492aa34de4a2c554fa906553610d8668a7971b0434e94590c924f2aaa5c35303865284a3d9202aa930d4c34e95470f625282aa3c1c3044250228ddc6cf273a07c431e91ba857b240c33b82bcaa8b42b49ce83ef881e0fba9bdc4c126f5505e2739416a7031aeca26938104d93ede2108fb691df1db434388eea81b503436e51b38d7208ac8d95543903a243a94dd29b22695286155835927d1058600887ef02c14bf632494a0a17b106c97e50b38bfe42ca34ac7472179026e34a809a81270fdc0495391881e4e421d9c051076508b61ba822caa271a7ca89477986aa1de23f6c0f30fd9533607994cc8cfb1c6ca21400f8192003a19cc67d06714e163399384a4cf162c93351a789b2469a47fc20911fd54ce3949532aa070deca8154c38802530a98ac5fd26294e5609b93949d1b0c64746538f81864e3a936c71d24d91fe62fc87f88f7b17ec3de41af8bf606ba3ddc5fb0f750ea62fc83a8a8bf1acca2f425f81be097a9ccc379273154061b69500a7371ca49cd536183ea4d829ecc69d27b123d636388f4a667) (ReplayFast.packedGroup 6 0x1aec05792af08c6179c1da962503111cde21f869f0eae240c8bc890910ee242c45384d90aee15cc20e867508521094661880f0e3e1cd439b91410db613ec14f83fd2c59203e26c843f0d3e1d5c48191790aee19d421484250ae64ab420e8909114a242c453910521b2450436d880f0e7544162c4913a998710fc95685890d3e1d5c48488a51216229cacc913b22821b6c3a1880f853e153cb1642b59986056411591850f0e0afc1a741ab8e8a17dc35f86430e3a18bcb1d87fb03560c7c19180f703c6203c15a4cc397361aec30a869f0eae240c8bc84d90aee15cc20e85890da6330c88252ad8d3e1d5c48488a51216229c46386430e3a18b48a086db0e760a7c956513b8c9244eab1dc6430e3a1cf2b16c4b7275b1684410886aa2771b4c3a7913b275a17fc2fe8ca8a2771b4c89d8cc38dfa4c325cdc6152c7658b45cd8cc315b21a7c3ab89032c7b45e4b17d62b2189330e0ac86150d3e1d5c481917919861cac15f83852bea0d3c34794490b12482c5784cc382b2185434f8757120645e4862858923012e6e34f8757121e1ebc48191791216229c26c8fef0aee15cc33a84250b121cac5cd8bf11712316c18f95f506fe4fb25cdc3850e56207cafa8b9b2c7e330ab16c69f0eae240c8bc962d2c7a58bab1fc64322a158f60ac82b926754fb61b193ecac771a7c3ab890322f258b4b178159070e0d2ab16c69f0eae240c8bc962cac5f42ac2c485ad218a482c62d562d89b215ccb15c5892155580e2fb96028f5320443d45621858206dab02c4370b4a160ab00c233045e00baae8c49f2a29573e91686109a871a84ae79166830f043404f81868c2b350c30a8b70a8d70efc2fa84210d4247dc430868122ce1b5c2235203821a13f28e0c3931f093b96a2b84649b7f1aa43054c4fa7f64ce260fc8210b4118566a1861516d92f9e357835303860efc90188bb0c2126369b8959891ff23fc177484189ce1c3a30ad60517ce350c62786150f2a1adc60f8ad7063e0aac1a98dbf0e225744420837f157a1a8ca0881b90c3e18641e4803f2bc60c7c4b692691dca3fd404f8661043243cc1539125276e4ebc06d91c090830e7c4c688410ce251aaae8c63d2c5a186435181b9282136fe1a982ab063e58fc6df962f17c24f9434e8bb10d861b74ae888db104e2294b0082daabc700b41e39580a4d34694a56832d24d24ef40a38233045e4cc4ad7c2c3005d56260ac8340aab31a8c8fb8819114e4f6412786e3076a027cad74c1f86f654ec9bd82271b7e22e40dc963d1892307c34e860d0d86573aa08c22106a609349069202a0ff56248a84615989e58145f38d430c2a55624c6c39f1086210445390cd28221b7230ac7952c5658ec58295e32c560d4c18f907f0e2226348fd837f2c423fd4b0f952f007a007c30a5621a9064694a56962120260754934822f277926364c7898d0c2a4694b20507f86a60c7c83f963fac2e2d7ab1dc7650d6258f2b15c63d0c864e745b355e386f654ec6df963caab358146a18ad6a9731b5421b85a52ac608bcaac4c4f9a861e54627829b052a5814a5c8abca5f7135c97d54b98d6e0deca9d80af22f6099c34b822908c6578ca5c81d8ac471b0cb07560b8cfe0d026c0c6d5086e1a6266fc3bf27b1313e14d82952c0a2f9c6a187950e9a582c5c38ba92c5a0c7c155835319be2f5c26c96230ec61d9483f85fd2c8236045e58731189e1c745f490ad03e20facadd82c10a5a0c4a627cc4f0e7941feb168be12c5e0efc814963b20fd337e14d8b8706a60aac18f87952c5a2ea414a963f17c21c44358964119be06e416c8823105643b447e87430e7a1514b158bcb2c870564a0e4cdf8f2a0a6c5d4962d170e0c7cb1f8be10d621c4414a86190c3e534c20a90ad07964acc5f4955f2a821c742ed85a319bd59065c382ab131a263ca419485295a053403d819b2c4206e40ea82d9004a208c41580b121da23f40c4873d02b258aab10c6190c3e5884934563f877e58349ec8bb123ee435447c8bcb0e3e1cf2b05cd430f2a58145f386b906f654ec3b78dbf0df258f46098c492c165834aa08c1eac7b0c7c1a9901d20b258eeabb865eac17304c624960b186d58e61a99202ac0b350c3ca96312c0958ce1e78464ac5307c418756059a862f9cb1496050f2a0de4b195621a9a642b230acff5206e3b94330961f21e61854b105637846600bab1ac72f03e20c4aa07c71d281d58ce15b871328ba58d41788dbf2c4658cc1aa821120b20a9c0398668903b192440e5635a8ba36fcabb865f20b20d54b115577a73a55dc8565633ac460d547ff4dbf8c7a4e746df56299a861e54b1496318d6e4e62b17c3b517c2515c9ec90ad23ee2fa447c926cac5b18f4321939d17d158ae374871d067a0d045f4837f043a4ef2b14c29b1a8658143ca83792c453d2e2228f4a9def42442228ef6ac4f0ed4b12c10d09fd588e5d4945d17c20efcb0693d9176222f443d96232c162f5ab11d54121aa135497d8bcaa1b31c7c86c5621a05a1114814561f8c32187c10c94d3215a430ab0ec0772b5b01d43344ee59dca3fd481b80df2b592076351860d117e227c40e88db049a586e33b86dca7ff0efc9ff93d8ac33126c22d56178d46070cb0ac649202e18343749200ac271a7432486daac230efc9ec922d09fd583e24f86daac1b1b0c324869d077e127c9ec93e1a7c2)) (q (ReplayFast.packedGroup 6 0xd9e26c92db1695061eb2d8ad90e561e741b3965b15c60dec3a78187075e20ec18f8abe9077153441d84ad15d120ee874883a830f1e74b2d837b259a2ba40c38319063e4fd464a8bf90e260adc9f982f309aa0434b0853f5957e136438982b705e60434b088ae4830f1e741b3965b15c615341bd92cd095a20ec874871327e613540c38c9525b70efc9178cde830f0dec571854d095a061c874d485290649bc269904c830f0decb2e84ad0d421534b1e8ae50ba619240c987430842136447c88f310c221d4225818709f9324e87490c49077406c80c94c1082e4b6a1b3c79d0d721d543a7965b0e56324c38883af06ce2b623ebc58d24150d9e11c8ae315d2153425693f510ee477418f832507322fe41b385d309b220ec45584fd0fae456408980ed1fdd598631e931eac5f225cb174c9395b22ba464984ad0a9a58f4b2fd62b0b9558f645791f719be2b92649cc931946327c66f963d11694fd625686a110be22b446d85d307361b7c37186750c7a4fd28eec877114a1d0c39f863d0dce477430b527389b249ca937d48324dd597639581590e9e0ebc5748ad915c25704572565b8f3a540e1c395029d27135c749565988621182b2bc90910ee13eab2ac16f2585594e3ae876117511ea63d481e2aca304ac275810aabf302bc9db95f8a80f459c1df9406a62f17dc98b56278a8a43648e5d1cb09f51f9e0e987e72c4e4c2230ac6ab0eae240c8bc87371fdd00ae30a875500561e52263c461098e118ab27c6910e1d593620394eeac970daca7b56498bb64abab01c4d72c05474eaa291d32abd591e33d86ed0675591621b8582ac83126c2f5563f8f3e1efa82bc29504d53e8e82b85df1f4558b62cb920aa7cf07b49f35625936e3fd2afbc6b308bd575e01c803b0311498e15c9262ab6f10143db559b8df21612acacfad068a3e8a8e5c63d076a185a5f0cbe10c7e2fa23d0c7a110d5203e09d84fc835717ac0c58541240500ae30a802b0356203c5b483572156169c5a191cb0eb5203e5b490ab0f0e175c2d5880ea6e30aac9b8480fa0ce151459a41ab8c2a00ac1ab869f0eb2240c40790ab0b1216b42d38b4522f206aa685c6bf1a15512639d84f327b131760dc8295043a09a2407c61500560d5c34f87591212229448588a718ba203c85585ab0b4e472ca248b2d1682541e86c92f58c7a4e728e5c589120645e4484874509b24c3c9058571066a541c33c91ca901f1cac1bf95f51216229c34f880f044e42ac2d585a72b29342e321963b07221b72407c72b2bea240c8bc890910ee13648558589261e4314905857102b22bc420e880e98bb1cac2e0802b0c2a0d5c34f8759120643b448787af121620641c495f52b364bd485585d70bb616ac2d38aaf1a16088414d92cb22de3174ac952f586ae1a7c3ac890322f242ac2eb92f4ab371cacafa83570d3e1d6448191791216229c11390ab0bae16ac2d392f52b2b2c2c59686c3212646ec5a052f58b12482c83385452a0d342e83390650a8a127c685527982b24b2a7d5c04f00a218ea6b3c6bf2bad31761d1832502c900ae0158b69005631745744c6b8fbe1fac0af4c5d80561854aef83872b2a0e1c6358d670eb624247d5900718b9470618f9598a00f1ca42d5930c9f570c7c5684d678eb6240c8bc92f506d605645a184d90ae61624acd4c6b86c62ada62ec8a52b322cd2604c4d92bed0a2e3558421089500ae30a802b05162baa5e8c16f2aad26de8e09006851730245a2869f0eae240c8bc90ab0b1216b40d5d20b162900ae30a81ab18d60c7c145935117f20adc39590ab071216b42d58c6d190e00ac8498c9685171a7caef828b12161d643ae89b707160e643c385df0bae16ac2d38fab0a8a2f02145c28b18ba231c18c95df215616243c387810b5a16ac15f8311061e04740ef92bf00562f446b3875d09ae1c7c2a29278a57f1afc321871d0c5d31762d392be85174d4434f828b06320c7c62e87571212229448588a717f20adc39590ab0f0e16ac187944903e2325a62ed3510d3e1d3c62e8bf90e561d5c1d7890b192a47dc66f428b85160c6485587870f021e0c2d685ab057e0c44118933d265e01bc330923b051d512635f864322a243645e0428b851630262d3838723210a2e34f87571216229c463831f05160e1c95d94491812177c2d68c17230a4632a24d2bb103e30ca145c22b0d3e1afc321871d0c5e1b740ef82950da60e1c14553ed870a4aea9a8c5a7215545be3ae916f27d94afe0b7944a936f26dc3ac4c6b8356185434f8c6b21554ab635a861aa3cb4afc4794c6b8b56169c3ab8909114a56645964b9b8d3e1d5a5c5c16f283926de1a8917c816f02dc15ad1e5033106ae30a869f0b8213643ab890b1212240c40c88a710ee45e45cd843f198606ac15a8c6b06460c9485585890b5a482c2b889b7255a2e2a0b2c07f01960592956c29b06c619fc33a84252b26544c8a880cf0ca656da635c2b518d546161c8839d1f5931ce3598616856b185434f8757120645e426c82b50e6f056499e42b58ae61624369944883572e6c30a869f0eae240c8bc8909114a242c46384d90b820ad439b81ab18d60c7c85585890f0e1e042d685ab241631cc5f982b7005544ee9a8811e98d731ac30a51058b5a42aa635c69f0eae24244529599120645e4b15920b215616b42d58c6a998700cc01b84fe901f) (q (ReplayFast.packedGroup 6 0x48cc3eb483b81d604c489d461f86da20ea30bc6bf0c86503a0c3c02b0f3a061c35b93990c3e185c388945f2bc62d3c568831f0a9a1cac74046178d6e4e645a7854d15a20c7c30b863d273a2d643208b608cbb4144937901c8c3f1e7435b9399115e1c44a2f95e328ba0d441b9861f0a9a30ac77586a30536088432e831f055650440dc86190c7a1d0c47c88f311fa206486688250f5e564c1a082db074a027c0ac810d1343064c0c4465d8a9a578c775907f05361cacab785fd0e9e477418c90ab0712446487490b3134230cc9ce81f10cba42b2859c54d2166419c3308393238a3ed2859c54d17fe40342af8acf158610b42da90b3299d477639595e31d031d3c7404eeb8a9a1cac3a78aa3063e3a0685583891d0252b47758061065930ae2a6874f157e0c7c552829b1856469485583891d0343a48184c2b9fea49bc806461f887e1e7435b9399115e1c44a2f945d06a255bcaf18acb063e30ac3a591dd0a8a2ac4351829b044247eca08837f0372187c30c83c90c7a42ac9168b2f0d460c7c2da8b3d161a1b0c2128e812af948b693480612991477618f82ab15621a8c14d8221282206e430c863d0e8623e447988fd1032433441287af2b260d0416d83a502220592874c5fd0abe4ffc292852105820c34856959d2b413baeab794ad290649a41968619028e06c40ea82c1062d30ae3ce88af28ba0dcc571465d8cba0c341879533058258dc88348af8f3a1adc9cc8eeb115e1534566831f0c2e18f4321939d16ad2ffe252858d28761f5a457c79d1dd62ffc2a686b72732192445790e90c921cac35b9399071247741a8837b16fe0a6c110907f2ab230cc47c957703e2436418695331855477635b93990ede1bec8ee8b7f20fe30ccabb9628a3bb089c5d1917b05f20a8c187958f062d22be324854d0f3a1adc9cc84d90c2e0c7c8ee835106f642ac2c48aa305360884aac8879113222bc27d85710b960ed420e9618a3bb0c7c18c854d0e561adc9cc876f0df60e2418782f903e22e8c5678ca9a0fe2a8a5ffc54d0d6e4e645ff8acd063e1adc9cc86170c7a190c9ce95bf19512ffe2a686b7273219245ff90e9863e185a5ffc54d17fd3c4e0a9819e97ff192439586b72732185c18c83891e260dcc1bd8b75053641fc5ff939d03e242b4186840f28aa19a410c900c9e271adc9cc876f29ee1bec18782f903e22e8c5ff907f16e93bae5a5879d1dd61adc9cc86491e260d4c18f905320b20dec55846178c2e520c937954d2141416680e954f20b13c4e35b939915953bae35b939915962d2c18f872b0d6e192477588f921b258ec82990ab07123c4c3b794f70df632248d08ca0a0a70c7c8744eeb8d3a47dc98d860d03723bac789c37306f62e42775d4f717462e4230bc61720612e8e11388b88c2f40dc1b3d535083656b20e8c38724ad061e015836715fe061c57c8af70a9a1e748ee87110d62074430b88f3245a18f4321939d15f9185e26c854d10ea209427d83b50c3e06e4b1c8ac083a31cac2a686b10e2255bc2fe874f06f20adcb039315023242ac1c491b103a22a9c1aa829b27fe414c7fe961f04320a9c12f90f301b63bac8268f13094a4e3a0e8c63d0c864e7430b861917464acc0e88355053601cc20982a71ff9046615b811906560bca9fac6cb0c65477626c854d0f3a1d3c36990ab0b122bec32491dd2a1215c420e931315820c7c9fa53138d724b3498955098a9a225c452922d8e860c7c56051dd8e260de415b86490d3a47743a1831905e248b417951dd91f223cc8fb88750c1a13f40dc810d05ed0d9e0158367169e47745a152db88260f4a8eec54d0f3a13648558589218a49cc44b887709fa04345ac87110d62477418c831f2c5e2b421b3c6a106ce4b6c2a684ad2cba542414d907f215616242e588af114e1b8cadac63d273a2d02a84d65d155d4b6e01592db167941fe35f86430e3a41fa96dc3670d4200ac96d854521560e242c490c51132229c558829b231a5424a678b2ea5b7108426c86a1030e1d2c3ce92db2156162486291a71132225c1da8819114e21dc27e810d2c7a0d5414d82212b6a502412781b9088a1b8c31e939d1b36596e38886b10c3d58f65ec87110d62477418c831f170258be1bc82b705e556d62fb86bf2b690d9e015879d0d724b341bd83670a9a12b4b2e96112c5e1c44b2f86a10e9e22bc43088a70da6089c34c841d088e112c1da809f0c2e09b431e82950dc558be256962f115e597ab17c6a10e9e218445386d3044e1a6420e844b013e09b414a86df0dc61afc31e939d1b1558462a68cdf0c924b6c8fb86e711f21cea1b3c02b06ce2cf2ae0c49f0a8a4132451c389299d0d9e015879d06f61ae40c3874f06ce1c44b0388a30a8a1364350874b15962cbc155822721560e242c485b5218a2c3444c88970d86229c98b91bb1699228e3ce871115960c7c8ee962e86cf08e41b385451696108435088a2a7ff44342af48a3877e337cae0960d27fe22d445e917910c6431422385a10962228c3e29492830f584456c9611030e2ba264bc49d0b1a596a0c3d63d0a9a061cb0886a1095a598c5c7829b192e23843d6965e992f1b7c37186bf0c7a4e7464b5663ac7a5976256854d2c56596e44990c4ac7b2b8cb08d5bf0f3955be01f803d0c3d48b608681b909fa48b430653f5954e2bec56090e986be585a41dc3872add) (ReplayFast.packedGroup 6 0x1c6c3a884e70e623454360829b279657ec6869315187d34566d595fb240e1b245b091751a2934366cf95fb240e1b246cd91751a252f9e3b78687250123fe47f8be71ad20dfc30a84ef1a1a36bc62f8ca328ba473c64f960d18dd36be1aa8ab09a1b0dfc30a84ef2156598c91685b30abe132c5a78b0d2b822cba5f3c8ff1a1a329c5ef8be72cda31025f3c4ef19da2f9ca2e8da09adb0c7c8fd4d0d8c2a13bc36990ab071236bc2d9855f0996598c686906306aa32246518d6d18dd418e2af8bc317562f6c6b6c545093e418a686c55f208240fc2a28d6d093e3432916c6d31b5d43a62d994bea08743b4a504daf8e5250ca280c319077e227c43b930b22ce06e439c82ef021a14025c0c6ef067523feb3188ff16a648ac48488a5170235a46d3c615215616c49194b81970235a6b038ca697b3157ca998d729703185446e90ab0b6243a247fd66326ee18545ec922b1212240c45290ed11fe2e046b483892c6e329a6b4d3770c2a41143cb90ab0b6247749169256970331045fd8b8121560e242d8922c91ff598c30a937717b248ac48190ed1212229447f95991ad21cf43748da70712329c9f48bde9b4f1e748224d698ea218f49ce9043071235cc6d384e70e624c546d748ff8c2a4ddc18c88ff07121e5c82d48ff856e41143cb872b21560c3c88785b111fe05160a2956c97b336c485583890b62157c6b48d708c2b18545ec83732ccd59be1b6966d8e264ffa928d2510ef559a61b694f68c2b2d4cb318b3d0c2a2f62b33d4f717b14ffe3cd876aa6334f7431e8641273a32828a9c7712bf930e68a990c497b32f6457147e78d6a1f9a5ecd3ff296e2f641bc931897b34ffc98c966309ea0e04b34966721ea2f643b48713170230e4113932118792f6635c8bdb17b259aea2c891119bd59a69ff8b3d2cc6108411083550d5e4fdc5a7528b8b324a2ab33d3ff0ee21e6a98cd3ff2cce0d4498c94b706ea2ac298cc3812cc62cf421082210d5e4e1c36486c50ee24c645a68b0d0b3242b41f68b2eaccf1dc43cb905b2ccb0d5c5a953ffa7fe2d52b31c4ef15f1597e44d90c4a9933d4485184f921014ddea649376acbb1adcb1ec79b0ed956b62cd920aa60323a48ac93008de31d1c37851338d4644caa85c3d521593b0e155874b063e1c7c2a284d72b3223cc473879b1d85528ea5188f0a8cf166495c498d8f2e157c6b98c41194e135c2a2871f063e1d2c1558ec3131913b612384ed0b0913bea3395bf09dd519eb1e9467296f2b8c27a8acaa8cf58c4277c4ef2b5a48cc5a98acb11e61eac9cf8b4ea7a305bc99e53859ada35c45e186c12bf544eea338b2e94cb1b0434f929a8cf74f4448144ef8cf6139c218873109de436c86a857f02b205bc2c48a650e3657f43bd8915219a598c3cd913b2a1658c4b2e93852cbd44ee21886bb2aba02bc957913b0822134402f82a5044e09ac8bd8375296e0f1c0e6945aacc713bc398867b09ce10c4532871b21b605bc2bf96632c62328c27a8c3ca70b13d49c256638b1205bcafe877b122a1eac86681591b5623dc65155fdac0e2b8aa85c77b122a43343d5950b0eba4b2c652550b97ba2e441ab883094cb436c0b78ca72c0e36b43cd8a651b621adcb18876d2506542c6204a6594ca436c0b6816914d245240b78ca702b21d4434f835725261d6415482ab1216240c3878c4123ee43b438a88cb1b422f7cafe93d89a171aa4308467b8cf656fc685565f8d6e4a0c3b68c9f06f6414c5c8565d8d6e4a0c3b68c3906f64f2c14d8b80aa1736841bd905317bd19eea85963d2cba2b8a27ac3810e361d1c18f82ab06a619ec27a96579066595ab2ec3810e361d1c59e84d915960aac1a986f18cf61bc447491c32caf245ca09555ba2ca556c48a5385a5962e0233dc67b270958f62778b54ac6f52845ef550bac62342e2778b4f2b5a58dc57182bf0f2e0e0c99e94f702b20d448368b530d3e1d6c48589091206229c45291791a16542c38d95711699542e6c48da72a164c3c1f69600ac6f58645a996070d3e58bc5aa55ad969e56b4277960716aa2d4c38d86c10d3e0d5c94d562f8e36587e360929aac330d5c1a98c3ea6332d5459e931916a5581e1c08b54ac032d5459e859b161957ee3568363253556b6b258ae2ab431054a3755899f7e40e41ce9014a9930d5c1aa8bdc89df13bca07943b29920e1457154c98d6e1cac21891cf22762b8c15f91b12b4113bea078431299250ec94086b70e9e1b4c85593130b6644ec5659233129a2ac4155835311e613bc11090cd2b1156861b99156ab1f10c49405559991231bc8498ca0aa9b42ac2d99544aa67151482a55178e9e1b4c29755098b66447aa64d63128771e7446e53c98d6e4f22a07c77127ff061c46e53c986e61db29b8d283079d43a639585890f0e2cbc26b871f21d14d665e18b8124ae135c38f9370a4d322949195257978647045c0523395964704597522d8abe528482085451859477664491c117f535a62a29040947328e45e195fb1ad143a645288830a8a43a2277c43121b6091c276c4ed09de580434c513b80da019c2689358a1d3566418c93c90a2942ce3ae87570d562e7a80ec2b906d607420e5c42d08bd059e1ba82b90456545c45c81cb02cd3bae20883d29d031d5c95e86ab19cd30ce62f8c9f18560efcb2b4c2b994a4af464f48fda0ce0e5480648af8b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3a6d5c5f525e24af26d3d34b1211367e2b4853a9b37027c2254d818862549c6b9c6f90afd35c60a495349ad748ac89591469ad308bc9f34d1b84420d744c691bd06753466324941527b134563a288e711d224544848bfa99d7190c3164ce98d921dda66fc71b11a533563609208994b1d243bb891726022452651c5ff0cbe3b52650d1ff2429327e26b962699130aac11081c3068231bea3d82dc98bf192434e871b1232245c61d91f7114a0b2e30682cb0e7930fe47488970ae130f627e91990ae130ee32485f50e361d1c48c891723ee2294a2488e8986704ac0174c2da1da22d23b4c71306f21da2615d5f12c7520961ae88252499306615586f0981707ac1874bfba6e61d5a5eed0b521da504a19fc677067d2f660b6843d0b0d2f463468bab83d6568a5c8c64111bd2e0698f929f28491a3e347917a8c631b143184b2f8b322cba5a6d1590f564b54ac24a39a44e482a51bc6491b3527de38f854509ae220c4528513254643624c6c35d2499232e15592f1278d20c634e86808e03109492d461583aa5674acf450181b202fa1d7c701181506de0db83af0c2a0afc277c16f24d50ebe2808831194a13bc62f88cb075e06dc8ee88f923ee328c66f89f6906313bc2808c5f11960ebc915927123b9140651b88cb0abe140441884f51d8635ca418c1b7259a1ae41d78615188230b438d84d70a8a1d441138d81183216748a389171106144c1ea83d9215a30ea280ca370a02232c1d7898d2c320e0427a8830946f232ca1d81b7259a1ae430a8751044e1b4c6c09313087655345978b4d169e424c58649f7aa76327a465c3af11962fec18f84ef18be18540db8751044e48cc4fb922b194a1ae49668d8118de28dc3cd8ca321ea583464f4a37919618540db84ef18be48cc1d78bfb063e27dc915837b194927de653871b1212240c45290b50e7a18f49ce8ca12bfa4592465c3af036e495c465835111fe5862465d2572bfa495c46581b706f627da4fcc2c12b5d27de0db88ff8d7258f2465d2570a020ebc41884f516a920c661f8c41187a1aacb174501875e13bc67684f518150ebe0db827f036e18545e883ae878b0e0441843af93f206dc30a875109de140447f83af119627dc6528db1070228da1d7c375056e0ebc92992dd25ee57b43978329078a199a47fc9f92bfa18543a8873109ce4c542808b4b11fe0d5c6d88a37aaaa36aa47fcca32aaa329a280c1b706ea27e43cb82390c2a1d4427788ff0abe2f646b49055070215146b88cd5146e1d6c355916b121235ac3978501147123fe0db837513f218543a884e70e624c542778b810e62185427387972bfa41145a583bf2096534c9fc83d3082614ec17f88fe970333b46738ceb18be1c6c352838125361b0467449f9836e09fca1d49f789de0d5c64484d70a8a30ca280c8a50a02566459748ffa0aa417c39c90209197327c1ab8d9e8e0330f424f8c1889db1ca438742ed8ef2204a0dbc70111fe06dc1bc8373296d0bae3cd9282836f23fc30a82ed036e13b447f836b05d605645a995fd0abe1e5c47f835109de232c38d90a30a8a4e12465cca717be594c412d1bd11950bae5a982eb09da23fc1b595fd036e185427790b3120642d438093352c8a44ea380c4ed16a90bae5a984ed0b1223fc1b595fd09de42cc48190b505d506de47f8615036e0bb69e8837c85d74cd45aa41b78e62185427384ed11fe1d441b582b7262a1c042bf8691086e10ec21e870f05d60bb40b481b685db23fc30a8751056e1cc427387010afe1a4438782eb05da10f421d8437262a0dac27691cf036f13bcafe8b531d0220944818bdf216a06da412d5fd0eba240c85a8b55036f1c6c89a86c913ee27e40db802e8e03185427387510e624c5447f836b09da16242d795fd11fe0d442778b910e0220946758b8119492096277875d0d5a242c481890f23ee218485a87af266a0e7c6768da11a360efc308841f10492e465cf8bdd17be1aac991470189de1c043ae8c2b19d62e066d88d19044229763578d148e0313bc4858909120647dc43b90b521da4cd46538ced1b4208845c0940689db1854276816f11fe0dcc1c3933b0da61c043ce878a904b091422644eda4ae4c2c2768b91178615143a584ef173e157c30a90ab0b664d645ed84cb1756127c75944ed89da42aa2bdc411091d13b630a88ff26160df439587510da623741c48765104a1c342be857b236213b40338069033e575a412d257261618542d988ff06fa237493488db0eca1d8c1c486d30e560d442778a5d05520b0498c8af90d5e369c479882515960c7c16c933703860a6c8c68d12a63323fc1a886150ea213bcac095bb2b3a534c21d95a5215a161410e815924d220cc1a09559194529763a891b10e1e1804301824714ba516a468d0cd2c8e23423c6c79d0f194c2e47f83792875495e30a92338b6242aa8e7c12b0215454e34b858491ff53dc47f506382de434a686c3ed21dd23fe8318b911a1a23fc38d877128ba4ffc64f871326322fea831c8ff09ea2b2c47f8d0d0ee259b26d7c03d00760bda68ac6c9083e4e1a686c8ff26ee1dc43cb8d0d1ad213bc62f8ca52456240c85a8b910d5e1c6c8a994591a2935a62af95331911343647f93770c2a13bc1c084f51ad21c6c9bb8d0d173e2f745ed86ab2c3d343657c86af1a1935a63b887970e36157ca9993849a1b) (ReplayFast.packedGroup 6 0x1c04b4183c3036e169c2d585890de60ccc3658fab2cee1c544558d65192a29344fb890924561d743ab8ce1179e1a6c0b348ab8e020f0c0db96830b5a16ac2c486f306661b2c7d596770e2a13643ed8c8b1476343ca1e869b0d562f140b38cd68fb71bcc92d89f70cde24243ab4701878606dcb4185ad0b4e16ac2c483330d9659dc38a86f30fb62c3c3808b308fb71bcc6b289f712120d5c3ad43c3ad061c541e187db115616cc59f48ab8fb60f0cb3b83332d061c5459f85890a9a1b2c37985b116622c3c4fb921b115a242457d85cb0eba126c9698ab28fb742acb4143c38a9a0cccb4186cb2cee1c54455881f0786499c45784ef8df21bcc48343c389de59dc38a87db06665a0c455881f0a9a1b2cb3b871505921be4379890322f21f5c1e1858b120f2cc458783ed244e0c2c31d48ab8a9a59dc1648589288e22ac1e1c90322f20f0a455c7152cee13bc3edd2bb0eb513beb3b84ef12061d5c34d875d24561bcc19996830d963eac38a894f15f6059c55944efad061bcc2778589261913be8bc854d2cee5a0c38a84ef0fb646fc2e688ab0f561d749f68bce8fb71534b3b871505922cfc1e1c4d92496241c98790c50ae222ac48484290b9621dc27d84fd07fa03b409c87db078513beb3b86f306665a0c36587152c5227dc48484eeac531c5459885b11b1513be915875d09dd44867f791212455515637d86f32c514b46998945521594aee1ab8ae489df1bec37c84eea08b0124023863097430e5c36e44ef89de4b445d04d8b8df61be41b5816f069a1a5c2c348f7a4e248aa199c3332cf206dc47b802b11b923deb41833386660e0c1bf871516ae4594336c91515ca1eacb3b83570eb659da199d67b06661c549a28ae486671c54199866d2cee24543d5898d0ee21c5438988f7179e0dd43ca8357208923deb3b89150f56433437c8d8b11ee436a6c5d677122a1eac915871515f519b638d86f922ca44d43bd8d8b0d9216249128d1c86671c6cb3b87150cda4aec199891522ca2d5a95dd6770e2a2d5c572916b25761ab4559567ba68a1c541c08ae4acf359e4b3d96812d071c545af5681acee1c7438a86c52c9659fe572967d87020d5c89a927fa2561d6a46fc71d24fe237ab3dc71516ad59e62e08713287550d638e869f0c8650d2a15c69f257e50ac3ab48cd8d92166c3bb44cf8b32133c46648f782b223dab3bc7130e2a2d72b3ad45709254de638d937919bd59ce6a88d5d0c82355a667d2fd199d59c63248b26accf1c4c59456638ee200aab29c6430c7e36eab23c2410899317e62f8cdeac8340548e68fdcac6f4314a009340a557153438d92aaac5f1b442475627886e16cc2bf561fa2724ca43bd889b0dce49a2071c0e3054d526e20c949aac330c7c39e56138b261c8c46953a9894a1a7c2e589050ead479638d8776a01f163c95c50098d3e479486c47e18fc220349d44f3ba01e3cec27c9008a54b49b432092a4ac1b037c1535607a2ce0efc62755fd89b213eaaf6c02b036d57ae5e5941717ad578e0158796abaf00443f7815ea59308c496451f5aace47c495e45978b2e47d2ae0c4210d0156ee89781b10c69328e2fe8ca2aa9b48ccaa655618d66578a860c58f2181003e1fc800e8c631c8431853138e9a4c4aa24c2c12ac14c6e354931aa3670dc48d948eb86e605bc1a686fb289223aa92fc03524bd4806354931b038648029ebc6a90c824c6c9eb926cab5f04e43dc55a586a630a2a3dc6a728f554f635c953ca7eb1c9c9fa559f88621adc6b9556d89361182a18c0772861556632186411889446e1bc911aa4f749ec22655338092011428b4c9f90ee229464f5413a8264af2a8ac6b12add2f9e389837917cd51ee1df947a8d1f57ac3a8868e8f631ec419d55098c8249549eb9196a8271904a0954b78f3e46c2a3dc49d2a295126343876ea867229ca11540b8c925084a059422a86301bc266484f8d7e190c42751cba396225aa11c6c3094a1b6aa0ac6bf0db5504e9389196a80f02bc13351cb8d621c442a68877114a472a9f4c3b50c7a49029f3cb650c862daa427d431232d1f6e42787db0225472e8e59196a69f03ac9a7518d8d4246329c2c6c3094a584a948c35725221d6a0d5c1590355489e3969226a6ef0d4c16c537387560f329acc4a50dbd4d2e25686a10dbd4cde36086daa6334c7c598452f8ea217fc367852ea6171274a114bfb91e623c43d590b517f547b609b91eca2371c4c3b5480790e2201a258c74b04421a8c34044ab895612c488d5303a6423092980c8a52cad330625284ad1981301e2568c06a5e316548b9504b8e9a412a96ac6a70c1935260db8d48a547151c2e5529f8d2e0a32934c58f23a9495e32188f4a4a74a0c62252398a9a06da863c595218d489e1f6853ea4131b2460d51dd8d92166c3bf45838b02160c37c9238a39f0b9c0c851b18dba1b6ca94873aa33303ec74251558d8242ce3648b12a15f16a49814d9b95b64c7c57341ab8356063424d8d9aa1271cec36d85412c812d36056843308c10f1e3599155005e0f1c22d43338f562d34199875aa0ab4e0c94d466d89b219b2177c10d05dd412e36a93129ae735cc3b34ec3a2564af222cc5b3086e1164a844d15a3160cea33dc49f213519b668a866d0ce619ec3ab4eb38df21a1c2c2468f8d1e42ba6cbcd970c753a0634193af08c610442684db18b12)) (q (ReplayFast.packedGroup 6 0x1cf41c89458974347c491549cf91f2424a4e5c6492c1d1ffe9b2916507aa245c29a88a525391ea605d84908ca31c4c59482410e36059c352865106ae0e043ff929a8ca31ea432887ff8d822c923d4c24103f2059c1bf877515ba46fca7b864106a20ccc907465182ce1a94120871b25365554592462d914e2e822bcc251019a09322a7c65103fe559a254d17925510f5e38d90c083f3403c1eb84d9095207e4120871b02ce1c4c2a789cf139632e466f869d0d8219247618c3b26f2246448b89150aa247dc45388a522b24f64306930f0ae20eec0ff81a7011603dca5b454f8af2403c1eb891522b2153c987457989521c4c6d4454f82b24b0a1ebc4a903f21c4c57684a90e262d1c37c83d6895307e437c84a90af218b412081670d4a1c6c2a7837f260918b61eb8ae68c1f0f9c247457984821c6c0b386a5260a12a480782410e364ae41bf8b410a9f46bc9868916895312a480782410e364ae40fc84ef15c112a612081670d4a07e46d2900f036e1c6c27793050e361bec37c837f2ae255044788adb216a33a21ebc16f22a6498a0fcc2410e36059c92d8d8507ae090438d900f0e2636940db9267110607e485683d5250a227c0b3939d0c7a1c54a2b81f10c4222941c082c90df64cd439e873b122a0c6419191592c6a2ce429884a90c1e36fc7f181e70ffe4d82254c4f3168e4aec2b843d784821c6c80786f90e2636940db9267110607e485683d5250a227c0b3939d0c7a459c0f888a507021bec99a873d0e76245418c8323064a153c866963507ae337429790db24f22f221ebc63d0ee24354a0b8531198e33fc34e934d09521e54306925f1fd507e69948241201e1be43898da5036e499c452871b02ce190439d8541118a2e4493681f90d8a18b41ea90d9208a0e043bd891522b21bcc9aa8b390a6a16a44af8b47162e1364aad842507ae15e415982b102ba1ea29aac3d50e262ce437c86f327c54ca63898b64a61b2294462824102ce1bec3798b912be249b295dd0c5084a2c0c8578b16a4cf0e0448b9334a4b709040b3871306ae0e04aaa8b6aa3f31c4c581500f84821c6c0b39667201e43061ab8d85a41e240c85a8d84a01f2b743898b2902ce4af448190b5235e46fa761c71b19be4d8ca104da5a01e059c76190c1114a3694120871b235e1dec8fc91bf15b947e638d854d28824aaa8dfc4ef164543060b389092579403e6d2871315da403c48b8da9a35e36a2807c2410e262ca46d28aed0e36059c45291970c8236a62778b649b4b090438d81670e26369448b8915114a1eac6d48b29232e18f4320939d16c936a61ab920e9b4b090438d8d8587021dea6b8c381189d35be2a193569acb19fcb234d5da44e0fb495a9355025610d26a5d0b911364ca2696c59b1629313e8bb877b0cee4dba5e7d2271ae24c7a5c0c07300ee067a457c4d9077e13fa403d1c3123a45ca3bec3bf189e4d02120cb2704822d1440385890df24adc5b48b8102ce1a943be8757121647dc5e788070b2622bc58a8167166e2c048ba91671a2f18fc5b1477d8efa2d42457c8070b121be4457857e99c30e04ab448af88622c040b38b81115e2da2403c71316de059c95e8bcf16d21b0448190b522ee2f3c8d7838119c11df65e78b6902ce1df45c08807115e2cdca0b8b00915f1a741df88af2455201e3be9147122a1eac403477d962a1be4aa04241979e059c1208b810d4a1df46ae8da920ee403c8ad8d850e4234b48ba8b608efb2f3c120877d0b1e2d423bec77d179e09045c081670d4a352c8608d3b257a456c4818d09216a46bc8ba8d588efb2f3c1208b8102ce1a9483b8a3925721c843be8d171ade45d46d2477d97022f3c360924b122a4ae4390877d19c32bac2778b628deb1a741df8421218a12b48fc42418e262dbc5e785c102ce0b246b292bd20ee1bd45b4824116011bd68df8ce116d2059c95e90af1216229c37b86f50fa22d8ca0c8ab8a37f2f3c6b28b3720ef1c8ca334d65979e35941bf8381268a320a6b2cbcf19c2357436081670d4a3594668842122d64a246ac91751a7535965e78ce11aba1b040b386a51aca0d8cafd92072afe42bc6ac4d65a6f62ef2687c5f506ba12c4485920e99c32f3c0b3871316de1a948ad8b1499af1b048bb4bcf96e22c9c38983c311b92f1631f88f4920b12943ab890521c12e063898b6e949b18fc83b490781ce1332457d1452ba1201e95e81668483242443b890b10c247dc26c86a50e8a0efca35934122ce4ce427f84fb034a19343258241027a07144038558915b18fca0a48ab89b21634a1e466d8b6619b20b3c71502ce2d6a1e1c02b0f390cce48488a51216231c38e86fb0de618bcaf8873c82cf1c54590967702ce0ccc3ab866b0eb60d4438a871b29ee59fa199c1670e360f0c0db8909114a465c31e939d06651c0637c8b808cdb10dc2c343c386660f0c277c38329ee0b94a2a43c38666059c38d86fb09de16241e189091206229485a877b06fe55c21e1c1670e3659dc277858925720ccc36787150de648ac3368c61192a505c2d28c8b078631c2336d67702ce1c6c33644ef8666059c38d96770e2a13bc572866d87020d5c3ac866b226a1c5433644efa73a18f4367871b0df6242448188a5216a55c486c837f226a1b2427743c3a28e16744fb891682cf0cccb4183c3036e059c01592b0842b103c10a866882cf) (ReplayFast.packedGroup 6 0x1094a9c44b5811e00ba1f3c75110810cce1aa833a85df1bbc33b866b1a290b9637786e706ae0af61c0824fa706415415e87588483001401e803b05e9085628e855e83f3442431d82150c69059e289919b07ba125c08f400582ce07e438983c311ba001211dc3bd0c9e182a0b3c167164907f61ba940682cf093cb33824102ce19240fe86a5000a1c4ca1b823b2cce090412781670c921a9495e890b114e508c583423b84762c6a127c1fd163d08ee3ce922283fb059cb3381fd049e320411d92bc849f599c0b386a506ae1d64592823b800a4d4412096671216229c0b386490d4a08ec36186dd052a45441278005176a0e241138333277a3502127c2412cce08ec23381670d4a1d140fe80050bea10943698add06ae1d6448591f7114e2c9432486c31a1e069436e95670d022aac57982950372087435d826b07124e34147423b800a441458341fda03a00120facfbf0f0e3eea0e2c71f22bd069e18c926c834b1b0c4e5400583f22cac0fc871316e6059c95e81f916da090400286e90dce18bc0fa81670d4a22cc48591f70c160ef4ab380351212229486c887703f21c5438986f3034a1af436183e7038a1e4c0db923905de1d0c127835105ca153c0fe8b67034e0fb498f863b041e19a425f841b212a422425a884c83fb1b0c33b81670d4a07e469584ef28aa31e41bf8d14838b1b0c0fc81a7163242bc5b341a783f22cea0d2c2411216229c45981670d4a069ca1181b70dba1b6c06a91f72ace07f400286e703ea182c1de83b5006a242445290d9120621dc3a281f90bea0b241f3896b0f6a20140d288cf084a2d240b386a511661b6c24d81f915fa071435d95ea838b22cc8a841a583fa08ec0d281c4834f090400286e70c5e22cc48488a521b221dc48588a723ee059c16483e7049e1a9436e86db01aa559c0fe860b077a00d44fb87b710da12dc2a681a687cf15444078742849f07e45468a4b22ea28220d3c6a50dba1b6c06a956703fa182c1de8035233a1ed43ec880522a2071427e800d0225001631781f502ce1a94459890b23ee182c1dd83bd2ace00d41208909114a4364453890313ee1d140fc85f505921cec39e919724721544279854f1b56069c3ff824f22821b6c06a80050ca212dc1f3886d14961eda002d567034e153c01a80050f6a20148a881c487cf12dc1f3886d215e2a343db46518e7615443a2896b0db6035401a91b10f6a1e7c4028427038a08ec46743e7896e28248ed424f921647dc40c890f0f5e059c35288b30c160ef431782411212229439e873b0aa21d142798dab0cee093c18c84f9247215040fa9567037243643ff81f90e261bec1f38d832c6a07c40a287951e610f9e36186bd03f22c640fc86f90de645d421685a909822a3c545848f092a14e4b1083e7017a30ca127c1671166559c0d382410a9e0c6401a86a505921bec379804703be0794405880910021e9c9b083630532093c06583a306fe0c3a317c1f90c5e1afc5b6462f82ce090448488a51166242c8fb86a50e3a182c39d8551077a229c0fc862f0db62db2317c2410e3a22cc48588c70c5e2424452816723ee49b42a7956703f2497c06a914116d907d60b386a51166242c8fb860b077a559c48488a5114e231c4fb81f9048234043288cfb0e3a1afc8a7873b0dba1b6c0fa855101aa497a5c8c71d28250bbe91c81b70d4a1d5c485890923ee21dc4529567232e1d0c0dc86e706320bbc27e4afd8862116a4fbcba122cd237e34b845a916709040b386490fff07e45b647db80562caa380c71f2509194632881f91609194657991f90ca2059c352824121561b2c2c48a390fb62bc42da8af48ca31bcc0b3824123f24af44848af721561b2c2c485b113ee2bd20fcc70103f2162438988b30ca2362c576465191660904380865103f2162438d81670e261be41c087ff11be2c5c3649135256e246458191f71721237e1c08afd0fff22cc12087010ca207e40b387130df22d943ff88de95fb07e42c486f90e021c4c45990d516722bf495b8b0291670904380865103f2162438d81670df21a94459838106ae331c9039569241e1b240ac890b0b0e47dc218843715e22c445c8d2f522cd22ce38081f90b121be495b824102ce07e42c486510e024af448591f7172249548b3863d273a22ca5c8c70103f216246c58ad895fb19440b3824109ae151497a923091ab190446a48df8b12237c32091651232245c8fb88a524aa436495b8af491bf16245b28b330a8a32e495b8afc9167362c57347ff83f2162412081670c821ffa380c167048222cc95e8903216a30ec5c8916516c20904459816711be30ec0fc8599166a059c12088df11661c6c95e8c3b121222940fc859b0b121c045894b9184821c6c4598167257a242445286fb06fe55c40b3824111664af4484837f261a30ec5b048b3848207e446f85990b3616240b387130df61bcc58b8965167245d45b286410ffe0dfc1c08aed29ee0b94887830f03be07a445947ff8e361be437987fe91bf1c4c5a38167048230ec5a148b382ce19441208b91118622cc92a87ab03f2163c0db85990b36162438986f90de6237c2a092bd162e25845818b390daa5754094853501760f8c03d4cdd86ae0e049034cc786ae0e0494d4cb9877e48ac94b924491bf190446f4c3b8d4a192495e8bc98d821c6c48589091206229c45290b50dba))) (q (q (ReplayFast.packedGroup 6 0x2bc0c18be11c4e3a3c1a687a1097234a4573835d175d1e866918bad06ba31c225cc405019218fc3d084b89d4f17f4a2b8ea6a61b3a8c9869354a6af05fc98253558c5e3ada994c62f1c794c36720930d1d454c3e75f850b1c3d4c3634883d50d1602cc24d8493260a1a44349870b0bfa180c37b817517c2060c0bf834d1d2e385497f92af26fe17f430181db1caa0b5c60ecbf3183a0d745bc53058d2217f4342860121f94bfe2fe860107a14ba62fe9456a577177c75e52a99d8e3aac2888e1ea53b3ae42358eac896b013408084b4a50b11bc2388ea6a4f31f2c05152678dfa1c24931c04d00a214ea2a7c06300ca153a92fd24516a1496e02592fe8acf053c20b8566a48b17f42ff8d9ca3f303e48a440fb809603ea3bfc5ff0c021dfa8f2d1e12925476e2ab92390ab112d63018601007212d28ecc0c51dd146fe16b8112a3631a44342826108b6035a8cec0c329a93a3606787b29cfb1c2c37b918b05e6524273dce7d1d1a39ea8cdc6410c7e2da25e4c595179144fe36e913f07dd03ee01d86030c02025407d802ea2bf17f4300963107a1456e8ad8e3a9097212c20384051d69212e4258ec0a2b738c43158e44a2a701dca3750dd8d4a53ec95e4ea19d42182472950958bc215a2794c2471c893ac66dc915b18a90ece349870b076530b698d8c2d29413a9620d953500ea153a74dc2190a9d3a2e1a98cbe9cdb0d841ab8c049cd3106c2a74e61a6b62fbc1aa8cbe9c9339d472a82451bc538e672486091cc11c0e5f6864117d118be208946e876705ac1a642479c7238ba0f4c6910d0a18ba04ec6030c02091a038c70321ba17f41d9802b1aaa39a486e870307661e54966802b03d201c418c85ff0d3a02746ad86bf0e3a5032734d0dd0e060ecc0158d609cb70aac1ad82d898a30aac3fd47038f361c0a5f0c6850dee060c3b747038bfa17fc32f870321b901c62fe85ff0cbe437403883b3994607a62ff83b2813b0a6c5df40718f3600ac34290dd00e202740f486f70ede17f42ff83791e51091ea2d824694bf297c72247038bfe3b541d9c3b307e3192431f8dc4876717f42ff83b283d317f42ff87951daa396c0f48ea50c120ecead58dbc83d351bc208807300f23af415386d91cf102762ff92cd0f2a425476a40718dfa1c2c38185fd0bfe180c37b807103b20be40ed807906264b3404e812b07661e545f0409d8c0617f403881db007a522c8a480ab007a522c8a486030bfa01c40ed92cd05f2076403c94910bfe18040f4809d0f2a02f41f88be19daa3a2c7348eb118a20c7c315950c83d302540f44071807a522c38585fd0c061bdc5f082f300e208449af81d7259a38d407c8209013a05cc3ca915e9c6b1bf43858e6c84131bf4385827b04f20c3a038c70b0dee2f8417986930bfa1a14301807103ae09b40bf8e3480e31c2c37b8be105e64f3c08c803d0dfa01e4031807104120c4c74d8e359cd638dc71a83971c653a6e8a485ff0c0205cc0bf809d033e04b405e83f11d361bf438485df0bca14d274dce9b1d160e5c73c4be1a1ba17f42ff915323160dd476a8e7905362f828c5c5fd0c06097410881d6a2bf3a6c74583991c8d456e0e18bea9cdb39b49c447b184420aac1ce83930f6248528a9c3790f29453e15582210386485490682d8a25339543048ea2a2131a442fe86850c02104487ec46107a143762fe8db90bfe370432f8b690c823b2a860c101295142762fe85ff0cbd07a6345869303d20a32844d287082e134262bd08916a1314662b8c490c82314284acb7116da423e3218b66a11306dc6a65055882e4762807c69f22b53fae8d7914d0c613f8e0db8b509e833efc84d85c7214d3cc67df90a30b92426a794cc291ab62efc6af95b11aa93c8601681ef07e136fe4bf8a7520fe29aa506c1b7141936a638d858f247212a4a224da7a4721cfa6d2cda70eb1362e4fc90dc9b0b1aac32194292455360e37986f91865352684b8f2508d6422a6a0cf2108e24212695d09d211e11ac7944d1589ce4ada687c72909ce30ca407c437101d33fe368842d093133ee8d78ae699d30194030856699731c7487e4c798d9247925e4c6a5235e18fca198918976b1b2c3938faa881b103420b848e8c5b1a7c360871b176a18b41c5838d281918b65da869f0d821c6ca2c95510c5a24625dac69f17921d6257ec71d2a1122ce57488b315fa2e2c5da4c33809a014429f4a01940628040174bb596da2d3c2ca906316252bf64598b6d15fa2e8659a8593169d2bf64598ae902de2db4b028b350b3a2c4a545c4c108c9292e39882c10e1d22ce5748387116528260b79604939735245b448b395d216248c8489d80562c9205bc07d016d21b602894e4909b2d142c78b7090831e6ca9e4831a0923d0427c90508d5f0e04a5046958d8a08843578694905f51243098634901f1b4424c480b89be5762400c42d26f91ffe2ca8b148f13209cb2b477f88160fca3afc2ab1a2913ce39284f28e2b1d44b2785868e27135c39186f08ddb1c843bf46eb8dfe15f43c446e583de54da332c4d911d119462fa88308c771a8cabe462f815a118a2a8d18b0681113e37586e50dda1d7a224c44f0cde11222a7c5ff0bfa199228ec22106ba0e0441743ef8d3e1d621d8c89b123622748e18d70858b18ec31a83b107dd08d61628235069d13ce363912889df1d9497486dc897f) (ReplayFast.packedGroup 6 0x311c1da91b11d2209ec1c78e9c800303140008dfc81ff11fc02940018002012c25a8039011a452407480ff0242387a093c2d7269d03fe1ae808d23550006046835d000246aa029c5ff0c025372000c62f009600e4046914901d20d7413c87e50c0617f49af805300ae016c02c80b3006e1bf434585f308ce120c23f87f1024e3abc7108e671c5a39646e583a702d609ec0d18e170f1e3a7c03887730eea1c5408987d30fb221443f4879f10060f6c0458089000214342cc868101fe0cd43fe47159c2e180c2fe935f1cb20b5c74388b71d31049e301835d0bfa4d7c3f2862f08ce120c23f87f10e161bdc37e87090e2a09e402c80b3076a1a2c70f827b0f1e01c40938e391d42530c31588591022079a093c47f0906012c01c808d22921bf438485fd167e16642c78b31169614d409384c120aa0a8c06b47f186ba09e405985fd0bfe399472b8ead1da618243158b568fcb106474d47a1874e0f6a317c08d009600e48a487090e160474085862f01d2015c08f462f86ba09ec0c282790c0617f49af80590fca2044317838f1ca2539c72f462f9cba539c72744bda4ba047a090c11d00ae016c0598467090611fc9548eab02420e9c3f1885507b50d760688e7486070fec85840b39d4654fc059421ba9da1eca0dfc21b180505ae02691f881673a8c2fe860129b23a8c31780b281f305040998e1c816702cc75194711096314c5d7816b188e0c0c07c8dfb1be231340a080350402017442d8df918a60d742fe860128de01cc20483d1087e12f425b82a7037d03e60598ea3007e17f434286030c021e840a08e130266387407c804d005e2d341e847a1860602cc7518c53175e05ac1ae8c47109651c460e87a104020814725946f00e60a9a3d0cea318a62ebc3d08043016651c43fb47a1806a2e0462581791c450c0e059816b188e3a8ca388dff1d8205040cc87f10f9251bc05c84090f4106fe36c8df308d639ba0b5c1bf016651c40b58b50850b4c3c755416b81663a8c14281930dfa1a442fe86850c0217ac0b58071111a43f20b5cea318a605aca3780770fea06fc2ff83031b8602cc0df81930bd60c0c2c48ea3007e012c04e85fd0bfe36cc6ca8d590d4a28e483b8d270b5235fa181c0b3032617ac2c481bf1d46012c01f809d0bfa46bc48a87ab0606283c5098d8f2496354a509cea30096314c5d7803f0e1617f434286010dee483c1a883b326b60bdc1e88117169a4522507c16b1d46314ca3780770fea06fc5b7430386ba3a8a0dfc0b302d63a8c974828528de01dc6298baf28e21a442fe860107a24abc6598303037d22363c395f527191fd68af832c86071a1419693990413598c3ca41bf8bfa02cc2ff8209143228545dc8d4f037e4bf46ab41bf90963b0475d8e590282034c3fa81bf0f6d08262fe8319109602cc2ff8bbb1426283c6a892fd1d823aec0a080d30fea22343db855723fa0c0c1044bbba54a1aa434e8bba99673f8c58f4285a8e2064c2f88b51248a3b520b5cea318a62ebc0599471032605ac14285f11d8a2d42629c07928dd2ebe34885fd0c0618040eb92af07a105ae0598c47175e212ca388ea302d637fc6fa8df1040e00d43fb8c4d80924ba46fb416b816605ac5d7c141027e39fa0b5c16b0166311c42594711d461a442fe86850c0230745d7817921f9312e01a80311ba9307662580b2975f010c7168e251c46081c01a87f682d702cc623884b28e23a8c34885fd0d0a180c97f8e1308c24abca37945700ca01e40eb8dfd0086312c6268e2b17021c2c37b82f50d0a3a8c97f8b4d007e45240748691255e11840598c4702d605f43b78c1d28a62eba626ce0b02fa3812625c2b51dd1311e06994a4983b1ecc8fe8e7b04ee39aa5d7c6910d16124c6f68e0f1c1a38442358c1c970300cc01a8e08850b02cc751803f0d2217f4301804b28de01e414292ff22124abc0eb8baf2182064c0c586930e162e041a78373070e1e525c0cecb0e161bdc17a85fd0bfe2e046238ccf1649311ea3881930be617f42ff8fe30bd616249c685a90b5a01c43a38da316d2314c36084d70e461ddc48b88e9055632ca5d7c04b1d4600fc34292ff169a452438586f70c0617f4a3780790d224abc0eb82f522121c24085817d1c162e0476542859d461a442fe86850c020f4423092af030a311c88e8285223a4e22142c6fd0e160a1418842099d8252ac75740b39d4608247208baf0165311e38585fd0c061bdc178946f00f2075a5d7c0d90d161a442fe915328de515c2089109271a538c2474bad98a635f432186411aed2e062ff8c471702466c3248c4a816702cc6fe44c79c5e03a470387090e163864085817d277638dc3e991be86bb1a4495792fe841302cc7238ea32a7e3a8cad08ea306ba3804a3784c729063b145b48ebd1daa1b641048e78970317fc6268c46898f51bc03c86910e1617f434286030c021bdc1e88461255e075c87d435d8c5e3a8a059cea30d221c2c2fe86850bfe180c30086f70166119c88b835d28de0f44a6c953f00f210443d09285253a2e042ef84c726ae4abc0c181d705ee520c7628e0b196d2e067518b8128dd1e8675d846b1d5d12e623385952c010d762ff8467222e38ec235932881673a8c2fe930d0166515c71d40b39d4618bc75185fd0c02536475380b30d161a44349870b0bfa17fc97484931d5e4c1497f843f02ea)) (q (ReplayFast.packedGroup 6 0x1f603e80c324f253520d3c03d007e1acc0d344c7a6360d6465041a78cce186a093ca3f147627d421f803f099a198c521849f14990486093807b0b1242aca63812112d21d1c0d38437127a435409689430b261c8c26b894b098e24cc288894f077e14249ce85570c7a24948b382b7048247dc4ad831911f215143a04509929e250c00c803f07e6254c4ab86630a11155e2fa872f273a07c431e9167116a1fec15482ab062e0e0c496451192861b541ae89610a22254c9ce863d12b623dc86c451186ba258400c86210d8a0fcc247849b12ae36144ad450da47250d20d3c937127a16744a184e70b12069c4b0857f0d220f9c49295bf125a13d44ad41a78b2a252c2ce8943171616544a5859d1286505c499892d283a05648b6869107ce24941c082ab0d56069a1f3c731000a0adc1f345098c7e41c42888f64898f00e401f8a8a896b0efc86441a786b64a4a090c1a70b1242ac093807b128e048401c803f12d225842c7859b129624dc25a892d267a056449e9121151624ca25ad17512a61b14390967d12c1069e2c490ab024e01ec4a3812112d2166c49b812700f656fc4a3858922ea1cc43a690ab12d224f44a9892d09b217dc39081a7124a0aacac68915070245921aec7112a29069e204835107020d740d3449786f2102223ec37b07b5102600282b71b5d0f6e11386b92929069e39091650de2245c15482ab114a249498a824112b6069c4a7435d8e1a090418c895b22ca245c452963b12ad0d361a98c18824f1624855812712d10bde027804d0e1a1bfc18b428b809e012c34b868d0525049e093828b128a167449c428b80a201342c487310a7e139c123c9390b362522093c051215a013c025804d0b121b548778437085a54748f3868705260a541bf81270e6214fc6c192b328a225644ae93cb12a1049e4a28599129104864b489470b32250a085c40926e5010e018804328f903fe39591d081f7417caa7902080b7542c57340598d4e4ff2006c00d1c3d015e38d8bfb0e79014e23e8052801b0034000805702fe390202bc00d0002015c0ba8e4080af015c0008e4080af1c24385810b00b2003402b85fd0c06054c0c1805b0192031c75b85e3082e15842818e7526be385474b81271ca9016e02d8dfc80b303ec07f8dfd0e16003407d80ff048e0a2c0c187090d22161437b86030bfa4d7c87d8be101923adc75f8603001a17f49af809f02421dfc3f28e1501660ed42fe84f900b23abc7478e531d42523202cc0eb0a160162145c00100ae02cc71f8e071bde13e407580c9022a38f43e981210efe1f749ca8e3a848f180c2fe935f01660ed437b80010e1605d40be8e3f1c0e38bc6f78e3705ee13e416b80c9184a38f43f28f2881ff180c00685fd26be000402b87090e16016c0858175098d03ee38486f7001a027c000870b0d0a03ec7198e3f1c0e031c06a80eb1bde38f407f805b024238ec08581690a1605f43b7805881f7003434887090e1605d45f085850216016c07d828b1bf6142c123428b8a0603240638e711ce61dfc2858e6e81f703ec12380c71ce9091e6f98df7069a4e9a07dc709001a027c37e83d50a7639d40638ded01d637ec06a805880b700e4301860124b5016602b80b30bfa13e49d58d351a7a34c43538757228a0a2a006cde3019a39d471a80fb1bc6030c00080c1001a09e487c8dee801b38d41ae87e5048e04843bf80fb0002015c02d8059018202cc1ed90f91c7e38c48ad8e3b074e142c1ef94e110b20034a5d43db9c6a03ec00080c121f23862090c6fd0e12048429d435d81f6378c06680cf0002030471e8e7121f238d2123cde3019e091c0008e3d02a6033473880fb2389091e06080fb1e26105c07d8de3019a030c00080c11bde38cc123848309a1091e07f80010fca09e48ad8e451c76012c70c8417018202cc1da86fd0e1217f42ff8e430a7e14446ba8a3f048e475c1088e7d029e415207dcde3000203ec1ae85e31c810d7606780011c7a179475e40fb9bc6033c00086fd0e1203ec29d85390b52014c95d8e3c81f7378c07d835d092e3afc1ed8e1e892f02cc1da83f58d221a1423143db8b820334061800100ae016c05985fd0bfe0f6c6f78e331c761f9413c83a70a16456c1ef8cd91aea21441df88890aad0f6e2f38ece86bb378c0678eb681f717046f180c3019e016c05983b50d221a142ff86010efe535c1fa845f1c3637e475a8ebb09163ae4284835d1c5203ec70884f91a6d0d7628480b30bfa03cc8f68b31077e2bd21a6c77f0243102ca3b400180b602cc06580c506ba00046ef8dcd0fca09e46f38dd701fe37741d3862b0242374425a8dd301e60d341ed83df092e51e21edc0ff1bba140c288850b1bca37842ea8566869b000406581211ba2016c6ef80c51b9a0d7413c8dd70fca379c07f8ddd0c560d3405983a7009603046e783db0a16378420b91d71c6912d605980ff1bba0e9c07d95211b9e379428883dba9be1f02090c0cb00020d746ef87e51bce03146e682791bae03fc6ee862b069a012c8608120869b02cc2fe85ff007a0f6c53541218002032c1ae80c51b9a09e46eb8ddf0fca379c07f8ddd0c561a4c38585ff1ba604846ec834d15ce0cc413d8dda87b718246ea41218002032c1ae80c51b9a09e46eb8ddf0fca379c07f8ddd0c5602cc8c58dd50c1217f42ff8b568003034c000835d0166) (q (ReplayFast.packedGroup 6 0x190c9ce8980807b260c01cc0390032256c035806d024e00f435d86b513c629c433489f70c82200a01ec12700261dc400c87550f2a089c01c895b0e361d1c034806700d601b4a4a8351007a29c4334920f120642d4090939d235e29fa01ec069007600f401f806b0c364b7431e832d13560c7c79f873d1d1240ac7e782cf0ac1049e11380130032256c034806700d601b4360869f024e52541a881210cf9049e009801912b601ac03686b50cd230ec009801912b618b4321939d14d500e64ad8019002600f401f897b143e18b431e8649255a284200cc241092e049c00c8241092e0ddc01c835d08120dc44bd897f08fa09044c1447d802601a4033806b00da048462f4409892e0d7400c824106ee00e4204847d12e9102600984f50aae284201cc35d002600e401e89a512e2264c11386bb04d60dc44d5829509ee26421bbc49706ba0904204836d06ee25d4425897e892f090400c8013007200f401f8a9713da2624113944d0d7609ac5488295092e26c496e836914f6273427bc3812795125e27b80128483004c24b8a97145601a4033803b007201ac036878f139a13d41aa8381024226c499a82b7122a247412090cd0f5e0c6496583a102b226823c7c4970f1e26c41b584088f1f004c24b84f7952e28ac3b88069007600fc03582c9063e0cb43ca8f3f205613dc744831f00261c6c3a3803d09f242ec47988e7059e3f3224bc0190ffa125c03580690fea0b2419681c3007a0c7c7e644978fea070c009835f092e1e3c1c0954916d11fd63fa89e92c6226ba3fac7f508122164a7b899090b3004c38d806900ce00ec01c806b00da0e04090877b122a43349658159031d1fd6009871b00d2019c035806d10b2264c1b689b50702048415b877b0482245c18c88a50e7a49b43fa485990b258c41b9899090b31aa42fa82211096004c35b871b0e8e01a40338039007e01ac036838102421dec2318919083a10b434086c91329212e15b82410632004c1c0806b00d2019c036812100261c6c3bd9553122e229439e926d0c7a200e9ce8a7e8ffb0d7400c89db0ffa58c44d247fd86ba29d40098a1109ea56fc4df47f58c7a4e744ef4497807a3f4200cc9610032125c512455780261c6c035806900ce01b409083db07021dec48b88a50e7a49b431e8556892f0d74508801308fa56fc24b897b1372266c3f8c3812a950066035806900ce01b4090835d0026006424b87f52b7e200c3f8806b00d2019c0368121218a225c43b889923ee1364009871b0e8e17d41df86a72c6e495430588af11d218f416787fc9007267c27a89bc8ffb4e744d347f586ba29d44d78a532c6e070c093c47d130900661ae801300d200fc036804308fa125c00c8569024e48e483c83bf0fe326fc27a89a4824f00f401f8a75130a26bc1df81c31fa9006624b806b00d2019c036812100321fd42d285a32a8a01b41ae80690aca10fc03384cd0ffa01ac036806712b61fc427c8545024d1ff601d8039007e3b647a58f448feb0d74034806b065a00ec01e803f1fb63d3c83e9035077e0b544d247f1807600e401f909f20f253242ed8ef68f1f0dcc4e34045808a490a3bad12b24551dce0e191f48e83431c86b8c788e2b4cf415f917503e21cbc48946c78dce234a331c4ad285118be2ca8c788c03165436494428be70c7ca064017802e118a2b3c5f511d114c63558fb68a230aac94943f38d3e28e205fc69f034d010e11888ea802f10b4268401380d2019c035806d002625a200ac31f2b51004e49e895b002e14440348067002a004c00c806b00da05c4919954d215604842b2812d12860fcc4a985b3017e15140218936866b20ec28a40438d8e00ec01c803d007e135c1ec8ef11fae3d248378f67110a3c64098949d0802080402187e2802f237400b895a834f164448240178a2224f40348067007200fc035806d0a62270c855838902421cac0158569141a48e419a835d1522005c4f181a70d6642b4ab791010df6117c8d08486802f0054009801700324b5c90d8a510b66280219ac74b007600fc035806d0cd229c49ce85f514fe1c7432091971e9a41ec7b9906911e613dc19a88e68a6324f4af6893d00d2019c01c8019007e01ac03685c10a62225c4848b9b0ace199c334835d21560484856954d2202295c26c90c50ae227b420e95f68acf24f429889091736236c034806d0b8215a42a685670c9242822b3c5c10e9e019c01c803d007e01b49ce85670d361a84351861b13b625fc53d92cd0fa2134423245678a9a00e401e856706ba29ac6df86430d7e089c35c90570db9159e035806d150e29ec38e884f034e12b44f64531927a22942b385308bcb1d543ce45678e3a190c8cb45318a9a159c298863d0c924e74535835d150d14c61c490ab038a1d0c18c895300d601b49ce90ad03e219a4186835d0a62291a2b3c06b00d2019c0368121071242ac2a6869f0eae4ea448687ad0b9612b42b381c50e860c642f2939d215a07c4a2a8669061a55bc29886b313b117964fe85b5147d159e035806d0c7a19249ce8a6b034e277a2abd39d142d0f6e18c831f13360adc120437186e20f6a288c5570a21158647884f70ff502fe03380130b6602fa2abc72b0da64c9c15f94f7070e01a400a806b2b7e0dac1968311025a401c3ce451180d201ac5188a9b29ee56fc1b595e313660cb4284c31f2071) (ReplayFast.packedGroup 6 0x466c9f093cc88831b04110829b07020d543bc82ed270e235c220471385561c4a54bc5a513d102563678231070607c499e87152b460254149407780ee4b82548c6a1095a5052545c6ab249e48d2543c2ab0acd29fe1c09135219e4cfa53dc71b0b1e1dda3a0c5950e81252e1ad894a94eb108436092888fc319d43398c3e897b29c42c792a0856b29c42c7965e83ef1c6c3908b62816b163c538877b22ee226c9964009856e0bc2003c1f70fc21f3405a8007001212f2061c0c3056a4672538c58f12364cd466b8b688ddb1b1437642ed84421b0414d82ed2b2529ae2fa82d7059a57343084a69821609d496d853494af570ca2b890494a31dc45284a53813e0622528c791149b00ac594422b8b1242ac1154a4ba1be532a4fec0910161106620c84d283df4c7c8b1820f03de0fb439786cd1f5627f429a92270256052421a8a0d093108ae2c7858b16ce08ac8ba8b3a845716342c78b1883a70da4aab822b05724c2435a81d32b911ec60e187b11356260c1ca90431045291e885849294871d24ae04a3f815e57cc9574a3b94264a5c5cd4a318f561d6a507c6a5141e483a515c031006e1084350927b1425289647a914d228d287e94f951e81fb03f47424a17855600d40198c6f0d5d28569fd90c8942713646614a1185ba48341284a0fa3e205ae01a80370c21004e009816a941b004c82a43b380260eca04ec013013921b6009886c9403004c6c549fd802635724fcc0131b2d0f1e00983c693ef004c4fc49f5802643da4f6c013297127a6009956293c7004ca8c422d802608b24efc0132a45276e00991d693b3004c8ab49cd8026516a4e3c013287d270e0099366937f004c91049bd8026487a4dcc01323bd08de0098236886b004c21a49b780264522480c013120126d60099102805f004c017407b802601ea122ceed048a3f4a276c74f09d923ae2e08da8830f1dc40c346658e9219920a8c15111d51ec61aa87b08297052c8e2475f86b61d7a0d2c69d034926ce3388d64899f1c8c26749b18b1e587a4c2c6a9130926be3a992c893570d648a744b98ee212e2162c68d0589269e3018a4a934b1a9cb03477d8d4e1df24d0c3591911258635393de826304c44b047a187ee1e8238ac3830e29203e2d9880e85870b0cb284119800a04624cfc00525bd266e00293f285e3001417842f3800a0bca38bc0050e2d26562d88d0e9327001493a484f8e3a213a347c6b30d1d26463a28daa93131a34740498586a6551a4c1c2ab26ed2606351940892ff1d24a35497ba30a26da4bac71b2aa125c638d9552812700dc049496d99fa02ca4b0c0eb0225256e005948692af57944a7c35706c62a924a5c7ab219a0aac9e3867106750af639182bc820b0c5c18781052ae501b6025805100da12444a585b900a2012c21b951e929725b4025805100da069c248858921aa252c4ae8949126a0184032871b129e259431c89410ad21dbc91c89431dee469a4a7d139235e1ddc4aa86bd129d254e4a18188929f1cb47d5494d99be24449ec494b809601440368947885a547a4a1c05f00360dec058463980c2014402680650de61be46cf41a78d061a1c249406d92da01b44a6802100ca24e44a881a7126a0f3424e8941048f0efc83a41a780da254449c894d048e259435289591792255431c8945034e250231cc051009e018c03286690c7124f6028804b009a3bfc2358f5492271bcc37c853a848f091c010806508621adc9ae406d927224f44a6891300da091c49a84310d665964a7e8943094a25624a1c16f25a605f449891eb209d24f64a6806d2456240c85a862f12b9244e4a685fd048e24e42ca891307ce16f2036c06d125a2592036c06d12b924de15391e680db24e438d894d0c5e245c452892900da25342ca824700a2012c026893d1e4624dc2de493d80a201342a38945126f139c398853a926744bca9d81d4925b1ac49cc4925828204fc39f42478b7624941238913127124962dd8a6914b6282c2c6891380a2012c6a44905898248dc2489525275d23de862940122cd1c3e5cd912b2c250c26184870e85eb001417a48eba90a067a45bc8b724722d442a18b36916f2c7c58d8547164d0bee0a394b105f52236009911923052156231846108221f3e06e84d08437119c25c96010b1a2d220f2c0132935071e018821a80171f3c42a800a8347068c0e3864103c922161fe803701a604fc3d9485980261984879484b8b3a2cb2401c0cb29a11ff634e871f0a8e502a3fac71f0a8e50823c7c4ad246a162c8bc88a9254515866aa82ab098e355431e939d1ced131e1ac8221098e48041c88c2c8aaf004c38391c9230d13de01a9342892f48e47f18543191d09b6337875884cf099c13681b303b111f67c88f0308d63e3a204c013009a47ba05cc0c908d602e21edd24f2b090dde0138433169a51a423143718d2e117a1aec2d507490b3e8018edd04923f2a120d47b22461f5a093c425224e1f5a034c72300d101b62a090ba80d71c8c2c9944280d3164c3bb406791a644ac5cd4019877e006201fd0b722ed00f636086dc8077163c1d8926880731b048a84019a1a247c48644013807208e4009801912b61c6c3aa877100d2019c01d803f00d601b43ae89091206229485a812119be46bc99a88030c7a1cf439d839107b615043ca82a71e7500e600c895b002600e401e862d0c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a1c07e8373013606244fe845303f10c26394874f061107e6659837b24de13a41bb84b303f2381c6c24453a4ee4bb42294377956237b20eac4171aca1e6c3a787290ad2422403a814f02a601dc0aa94cf0b6a1b4421683030f3a0dcc1bd876501360a0c34c818919fe075422a83ed2722187468b8fbd1c0e404a10dc21b2c0212e458c40ad815a0dda082c70d020902de09c80b69a830a546a04d0f8432343a220c6a10881285e1af8a169c131a7ca11484b8b36212a670c35719c132866508e089bbf1cac6ef41678dde059a446cc3f111913be38884ee838f486426641a383f6068a065c0cb038d02de06580b693db1d444f649f98e5a27e26e6cdcd0302060c5254dcd9e4e3db46e68fbf02fa529c7ba49e38922382c24a805113c538461bd80d698df1bdc6374dcd9e4e40546e68efa89d35714a2b84e90a7d383e237909a94973bec7a88f271eda292c3e04e0d8d061a241464e0b89224814704c6910d161252181c7630f3902a601987df0fc6478414e829b073a02a41814e0785360e745599029206e18247e64e05a07240541c8906c9c034f8430644c5898a314c5ef4dffa12e3be4222907c9a831a3434b91e684cb09946a04dfba26e44f401e4dd1836206d41874dcb9b963e42151c2a5054601ea072c0e5030637426fcc393071e3c2a523cc47148d37de07294c09beb4f1436f4df38d3a1a8c5594a47885a4ebc52384649a835264679447188e2420a695cb0d21350b3e1678d411a5537c61cb903c9bdf0a6c80a4be597ca2aca6f0c69f2a220fba2bec42107b511c62388f1e85a30b446f044f18afa13c26eacdd511b9301e23286b72506118421783ce85a3301c79982d11e5d37760c58189015e0df2003c0c7000d355e88d953d1aae046a6d4c399207135de6bb8da89b47426c80a86d9215131ce6ee8da28c331adc23044538d66186463981d508a50c1614d8aaa81330264146822f13d1026614680990d260c126edc08f01610dc6344837088671194013843325b1161e90885869bb31a14348845a9ba70e447be4c079bc20b5c1698fc2961b367c603849f1619104e20995b880e701e46e9406f80e601bc2b24dd58abe175c8554dd380ea15926e1d62512f60e548124d3d9a7a12ca131cdd108c9095613182549a7b25ec6ec902c8967374c7d944a3894612cc5864ca1a8da3282689cdc31a79339e6ed8dd4998333046898cc1093e339a677c68725d50996324864319dd095e12b82649bdb345c7de4de78432561a6f2c69d283650820b8d4c7298a05c26f0cfc51fda0b5479a4ddf870a4d1a621d5590c92310a691cd2316a1376e6ed9023071e40626eccdd92c49365ea178ddf1b2d376636c8dd89bbf0e741ca9022847b08f403e4ddd9e6e3fc416a8fc69b6b594cae58db4959700945654ddb87260e6481f4c079b3e2be21d7c3af094a301a6ecc395073a409a6ebd3a3231d37567d48f9107163e7a558c65f1a2e2ac484c85c72149374620b80169a2f345c5ad864316ad345e3248d16959700a40b848df8d12237a558cb511596374414d8ab09ba73e1436c8fbc9b87370c80c839b1fe1374618f8ff49a7b3e0469e8f909b9f034c0628f0e9b9b0a6c03e4dcb9ef61b647cc4dc387320e747fd4dbf87120c326d9c2612c1a0df4369820b04620e1c1494daf8dfe52fa04cc09902e136ae368809a9aff35fc51bca3716a1368e6d18f36910b081c44243039dce0c0c7714da99f12400c1cc8ff89b4720ec7ae4d9f895a12945784d979fe20e4c8024d8b818a53326c2d0110b8e402a51bc643146d35fe691864919811b8e0cd819d00f51b86371866b0dc135f634f913e802f005c2694d77852a3e9c1cd83971f35025e1198097051935d63338bb500f535961bc879c9abb42642e490a097cb192431f8be49aaf008c0584d539dbe01f4785430380920c0a69ec3971f3d026604c828c9a6f3e5c7c383971f4934d618a80b09a63081cadb48eb89b223aa694c4d90979348e5b484ad094a331228fd0ad2a8a4a5401695808613147c1844d0f8d720a9a652d09b1df6111484042cf9a5611bc2348f1c848b3b5c2358ef284870b3c12182448fc31f846524cfdaa0a550266cc6a1114e218422393e90db532de00285ff0e5e4fc235ac2270bfa1ad434c45578e16155a506c04b14190976855879a8423084412e82a684b3101c103873929dd075612c81b383660752650c6910d16124a465c74511950af615583530579324e0e1921523fe4d02644c5432c26164c8754c6f8d0a1d9a262c77118a613145e64c5398a6163c2c98bc098a72f5c2c58bca965f30645978b54989b3e6c81985c9205d312e3609208988f10b43668492987f0134027830c8af722a42e6410b821615ec1e94c3ba1c63fba616d0eb19ad12e62e084b8942b51ec1df8a14898b16645e144c3898a130c03d4c1d8d0e1a0c025805109312cbe5978b3c91774c4445d90c88ac330a45df85611909306660c8b490b162cea60cc5930b1e2cb22c8cc0316322d542c88b3a980744ec2ca8593161112e625c858f1615196e30484010cb50a0e14191a90d312f8600282b906da53fa5e4c2ab06a60cea263c2ab098d2eee44f88a50c1a1cf40dc831905e12ebe649921c97031a8425686e2969b136421083bf268258dc5a588bd0b86218c2234b4b877e48bc9a04b318ed61db437d93489537) (ReplayFast.packedGroup 6 0x1e140db88ff2c7a1adc1a6945d1b1236b46a68da119da2f7c14d83bf098a2f840ac8fef12c2226443089b312fd13165ef8da118820d7c385434dac7a1adc47f84c528ba4ffc5a88fe31396001461190531a8d06de1a681b6898b2f6c5e68bc3176e13145cf86c10e4630e21a6c27f18ae3f8cabf8d3f18fa34cc61184df07020d323c2c9d90a3605b447f81b68e8317d43a582ab2b9a43220dbd45d27fe2d4462b8005036e31f46118d470fe22eda385c1c31ffe47347e847078e962a1a34ac54324e51a262568c888cb715343a0416d82da16e43cd848882db05b428d452195be2cd457a8441155905b6b1e86b70d721a24341874d27fe1e6c37c80051e6205b4290453395ba2b941df8ad88a4f0d4c1aa8b8686870e04574416d80ee05b40b4811b06860642291c399071e528c39f45218b0a160421b85bc8a3b1a7c360851c8a371e6445b90a289db2bb41a98ad489d31ab428e44b9a3262454259c7ab13191236259848d0b8a171c84844b39f6a3eec2e18fb28947080432d448da12e172484f44899f7e428c2e290a6890b12141c6838b1ef512167c683971efd11fe2dc8b2f214d11ee2e4903088ab109444a88cc88a7109444a91dc885f1e5c7df90a30b8a16e485343f587ea1e5c59785b920b90fd6b328ae287bf25ec6e18f94876302cc1da80af07e90d9e2c7836686ef1c6c1c082ab260242ea1b3c4d90fc10d0e0708d34860f02cc20083f71d5d0c0e6a5924b0cea24548bb42f58096014424842e589b230f2161d08d27823fa213ec4210d2909e640386ae84db2b649398ae483eb0b941c0858f016a0ec448a85710f5609b2083c75b120645e485a88e481cb12a445440998d4a2aca048c58f1685005e57f849d1625002e0058017259a026200bc00b0d221a1400b80b3076a116c2fe85ff01221e7465192231afe3af2048c5fd0bfe1e6475e81f51945005e048800b002e4b3418440178122039c20b800b0dfa1c24a3081070b6a30cc4ed93b501660ed48c5870b0d0a005c072817d030a0bd49cd8ddc820f0d44048800b020e105c9da80e701660ed43428799259a463c00b81e900c605f40c282c3136d041e20b9461276a1f9424d85fd0bfe1bdc14a9223243201c43608ed51bc236d207ed21104a5002e005809106f60c22054c30708c1026e1c08abe801f53ac3e5919c80170244005800f013602a4291848d091209e4292809904aa1c1c18b409986120242005c09b01521484292800f299e1e6404883670132140c233800a8153026c00794cf0f3202441b380991e8232ca007c09106ce026c23380990a0602a429285210b6a1e6413d800baa3e251c2098f2721363db47df9081211a03241fe800b001e1f8ca3c40a9812209ec04c809b01521e64394874f0f0a0c0c048836704fa14cc24a8e0b1b6603f41a18107031102a6048836706a2140c36a827b0a6612542488801083a149c7a08f271eda3efc85380a9163e2cf45a987ed0d420f6a13ec0050f321e143a789e283eb28dc25682648137026c04c879d1a55026e04880990a06026c273958f086234542c287990a4a14840be923d02f609f204dc79d01220d9c04c85030136162429285230a4216ec369878b04f6426c79381f51eda423425180c9026611ac007895a8137465404d436782a64712184c661250e46d42b44307885e58ca13ecf27211a426c2358a4a8137086c85340998122105ca3093b5085a026404d856884e71e6c90c426184e609f434c409ba096198204cc091082e518413094cf0136039c24d83510132162429182950a820c1c4b28b7316a6276c6168381268e2bb204cc091082e51849da90d527aa0984a6780e709360c241b3835101310d9e13c916286134354a67842d01220d44686809985061e6414a8541061237844b2809913b63f041c9903a84c3024420b946108ce4ed421f879d2912198413d82610fa237ac9c78e0286130a0c6f0809916e630b45a943078d3e1d64485890d114e1eb436f85cb0d822d52141c6c10d7e2d9a131cb51036e332a0ccc5c70331085642883de83f34f9c5b741d5885a58ba0dacae10b1a2b6a04cd21316e5024604c80910bfa17fc68b8ca281533d0457c40998132052405480912a6a368a054c09901370524a444099a5ce024404c953502aa562204cc0990122368a04cc41727aa026403b85688133105ca47809901361acc0da817d082e02442819287211215a413180752186458c2338dcd1da20a0423d4099836a05f421f84170122140c8448569025e05542338dcd1f7e3d4480a809908fe034405441b58122105c0c493b308ae140c2b4815508ce373476884850506381204dc65f263a4e8c107916281333d443e08f6c812302446b2926f250e3c4c2ff85fd0cbe345c52f409181221d4427390d50f361ca49408995245a16c4943868d02c64844181816f09da0c1c04c4091a5ce1e6c0fc94cf0e520754048817d250e1e6c3a78d6506061e7493783730eca365c04d8989161902463cd81f903aa085420d953506ce01d4030814f0cce0624365881f0a361e6c943874f1aca0c0c3ce910d06f61d940da89fd0122513c50042159aca49bc69e41f98f3635940ea87870f0a0c0c3ce876506121d3c1bd92870e5203f41b9809b031227f404881f9083654d41b3807500c255843338377137e08540f690bc86ef1d3c50041f986f6)) (q (ReplayFast.packedGroup 6 0x95212bc00104ad17f60008daa8b3b000469a40978002025a17dc00105f5154600089ae8a9f000444643e780020f9a2a6c001140114ee00095168a6b00043e8428780020a1a129c00104a514b6000852c8a53000488344af8002266a18ac0010629128e0009118893b0004294440d80021a621ffc59b13950f16362967c87632dbc1d88b171136166c4e343b1965256b458b43778256270a183d12b19ad0bb6615942a825b4eb425d410182024444a13812c85d310dca5e42858e3a0c8c323873c84e32ce42cc8b4684d702545a040fd932a1c7410440db8002036c07e421587022b82104c6bf19d507ee1e18adc83eb2cdc8a38b1483d34e7457341db87862c9a0e3c04728562a320b3d08f16e10556346843d13be18d20a9cb01093e2c520a4caad0b3a2aa2097c71b0e462cda08bc35314c104161ad855081f3201c688400d8bc20032075c79116d903a61ab83c481670d5c0fa409d86a60dda038c35505d9014e37f8104809305043c540458bc64f52009c6e902cd003620b81c6800300040328061041215a400640018412003404e8ea51d96000405983b50d221a14767801302fe118c6f18df7185a111475b40139d96497c000815301660ed434586910bfa385494392ef0ad2157c5cb886d082e140c7558dd91d6e30b44b684ad095e12740248d8d16d2347c09d88eb081a16d4038400d8412000484e8ecb17b606040bf814b0026519434940019c8200041048285001a140c674400d8a9e0144183804d001a013c02080b3006e387c7318eab1d9604cc0fd83a70c5608543d3401381660ed4894826a800339040008013041202cc1da85fd0bfe157c94392ef0a0639a47658895008a01ec43684171d563adc61182711c3e04cc0248dd900a5012602480b31d96100401b849d088a1e846f188510f4e08141008e7504be3952029cc2d1d9501160598e691d96100401b812f029e05540a48e151d06387c07582070089004e05983b505d208242ff85fd0a6a2254a39909d0c06390475f85c51d8e014c7558049172e13e470a83b103d226dc00980e9022e076c07c42e9841217fc2fe8535112a51cc05986fd0e121a147208ebf0b8a3b1c02982e907fe2e5c2a184f924720efc70a8d79186614ea1ffc2090bfe17f429a88951c823afc2e280b307fe48e41df8dbb25ae02746c743ff972e14d2174c2090bfe17f444a94731c823afc2e28ec700a63aac0248141000202cc01b86fd0e122eb4132854d09f248e429d8e150946447472a946505d20ffa29ad09d1d950a16933854f00a2013c02685ff1d96398c7558285161908261048c6f0dee176c2f086fd0e121a145ed85350efe14e4619d39922391bde1048c3318de175c05983b51bb217fc2fe86f70cbe1a143b78eb71d8e3b2c61684451bc638446fe8ca108de25b42fe85ff1a3a34843218d1e9867082437b86850ede02cc1da8dd90bfe17f432f8eb71d962f6c6168445030a378a616c5ff0bfa0994678919b19ed2eb62fe85ff199914d676385ff0bfa197c7658ebf0dfa1c2429a8eab0a0a2eb2104cecf0bfe17f432f8ecb04122e5a5edc5ff0bfa197c0598ebf1d96385427c8b978bfa17fc66785fd0bfe59ca349ce971d060e5c73a426b8d2617f4342826b1c922aca1ffce8307323a5a07cc3ff01f2003475f8e551d96387c75584f70fc64e521ffc3ff01652e169ad8b97170903e607c8bda98473b1c75b85c71c812f6e71f81371c31287e36a8a1e89a7019402f84d282db157c0b64b0d8c562902295c731085e14ac8874017802e2c325e6c6c916212d3e2dd93bf0b791e5eacd876687ff0fdc1ff8ea8826b1e5c3c581351f252c365868b4e976f002c6ea4b9f8e620c4a0d9c1b3226207725c3c71b28061cfa5a9c6b72bd1241e8c78079120d2cf601980371e8d2be664c859b18e9270e21c8051138511c6238846908de3c6a3cbc1410f2d2ac60158c289537100c2ac42678d76099a543c1c30d5209424e5c9cb2b59298638d831f05560e045ee93a494bf018c030832d187d15ee254857a94974fd45734a478b12337a51bc69d1c0127f618f9616936b0c5c18894831369278e6af8d01187636e24edc6491565272e44d89c7923631e24dfc1592bcd26ce3248de4932b49f4b1d4993a7ee1b7c04f841d2ad9042e1d6810a823b42b408e9330931342b4573497fa4fe31e24bdc6cf26a51f9e15487e68597229434e86490596159a28cc59d2885047608e851892b7192498d48ff8c8635f2472c49b0dc123361c08a6122ed1f963f28d36912b36745a847e58fca407c1ce9000903f2c945558b23158a56c45904807938e16123f0c07727a513c608484f08a9b1f842a648019906151c63d454d9992153466d44ed89da1fc61ab8361157d005e6cf80168fdb0adc17947e587360e647fb441981ce10623f0c5470a863342242c4851f3a374c7c547cb8c92264a22ec45d148d1f061e983d100f252d22a8c2ab0aa11e5e09b81431ea51e2e09f81331ec1142e8518f6d0a1642323c2d011201a17147c2470b9ef23eba28dc6d50d6913160f8830c885f00149f843f59aba3ef21d9c6bf1535031e06380d1018a3c22063cf83018e3c121a6c0e11bb504d609a8f5881331ab404c41b7a0ce41942e48fac82db05b41d981b7069a05b437b86850ede0fd21a6c16d0dee1a143b7842f036f02740b6c51b02da) (ReplayFast.packedGroup 6 0x18f4275841b0b1218dc8d7891910ce1b142ef804f0096187406980c508ee18ac783461d8096001416480510042019423e883b1dfa0b9ca74861d12a111f6026893d1ead012602880410096013423e80491b9e1fda39dc6690e5a106c27586370b1246bc48b88a512ca1856310801f00c626b418f926d0c2a29ca334c72d083613ac31b8589235e245c4528919114e231c39085d70cd21cec321893312d225cc5129619133125ce028804d2c32267401c8913259e25ca4b4c643235e2464463804f009a281c92b8a4926f20c645cf87310e1a498a499c96500be013c025806304fe4e641538e0c8e77281454c873b04fe24b44c3941914f11cee310801f00c62b4c39d8a790c2b1ac430a473b80a201345e295b1148a261c48992ce8cd319a44ae466fa732007c03186158e221852334c41b0b52169427586370e5a16248d78919114e1b143348d670cde1a8c34e873b149225f4a9d8a3c8e774a244a4472d8c6e1d543b887948cd30a54028804f0096287a31bc63709221e444b2463789d6106c2ef917f0f0e16b42d58637005628a231bc0630c42019433386370056288a31bc0510c86251449c83d901fa3ec41c9906089d713ac20d8051009e1cb45da863714161b34a9b463788360144027873b1266281454c8b690d9a1b0433486369267256438d858900a2013c0258cdf122e22944998c47140e58c44cc96190c7a54c2499c58919be2464453801f00c625a450389d50d4225e431e864913f624b44994979809e012c01e8039052a43fc4bc49698b12337c48c88a700a2013c02585a90d9a18dc249863d12d207fc4f749698d42350401e473b976a45fa396c58900a2012c4ff8a83150a16b40d38a8f0e36337c48b88a50e5a45fc544472d8e764e64b0c89a889d7106c4b484eb150a2a3c39687950e77007c0318a830c9229bc3588711125a1856a9d86148e5b162463c8917114a2464453871b2c3226a43968a892c624e6454189e10d36588a396c58918f2245c452871b0e5a1cea4b4c051009e1b3ca9b466996d2018c032863d0cd254ecad38987139220063bc88d700711ea64b28941254e2522396ca1b0e3615149538a410b46293a1f9caa114b60fcc51a470580a2012c0268f691e0211ac7b344eb8ee22ed40158a1a8987018402f806300ca25a224cc973053626b2248c02b1469106e0258051092224e4028804b083511c62dd91630b7110d63619358883711c46a44281831a46640c8420f8e36507ca2c41ed841e2f3c98f953509d6458c39686cd1f560a0424781ed08690a06382931f22c61b34b0e8077085a1acc24c82810819083e98f841b22c6083c39686cd1f56157426187a900f51a4698f9163041e265409484c30d21038607080b0892f125c4004badac622fd25ced63115a5158e41d8562972f012c02882f519fe134a586cb0d18b12d3e35586c90b2a48ac485886110ce439c03e8f2a961b39b4745468f87020ad2208c4d908424a32133d2d32aba104405793a328c21a3c1334a8d906a246462746c78b1e226448c86c70ae12986216855093271b04351829b04421de41aa807111ae264a500c4312c924ada101c203040e1b722a6c73124c615324fccabf15d62b9c5528ae5063e4f5a1fac65f1a2e0fd24c0c6c1070226048a843eb8e6246ec0f890ad0d9e35a411983eb13f227dc09593308afb1aac2be453d8a5a14f2023c04724b1277e099936c8f9f120c3e749d786de53da4e5c17722f925b61bf896c938f0e0c1a78177068d26de14d8be48dd72c9495f8b2688b31b4422c86eb2c4d26be321863f1959249649283250741267e38d86af258e58624cdc41721290936356924d2a8609324cac04d1e59260622080ca91cf2d3ca25489586ae0fba277c819114e13ba3dcc6a12c451ce680195872c1a3c540078eec8ae70a6c55344e18e3e158c3a484d722b221d4270857110960aac33c88e689c3135c8ac88750ae615c4749808b01e631aca4e41ffab7e2bfc56c84e1112a2bd439191371232245448e8819114e43343d781ff0e72275c065827f17391ce6270889515ea135c13f892d0e72276c5d347398e4644dc48e87af122a433448b88831232229c40c83550536032c1cf89eb0e7254ca2a5c3792cd907fe57a8723112a44dc48b88a51232229c56c84e1007209fc5ce90d9174d032e36086a306aa0884038829b259626041cf86df074607fc202813f0195152631e8643273a303a270cac1112a2bd4391835305562f7441f9657114a209c38989d719a2027418f9619022e58e42a585490de20e7c16d80d1040213843dc496d82b234a244ac3812b7e2b62446c63d0c8607a2436c71b14c9214626c857b8b1e15ea253c13d0aa608043dc84a7032e173a425c58b09be158c2a1883b09f920f636188ce900f311404e8caa8fa318f40f447a1981a1104624478b863e2e1a277c981037213ba3bfc3b51a311c261b1875d053645c237ec599158d1bde37d830e8a574dac295936b10961664584460f886a183c017413982721fda372c29b04421b84126863d2b051a662d0883d0f8d1a4e1b5899e8d231b3495a942507da1b9427584348d0b1a14862468b8c7a2c3c98c8d168d0b226c48d8cd68c0742dca2c45ffa7de112a295c84b1615037606e923a8003000429541b3800206ca217c001085d098600082608207000408142558002))) (q (q (ReplayFast.packedGroup 6 0x10946a58ed10241001e0258015007e007c793800d0b82001c028804d0872178c7ba8fbf1b163db200dc03f002a007400d801f8bc2176c4ca401d801a251200dc03f002a007435b801b0bba012200ec03f002a014402687670172244a006c015007e007c064801d000e451c48c88a70d92119c39180150936017c03284cd12b2512c89987a912420dec006401d927200fc00a84c101c2001c030801d016e011408d804f12a6062a027c03f002a011460e8061009e013403194810de61bec1968312816f02dc0648965128241dc4a440e1807e005400fc5db0baa007a00dc007002a018400e801b223654f408d80e1031102de01f80072c0a24e2036c6b7132500fe6598007016e018400a93d302e2032401f87210d8a126c03689411292163c0d185410a8626544a2406d819205c405b800700c200549e9803f0ee216e431c801d00da046c0c5818904e6250a01fc0c90d8a1d343b8801500c2017c027801d00360134036811b031606241a8837b1286115c228944b11ce436c2c484810e1a1bfc17b91af0b3a0c4c1bf8915043a0c64866803f09322f2409b4171802a05c44aa41a3a1d61dda0b8c05f00a2013c03281712a6d02de05b896482e31b3426840b7816e032452f837f03460d5c494817112b9068e05b8a5f070624c20b8c2ab0e36093a05bc965019205c405b871b0e4627245a88a4501660f9c52a40b799660adc0d3804f009a0c4c18c81a302e202dc064895d06ae55941d0967d17f619ac39f85c5264502de06489c917f602da0d3c1a30192005424d8731128a32cc2c9877b12361eb487092a31451068e06481a702e3001c96141378aa2271414d897680db01b400a40b79b4e26ea036d63109a5012602f8065183a1adc2664045802a017c032963100924e62006c06300c2019400a805f099a58c419686b7009e01343b786f300d9001e003800d1292005400380b70baa176c2c481590192018402f806300ca05c43a9801f128a16a449c84bf1136246c022812180a20134489837f026d02de003858902b203243b8806100be013c0318065001a05c44a485b908e225548d78915116245644b2857506e618e42109527126900362c48159019205bc498838101d2259400691c3123a011699a895c801b4cfc965892904fe2482003c01500c2017c028804d000e01140cf84390bce007c4a240078192017c027804b00c6001c1bf838112620a24aee82a6800f0564064806100be0144027804b009a018c032800d129205bc49890ad024225540748fe71ed63c948458fbb0dda18ac4b28133000e24548529011219a343c99f9399125100360ac80c900c2017c025806300ca15ac0b8800d06a205ec0be83452b2a3d0c8358eef1e2e166c2c780b6801b03240068cb31a522502006c0c9002a068c4a2899512ba15042f0800d0e36416c4b28fbf17f64be20d1c0c9099e1b044ac400d80be02e43b38c1d001903260d181d7019212420ebc0c90f36068a064c1a3002a03242ed90aa8193005402f806509a22e5c36887870191068e46e84c28193013c025806305120a4c113918e8173018403285d5034501b637d83128093307426640218d4e104200fc051009a142a00ac04900da012426180b9126a005402480b9003e256401082f503ae16241bf877519ad008600a89590cf624e200fc02112b2012c7938051009e0b9ca9e89ef0d42032414a90ff143e0a245448a0706fe459424f8919210a229c00f96228193014402580c9140e0b3c8c6858911ae42d48d790ad1511032617a828b03ae162452c837f0d0a28b2010c95900be006c010806300ca0a9c0589015053615cc4c59283079a329205cc01512b2017c010806300ca02e412282a7202a0a6c06493711315091600a80b9087e012c793953d26f602bc503800f04890b9e173953d154102e600a804912b2012c02887550172251c50582cf0b120b9c96983f285cf017c03182a71bde263a122c0510096091477a40c980be018c23288df2b8e02bc49b40b9802a256405c805f00c64b4c15390150536248205cc051002a25640258f270b8210fc4a4909b211a403c1fc80c9096e21ac3e480b88517169417a41d780a2012c145951e834f0e0449841a39b061592024c01511b9007e235862b1fc9005600f85e512ba259400f804903460054a4f806100be018c0328d75176a00841e59241033e0fd465941a3803e1e6a09bc01b00420bdc2a64049803e1e6cb1886b7003e00545da949f0cde3b6c0318061065a017c00e802100ca046c05483cf015e467c22d82a71a8232cc026936903060b4463984a513310056030805f003a0084031806514c61e6c5da8d75150615a451180490d6e58c4337832d135a046c1e780148093279c010806514460f2c57e924114e5010646b934a803f19a45b4872d0cd2106c27586370b1246bc48b88a500a2012c00f81a712ca4e6430a401f8e5a19a4501873b09d6106c2c48637235e245c441801f00c6010418c804906f209fc49681d700110126027804d056e2e7c52483d90e0228b2020c4eb0836162431b91af122e2294390873d09d6106c2c48637235e245c452926d059219a448f8919118e177c2eb85c100a2013c020804b0c7a191c322804908ee1874385847d026e20ec3da90b11dfa204440287e305ce048c1ec84f303463dda30ec0410fee04cc0a0870488ef) (ReplayFast.packedGroup 6 0x35541a28d610c920c7c82c41698f2254f20a9d1e5111504360d28aeb021a1dc4420410d834a054c5a28b2715a604342cc859b0b1205a49bd8b1482d30aac1bd926506a60e0426c86f10e421be4379953b02d233140ff81ef19f105a61a98b5b077e41245348b36821b0e04569835306f654f4a9d85c1055609fc36086b919ae23345468917122a24740ac88a710ee209c86687af1792087433882a102d204340c581931f4505a616d82dd06360c740dc803504d20a5436e86df0746101406987f714ee27ac4578a2682a7069413f877106f61ae496786f30df21c44a9e884119fa28045ad8aeb15a607d42d1941d14d205a45938ad31602054c1a983bf208e1784a18811b106107d615585f5166e2c9c3a3872309ae23a448b81f4834b06941f5428b98c213d460641a585164b3c37c871b04fe1b043b8837b0d3a19240d28841079e459c1df8d43113e47dc4a6829511b623e42c490930afe16040ba8cee879f54f496786f904fe1dc44208a0106f61ae467e81ff0b4645b40328bd90d2e1a34990837f17550696145953d259e1be438d827f0ee20dec35c884119fa280457981a519be51642c4837f00ca15fc5ec822917a106963248919122e229c45281a50e7a0c7c60a428b84fe1b041bd86b9079e2c741f585f50d3a1924065828b123247dc4538a430c1a317401e428b851651621f5c3cf04fe54ec63f8c2507020c7c4ba83d98c7a4e7466743cf84fe0dec35c953b079e0f6427a8ae487b31ae41bd827f079e54ec56643cf879e2afc1c0822726410f3e324869d0e361b0418f8227202e4f0ca0642e789ea3262116ca1d1442309c6a8822d190109fe173953d01d609fc5b48b2515a213d4adf8ae885cf0b9c65943cd8de61bec4da4331866214ca1e3c86f09c1073e19481cf00110d16ad28c84862b1c6c99a93631b4d0c4e398842e861b170424b42f787aa4c2c2398af3093602bca2f8ee4800f589c00342e785ce17041bd8b251686010c13f8ae9061a2da2173c5c106f615ac5928b6924720bdc173872b15fe325c0c38b1321ea447c5ac858924e50b9e59282e706f658c45748b690b820c3691c8b6915a20d4c18f865c85ef17041bd965d164a0b9c57f8ae90d1e2db2173cb69164a15ac2e082e702b20bd499942e7964a1704173856b05eb061c3cd42e7964a0b9c2e0923906f6450c87a91b3070e278a173c5c10ee21e6c8d9896d26650b3e03c93a30151012e0258ac48547192451b40cb95e656fc06582a305ce0b3c13f8bf50702089c35b945f06f64c0a173c6b713262eb2167d63116f50a8e35b8ad3190609fc4c98bbc8197032c59342a1815e517c1bd9381031a063c014819b0235032e1459459123a1ebc48a90cd1232229c40c831f12ea190c31e8971273a2bcc50c8ae71a9e032ca2f8bb885170e0456e4289a34a05447c14267a86217c2122c6c1100108de1bc8bba845b1c6c1c0835305560c7c08b809d2a962f740f28141107e23c40e0839f2c32034432782a0841310842568cd883db0e1439586d12bea1e7499340fd8d3e495c1ec88c3118a03f43d588db07de0e5c6b341e585560e041a98789130507862c981c526c646ba0ebc3ed0b52075c348843883af16a408141338d7e0d5c47f41238266478c091410387da07b206dc49b216a291c2f440858abe1232025c5c10f362c9c164831f01b62aac829829b16421c440258aab05362c9c3a685c10e56021445b855f20fe3fcc591866103e20e24081830c80971ac438885c124de520ca4291a5295a0214204804b116e3ce49c98f5e81b717043cd8ac5164e0c7c36982272626036ca419485010a0e2485594af090e0a4c85681df2b2e2c8a06dc5c10f361b4c989837b0d7208e4593831f0e9a540c56e835303ae10b4057960901b6354a0ebc5c115e612b480c84cb00ee1f844cd84791f2a406c2e2901e810b42ac2d88b1d0b6a2c1c04284a5164902162da8b070b122c9c0eb8ac503c21eb42e585cf0aa615540cb808483c316d45838ac5063e075c47088fb164a1b0c9c2963b22662c845918aab0e220deca2f932515e61e1c35081be810b1094593831f127e226c43491b90aea1b9c37784e309ca05640f28add06a6021441188f12c720b6cb0c82012b5d021649d893f10fe2c94361847308ea0f5404291d9215a1f3459187b70f4a078437541e586e60d220ebcac50e52170449f8b2906c22c9c18f81d7163a1d6c1c4890912062434a67878d104e22948bc87ad160e16248dc86e70dde1394b0c873f05b6129c16c41d78e5216c41c4878c800f001c13341bf800e0faa0d4c0070c1d05b6003816c81f3001c07c41a7800e0a8a0d1c0072b2105c600386e2829b001c54b4137800e06fa090c0070aad0396003885881c3001c0f240c9800e0f1a05cc00713ed02de00389f480f7001c4f64065800e27a2031c0070459018600389d880bf001c4e64051800e26e2027c007046d013600389008097001c0a6402f800e00ba024c00700f5011647e8fb4807f0c54246400f9df6003c793401fa46a12b4449401d8d3e1d5c48488a51216229c46385f70d7e190ca1594350e3a359cb1d801d04061b6c0a1841d2a521a0440481a903c5007635f8643041250b436d401b8d8237d200ac69d1159003607285ca800f00344a2801b007e032400a801f000e16242ea85a90b4625044a4893912ca)) (q (ReplayFast.packedGroup 6 0x1eca151c2a300a9090631e82b917be09045d882cf263e1c0a167c56b1796314c34a42b98d4e070c5a68ca706b208fa0f9cb05165601540f982a397da19245f5421f877e1a9c21083610eb215f4485890923ee218443b9341089a546c13f81c100fe101406791e883e72b5c0e1873712c1015602a8b0480b30c740888da480ab015456b85f50e92108459584d914560efc4d288f722ce48c445a88bd22f221ec7f788af00fe043c02c85450a0a141c1d487fb05560ab454e95d680b3015459589a511ee108402c80cf095a459c45a91791fde127c0f98699292507ce5958ad700aa414c26c88f72462108402c84ad0806459c45e887b04fe127c2ac8c1f1111015602a8d5e821700f4003856080ab340426c8ad70bea1d2421083bf0d4e269447b91672462016445a88bd0806170c8bc887b1fde22bc13f807f021e0154533821f111e1fbc8ed850718a2057a02acad722ce22f443d88af021e269445a91791fde01fc1df84d904fe227c48488f72462108402c85c30936100c2a08589019e00c435385f50e92015408590d101d62a7c10f91f30fde0a32075c0eb0bd1042e8b388bd10f6269445a91791fde136413f92310842016420180cf0062524c3e18a950f6d015656b9167117a21ec457810f134a22d48bc8fef00fe0efc26c88f72462108402c85c30806033c01886a70bea1d2402a821f0fde042ca4987c30f8e216c25d846d08d2057c46783a904461e92085c7490bea136421083bf0d4e269447b8ad700b2459c45a88bd2462100c2e1887b22f23fbc03f88af021e015410f87ef038207cc2c486050472077414682a3119e1af47ea810b1a5d0a8e7f782a18442057a146d1791fde10843a4828c843f033c01888570f8a12ec051846d08d2233c1d4821f00210a36236815f0442233a13fc4d9077e22bc09e84fa84df17b42f7854109360082134d0531975097e8298d98847f088415583bf096a324c45d88b50722410a104c4d904420aac1a08837113615da0e8d62103d64734146403d807a2c92090c35f155500f6003803d2b4e2c82065c6c108420824363403d807a032c5df8121000a0db4a938cd31ac219240e892d5113e236ca0c825e83a300f40658bbf163a04841b682b9000a549c66985f51ac254041bf81d10c9210843a4823f0c761afc12fc0951ab50746324829b0d3a20740dc82f106320e7c42188a72c3655ea090cc2920a63582065c0cb163e1e441b988ec819700f42e080cb1ac22efc829966f1851032e58e8aab01960dcc210829b22fa0d242c481590aea226445396711701032e3698af30d6e0dcc09081d0807b2c74065803c84b7025459140cb8b821b043b88b270f3629ec3248919114e4fac9e48af2807b1a7458e8b270e361924182803d11b6097c12d80ca84bf0db415c8bba84b71b0438d864914ea2b14555893f1276070c80b8a371366050c19084aa848f1bf45644091845202446c342298b1e32ca0ecc4ad175d06968558ae915d608a42d885b3034a10fc2658dd503b212b41869090845323740c38adc83eb16cc85541d99966069646e87910ee207ea0c7c6410c8632aa0c5c25b276d05a61c08aea829745d4597410d84524c1a07dd5cf09f5001e35c9399000d02a66218ad2800f56fc003404b830e2d12003c37b01f605a465980a904fe54f4932953b0df2012c08680070296589c0c59239063e063cb0886490e8623e4453938515e1063e2658cc1205a49bc848418b8996348c580818b209e0d4c656418b8d3a0efc123904f0766534c9fc83531495052e0c38ce31936363c2568353077e413c7759048800f0dec93286f92a7603ec0b486b90e9a02bc0039609174614d416781d9159606340a5818e821b012c1bd953b01f61ae43a6810d015a2e8c29a82270da60e2417c95a2821b05a4a9d8cb304fe2b0456996111599012e07d81691966012c13f40fb821a21043ed953c815354ec0c585c1108202a407d856b281d03ee07d80a9044e062c2e0827f06f61d3457980af2a4e58245d1853527022104379829503721b4c989841d034903ee054818b0b82043413f837b03ea1e6c12f8c291aaa0d1418f864901f5097e3c784ad0d42213cb088bff1b6e35ec8ba8d2483eb062c13f80a90ad6503c025c04b11b902a6054953b16b502a60c5810d04fe0dec35c874d0c0a1a740fa826903720be430688b5113e45e446d942301522d3491a8a911a1235648b18d3a815309fc34e874d0d720dec086818b03ea09a40dc860d113e236c45a91790c0a02a4b048b00815309fca1182f906f61ae43a6829504be1b7437086750d7a1afc24d88c104de549c29a80a908ca1bcc69384150c6909be6628cf922c62bd2134c22704fe0dec35c88b904de09a404f82951602108425685ff170107d634e860515a6089c31e863f054206e4137826903ea027c14a8421095a112c42f885d10ca218c43b91790f5e238491a918d054635846678d3b1a121c9c1f69298854712b437a8021115e171416b835c854318fc31e869d0c0a0f645a6939d04ca582429a82951a4e1f5ca3f843483eb089c45c939d19f106960d28c15184a1b0c25282a2834b09fc18f81f50d3a192430681a5113e0d4c46d938518d107d613f8c7f1a0e58e436184a50b1a20a443388a705ee1b844bd8cce834b1a74b0a418b821a09fc1bd8cb32a7a54ec3c8802b1562) (q (ReplayFast.packedGroup 6 0x1c5401a801d20a62fba00ec6490e9228ec0e390090ee62fa45e585a9003900d65f68dc9006a1dca040cbeb1b8e2da43b98641010101fe62b807f1b8e2da45c880818e2a370203fc7930c0a1c5432f83f1215101663a484251079015602a8b2b003201fcade8ad700aa2af41a982ab00322cac02a807f0d3a1364302843f038626143d884c71356205c40d864b0c7e193418e889f10ee209c3d6816b21920b7427c808100b203041048a6704561732040c02b2c81016621f860501020164b2e879881030204051800b2761028e80691cd1fb102060ee82a71f9101fe302843f18aa2fac7588a9515261aa402e941116d10176263822106a60aac26c85f50e920a5c14c807f11764c441de83bb1052208c104881921da1fec0888a87068203ac02e815b0f862034120407f85320a5c26386a907220c74a508209106a0ef4a7c40598c0a405439c91cd0432085c7e9905f2042192430484ff05aa2b4a02ac6051656020435283570eb2240c8768019015e1aec21f8ad70556016402a807f0b824dec3ed80ad1df6003c0b285011f7d01fe0038b550f3222ac58c8ed10a690156b0583da80332cac008c0190472015456b8b05002201fc509808112d6087a040c00716e501fe43991791fde056415f926a806b466c6e24011960a2b5c00c8007002232fc02a89d10472274c10f40118032015456b80110c0e01fc4818035000e4f1c682403580fe240c439885d00aa00443048ad70382181c01a82ab003208e43028421035e045426c9339115e09fc27d8447019e0b5c20380ed0f664784a4980a3010220e2076c007153d01fe02a80110c122b5c0dd8607006a006411c860522f201fc21080ed146603c408a835b035e14c48ea890b02b60574271810a81e303b45198ad700aa0064008807f21da18240dd8607006a0aac11c86050bea1d2407880fb0ff6138c272856d022a1084155835b035e0d044858225021721843d28447089a1f0c06780a281f728cc21091790ad61b9c08581af0aee242c0ad815d10c2111c2268405019e03eca4940f181da28cc56b80550032004403f842122f218240dd8607006a0aac11c86050bea1d242b584df02161fec0d7850f0aee242c3fc815b02ba21843d28447089a1f0c067949281db2b5c02a8019002201fc21091790c1206ec3038035055608e42fa874909b243147f787fb02b6057407680f10a1e141c3fc802109f621e443b886112124ce40d780cf29262a7cb1f40f181da2b5c02a8019002201fc8bc8fef02ba056c15585f50e9213643fd90c5084218240dd8607006a08e4078802109f6101443c887710c2242499c81af019e524c54f80fb8f86211c3d287f908d2189c1f040f195ae015415580110c0e182400c807f22f243142fa874909b21fec07684210e6603c42238861121606bc6e440f180aa101c56b8011038200d4155832f01e2044413f814310fa21dc415890905b606bc58640f18b86156444488210b42128454e94ee81db001c00c407f800e17d466984d90c12181c682835b0eb2242443b84fb05561d2426c87fb0e66340a008cad70556006402a85f50e9201fc338812d0022334c26c87fb000e34141ad87591212209c12c4011825a45e403f8223044a19fc3388ad70556006411c80550c0a03ec5198a2f022a0d6c0d7890b121247dc413861105ba0b641dc813b002203c4076857680230044a4b40fb8bea1d2426c83bf169a25849a0877d2c6e1fec07d88bd0a0e1ccc431887b088e09fc0678153153504562b5810a80ff2b5c302856b00fe13645798115120607ca08ac07f09b22bcc3538421145e28cc27284e315ae0aac02a86050bea1d242b590ed119e042c1ad8759068224240ae88271cb60b74103813b022a1f4c404879f0f7618940f3407f95ae0aac2fa8749025a01fc3fd412d80322b5c302856b116a240c096934103e7042c0d7c35b0ec104b609680071a0904b61ad918880ff2c1438c80550c0a17d43a4856b08421a9c467862300fe042c1df8b4d26821df4b1b8b4b117a101c2838863088e033c36b846d0259042e0858d6280ff1a9c3a485f50842233c35e8ad722f20aac02a863d06b61d842bb8a0f121624240ad815d23ee209c9a0861105ba0b645198d5b077204ec08a86350fa6077c0d7879e8033015456b86050bea1d240f9856109b200644f989f11752319c35481c305560d64110807f051a48542bc8251040a082402e80a502221f0c16e89a1101a20a4411815b23ee1fec30883bb04831e9412087ba851b0d6415581c309b2205c413870704b30b6439a8d02841308841ac82ab03861aa426c87b70f4e1f0c40480eb021e082412888171026227c38390ed0682057412086110f7a0eec3cf42418c52079a104c05d014903ae11083590556070c35489a114220574052407f8c9e340a02ec35900fe10ac10440198c0a07cc2b084d900aa2b5c2fa874908421a9c1df82410b820a8c0e18019096a1df4b1b8b4b116a22f401880a10b121504203886310f6111c457827f0936096415080eb051a017453588710a0e1ccc54d40eb8936274c07582210dae233a150c64d01d50a3625a88bd10f622bc087827f0d4e10841df8863088e13640e18b4b080e1df4050896100fe00c445a96370bea4ee402e87e910b60a3425d86d90542324a12cce61197e2a7c15587411176141c12c42b9a3ca) (ReplayFast.packedGroup 6 0x2b4c55c829b02ae51d43cd87810f061adc3a6816b2ac2025c0c480b905f652b4998958b062d062e330814515720a6c0ab94750f361e043c186b70e9a468c0bc87112ac2062615184a30a9e08cc017417995722b4c0b5cb5b2b6205ac5b141579572446c941901515a62d6c8e681c31fb905160a28b6f02362dc40bc8b010d6e001c55c899302ad05e60a28b6f02362dc40038ab90882055eadf8aea828b018408d917e826b10840d5912080c30184569911b16de04d41b5905b06c6275c55c413582362dc4360806115a6446c5b78aeb09d20d5c55c837520b50186030813506e6001c82d835f157104d6030811b025f2dc40b48aeb25062d6caa48007157101860308b6f15d6421c48190ed216a1a7c08d8b71025e2d1457582ab06b605a410b82bd2526162459b815902c504be5b78aeb210e240c87690b502362dc41ad869f19aa2cdc0b48217240e34b40eb8b6280c32dbc34f82c902362dc4360806106c2416c1b78ab90536544c80a849b0e620afc99e83830cc2468c0bb8311054e14942f8406180c22d1459b812f0b32510c4eb8365157101860308b8b14120d4459b812f0a322c5208dc05911b904361b98aea81b30364a7a85868187576c35d80af016e04340d14059a1561e44061877100b207ea062caeb15da2ba456f80fd15b501662d580c300b204d4528811b00b2030c3c885a70b5616b43c3895714a205642c480c5026b13c425740c5818a04d455b8ad10442090209ac3ef1216242448188a7114a45e409a8ac91586202c56341358d3e0c7c082963b043a19dc11091bb156903165b48ad315721a7c11e405981861e442d38c9d0b5616b42ef805909da04d41be818d1d2a027c0628b39168e2dbc5b58b1715762b5438f84df0d86109411086a30556501209ac7910ee2293402c811b8f22030c27685a70b5616b43c385db0b121dc401582f116362c1c58e81db158a0fbc34f86c30e3e48a426f80fd1216232c5798b23114e3a540c591ba80b3169c2d585db0b121dc40158a5100b22c6c58e95f924522bca02cca510bbe016452980c581861e444ab877100560bc4555822105361d74aa1959280b3030c3c889570b4e16ac2d687870ee200ac3958145221e2ca41788b07163a2aac171869f04421d7474a80591205030e06183191bbe42ac2d581450d261dc4015821e8187030c2ef89cb2301030e1c380c305f208c4369912d052645f4105836f0616463c2f540c385f240741c38783046244b4149820b01864cec062811b0696198208dc2c7023503161a5960d0311030e0f68f9505f21e0c1c38231052644b42eb81ed01861984062815706de0a5a062c0c302f205ec17c83870f0644b4330823903da407416e8d52818716ac2eb82f903da0e1c2e0932f026a03140bc817b1dc2030c6fc8f0c818b1dc40f682f90b5600ac2e0932f1e223d8c0628f3c85f30be4855430ba00e375217cc1ed267a16b491e838707bd0bde2428f8d071e0e547f641eda03a1e44a4282bf03da0bdc91d933a85ef4074aef91a521561e0c1c3912c85e74f5c5ac42f18ee2227216ec77100561e44526836115890b5eaf794d285ab052c5a042d3a4721c6c2c781c109b223ac15484a906320bcc43992028017002c2af40db8c921b044ad81c3116a036c51b42cf956600745eb42cb8c7a26bc0f44011802236f2160c79b20b50ae65ac831f273e2424452963b16ae0ae45af90ab02d71c9c3a78389215a07c49ce95771b7e05acb0e84a329e10ae634f86c10e36331c04a8ae480930ca41958048826f4bdc09b92dc841b0cb48d1820c854f3d042f78cb2851f4f6c305428780ca00941178bab03d61a348b680530afd042638d84d9239649a202ac6c300a903262d48a56811f10dc3a886b328964adc9f2890509821184aaf808f02120f24294822f0191025e1198097050e0a3a151c2c118150a866cc801d1b710a660f383ca852f0c2c1a3428d9be24052145cba116d909c61388b7284ff001c5bb8c1104b20dcc5f888dd182615241224259800e2ddc82d83552b7e2fc2128c28b19e5006600c8cf48047008c014873106ed09063568104847b0884082422586fa2e1482d421f958a0c7c593421b96b60c7c5664219801612220a5c14b0435085e1ab8d70818b031488a420991662be20f9c89f0595079e216845c838f1d3c2fe41c18e920d9a0ddc01d16bd06be7a882d3207106665688ae9156e26ac5ac416b8de61bda0b2cae30452165457090d515b5054e55f84ed06be050e0038aa4811b0234219412d853a0a6c15c412781ca106429a9462806704f401984031d1904561d383f7078104462fb85f507f604444648656822317e42fb83fb07b9014610580508217034c0cc40fb8ece4a0c35c8ab281e3107c36186a110c2219c453868108963cac11e843481db0c740ca83a081d71afca0640cf87020c7c4ba40c1870208841aa8a5c815b10d402c88d681471a743e5408191e60f1c478407f98924a0c62c405d83861aa402e941080ab1d24093401d803a015400c86b716560dcc9e4802b2c79015600e8ad700aa32ec0038b9920a632f200ec05515de275c5b9801d15ae2cac99e815901022fac03f8bb081030564352836521a20f6c485867f084a206490a829b1a5d01fe604889b121a4e7a01ad33d29ee05641a883da803b1b543a980190a6a2b5c595807f0102))))) (q (q (q (ReplayFast.packedGroup 6 0x30c461b827f2cd630d203ac07515660d7c82d4075819e01d418f871b12e24f745e940cf82d6416a039c0092236001c037818f02fa2d2459f821503ca01cc0d580ce835f00241b990e48323053c6ab417d83c6326a03ac25f17ad01ce58e82a1186a0b9c5b4406f838601bc03a85a30bba01ca03ac0090b0605dc4774073846e07fc0c781ed0012446c039817702e605d4652905b07a6520c0d74073846e07fc0c78009043a060c03987670d0e161413a8ca480e71be4130858480df070c0378009043a0d44a0e8043031e001c0f6911b03f501be0048fbf031e070c11b8007046601cc2d1800903fe01bc0c781c3046e001c0f68043046601cc2d285a300ea16240ac89070012446c80a823d05360e5466b8915219a4cfc5ca407583fe16240ac8075069a06441a88ae9055642cc4664075801201be2f892db00de26f40be8ca480e7063c003800922360194039807503ba5882039c0090bde17b40e880dd141a435403941d1801201940c78007045e446cb1081eb03a24734706868d1ae504be88d812e84670024119858302f623ba119c0092236010c0c78237000e07b42d285a3048257fc10e835103f708cc097c12f03f6033a119c233045909861d68ca48483053c13341ed8012446c569818f0012446c00380430482026e04d823d019e4f2c0f642418012446c568423f801209fa11bc007282e002411b957f0d6e10c43cb81592b3e16248a1911b031e05f4b2c849b008608b46f9801b047e08f4569422d845a2da211fc6c11be6006c53f829b171908de02180070d6e0024acf84310f2e450c1a89219282e446c0c7874d02fa59642648237202a198413094f3079908f614d80ce846f08cc14d80cf157108ce1a1821f95d22cd43898ad0843b1dac759876c8387070c00380092236010c0c78b5f043a2e6465e826918090876293818f0ac22af411f8ad68387063c5af80070012446c021818f0ac2070c60991430d6e505c2188ad3185e1e5c38f854502fa118c3bf8c548387086c58280430012450c35b84310f2e05f423183b5219222fc4158b710386414cb1c8cba8437001c55e41e595a62da46c7954917a9078e5fc8c951932414c0038b8e83b7002488d418f80124a0a075c64301d50026004802b805601645954009801205145b44141888201b40ff4009800e050455b818f28ba05040ed80070702516448c91f7156619246f9860d037225c418c832f0012033a0edc007031e0504a7b8aa4831f0de40c741bd800e2e4a0c7c007031d06c631e8643273a2b3a0c7c37302822a8c55284f51555033e55986491546033c552418d808600f20a0d5bf031a2ba40c7818d02822c4c060963115fd063e0c695bf068605040c78b2503624b2c0ac9605168624b4b188b5915fe4a2c13e8b3503ae2d820d8c8332386229448e916516c24e748ba863d21b22cd20c7d5bf031a2ba20a0c1410d8a56fc0c682390e360d0c5689165063e0d7c48c8917122a24745c388c7104e229486687af208a586414286af124a0e841cf863d031e19144e080d1225e1e9c0dc81b10fba202416c82df055a078c31893971fc23f7c17f8f5a828356fc0c68ad115d2170418f871b0702045c04e899f142e07948fd80d10282101c31e81bd0fee4e74540418d83b651741b981db28ba1a8c14d86c10e36086ca2c8dfb123218f4321818d044207a210dc6a305361b0438d838104360874573939d157e18f42f9421d8e36190c6b388db114a586455f421b925a076a106c2b7196e42b40f8853d00a5076e351871b03b60adc1068649007208dc46d420d841a076c351829b0d821c6c3a3821b043a51646fd8919122a247440c88a7219a1ebc899849b059601c41aa822111a2260404f841d0c32277210ec3812c62318210dc44115c90836b3481da83f70a6c0d5821b15ca0e0430141dbab7e1a8c14d86c10e3601640ed81fb03da0c7c1af940d0c060e0416541fba0a619241228bf483b706fc0ed41ed97fa01b43d041db83562b320dfc6a305361b0438d831f09ea0b2ca0641aba0a619241228abe83471c6c360864912b6317c44f91f70b12236c4e7418d8d460d44277418b99ae337c0b44179a16e1dea0b5c35128ba05ac1af8c3115a6192461a416b97a6276c5ea410d8f2a01643ce4097828a2d4402a8b6f012e2dc43878b3702d61624086416b812e2dc40a28b5100aa2dbc34f8757120642d448588a70e1e2cdc36091af19ae2d8c1bf81be821b21343ff80b989ce489204bc1452876015605c88dd00aa05145a88097160202e40038ab9053612b40868bb702d6402c26580770fc21e14a3a8483041a0f7a0b5c10d0eca1d8c0a280b9176e01545a88097000e1d3433091b723464714246878128ea05e415184a32a5e56748979125215a53c4262410d80aa2b4c0a28b51012e2c0405c800715720d7c14d84ad021a3fec33091a3238a0e24673410d800e2ae405c829b028a2d4404b8b01095a132c45181568173001c55c805515a60d7c0a2809716022dc43cd8441021a416a02ac0071572025c580805516e21104b348aea80ab001c55c829b028a2d4404b8b01095a1a841bc8b2701720d541108e9502ae2f9c4518b4500aa2c520abc8b70abe42448db900c8173187c5754097800e2ae414d814502ae1e6c8558ab90536055cb188ad303160d7c04b87631ffd025e0a296310316) (ReplayFast.packedGroup 6 0x544a429483000e0c7c3a691a500a256fc0108045202a1d8c3b2936905f61f3c88084d1101e119c2da81c7116e3dbc1448f5f1e12031c0ca8290808b0b2400c8009000e4694937815100ba0e2491c8044804300248d2926f02a25214a41905b0f0e016c02e923900420e54820405d860a2c9202dcffd1efa22dc2e485b529b5014600382c900320d441a9835f02a62aac021818711d900de855801980360b2400c803700a20024595926f24723ed2028c2c90036006401b95b31f2900de00495b302a2002459592e7004f48e4818402180123e2c9378fa08037006408b801b0e3656fc010823905922b944fc92f527b9008600482ea8037006408b8143063e001c00d4019863e001c010802700322a9400dc043155e23ac55540198042006c1c0809d0b8a0062013c02100360c7c01b95bf15ba23ac0134037870247ea013c71b063e002427a8da715c223c485a886f0c5e2b6c86a8adf0b2643c48d7805a80430b2418f81930036001c55e835f00421c4400380090f362db482d90152432002c8d291b71899006e003801b157a0a6c5b64021800e2af41648b5f0f622bbc02181bb0021006e1ca831f0592002400d82290b8a164c04e8b870d82009c00880430041009ead38ae88043059456f401b8e360e6c1ca8197063e002418a9335122e209c45290bb2c32154c31e8205003644bc0dc82d905be0abc49f95ae80370e5499a8915219a0c7c0048315000e2aac59093d72942096c56e4019863e001c004871b062a04840bc4011802256fc0be401180222cfc26380190c7a4e748cd8d948033004459f84c70c7a414c320939d1b2500460038aae8013004400488dc8023001c01081db031e002400c91430eda1dac34186f320b601740ff80110ab6006c0138ba506be3042013c573202a54ac013401b802200640ed801b0501009e028863504ca42a2008c06f001200648a1805d15e61364010818f03b6001c00887490be217a40ce8589004e53240b98b3104a200dc0c5891716021c6c0f98258804f0f441e987c1004e01e405880e3048640542b98ba480bb0064004818f03b6416c3b586f30eda1a1c3419143000e004402e8ca505ae4b6c1e993f90f8218cc2f880792906038c1219015051a2acc8cd89b717c5017603780190012063c3b6869b0d0e1a0c8a180070042004406b801b02fe06740ba80b11662009c1e8805d0bb2532403a405d892a429c2cd8d2d00ea2c4c0398b0e8037006400881db001217c400d948501be35da00dc0092286001c0c889bc8033006c00c8009002201842f785890be215041b9802100de063c02e809d04da2b7202ec1db00de063c566823f24e62b1200cc0190037002400d40198042063c004837306a2001c0ed806f00ba0ed4ae1807f045a0064574407f825e026a02ec009002201842f7858906e6001c01081db031e01744a6809b15ca13d4590405d80420dcc1a8800703b601bc0c7822d06860174064821e80c30dcc1a88007004200440ed806f031e00240c1806116a6119460383b500f2038c80a801b047a01741164061830600440c7800900c217a496d8ca51602064c1b9802103b601fa030c19306e600840ed8061160201fe11f811715b101862c4818306e6001c010801103b601bc0c78009194a0f4c03c80e3202a01fc11e806080ff08b45b483430e364942010c06f03b6063c0dd4011ab7e004200dc06116d1004600380210de6076c037818f001200448a1835100362cac116807f17ea320c63f89fd1719006e0ed8009031e01bc01086f30022450c1a884c10ad6006c1508b690e3600646008cab037a0c7c9ee93d70fa1006e03781db0012063c01086f30022130424d8df3037601fc575871b01422acc638829b0b36006a050c71b09b21d24324933711b623640f991592b5a2fca03fc18f0d6e126c1c0899315664d3455c405d8ad60a845b48019180232ac0de8c75041243244888c7880330e0427a8c4b183631145c184250d5208849c340119dd6006400890808033126c0b5801904a200dc6f9805d035e178c6328bf101b62e2201bcb6918c613d46084011893605ac2b583bf00220a845b480cf18890046559829b202a4694483952d231e40e436a90a9041618d405482cb063e110400840218936076c037818f0012170490c87670ed61a6c35c8eeb004244740bd807f02d606040c29081006e01747df83bf1df63db47ba80fb014252ca02ec01904a206bc0d14037806e1d9c35c856b05422da40d583bf00b906ae92980cf89ea32aa03fc009247d0086004876b06e6063c037856b03b600243b386b92432126c3aa816b0042007415082cf002201fc14d831f202a469481c4021831e01bc0ed849b001248643b386b902d63bac59e80cf0bc617542a0802116d2201c137805d974a2794631805d182100860c7806f03b6126c00492190ece1ae40b580cf0bc617542a081ab035e008422080fa835f0e04128934d15a655245d341ab80121d9c35c869b2432076c037818f035609bc0d1cbf11712068c63241ab995a2ff40df80fa82d72bcc595822d02d62fd46418c7f20a62e320b5c38108822acc9a68bbc819f063c00492191dd61d9c35c806f0ad6532401e8af3165601d65928add08822aaa039c3bf0d821c6c324966b2bc20e44147406f800e01bc0c78009223601cc0d7837327920dfc58e8b4500ea)) (q (ReplayFast.packedGroup 6 0x10c0058b1c8087008400581090d1230d201fc0030d621da4012c771002f00243cd400380060024002877106f24ffa001c03f004e164c0038ad30a8e000c7618024800700fc56980270b26151c391805d0086137c00b80030a2647541ea889b00ee29c2021c00b186900c686783328007009c01f805d15a6010c0348003002f21bc44388f114e2005c0e2400389be151c3918593000e4dd428a953307aa01dc3bd8a711232245c48e87ad23ee206445287af038a1cfc4928031064601d42e880d5000501de1c0801703c2262203ac8450ef501a6003806916f5005e1c0801680d30d545fa400387f6024c001811f0fc642c427b896f1a16268a001c00301e611549604031864a0c8c1fd8747032e148c1c9839d0ef6245c01887e3023e277c07a8453022223a2018d0b109ee00c4125896e8087137c39185930952010c439884a80bb2b4c2a387230ee2140c0048373031a135c0b681930af6002c564403f804e1c8c2c98747000e002c01f805d06a60aac1c096570ef6245486686af1566159c26f8b1c80bb009c01f800b007a008464140439102220c8ac8917118219d4034403f8e46164c3b88503001600243a6854309ae010c0ff86b700ba214400684a90326126c4399247076a237c232919f2b8e16dc2af803e80bb0b24023c00b0021010e26b854305921c8c2c980070016004421081c124e621448d382e524a230e400684a915660e542218445059a19dc29b4025808e2aca00dcc8300422fd200bc05d17f9002e0048cb3004a01d403980070086002c561892712462a8c55f8ad104420d543a586c3094a0a6c89986a311b2238c866881511a21ebc965833b2b26107c211842707460acc158963f1005002e00580091966009403a911b2c622f9c265801700364b9445b90908037002400d87870abe06da00dc0090109002e0048cb300ee0de400d8b7100162b5a00dc07500ee0de400d8043000e002465980250b2a45cc48a90cd00fe2a8c55f80c125962b040ac88e680ff008455c94a115d5006e0048cb316322c5400d8ac280ef51740218007004a01d4004854b00ee16242de807f157a2bbc5af8b712a962b5a03fc043000e0024659802500ea01fc0108b15157209e4575407f95462afc5618ad3018218bc5608915137e4efa03bc0090a9651740218007196601d46c0807700f2006c5518abf158603045604079962a2ae458080c115d501de58c8abd16be158456b8a1516090096012807f00f201c2012c0250b6201dc03a8009000e0de4659805500162b445638ac315461b0c25287fd22662b3446d81b10d621c4428f88c511ea2b3a03fc37300ef01dc0029527004a01d400480430a9624b45f384af09e209d42af84cb002e22dc8268f71066241ca03cc02500ea00241f385bc80ef0094a2e8075001232cc02180731c9a2b0c56685b1158e2b443fe8ad280ab01545b4406d95ae00845b8402580da0dfc03a800921560194b1e802503d608bc34195a280db42ac1b9806d06f2393203ad0d500e600240218075196601dc5fb8c8f191a31ecb18892d15ea58446454077801232cc1868abf15d62ba4b18892d0e3e14cc68c8ae480eb010c86a807703ea01e40048cb32c62001c55b8abd154e1484344807480f301dc0398007154501de03b85b308b2002412e4077a1aa01cc00480770282152c56b407780e600242a58ad080e701cc0108b6880e7008402a40719c9a01b6010816916e1011e0368047021a416c1b1835529ee32ba036c0470ee200240368355058101b6adf8ae4808f01e4036835105361a8c360807300e209143bc844127164fdc018863d11ae0e7c1d18083273a44cc10180d3027e029420287c323c234c49d080470fe629b40858fea80e701dc0398b5c80f301cc5ae838100ef01dc1b98bfd004232b203bc37900f201cc03b94591b7501e6039838106d632ba03bc91d0f5e24548668919114e2064039837906d629f44c08cae80e701b41a8829b0d461b0428e807305923784a1c824d080a080403b886d22de481c3848659027e2244416832680ef00141bf8ae50ea6083468b406d80da08843608077195e0b2ca1c407780ee01b45ae407786d601ce56682b9012d01b63b8800706e62acc572806d00e5010635f950f008101ce57d844116bd01be48d8cfa80c317dc3628a4280bb18f432081e880b71d1c85a92e30ff5014691c95fc808b162c0404027801232ca010c009001632ca00cc35f05360e92005c0210032002418f80450016009c003831f0e9a2aac02e86a320a600dc5908b230d621c44ad386cb0e4e2b746b6941106fe06e4856965b07560624a69400b80a2011401080070032002418f82c925ce002c6ea92ef06120bdca2e81dd0f0e37cc98e87e500c2422402d8103103d018668985c71b95016e005849b13364224427814f02062ad414d82d080a30084284404580420c7c81c80450042001c00c8009063e2c9491c9031156e002418f82c90e9a157c977899b2112105c03b86d10b6a10b408181b316c2199c89782f2808b0114010801900120c7c81c8b25247240c4973902d1f2a0f7c2e3878720690116010800700120c7c028866106124714022902c80a3001c18f82c900a20a5400491b71bae066435b8a6080a3039c3a68009024e5174108912e808b11ec7ca40378e3a03aa010c03700120b2493780190e56) (ReplayFast.packedGroup 6 0x58243698535081a10745cd82950d3e242c48188a722f21b7c37086bf0d8618f45738c6d2ba61c9c85c82771b61026e1ab8adc81270d5c0d2408d82fe060c3f64087a41e49c465c40858cc648aa041c94b122a0d6c62791bd219502062d98daf0cd901fe057917b03fa0dc40dc83b521b901de04b8b68802301dc0408b49282e2c142d184e7163201fc2ad941d22da56e43ed85ef01b205d40088dfe80ef2dc42d48076810301fc28185c10102176429285d71f7e3db484d80d30245020658c807f0ab602043ed85ef2136429c2378f27011a1402040cb19165613640038541160a4b5c915890910ee13ec1da87db21363294237938d1e4d01fe2ea808300fe020458c40838baa1784595896712d6001c2ae855b0a0617045a481631a2a45b41f390d502b2037458295b92bfe2b5c355816f00ca429c79390811ea22bbc0d0859f076e043c08288a1010e1e92040c5e30bc2126c0038b711656259c4b585c10a822db426c869f17361b0c7df890b1212229c43b86df0db613f406886550ca604e203fcb7100ef001c2a0810316ce50d45b6407585c2473a001c003018901ce001827080e3000c1d8406f800607e2036c00312ad01a600183c280bb000c9f340598006258a02ac00312bd013e001810c8097000c3cc404580062ce2021c003162d01060018b6e807f000c5a3403d80062ca201dc00315d900c60018b64805f000c56a402780062c0a012c003157500860018b5c803f000c38b401d819a47a200dc04f046a03e41a7843b087a0b1c017401780062daa008ce0f1e4d003602c956a8017000c5958b1d020e2ca2004c0030449001e5b980038022001c5558009000600440038ab90016061a004c8dd0007000c0038009002200345e1800b1782005c5e3802116fa0de41698bb2801b0024659801d0036005c3a6838114e2226c006801f2c622bcc0139268803f0044006801f000e2ef200fc00700422dea006c01b002e00741c08a711136163c00880070012136415a80b50ae2245433f90cd1792007c5698b770d6e003200fc0092c620de401f401d8036005c0088007001256fc5ca802116ea0de41698b8c80370044003800b155d005e10d80118022005c59580110006006c0048b1f000e34ec0108c212c622bcc69c829b095a055a00dc00b002200f4593801f003658c400e401f8042007c1aa8221164a1a8c14d800b163a002458f8b07158a02b41bc8e94803f2c94110800b163a1d240048b1f0d460a6c562963122ea2bcc5918421008100760d28af2802f004400b8ac500422c9a00bc0112c622bcc0058011007a005c58e8add04420d541c0803b016a1bbc01840178022002458f401180aa005cb18801d00123f8c35b8021001a004400180172c62008400f88a3158d007e00b80091fc60074b18802115a22ffc561401180120bac008400da472136447583ff0e36163c0e0857b0952003409f887311e2126c0698051198613f48cb83b507fa03bc0898207233e1f644cb90b0803b005c021963100160084564401780123f8c00e80030016007c596802506f243d400b800b009500963a68025004f135418940258086002c57b80092472002c59f923115fa56d200fc00b1592002c0108b44803b56fc00e801f004e0094022807105690116012801f00d9009600f80450049011e38e8da6808b0d541bc801720b5009600e8027003e2bbc00284d90e9a0ad42c7926906fe0e0444d820d00dd007e0048cb30006009400f8b36804b007402a962b03b2002491c800b030e325c9118b12803f002ca07401d803e00740018af5158200241318379004a00fe1698b00804b015400482630016009463381872446318c5ff8c5a804b0de4005835520b6061c582401f803a2b045f0800904c6407426c815906e608c4889837f097a2c1200ec0211601000e039803f00062b4a008c01d1891000e0138003002201142a1803f004a162c0038379008e017488d8b69003e2e9c828909f06aa1e1ca808c64803f150c2c5801e80bb140c004855e808f00fc0018b70808b009c0018025008a140c00488b6808b0044579923522f222a40088af30b16172c2568b24807f00940138003002200fc57f9235112e21dc4418b250e3e212a01fc5470022140c3c78af3001600242af82f52145009601380030022001c0049631007e4a0c0128b9d0f36011c36587272b7618f4562804521b1011eb188acf2c62151c0038ca8807f58c456696310d6e10fc01380030022137c2c58007004a2e7438f85470fea1ff468c88f911e623c41da88a710ea21bc9ba851507ee0e9c01f83dd10a61f5442481311ade045201fc01520fe126c8cf8b78804b58c45684011800e002c01f80110d6e58c40128c3116fe2e7461a829b0e3e151c3fa87fd0c92346447c8c17076a229c472919e804b58c40234011802200fc003800b004a363c5ea8ce316d212b458e9249251e21e433a88a722650096004879b00160092008c8dd007e002c672805d002230da02ec03f001636440038bd706f22c746a28d990a8649241df8b4b095a21e482d88610492112201fc0432506002c012800b169100960c38b1c8007009c001803f004a010e0058b44804b1c4402180252431010e28181ff01962da201fc027000600fc281804303fe1dc4004871104e5010e2c987710086063402e84df23aa226c0388a7080bb))) (q (q (ReplayFast.packedGroup 6 0x1d84557806315ed021e0258b8b29ee09ac1b786c500362d0ca1c86431689012e3b880870126023c48190b50132026c2c4933d29ee05dc659804b04322d0a04dd1af04d502666598087011e240c8bc858f0e6e452a049d3d1010d023e001875a810f021c0478914810f32cc00187710126021c0a591750eb6240c876821715c2041c56d40939966139c049838101322b6c2d7922481331dc431780a08127000c8b292f101261d6c48190ed01322b6c1f38ac309ea2c5204cc4e70b5e434c0f7815915ce4cfc1f38ace81272c8c8ba8b06811f000c5184087810e000c10a808d968245a43ad40878006163c51880b3122a33ea03ec69f0d821c6c3168cc70c7a190c03e407f87022234316405d80ee150400b803b010e00bc15b807f00ba0e04107408780ee00ec2a0809c80ff15049ce92d10c7a0dfc107407d95ba2b849538d9a80cf56cc07f92b100ee0c7c006802f15a22b3c56180fd158d015e38d8003009e416c1b5836f00261d7448488a500ae019c5928ad1063e42ec1188da70a822e2c5a192b90b1217b415f89c680cf000c027905b06de004c1b5862d053640548d29039063e06c202bc00320b60dbc009875d121e1ebc48190b5121222941b5871b0ee2015c360886d11a6544c1bf85890936464459782470bde0c7c0c9801880af2cd459291c115a100d604a8b3280470afc3ad8909114a025458882ed1625004e5558035155a006c55e80570006004c0118aa71516165c65991051551004e00d8abd00ae00d455684df0006026455987591216242448191f710ee220c45291792c5a2ae438f854504764bec74995991322021c1dd813b01de58ac00940238d662ae401a8aad00061c7c2a2875b1212229464f90bb004500d601a869f156d00d600d8abd006a003465940359556006c55e80571156228c5544023800a2a8a00dc067154e1aac00d8aaf22ba1084554807d00fe2ad4390967d154a00d4555401b80ce2a9c355801b0ee2000c0118cb317160f9ca0e8aa5154605641c0851080cf006c001806715524354557808d0b1208a48578905156a0f540478ab3241e242c46388d51571023e00d806715524354557808d045242bc55a86c50e421accb3e8a611549023600d806715524354557807f156a1c8495c8aaa80ff006c98f863d156e18b455c407d8d822ada033c01b000601f4659941700cd01f63b880030046019e0838aae80372ab400d8067155d006e03e8aa70ee2008c659801b15465954552807f0b120524b22808f02b23384559407f80362a8cb2a8aa507022ab48c989150f56225455b401b8ee2008c6598aad057a2a940b78a0900362aac554837f0d922ae42a2878a80fb2ab455587230ee2000c83b8761155e35ac4818023155243b46598a090b4a2a94b2283812cfa056419f4067a0ee2aaa011cabd156e008c2c485950b262aa405c8aac8047008c03383810e422a9404a8ab480af2abc55b8aab24662ab402b80bf03ea2aa203ac04f001101b686981592521015e9a88cb2806f013c46e400386a253dc0014023860e2e6a001c07f06ae2bbc0118cb306ae000c01b858f15c100de0118cb3006e01b43f8835700ea015c4d8830315b2320c031809b264501d61ab807f15dd015e0118cb306ae00dc0018b1d19360c541cc92aa80470d441ab87f100fe01b4001803700fa015c18c802300ea2b640468093193632f42cd8c7680eb073c08c80af016e01d451f40938d56023464d8c83147231da046d22b1212229443b890b10c21aac0498589011a45ac38d90bf03d102365a4808d1909024e355932316924b5c642402381260bfc17e8301004616fc295804f214d008e15d8119033a04dc0e78171056e001401185df1da255e424e8ae70cbe0b0a011c55b039e008c4e18439018602aca2b840b15b2013c6524093809e41b202bc35700da4dec56c800300fa0c6403f87f106a21d14915890910ee229456e8057169232f426c95991922075c573926d262e1f9c658405786ae000c01b806d26f62b64355922b120642d456e8909114a01f418c916b15ce024c64d959900ae5984643409386ae41dc0eb8b3728b23232046c6ab09b204d203ec04f011a01f46d48fbe811b40541cb903880fb013c3f8803706c641b413d808d00fa3c9a01bc35707160e34036807f0fe20d4408c80a1006e013c80a4037834e024c34f888d006e18b40f4840f196902860b48cbc81270d0c65d407d80fa3bea001c06d00fe1fc41ab835101260e3c1c68003009640540258cb3054a04641f3819f0abe0c347dc400386fe1d4403687f1000a0d5c1f39575041a05340018ae681371a9463f409380da01fc3f883570126026c65d88b3266a24543d5922b15b2018c95e8caa81371a7c049835700fe1d5c48190b528b22bba049c35700fe1fc465e8b691906024c0a28fe281271c3c1f38b3680ff01fc1ab8ae880ff0d5c1b18aa50136126c3f8874f06ae0d440498ad900c61aec05780a518fe046c58f84a518d201fc36880a0814b046c1ab809315b202bc35d87f100c6026c24d874f06a232cc2528b9b121221dc05286d1085a072c1da9457248e075424985b504a601fc64540a59736240c8bc92d3015e1aec0318c7118da06d403f90b9052a107433a845f2282515c31e863f1495028621681cb04a659d204dc94f06ae024c56c835101361aec3a7853b044e) (ReplayFast.packedGroup 6 0x32cc0028013000e000c00f8007158e48cc86993bf15ae00045a78ac0804710040964021800e000c0028013003f0dd40144005806e007c0028021000e000c659801b16561d6c481917907ce2d243eb800122ea2d9c5b880070a1a005a002c037000e007c659800300461d6c484890d10ee220c3d6800506fe0e0459d84d71ade150c01385890b2230643a880250ba6126c17483d500420b240218b670e4a20ec28b4025800e000c3ad8909167622940124027800e000c659875b12122cec45292c5004b0e4cacc8b70800b001c001801f196600dc011875b1212220c43b82210d5a346c412875f0dde1ba40ac8025167635bc2a18335006e2cec00f8cb30b12164460c86d5086e001c001875b121221dc92383b515ae00142a18d6f1106242c4538819289620ec582851724920f545af848f002e126c0164025800e147400b4023800e2cac58d83810b2612e2010c239065e01d200fc11b044208e40038003003e005c14d851d16ce0084015898d202a242c40c81d7273a42b4ac98de701ca0fa41f2809f0532079c6528b048043005c00086c3003e001c00b851d16ce4bd4a1c401f802e001c14d8133012d001e00380410e36011400f913506fe008415f809500624cac9a28025005e0c7c30b80168043001c020871b008a007c89a83810075007e00b801f007624644538007012a01bc02580390049007e011803f0042001c00f8cb300b6015a00fc023004224540038381000e0cbc02e803f22b200f400f800700821c6c7f784d9004e011c00085a90982013c2f440238042011400f800700821c6c1f38a7f005d008600b8051008200f448a80070e36016402a802101120ce4111802280a3010401e815912361eb448b88a510ee245400f8503000e1c6c02c80550cf2022c031802700c200141f382b7007e56340ad8425085215bc15880010f461f7c09280651966369c0289239232e2144442921c80cb16a44828f6b1d9214b2031c01f083e108400090d3007d008601e81591232011400f80070e8e194401080630bee00c40328069007e45d40384069803e001c02090d30002196ca0e8cb280cb056400f80270d664efc01385fb0bf2001c02c8055007e05740ad879f0f7e01944c9802480cb08e405780a7009e37a2031c919000e1d1c02286510042056448b868109621a84012802700c6018601e801f000e010438d802f055619949df803e808b007c00386c90d8a00048ba8030803f007c48b88a5008a010403095070079018648b88a500c1012e15f8917114a001c020871b00de586401781d306d2012a030c041007a01bc86c401f800e018401d8065235e007a032c007008a451c000803700e6164c5048cb280c3001c020838128b2005a02dc381000d015e694803c8097028c01040498ad616ec85340098ea210dc28d90630011011e2cd845280870014106402d8d461b92014c04f20b5005e00b8b248047136426e84db02c1005e01b80170052023c48190ed216a008c2e08b6d00360a2c10b4023802e000c5748033002e1d6c4848903008600a42e080230059010e45980170eb6240c484802d91062db400b801b166a135c01640338e56013c8b0402da16a1c8c00b919300b646bc1bf82a9023a2d82014ccb30236005c0018b6d00361d6c59a890320ee1c8c85a90ed1686451c000807b1412581434d8ae90686056419f8cc6804702445b64007806e001a009c0130049007e04a80308003010c0148b13160e000400f8b19162a01a42868b11070a471a00fc043000600a45898b9b1206012c601801e8003010c001802919662c1c3ad8909110621dc0118b190e9e00b45618005071242ac1068589162200045848d6f0e4a158a000c74f000a0e241068b11215616240148cb3008648cc0008b0b162a0c6438e9260805b010c0018029160e1d6c48488a5162a48e418f8743008e18f49ce8b108053010c0018b130d3e00a408d8b1922aa025499e81f70036510c0b7852a8053008c08d8b1880472c4c021800315b60e044368b14803f42d487691af1ae22c4404a8ada8037008c014804b03ae2d8400f80230052012c0eb801b0ad601f45b140238036000c011802d020e2c42016c01b0ad6025402b8b1500fa2c4a014c04b0036000c3a385f70e4200a400f8add09b21d6c48589091206231c47490b5055245941bf802d15b22b7426c87210bee1d1c001875b121223a489080f712161aac0308089035a229443b8861125624bc57595d702be0a141db87eb2a364ce427f803309f500b636a85a90e621304aea9237017602f41ea83e30c62077c1878317028e0124196812b042658840d440238006006c08386210e6200b43ad8903216a45941bf80231629015e0018106805b000c0838adb162200a639083c4803f015c03b401b8036021c10a804b0006007c58581d70119007e00d808715c22d14364871b2cf9006e04380930b121cc402580030ea2505c1f384e700ca45b4aa089a7283a1a1c00f809b025200a404e802d0c3607240e6832d003601e46e886ad0e360dfc9038bcd253500b688b8413020100a634b8029005a51243098154813b139c3a889a70c26588204dc68d0d2e1cc429f85390ab6485c790882e81332b646708afa8127024c273804b00065504a0e815901d22bac4bf8ada8127000c570821501062b245a283d7266a2cfc48a87ab0966)) (q (ReplayFast.packedGroup 5 0x180413580010d16002401a4005800e1a7c0028003001a32cc01b8aef0d8201ac005400d800e003c0028abf273e24244528aeb001a2234b0c400d800a1c6c38f8aef001a2b7a007c04f000a592c00788dd15dd003e00380172c9600140018aeb00fe21b2005c01b15bd001602788dd000a001c00b801500ed00160078b4912ce25ac00f80070006416c00280131d9a0dd456b802105561d6c59d8903002245e4876802302ba00742c485a90002482c005401da146001c001875b121e1ebc48488270026416c1ba85c10bda019c2f481930306005c0cd819d05b640e41d28efb01c204f414e829f003a42a4329964c8047416c9798f750b1205dc2f6402189be001c001874515ae0aac3ad890911d21c7c03b401f801e11fc007801f00422b5c1558007000632cc5a4875b12123b4400280130e8a008c1158b2b09b24c5c42640238556001c0018cb30eb6240c876890f0f5e45e448588a710c2259c4b5874525e6012429a9175160a2d9c355842123aa009407682ef0046005a012c3372a1e005a010ccb3000e000c1c080b315920aac041824f0e420b5200fc0070006416c002837500250056001838110d9003e01b8007003e005c9cf890321da242c453800500260cbc0078cb3002a07c401280272c0a55040ac802100a5009e9ce863d0a5e1b3c0f8872f0ea2001c00082c523a61ee435a815901322c12012c1d7004900560078cb3006e001c00f8017273e240c876801521aa009200ac007273e242434f82ab002a001c3a28b671676580c59540258b465074143815900430dfc99f401587020af48b58b32801f00dc3a88005002617043cd8015087e1aec21880af0a6a21540074015800e000c00b80370b821e6c82d80050026089c00f87510042000421b86d50a36095412b90152c42005401290ad07d246b4245805f017a0132012c0070d3e0a0c012808519ba2c1200ac007273e242c453869f0c7a1b649ce8025002a33745af40258556001c5b382bd070201b45994021800e4e7c48588a71c12008431e939d02cd008e34f84ad26960214223844b053e008a010c3810b2a020a00fc017000a004c003800307de242c010801f0ce61b040144021800e000c1f78903216a008408d80070d3e0cbc0018ad71c9a44dc37487232526590c563401f804a001c00183ef1216229c34f800500260dfc1c0801f004e089c2fb91bb159d0096003800307de240c876890b000a004c227802502b20cf43748a650053007c013ccb3000e1d1456b8389215614ec39590e9004d0096659800700060fbc485800500261d14012870f00422b5c1c490ab0a760204013c589158200041d780f0804b) (q (ReplayFast.packedGroup 2 0x1c002800f0066000456b939f121222945b895b32c7602545b340018d82001c34f800f0006025c316871b0cfa00040d880070d3e025c3ab890f0f5e242445285890006013c82d8005063e42ec2a085ed032600641b780128003001c001869f0d82025c33e80050c5a190c324871b001e013c659822900d6) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32003 : (runProg 6 (evenMask 217) (s32003,get4 s32003 0) p32003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h58 h64 h78 h79 h87 h91 h96 h106 h110 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32003 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z7649,(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R Z4538 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z5336 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z181 1),Z3718,(R (R (R Z7814 u46 46) u64 64) u110 110),(R u1 Z181 1)⟩,⟨(R u87 Z1167 87),(R Z4695 u120 120),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2011,(R (R Z5547 u106 106) u120 120),Z2011,Z2011⟩,⟨(R u53 Z2736 53),(R (R Z6517 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3868,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1374 91),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5704 u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2938 121),Z6912,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4170,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1557 32),Z5081,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2344 u110 110),Z5809,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3243,Z7428,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3559,(R Z7696 u64 64),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R Z4575 u106 106) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),(R Z5373 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2613,Z6226,Z2613,Z2613⟩⟩,⟨⟨Z244,Z3753,(R (R Z7844 u46 46) u110 110),Z244⟩,⟨(R Z1205 u23 23),Z4732,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2034,Z5567,Z2034,Z2034⟩,⟨(R u53 Z2756 53),Z6602,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4052 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1409,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1409,Z1409⟩,⟨Z2220,(R Z5740 u124 124),Z2220,Z2220⟩,⟨(R u57 Z3010 57),(R Z7026 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z811,Z4284,Z811,Z811⟩,⟨(R (R u32 Z1629 32) u64 64),Z5132,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2426 u15 15),Z5842,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3318,Z7448,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z7736,Z88⟩,⟨Z1082,Z4604,Z1082,Z1082⟩,⟨Z1928,Z5402,Z1928,Z1928⟩,⟨Z2668,(R (R Z6334 u46 46) u110 110),Z2668,Z2668⟩⟩,⟨⟨Z334,Z3784,Z334,Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4940 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2058,Z5657,Z2058,Z2058⟩,⟨(R u53 Z2808 53),Z6682,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,(R (R Z5031 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2242,(R Z5763 u106 106),Z2242,Z2242⟩,⟨(R Z3076 u58 58),(R (R Z7133 u46 46) u110 110),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z879,(R Z4405 u120 120),Z879,Z879⟩,⟨Z1734,Z5157,Z1734,Z1734⟩,⟨Z2454,(R Z5865 u120 120),Z2454,Z2454⟩,⟨Z3373,(R Z7487 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3675,Z7780,(R u68 Z161 68)⟩,⟨Z1116,(R Z4658 u120 120),Z1116,Z1116⟩,⟨(R Z1974 u110 110),Z5526,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6418,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3831,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,(R (R Z4971 u15 15) u79 79),Z1325,Z1325⟩,⟨(R u57 Z2099 57),Z5681,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2884 u64 64),Z6830,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4114 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1513 32),(R (R (R Z5047 u15 15) u79 79) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2290 u106 106),(R (R Z5787 u106 106) u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),Z7243,(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z921,Z4496,Z921,Z921⟩,⟨Z1790,Z5182,Z1790,Z1790⟩,⟨Z2497,Z6010,Z2497,Z2497⟩,⟨Z3425,(R (R Z7601 u46 46) u110 110),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R Z7666 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),Z4551,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z5355,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2576,Z6114,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z192 1),Z3725,(R Z7826 u64 64),(R u1 Z192 1)⟩,⟨(R u87 Z1176 87),Z4704,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2018,Z5552,Z2018,Z2018⟩,⟨(R u117 Z2741 117),(R Z6529 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3876,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1379 91),(R (R Z5003 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2196,(R (R Z5714 u106 106) u124 124),Z2196,Z2196⟩,⟨(R u121 Z2942 121),Z6977,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4182,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u91 (R u87 Z1597 87) 91),Z5103,(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨Z2401,Z5822,Z2401,Z2401⟩,⟨Z3258,(R Z7433 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R (R Z7708 u46 46) u110 110),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),(R (R Z4580 u106 106) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),(R Z5381 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2622,Z6270,Z2622,Z2622⟩⟩,⟨⟨(R Z254 u14 14),Z3758,(R (R (R Z7851 u46 46) u64 64) u110 110),(R Z254 u14 14)⟩,⟨Z1235,(R (R Z4910 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2040,Z5572,Z2040,Z2040⟩,⟨(R u53 Z2760 53),Z6634,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4060 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1422 91),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2226,Z5745,Z2226,Z2226⟩,⟨(R u121 Z3037 121),(R Z7035 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1680,Z5137,Z1680,Z1680⟩,⟨Z2432,(R (R Z5847 u120 120) u124 124),Z2432,Z2432⟩,⟨Z3325,Z7455,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3621,(R (R Z7744 u46 46) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z4616,Z1093,Z1093⟩,⟨(R Z1946 u46 46),Z5407,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2677,Z6350,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z341 4),Z3793,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,(R (R Z4944 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2071,(R Z5663 u106 106),Z2071,Z2071⟩,⟨(R u53 Z2820 53),(R (R Z6692 u46 46) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4092 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,(R (R Z5035 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2250,(R (R Z5770 u106 106) u120 120),Z2250,Z2250⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7153,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z894,(R Z4412 u124 124),Z894,Z894⟩,⟨Z1750,Z5163,Z1750,Z1750⟩,⟨Z2472,(R Z5872 u124 124),Z2472,Z2472⟩,⟨Z3382,(R (R Z7508 u46 46) u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3686,Z7789,(R u68 Z165 68)⟩,⟨Z1124,Z4672,Z1124,Z1124⟩,⟨Z1982,(R Z5532 u106 106),Z1982,Z1982⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6446 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,⟨Z1331,(R (R (R Z4975 u15 15) u79 79) u120 120),Z1331,Z1331⟩,⟨(R u121 Z2123 121),(R Z5689 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z6839,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4118 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1531,(R (R (R (R Z5051 u15 15) u79 79) u120 120) u124 124),Z1531,Z1531⟩,⟨(R (R Z2294 u106 106) u124 124),Z5796,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3206,Z7278,Z3206,Z3206⟩⟩,⟨⟨(R u91 (R u87 Z948 87) 91),(R Z4502 u124 124),(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨Z1803,Z5186,Z1803,Z1803⟩,⟨(R Z2501 u110 110),(R Z6025 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3441,(R (R (R Z7629 u46 46) u64 64) u110 110),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R (R Z7682 u46 46) u110 110),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z4566 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),(R Z5359 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2585 u58 58),Z6146,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u65 Z207 65),Z3732,(R (R Z7833 u46 46) u110 110),(R u65 Z207 65)⟩,⟨(R u87 Z1180 87),(R Z4714 u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2025,Z5558,Z2025,Z2025⟩,⟨(R u117 Z2747 117),Z6546,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z456,Z3880,Z456,Z456⟩,⟨(R u91 Z1390 91),(R (R Z5007 u15 15) u79 79),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2207,Z5724,Z2207,Z2207⟩,⟨(R u121 Z2977 121),(R (R Z6988 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4258,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1611 32),Z5108,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2406,Z5827,Z2406,Z2406⟩,⟨Z3293,Z7438,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,(R (R Z7723 u46 46) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4586 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1905 117),Z5391,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2639,Z6298,Z2639,Z2639⟩⟩,⟨⟨Z277,Z3762,Z277,Z277⟩,⟨(R u57 Z1253 57),(R (R Z4914 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2046,Z5576,Z2046,Z2046⟩,⟨(R u117 Z2784 117),(R Z6650 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4068 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1450,(R (R Z5023 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2233,(R Z5753 u106 106),Z2233,Z2233⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7106 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4306,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5147,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2439,Z5852,Z2439,Z2439⟩,⟨Z3341,Z7472,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3642,(R (R Z7759 u46 46) u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R Z4634 u120 120),Z1101,Z1101⟩,⟨Z1954,Z5411,Z1954,Z1954⟩,⟨Z2681,Z6366,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z351 4),Z3803,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,(R (R (R Z4948 u15 15) u79 79) u120 120),Z1299,Z1299⟩,⟨(R Z2081 u120 120),(R (R Z5669 u106 106) u124 124),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u117 Z2846 117),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4100 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R (R (R Z5039 u15 15) u79 79) u124 124),Z1500,Z1500⟩,⟨Z2258,(R (R Z5775 u106 106) u120 120),Z2258,Z2258⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z905,Z4417,Z905,Z905⟩,⟨(R Z1763 u106 106),Z5167,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2479 u64 64),Z5962,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3390,(R (R Z7527 u46 46) u110 110),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3696,Z7801,(R u68 Z169 68)⟩,⟨Z1128,(R Z4678 u120 120),Z1128,Z1128⟩,⟨Z1995,Z5536,Z1995,Z1995⟩,⟨(R u53 Z2725 53),Z6470,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3858,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1336,(R (R Z4991 u15 15) u79 79),Z1336,Z1336⟩,⟨(R Z2131 u106 106),(R Z5694 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u57 Z2929 57) u58 58),Z6864,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R Z651 u79 79),Z4126,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1535,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1535,Z1535⟩,⟨(R Z2316 u46 46),Z5800,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z4509,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z1814,Z5328,Z1814,Z1814⟩,⟨(R Z2506 u110 110),Z6046,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3469,Z7637,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z7691,(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R Z4571 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z5366,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2608,Z6174,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z218 65),Z3738,(R (R Z7838 u46 46) u110 110),(R u65 Z218 65)⟩,⟨(R u32 Z1196 32),(R Z4724 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2029,(R Z5562 u120 120),Z2029,Z2029⟩,⟨(R u117 Z2752 117),Z6562,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3884,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1394,(R (R Z5011 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2215,Z5736,Z2215,Z2215⟩,⟨Z2999,Z7017,Z2999,Z2999⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4272,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1618 32),Z5114,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2413,(R Z5834 u120 120),Z2413,Z2413⟩,⟨(R (R Z3314 u96 96) u120 120),Z7442,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,(R (R (R Z7729 u46 46) u64 64) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,Z4596,Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z5397,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2663,Z6318,Z2663,Z2663⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3778,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u121 Z1268 121),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,(R Z5582 u120 120),Z2053,Z2053⟩,⟨(R u117 Z2788 117),Z6662,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4080 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1464,(R (R Z5027 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2238,(R (R Z5757 u106 106) u120 120),Z2238,Z2238⟩,⟨Z3072,Z7113,Z3072,Z3072⟩⟩,⟨⟨Z864,(R Z4382 u106 106),Z864,Z864⟩,⟨Z1718,(R Z5152 u106 106),Z1718,Z1718⟩,⟨(R Z2450 u79 79),(R Z5859 u120 120),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3355,(R Z7482 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3649,(R (R Z7764 u46 46) u110 110),(R u4 Z153 4)⟩,⟨Z1108,Z4644,Z1108,Z1108⟩,⟨Z1969,Z5417,Z1969,Z1969⟩,⟨Z2690,Z6394,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z365 68),Z3827,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1310 u58 58),(R (R Z4967 u15 15) u79 79),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u57 Z2089 57),Z5675,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,(R (R Z6744 u46 46) u110 110),Z2878,Z2878⟩⟩,⟨⟨Z599,(R (R (R Z4108 u15 15) u79 79) u120 120),Z599,Z599⟩,⟨Z1505,(R (R (R Z5043 u15 15) u79 79) u120 120),Z1505,Z1505⟩,⟨Z2267,(R (R Z5780 u106 106) u124 124),Z2267,Z2267⟩,⟨(R (R Z3180 u58 58) u64 64),Z7197,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z914,Z4478,Z914,Z914⟩,⟨Z1782,Z5172,Z1782,Z1782⟩,⟨Z2487,Z5990,Z2487,Z2487⟩,⟨Z3417,(R (R Z7557 u46 46) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3712,(R (R Z7808 u46 46) u110 110),(R u68 Z173 68)⟩,⟨(R u87 Z1161 87),(R Z4684 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2005,Z5541,Z2005,Z2005⟩,⟨(R u53 Z2731 53),(R Z6490 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3862,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,(R (R Z4995 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2151,(R Z5699 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2933 121),(R (R Z6878 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4148,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1545 78),Z5077,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2321,(R Z5804 u124 124),Z2321,Z2321⟩,⟨(R Z3233 u64 64),Z7418,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z978 4),Z4528,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5332,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6078,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3477,(R Z7642 u64 64),Z3477,Z3477⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R Z7651 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z4540 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),Z5338,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6100 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3719,(R (R Z7819 u46 46) u110 110),(R u1 Z182 1)⟩,⟨(R u87 Z1169 87),(R Z4696 u120 120),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2012,(R (R Z5548 u106 106) u124 124),Z2012,Z2012⟩,⟨(R u117 Z2737 117),(R (R Z6518 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3873,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1375 91),(R (R Z5000 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2189,(R Z5706 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2939 121),Z6935,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4174 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 (R u87 Z1590 87) 91),(R Z5084 u120 120),(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨(R Z2345 u110 110),Z5810,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3245,Z7429,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z7699,(R u65 Z28 65)⟩,⟨(R u53 Z1041 53),(R (R Z4576 u106 106) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1883 53),(R Z5375 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2618,Z6238,Z2618,Z2618⟩⟩,⟨⟨(R Z249 u14 14),Z3754,(R (R (R Z7845 u46 46) u64 64) u110 110),(R Z249 u14 14)⟩,⟨(R u87 Z1209 87),(R (R Z4905 u15 15) u79 79),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2036,(R Z5568 u120 120),Z2036,Z2036⟩,⟨(R u53 Z2757 53),(R (R Z6614 u46 46) u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4057 u15 15) u79 79),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u32 Z1412 32),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2221,Z5741,Z2221,Z2221⟩,⟨(R u57 Z3011 57),Z7028,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4289,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5133,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2428,(R Z5843 u120 120),Z2428,Z2428⟩,⟨Z3319,(R (R Z7449 u46 46) u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3617,(R (R Z7737 u46 46) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R Z4606 u120 120),Z1087,Z1087⟩,⟨Z1936,Z5403,Z1936,Z1936⟩,⟨Z2671,Z6338,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z335 4),Z3786,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4941 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2061,Z5658,Z2061,Z2061⟩,⟨(R u53 Z2809 53),(R Z6685 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4086 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,(R (R (R Z5032 u15 15) u79 79) u120 120),Z1474,Z1474⟩,⟨Z2243,(R Z5766 u106 106),Z2243,Z2243⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7141 u46 46) u110 110),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z882,(R Z4406 u120 120),Z882,Z882⟩,⟨Z1735,Z5158,Z1735,Z1735⟩,⟨Z2459,(R Z5866 u124 124),Z2459,Z2459⟩,⟨Z3375,Z7501,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3677,Z7782,(R u68 Z162 68)⟩,⟨Z1117,(R Z4660 u120 120),Z1117,Z1117⟩,⟨(R Z1975 u110 110),(R Z5528 u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2715 u120 120),(R (R Z6434 u46 46) u110 110),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3832,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,(R (R Z4972 u15 15) u79 79),Z1326,Z1326⟩,⟨(R u57 Z2100 57),(R Z5684 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2885 u64 64),Z6832,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4115 u15 15) u79 79),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1515 32),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5788 u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3197,(R (R Z7244 u46 46) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R Z4498 u120 120),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1796,(R Z5183 u120 120),Z1796,Z1796⟩,⟨Z2498,(R (R Z6014 u46 46) u110 110),Z2498,Z2498⟩,⟨Z3427,Z7609,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R (R Z7674 u46 46) u110 110),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z4552,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),Z5356,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2581 u58 58),Z6126,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u1 Z193 1),Z3726,(R (R Z7827 u46 46) u110 110),(R u1 Z193 1)⟩,⟨(R u87 Z1177 87),Z4706,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2021,Z5553,Z2021,Z2021⟩,⟨(R u117 Z2742 117),(R Z6530 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z436,Z3877,Z436,Z436⟩,⟨(R u91 Z1384 91),(R (R Z5004 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2198,Z5717,Z2198,Z2198⟩,⟨(R u121 Z2943 121),Z6982,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4184,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1607 32),Z5104,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2402,Z5823,Z2402,Z2402⟩,⟨Z3259,Z7434,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R Z7711 u64 64),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),(R Z4582 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),Z5382,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2623,(R (R Z6278 u46 46) u110 110),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z262 78),Z3759,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1242 57),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2042,(R Z5573 u120 120),Z2042,Z2042⟩,⟨(R u53 Z2761 53),(R (R Z6638 u46 46) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4065 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1423 91),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2228,Z5746,Z2228,Z2228⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7075,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4298 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),Z5141,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2433,(R Z5848 u120 120),Z2433,Z2433⟩,⟨Z3331,Z7456,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3629,(R Z7747 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1097,Z4619,Z1097,Z1097⟩,⟨(R Z1948 u46 46),(R Z5408 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2678,Z6354,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z345 4),Z3799,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1290,(R (R Z4945 u15 15) u79 79),Z1290,Z1290⟩,⟨(R Z2077 u120 120),(R Z5665 u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2843 117),(R (R Z6694 u46 46) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4094 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1497,(R (R Z5036 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2252,(R (R Z5771 u106 106) u124 124),Z2252,Z2252⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7159 u46 46) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z895,Z4413,Z895,Z895⟩,⟨(R Z1760 u106 106),Z5164,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5947,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3384,(R Z7511 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3689,(R (R Z7791 u46 46) u110 110),(R u68 Z166 68)⟩,⟨Z1125,Z4674,Z1125,Z1125⟩,⟨Z1984,Z5533,Z1984,Z1984⟩,⟨(R u53 Z2721 53),Z6450,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3839,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1332,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1332,Z1332⟩,⟨(R u121 Z2125 121),Z5691,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z6843,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4119 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1532 78),(R (R (R Z5052 u15 15) u79 79) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2295,Z5797,Z2295,Z2295⟩,⟨(R Z3207 u110 110),(R (R Z7287 u46 46) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u91 (R u87 Z954 87) 91),(R Z4503 u124 124),(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z1805,(R Z5189 u120 120),Z1805,Z1805⟩,⟨(R Z2502 u110 110),(R Z6028 u64 64),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3443,(R Z7631 u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,(R (R Z7683 u46 46) u110 110),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R Z4567 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z5362,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2601,Z6150,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z208 65),Z3733,Z7834,(R u65 Z208 65)⟩,⟨(R u87 Z1181 87),(R Z4717 u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2026,Z5559,Z2026,Z2026⟩,⟨(R u117 Z2748 117),Z6549,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3881,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1391 91),(R (R (R Z5008 u15 15) u79 79) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2210,Z5732,Z2210,Z2210⟩,⟨(R u121 Z2979 121),Z6996,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,Z4266,Z758,Z758⟩,⟨(R u32 Z1612 32),(R Z5111 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2407,(R Z5828 u120 120),Z2407,Z2407⟩,⟨(R (R Z3311 u120 120) u124 124),Z7439,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,(R Z7726 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4587 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1907 117),Z5392,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2660,Z6302,Z2660,Z2660⟩⟩,⟨⟨Z281,Z3763,Z281,Z281⟩,⟨(R u57 Z1254 57),(R (R Z4915 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2047,(R Z5578 u124 124),Z2047,Z2047⟩,⟨(R u117 Z2785 117),Z6653,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4074 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1453,(R (R Z5024 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2235,(R Z5754 u106 106),Z2235,Z2235⟩,⟨Z3060,Z7107,Z3060,Z3060⟩⟩,⟨⟨(R u65 Z843 65),Z4310,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5148 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2441,(R Z5854 u124 124),Z2441,Z2441⟩,⟨Z3351,(R (R Z7475 u46 46) u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3644,Z7761,(R u4 Z144 4)⟩,⟨Z1102,(R Z4638 u124 124),Z1102,Z1102⟩,⟨Z1957,(R (R Z5412 u120 120) u124 124),Z1957,Z1957⟩,⟨Z2683,Z6374,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z352 4),Z3806,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1300,Z1300⟩,⟨(R Z2082 u120 120),(R Z5671 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6702,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4102 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1501 32),(R (R Z5040 u15 15) u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2259,(R (R Z5776 u106 106) u124 124),Z2259,Z2259⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7191,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z908,Z4419,Z908,Z908⟩,⟨(R Z1764 u106 106),(R Z5168 u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5966,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3412,(R Z7530 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3707,Z7803,(R u68 Z170 68)⟩,⟨(R u87 Z1157 87),(R Z4680 u120 120),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1998,Z5537,Z1998,Z1998⟩,⟨(R u53 Z2726 53),Z6474,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1337,Z1337⟩,⟨Z2138,(R Z5695 u124 124),Z2138,Z2138⟩,⟨(R u121 Z2930 121),(R Z6868 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4128,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1536 78),(R (R Z5056 u15 15) u79 79),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2318 u46 46),Z5801,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3230,Z7390,Z3230,Z3230⟩⟩,⟨⟨Z970,Z4511,Z970,Z970⟩,⟨Z1815,Z5329,Z1815,Z1815⟩,⟨Z2507,Z6054,Z2507,Z2507⟩,⟨Z3470,Z7638,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,Z7692,(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R Z4572 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R Z5369 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2609,Z6210,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z219 65),Z3739,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u65 Z219 65)⟩,⟨(R u32 Z1197 32),(R Z4726 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2030,(R Z5563 u124 124),Z2030,Z2030⟩,⟨Z2753,(R Z6566 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z490 u106 106),Z3885,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1405 32),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2216,Z5737,Z2216,Z2216⟩,⟨(R u57 Z3000 57),(R (R Z7018 u46 46) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4274 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1620 32),Z5127,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2415,Z5838,Z2415,Z2415⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7443 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3601,(R Z7731 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1077,Z4598,Z1077,Z1077⟩,⟨(R u117 Z1914 117),Z5398,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,Z6322,Z2665,Z2665⟩⟩,⟨⟨(R u87 Z317 87),Z3780,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u121 Z1270 121),(R (R Z4919 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,(R Z5583 u120 120),Z2055,Z2055⟩,⟨(R u117 Z2789 117),Z6666,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,(R (R Z5028 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2239,(R (R Z5758 u106 106) u124 124),Z2239,Z2239⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7117 u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z873,(R Z4384 u106 106),Z873,Z873⟩,⟨Z1720,(R (R Z5153 u106 106) u120 120),Z1720,Z1720⟩,⟨(R Z2451 u79 79),(R Z5860 u124 124),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3357,(R (R Z7483 u46 46) u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3651,(R (R (R Z7765 u46 46) u64 64) u110 110),(R u4 Z154 4)⟩,⟨Z1110,Z4648,Z1110,Z1110⟩,⟨(R Z1971 u110 110),Z5521,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2692,(R Z6398 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z366 68),Z3828,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1311 u58 58),(R (R Z4968 u15 15) u79 79),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u57 Z2091 57),(R Z5677 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2880 u64 64),(R Z6805 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z618,(R (R (R Z4110 u15 15) u79 79) u124 124),Z618,Z618⟩,⟨Z1507,(R (R (R Z5044 u15 15) u79 79) u124 124),Z1507,Z1507⟩,⟨Z2273,(R Z5782 u106 106),Z2273,Z2273⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R Z7223 u46 46) u110 110),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z915,Z4490,Z915,Z915⟩,⟨Z1787,(R Z5174 u120 120),Z1787,Z1787⟩,⟨Z2488,Z5994,Z2488,Z2488⟩,⟨Z3420,(R (R Z7561 u46 46) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3713,Z7810,(R u68 Z174 68)⟩,⟨(R u87 Z1163 87),Z4686,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2007,(R Z5542 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2732 53),Z6494,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3863,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1370 91),(R (R Z4996 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5701,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2934 121),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4150 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1546 78),(R Z5078 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2332,Z5806,Z2332,Z2332⟩,⟨(R Z3234 u64 64),Z7423,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z980 4),Z4532,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z5333,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6082,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3481,Z7646,Z3481,Z3481⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7654,(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R Z4544 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z5339,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2560,Z6106,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z186 1),Z3721,(R Z7822 u64 64),(R u1 Z186 1)⟩,⟨(R u87 Z1172 87),(R Z4700 u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2013,(R Z5550 u106 106),Z2013,Z2013⟩,⟨(R u117 Z2738 117),(R (R Z6519 u46 46) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3874,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1377 91),(R (R Z5001 u15 15) u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2194,Z5707,Z2194,Z2194⟩,⟨(R u121 Z2940 121),Z6941,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4178 u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u91 Z1592 91),Z5086,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2346 u110 110),(R (R Z5811 u120 120) u124 124),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3246,(R (R Z7430 u46 46) u110 110),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R (R Z7701 u46 46) u110 110),(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),(R (R Z4578 u106 106) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),(R Z5376 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2620,Z6250,Z2620,Z2620⟩⟩,⟨⟨(R Z250 u14 14),Z3756,(R (R Z7849 u46 46) u110 110),(R Z250 u14 14)⟩,⟨(R u87 Z1211 87),(R (R Z4907 u15 15) u79 79),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2038,Z5570,Z2038,Z2038⟩,⟨(R u53 Z2758 53),(R Z6626 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4058 u15 15) u79 79),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u32 Z1413 32),(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2222,Z5742,Z2222,Z2222⟩,⟨(R u57 Z3013 57),(R (R Z7031 u46 46) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4290,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5134 u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2429,(R Z5844 u124 124),Z2429,Z2429⟩,⟨Z3321,Z7450,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3619,(R Z7740 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R Z4612 u124 124),Z1088,Z1088⟩,⟨Z1937,(R Z5404 u120 120),Z1937,Z1937⟩,⟨Z2674,Z6342,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z339 4),Z3787,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2065,(R Z5660 u124 124),Z2065,Z2065⟩,⟨(R u53 Z2817 53),(R Z6686 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4088 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1476,(R (R (R Z5033 u15 15) u79 79) u124 124),Z1476,Z1476⟩,⟨Z2245,(R Z5767 u106 106),Z2245,Z2245⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7148 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z885,(R Z4408 u120 120),Z885,Z885⟩,⟨Z1741,Z5159,Z1741,Z1741⟩,⟨Z2461,(R Z5867 u124 124),Z2461,Z2461⟩,⟨Z3376,Z7502,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3679,(R (R Z7783 u46 46) u110 110),(R u68 Z163 68)⟩,⟨Z1120,Z4670,Z1120,Z1120⟩,⟨(R Z1976 u110 110),(R Z5529 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2716 u124 124),Z6438,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3833,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1327,(R (R Z4973 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u57 Z2102 57),Z5686,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),(R (R Z6835 u46 46) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4116 u15 15) u79 79),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1518,(R (R Z5049 u15 15) u79 79),Z1518,Z1518⟩,⟨(R (R Z2292 u106 106) u124 124),Z5790,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3199,Z7270,Z3199,Z3199⟩⟩,⟨⟨(R Z941 u27 27),(R Z4499 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1797,(R Z5184 u124 124),Z1797,Z1797⟩,⟨Z2499,Z6018,Z2499,Z2499⟩,⟨Z3428,(R Z7622 u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R (R Z7678 u46 46) u110 110),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R Z4562 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z5357,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2582 u58 58),Z6130,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u65 Z202 65),Z3727,(R (R (R Z7829 u46 46) u64 64) u110 110),(R u65 Z202 65)⟩,⟨(R u87 Z1178 87),Z4707,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2023,(R Z5555 u120 120),Z2023,Z2023⟩,⟨(R u117 Z2744 117),Z6534,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,Z3878,Z440,Z440⟩,⟨(R u91 Z1388 91),(R (R Z5005 u15 15) u79 79),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2200,Z5718,Z2200,Z2200⟩,⟨(R u121 Z2944 121),Z6983,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4186,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1608 32),(R Z5105 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2403,(R Z5824 u120 120),Z2403,Z2403⟩,⟨Z3260,Z7435,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3587,(R (R Z7719 u46 46) u110 110),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),(R Z4584 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),Z5383,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2634,Z6286,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z263 78),Z3760,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1244 57),(R (R Z4912 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2044,(R Z5574 u124 124),Z2044,Z2044⟩,⟨(R u53 Z2762 53),Z6642,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4066 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5021 u15 15) u79 79),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2230,(R (R Z5747 u120 120) u124 124),Z2230,Z2230⟩,⟨(R u121 Z3039 121),Z7076,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4300 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1692 65),Z5142,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2435,(R Z5849 u120 120),Z2435,Z2435⟩,⟨Z3337,(R (R Z7457 u46 46) u110 110),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,Z7754,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,Z4626,Z1098,Z1098⟩,⟨(R Z1949 u46 46),(R Z5409 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2679,Z6358,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z346 4),Z3800,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1294,(R (R Z4946 u15 15) u79 79),Z1294,Z1294⟩,⟨(R Z2079 u120 120),(R Z5666 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2844 117),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4096 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R (R Z5037 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2254,(R Z5773 u106 106),Z2254,Z2254⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7165,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z897,Z4414,Z897,Z897⟩,⟨Z1761,Z5165,Z1761,Z1761⟩,⟨(R (R Z2477 u46 46) u64 64),Z5954,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3385,(R (R Z7518 u46 46) u110 110),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3691,(R (R (R Z7793 u46 46) u64 64) u110 110),(R u68 Z167 68)⟩,⟨Z1126,Z4675,Z1126,Z1126⟩,⟨Z1985,Z5534,Z1985,Z1985⟩,⟨(R u53 Z2722 53),Z6454,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3841,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1333,(R (R Z4977 u15 15) u79 79),Z1333,Z1333⟩,⟨(R u121 Z2126 121),Z5692,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),(R Z6847 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4120 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1533,(R (R (R Z5053 u15 15) u79 79) u120 120),Z1533,Z1533⟩,⟨Z2308,(R Z5798 u120 120),Z2308,Z2308⟩,⟨(R Z3208 u110 110),(R (R (R Z7289 u46 46) u64 64) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u87 Z956 87),Z4506,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1808,(R Z5191 u124 124),Z1808,Z1808⟩,⟨(R Z2503 u110 110),Z6030,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3445,Z7633,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R (R (R Z7684 u46 46) u64 64) u110 110),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z4569 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R Z5363 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2602,(R (R Z6154 u46 46) u110 110),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z212 65),Z3735,(R Z7836 u64 64),(R u65 Z212 65)⟩,⟨Z1182,(R Z4719 u120 120),Z1182,Z1182⟩,⟨Z2027,Z5560,Z2027,Z2027⟩,⟨(R u117 Z2749 117),(R (R Z6553 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3882,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1392 91),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2212,(R Z5734 u120 120),Z2212,Z2212⟩,⟨(R u121 Z2981 121),(R Z7000 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4270,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1614 32),(R Z5112 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2409,(R Z5829 u124 124),Z2409,Z2409⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7440 u46 46) u110 110),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,(R (R Z7727 u46 46) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4588 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R Z5393 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2661,Z6306,Z2661,Z2661⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3775,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1256 u27 27),(R (R Z4916 u15 15) u79 79),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2050,Z5580,Z2050,Z2050⟩,⟨(R u117 Z2786 117),Z6654,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4076 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1459,(R (R (R Z5025 u15 15) u79 79) u120 120),Z1459,Z1459⟩,⟨Z2236,(R Z5755 u106 106),Z2236,Z2236⟩,⟨Z3061,Z7108,Z3061,Z3061⟩⟩,⟨⟨(R u65 Z845 65),Z4374,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5149 u106 106),Z1712,Z1712⟩,⟨Z2444,Z5855,Z2444,Z2444⟩,⟨Z3352,(R (R Z7479 u46 46) u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3645,(R Z7762 u64 64),(R u4 Z146 4)⟩,⟨Z1104,(R Z4640 u124 124),Z1104,Z1104⟩,⟨Z1963,(R Z5414 u120 120),Z1963,Z1963⟩,⟨Z2684,(R (R Z6386 u46 46) u110 110),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z353 4),Z3823,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R (R Z4950 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2083,Z5673,Z2083,Z2083⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6710 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4104 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1502 32),(R (R Z5041 u15 15) u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2261,(R Z5778 u106 106),Z2261,Z2261⟩,⟨Z3158,Z7195,Z3158,Z3158⟩⟩,⟨⟨Z911,Z4472,Z911,Z911⟩,⟨Z1765,(R Z5169 u124 124),Z1765,Z1765⟩,⟨Z2485,Z5974,Z2485,Z2485⟩,⟨Z3413,(R (R Z7542 u46 46) u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3708,(R (R Z7804 u46 46) u110 110),(R u68 Z171 68)⟩,⟨(R u87 Z1158 87),(R Z4682 u124 124),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2001,(R Z5538 u120 120),Z2001,Z2001⟩,⟨(R u53 Z2728 53),(R (R Z6478 u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3860,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1338,(R (R Z4993 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2140,Z5697,Z2140,Z2140⟩,⟨(R u121 Z2931 121),(R Z6873 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4134,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1543 78),Z5074,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2319 u46 46),Z5802,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3231,(R (R (R Z7394 u46 46) u64 64) u110 110),Z3231,Z3231⟩⟩,⟨⟨(R u4 Z973 4),Z4518,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,(R Z5330 u106 106),Z1817,Z1817⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6058,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,(R (R Z7639 u46 46) u110 110),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,(R (R Z7693 u46 46) u110 110),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z4573 u106 106) u120 120),Z1023,Z1023⟩,⟨Z1871,Z5371,Z1871,Z1871⟩,⟨Z2610,Z6214,Z2610,Z2610⟩⟩,⟨⟨Z225,Z3741,(R Z7841 u64 64),Z225⟩,⟨(R u32 Z1200 32),(R Z4727 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2032,Z5564,Z2032,Z2032⟩,⟨(R u53 Z2754 53),Z6578,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z493,Z3886,Z493,Z493⟩,⟨(R u32 Z1406 32),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2217,Z5738,Z2217,Z2217⟩,⟨(R u57 Z3001 57),(R Z7021 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4280,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u32 Z1623 32),(R Z5128 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2418,(R Z5839 u120 120),Z2418,Z2418⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7444,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3613,(R Z7732 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1079,Z4600,Z1079,Z1079⟩,⟨(R u117 Z1917 117),(R Z5399 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2666,Z6326,Z2666,Z2666⟩⟩,⟨⟨(R u87 Z323 87),Z3782,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u121 Z1271 121),(R (R Z4920 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2056,(R Z5585 u124 124),Z2056,Z2056⟩,⟨Z2806,(R Z6670 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,(R (R Z5029 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2240,(R Z5759 u106 106),Z2240,Z2240⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7124 u46 46) u110 110),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z875,Z4390,Z875,Z875⟩,⟨Z1726,(R (R Z5154 u106 106) u124 124),Z1726,Z1726⟩,⟨(R Z2452 u79 79),(R Z5861 u124 124),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3359,(R (R Z7484 u46 46) u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3671,(R Z7767 u64 64),(R u4 Z158 4)⟩,⟨Z1113,Z4650,Z1113,Z1113⟩,⟨(R Z1972 u110 110),Z5524,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2695,Z6410,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z367 68),Z3829,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1313 u58 58),(R (R (R Z4969 u15 15) u79 79) u106 106),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u57 Z2093 57),Z5678,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2881 u64 64),(R Z6828 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z619,(R (R (R Z4112 u15 15) u79 79) u124 124),Z619,Z619⟩,⟨Z1509,(R (R Z5045 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2275,(R (R (R Z5783 u106 106) u120 120) u124 124),Z2275,Z2275⟩,⟨(R (R Z3182 u46 46) u64 64),Z7232,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z916,Z4491,Z916,Z916⟩,⟨Z1788,Z5176,Z1788,Z1788⟩,⟨Z2489,Z6002,Z2489,Z2489⟩,⟨Z3422,(R (R (R Z7563 u46 46) u64 64) u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3715,(R (R Z7812 u46 46) u110 110),(R u1 Z176 1)⟩,⟨(R u87 Z1164 87),Z4687,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2008,(R Z5544 u106 106),Z2008,Z2008⟩,⟨(R u53 Z2734 53),Z6498,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3864,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1372 91),(R (R Z4997 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5702 u120 120) u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2936 121),Z6886,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4156,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1548 u96 96),Z5079,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2334,(R Z5807 u120 120),Z2334,Z2334⟩,⟨(R Z3235 u64 64),Z7424,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z982 4),Z4534,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z5334,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6086 u46 46) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3483,Z7647,Z3483,Z3483⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R (R Z7656 u46 46) u110 110),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z4548,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z5352,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2573,Z6110,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z187 1),Z3722,Z7824,(R u1 Z187 1)⟩,⟨(R u87 Z1174 87),Z4702,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2014,Z5551,Z2014,Z2014⟩,⟨(R u117 Z2740 117),Z6526,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3875,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1378 91),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2195,(R Z5711 u106 106),Z2195,Z2195⟩,⟨(R u121 Z2941 121),Z6965,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4180 u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u87 Z1594 87),Z5087,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2347,(R Z5819 u120 120),Z2347,Z2347⟩,⟨Z3247,Z7431,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z7703,(R u65 Z30 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4579 u106 106) u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u53 Z1887 53),(R (R Z5378 u106 106) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2621,Z6266,Z2621,Z2621⟩⟩,⟨⟨(R Z253 u14 14),Z3757,(R (R (R Z7850 u46 46) u64 64) u110 110),(R Z253 u14 14)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4909 u15 15) u79 79),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2039,Z5571,Z2039,Z2039⟩,⟨(R u53 Z2759 53),Z6630,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z523,(R (R Z4059 u15 15) u79 79),Z523,Z523⟩,⟨(R Z1418 u27 27),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2224,(R Z5744 u124 124),Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4294,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),(R Z5135 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z5846,Z2430,Z2430⟩,⟨Z3323,(R Z7452 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,Z7742,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,Z4614,Z1090,Z1090⟩,⟨(R Z1945 u46 46),(R Z5405 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2675,(R Z6346 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z340 4),Z3789,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R (R Z4943 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z5661,Z2067,Z2067⟩,⟨(R u53 Z2818 53),(R (R Z6690 u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4090 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,(R (R Z5034 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2248,(R Z5768 u106 106),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z888,(R Z4410 u124 124),Z888,Z888⟩,⟨Z1744,(R Z5162 u124 124),Z1744,Z1744⟩,⟨Z2463,(R Z5871 u120 120),Z2463,Z2463⟩,⟨Z3380,Z7506,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3684,(R (R Z7787 u46 46) u110 110),(R u68 Z164 68)⟩,⟨Z1123,Z4671,Z1123,Z1123⟩,⟨Z1977,Z5531,Z1977,Z1977⟩,⟨(R (R Z2717 u120 120) u124 124),Z6442,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3835,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,(R (R Z4974 u15 15) u79 79),Z1328,Z1328⟩,⟨(R u121 Z2121 121),Z5687,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z6837,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4117 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1525 u14 14),(R (R Z5050 u15 15) u79 79),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R Z2293 u124 124),Z5791,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3205 u110 110),Z7273,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z942 u23 23) u27 27),(R Z4500 u120 120),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z1802,Z5185,Z1802,Z1802⟩,⟨Z2500,Z6022,Z2500,Z2500⟩,⟨Z3430,(R (R Z7627 u46 46) u110 110),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,(R Z7681 u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R Z4565 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z5358,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2584 u58 58),Z6142,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u65 Z206 65),Z3729,(R Z7831 u64 64),(R u65 Z206 65)⟩,⟨(R u87 Z1179 87),Z4708,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2024,(R Z5556 u124 124),Z2024,Z2024⟩,⟨(R u117 Z2745 117),Z6542,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z450,Z3879,Z450,Z450⟩,⟨(R u91 Z1389 91),(R (R Z5006 u15 15) u79 79),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2206,Z5719,Z2206,Z2206⟩,⟨(R u121 Z2945 121),Z6986,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4188,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1609 32),Z5107,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2404,(R Z5825 u124 124),Z2404,Z2404⟩,⟨Z3263,Z7437,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z7722 u64 64),(R u65 Z34 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4585 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1903 117),Z5389,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2635,Z6294,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z274 78),Z3761,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1245 57),(R (R Z4913 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2045,Z5575,Z2045,Z2045⟩,⟨(R u53 Z2763 53),Z6646,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,(R (R Z4067 u15 15) u79 79),Z546,Z546⟩,⟨Z1447,(R (R Z5022 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2232,(R Z5749 u120 120),Z2232,Z2232⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7083,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z833,(R Z4302 u124 124),Z833,Z833⟩,⟨(R u65 Z1694 65),Z5143,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2438,(R Z5851 u124 124),Z2438,Z2438⟩,⟨Z3339,Z7469,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3641,(R (R Z7755 u46 46) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,Z4632,Z1100,Z1100⟩,⟨(R Z1950 u46 46),Z5410,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2680,Z6362,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z347 4),Z3801,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1296,(R (R Z4947 u15 15) u79 79),Z1296,Z1296⟩,⟨(R Z2080 u120 120),(R Z5667 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4098 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R (R (R Z5038 u15 15) u79 79) u120 120),Z1499,Z1499⟩,⟨Z2256,(R Z5774 u106 106),Z2256,Z2256⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7167 u46 46) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z901,Z4415,Z901,Z901⟩,⟨(R Z1762 u106 106),Z5166,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5958,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3386,(R Z7521 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3692,Z7798,(R u68 Z168 68)⟩,⟨Z1127,Z4676,Z1127,Z1127⟩,⟨Z1986,Z5535,Z1986,Z1986⟩,⟨(R u53 Z2724 53),Z6466,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3854,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1335,(R (R Z4978 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u121 Z2128 121),Z5693,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R (R Z6852 u46 46) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4125,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1534 78),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2310,(R Z5799 u124 124),Z2310,Z2310⟩,⟨(R Z3209 u110 110),Z7338,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u91 Z958 91),Z4508,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1813,Z5192,Z1813,Z1813⟩,⟨(R Z2504 u110 110),Z6042,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3446,Z7634,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,Z7688,(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R Z4570 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),Z5365,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2607,Z6162,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z214 65),Z3737,(R (R Z7837 u46 46) u110 110),(R u65 Z214 65)⟩,⟨(R u32 Z1193 32),(R Z4722 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2028,Z5561,Z2028,Z2028⟩,⟨(R u117 Z2751 117),(R (R Z6554 u46 46) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3883,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1393 91),(R (R Z5010 u15 15) u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2213,(R Z5735 u124 124),Z2213,Z2213⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7005 u46 46) u110 110),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u32 Z778 32),Z4271,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1617 32),Z5113,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2412,Z5830,Z2412,Z2412⟩,⟨(R (R Z3313 u96 96) u124 124),Z7441,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,(R (R Z7728 u46 46) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z4594,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),Z5396,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2662,Z6310,Z2662,Z2662⟩⟩,⟨⟨(R Z303 u15 15),Z3776,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z4917 u15 15) u79 79) u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2052,(R (R Z5581 u120 120) u124 124),Z2052,Z2052⟩,⟨(R u117 Z2787 117),(R (R Z6658 u46 46) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4078 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1461,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1461,Z1461⟩,⟨Z2237,(R Z5756 u106 106),Z2237,Z2237⟩,⟨Z3062,Z7112,Z3062,Z3062⟩⟩,⟨⟨Z859,Z4379,Z859,Z859⟩,⟨Z1717,(R Z5150 u106 106),Z1717,Z1717⟩,⟨Z2448,Z5856,Z2448,Z2448⟩,⟨Z3353,Z7481,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3647,(R (R Z7763 u46 46) u110 110),(R u4 Z152 4)⟩,⟨Z1107,Z4642,Z1107,Z1107⟩,⟨Z1966,(R Z5416 u124 124),Z1966,Z1966⟩,⟨Z2689,Z6390,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z361 68),Z3826,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,(R (R Z4951 u15 15) u79 79),Z1305,Z1305⟩,⟨(R u57 Z2086 57),Z5674,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2865,(R Z6730 u64 64),Z2865,Z2865⟩⟩,⟨⟨Z595,(R (R (R Z4106 u15 15) u79 79) u120 120),Z595,Z595⟩,⟨(R u32 Z1504 32),(R (R Z5042 u15 15) u79 79),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2264,(R (R Z5779 u106 106) u120 120),Z2264,Z2264⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),Z7196,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z913,(R Z4475 u106 106),Z913,Z913⟩,⟨Z1777,Z5171,Z1777,Z1777⟩,⟨Z2486,Z5978,Z2486,Z2486⟩,⟨Z3415,Z7547,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3710,Z7806,(R u68 Z172 68)⟩,⟨(R u87 Z1160 87),(R Z4683 u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2002,(R Z5539 u124 124),Z2002,Z2002⟩,⟨(R u53 Z2729 53),Z6486,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3861,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1339,(R (R Z4994 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2145,(R Z5698 u120 120),Z2145,Z2145⟩,⟨(R u121 Z2932 121),(R (R Z6874 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4136,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1544,Z5076,Z1544,Z1544⟩,⟨(R Z2320 u46 46),(R Z5803 u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3232 u64 64),Z7404,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),Z4526,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5331,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6074,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,Z7640,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,Z7694,(R u65 Z26 65)⟩,⟨(R u53 Z1030 53),(R (R Z4574 u106 106) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1874 53),Z5372,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2611,(R (R Z6218 u46 46) u110 110),Z2611,Z2611⟩⟩,⟨⟨Z228,Z3750,(R (R Z7843 u46 46) u110 110),Z228⟩,⟨(R u32 Z1202 32),Z4731,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2033,Z5566,Z2033,Z2033⟩,⟨(R u53 Z2755 53),Z6594,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z3958 u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1407 32),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2219,(R Z5739 u120 120),Z2219,Z2219⟩,⟨(R u57 Z3002 57),(R (R Z7023 u46 46) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4282,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5131,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2424 u15 15),Z5841,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3317,Z7447,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3614,Z7735,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1081,Z4602,Z1081,Z1081⟩,⟨Z1924,Z5401,Z1924,Z1924⟩,⟨Z2667,Z6330,Z2667,Z2667⟩⟩,⟨⟨(R Z329 u79 79),Z3783,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4938 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2057,Z5586,Z2057,Z2057⟩,⟨(R u53 Z2807 53),(R (R Z6674 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,(R (R Z5030 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2241,(R Z5761 u106 106),Z2241,Z2241⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7127 u64 64),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z877,Z4398,Z877,Z877⟩,⟨Z1729,(R Z5156 u106 106),Z1729,Z1729⟩,⟨(R Z2453 u79 79),(R Z5864 u120 120),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3372,(R (R (R Z7485 u46 46) u64 64) u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3674,(R Z7768 u64 64),(R u68 Z160 68)⟩,⟨Z1114,Z4654,Z1114,Z1114⟩,⟨Z1973,Z5525,Z1973,Z1973⟩,⟨(R (R Z2713 u120 120) u124 124),Z6414,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3830,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1314 u58 58),(R (R Z4970 u15 15) u79 79),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u57 Z2095 57),Z5679,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2883 u64 64),Z6829,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4113 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1511 32),(R (R Z5046 u15 15) u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5785 u106 106) u120 120),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3183 u46 46) u58 58),Z7233,(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨Z917,Z4494,Z917,Z917⟩,⟨Z1789,Z5177,Z1789,Z1789⟩,⟨Z2490,Z6006,Z2490,Z2490⟩,⟨Z3424,(R (R Z7584 u46 46) u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3716,(R (R Z7813 u46 46) u110 110),(R u1 Z180 1)⟩,⟨(R u87 Z1165 87),(R Z4694 u120 120),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2010,(R Z5545 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2735 53),Z6514,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3866,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1373 91),(R (R (R Z4998 u15 15) u79 79) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5703 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2937 121),Z6902,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4166,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1553,Z5080,Z1553,Z1553⟩,⟨(R Z2342 u110 110),(R Z5808 u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3237,Z7425,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z984 4),Z4536,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z5335,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6094,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,(R (R Z7648 u46 46) u110 110),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32003 ok32003)
