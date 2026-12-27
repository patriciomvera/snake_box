import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s37242 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424567) (lf 8117306064141126238228) (lf 155653)) (node (lf 30239724216359) (lf 1008926172358901850) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687948871) (lf 9150512902146787754038) (lf 56630687948871) (lf 56630687948871)) (node (lf 59930430971973) (lf 1130524462816133142) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 5033287691) (lf 3457383) (lf 7969822186842263846938) (lf 5033287691)) (node (lf 11068532859376786243596) (lf 819750793317302300) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510062301381) (lf 9371981919621785370682) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 1022418282294476848) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 126452763508764) (lf 8117360116132747804708) (lf 12013707411)) (node (lf 12550824083) (lf 1144037459110920220) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587159) (lf 9150593984532266614870) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783975) (lf 1044959922079203408) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129505521691) (lf 918836583665713157) (lf 990900782289879110) (lf 51129505521691)) (node (lf 9224227823600260169882) (lf 9298194935630231552044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057693) (lf 1022435872064864268) (lf 68725987057693) (lf 68725987057693)) (node (lf 3449251) (lf 7969849200743446724620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3293511) (lf 882808890990297108) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1035951068523839584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 9371954895824997842998) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 1022408385615937568) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 8117306070738196004896) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 981884780365135900) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300559) (lf 8486484170782192386124) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040730801) (lf 1130507972423172152) (lf 16040730801) (lf 16040730801))) (node (node (lf 10256632912558071889926) (lf 963864887183458348) (lf 846777896155938854) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 9297942734051098345516) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 9371954915616207143002) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 7010429357724455305228) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805764239) (lf 1135009369000722437) (lf 10805764239) (lf 10805764239)) (node (lf 69823216705591) (lf 8486340039101441851438) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101288655) (lf 1022424877082640398) (lf 15101288655) (lf 15101288655)) (node (lf 3260687) (lf 6493974567954688507918) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3375445) (lf 8560280123490093989908) (lf 319495)) (node (lf 11879653543) (lf 138546787418117) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 7896134307331279798330) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712016041) (lf 1130517866417356832) (lf 16712016041) (lf 16712016041))) (node (node (lf 11745222795) (lf 3408255) (lf 8117396142730743578656) (lf 11745222795)) (node (lf 105015105872015) (lf 927853678659469340) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573321) (lf 8265105228598277226574) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056437) (lf 138001461510206) (lf 2056437) (lf 2056437))) (node (node (lf 2214797333) (lf 837765197262700590) (lf 990895283926433840) (lf 2214797333)) (node (lf 1515577) (lf 9298077842039919706156) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570648) (lf 9371981940512506298464) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072827) (lf 6051252709085342334988) (lf 2072827) (lf 2072827))) (node (node (lf 855771900466610318) (lf 1117004866700378188) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 516153) (lf 8486466139891008454702) (lf 516153) (lf 516153)) (node (lf 1761487) (lf 1022418280415428628) (lf 1761487) (lf 1761487)) (node (lf 3211553) (lf 8117540248023215046670) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1187973) (lf 3440987) (lf 8117459187627968741398) (lf 1187973)) (node (lf 12550774955) (lf 1144050653250650117) (lf 12550774955) (lf 12550774955)) (node (lf 8043708269824413548682) (lf 981886980059775034) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958091) (lf 1022435873675477028) (lf 1958091) (lf 1958091))) (node (node (lf 11879456911) (lf 102258473926661) (lf 7674737335355692335136) (lf 11879456911)) (node (lf 11879702701) (lf 1008923970718318620) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 1117005965339426894) (lf 14430134419) (lf 14430134419)) (node (lf 16913465589) (lf 1044959920871243838) (lf 16913465589) (lf 16913465589))) (node (node (lf 7969822190145161576596) (lf 927841587856785462) (lf 7305766438277950718008) (lf 7969822190145161576596)) (node (lf 11585104751532957909034) (lf 8265123224305089069100) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 1022399588180606988) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678910) (lf 6789194529629104635916) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013838499) (lf 1144027563976278094) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 9372062977818008420398) (lf 14161633475) (lf 14161633475)) (node (lf 15101304993) (lf 1022405086409916438) (lf 15101304993) (lf 15101304993)) (node (lf 3457325) (lf 6493974571253223391252) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 8117315071340380995604) (lf 286739)) (node (lf 56628540203047) (lf 1035947767908483077) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 8486466144289054965814) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134568226422340206660) (lf 828747000475746330) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 13624254603) (lf 3359083) (lf 972880883940524058) (lf 13624254603)) (node (lf 103915460059277) (lf 963865983540641820) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989769924) (lf 7896134317226884448332) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449731119) (lf 1130507971886301232) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 136348502523932) (lf 8560118002699601379364) (lf 14161240211)) (node (lf 3825508373) (lf 139646433263644) (lf 3825508373) (lf 3825508373)) (node (lf 12618104419557713788950) (lf 1117010363385938006) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781943) (lf 5903597691702104670220) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 981886979388424197) (lf 1044956072446328924) (lf 18143888187405)) (node (lf 16912982202) (lf 6863008546213539004462) (lf 16912982202) (lf 16912982202)) (node (lf 68725718491165) (lf 1022399588314824718) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178761) (lf 8560280119092047478796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 1044938477575929876) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1117015860944044039) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 9150620988537844842550) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1022418281220735008) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774698310208405636) (lf 3506553) (lf 8117315077937450762272) (lf 774698310208405636)) (node (lf 34637770743823) (lf 1135007169977434140) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893198023) (lf 8486511192379956658252) (lf 13893198023) (lf 13893198023)) (node (lf 130857454665904) (lf 1130512370469748792) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 12282175639) (lf 94564711235589) (lf 882808892198256678) (lf 12282175639)) (node (lf 101717107957911) (lf 8043600165833586163756) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401625) (lf 1144034160576069722) (lf 5973401625) (lf 5973401625)) (node (lf 136904835801273) (lf 8117234002149041668108) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319055) (lf 1144016568994218042) (lf 1319055) (lf 1319055)) (node (lf 12819325111) (lf 7600977388355065577518) (lf 12819325111) (lf 12819325111)) (node (lf 17114603735) (lf 1130522263255973902) (lf 17114603735) (lf 17114603735)) (node (lf 3211543) (lf 7969714093854136991758) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3490133) (lf 846764700942467094) (lf 1368199)) (node (lf 12416524453) (lf 139646903238756) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 8486430117691059191866) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 1130524463487221792) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3539327) (lf 891816091050360864) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 1035940071326973980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 9371909873022863589454) (lf 14027432137) (lf 14027432137)) (node (lf 2056439) (lf 124808529936464) (lf 2056439) (lf 2056439))) (node (node (lf 5972959257) (lf 1008901983103090734) (lf 7305793455477668479024) (lf 5972959257)) (node (lf 466985) (lf 8265069181109560524844) (lf 466985) (lf 466985)) (node (lf 1794139) (lf 1117019159478976612) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 7010483400919983849484) (lf 2072701) (lf 2072701))) (node (node (lf 53328528777233) (lf 1144026464464650316) (lf 53328528777233) (lf 53328528777233)) (node (lf 3825606689) (lf 8265123225404600696878) (lf 3825606689) (lf 3825606689)) (node (lf 1843297) (lf 138001326964756) (lf 1843297) (lf 1843297)) (node (lf 3424547) (lf 8117243013746342936596) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1253521) (lf 3318163) (lf 6493974574551758274586) (lf 1253521)) (node (lf 11745452171) (lf 1144052852743716988) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 9371927876426256826426) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 124807187578918) (lf 2056395) (lf 2056395))) (node (node (lf 14026940557) (lf 112159246352412) (lf 8117504229121800667168) (lf 14026940557)) (node (lf 11879686289) (lf 1135024762163740700) (lf 11879686289) (lf 11879686289)) (node (lf 5973368901) (lf 9371981930616901648462) (lf 5973368901) (lf 5973368901)) (node (lf 8121147479) (lf 1022435875822960708) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707979) (lf 1008906381015384118) (lf 8117450199120411656248) (lf 50031738707979)) (node (lf 94905178124557991190806554) (lf 9298140892434703007788) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555816989) (lf 1022407284762116108) (lf 53332555816989) (lf 53332555816989)) (node (lf 8523817057) (lf 7010591487311040937996) (lf 8523817057) (lf 8523817057))) (node (node (lf 1351717) (lf 1008923973201428566) (lf 1351717) (lf 1351717)) (node (lf 6778560579) (lf 8486340043499488362550) (lf 6778560579) (lf 6778560579)) (node (lf 123709890961617) (lf 1022413882503069718) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440943) (lf 7231844334202947633172) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 7674638249566820237332) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 1135026961791287386) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 8265123229802647207990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1022421579353014298) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3539307) (lf 8117504225823265783834) (lf 11476885643)) (node (lf 103915460010125) (lf 1035923578652311580) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989720716) (lf 9298086866831360507980) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1958063) (lf 1022438073504071728) (lf 1958063) (lf 1958063))) (node (node (lf 172051) (lf 139646903238684) (lf 7674701308757696561188) (lf 172051)) (node (lf 1387139474911428628) (lf 1135043453861691420) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 16577667287) (lf 9371981935014948159574) (lf 16577667287) (lf 16577667287)) (node (lf 66528440164409) (lf 7969633027961332547596) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10478164982626875818004) (lf 1008908580038639674) (lf 8117540274411494113342) (lf 10478164982626875818004)) (node (lf 1564735) (lf 9297978763947629002798) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 1022407284896333838) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293449) (lf 7231790287708884205582) (lf 3293449) (lf 3293449)))) (node (node (node (lf 303109) (lf 3440975) (lf 7969849205141493235732) (lf 303109)) (node (lf 7046766631) (lf 1144037459580928096) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 9372080996614564446262) (lf 14564270279) (lf 14564270279)) (node (lf 66527500754985) (lf 1022421579755667488) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 918828891648401540) (lf 3391869) (lf 7674638256163890004000) (lf 918828891648401540)) (node (lf 91277957943850287122137102) (lf 963872580610506780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 1135019264605716556) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 1022435875017654328) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 1116987273641295877) (lf 7305793449980110340134) (lf 118209782145171)) (node (lf 101717107859607) (lf 9371765739143089799212) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584074776) (lf 9372063002007264231514) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9187586568371679461560) (lf 5903651734897633214476) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269911) (lf 981896877879017548) (lf 1269911) (lf 1269911)) (node (lf 17114325179) (lf 9371864819434403758126) (lf 17114325179) (lf 17114325179)) (node (lf 2089185) (lf 1022399588717477908) (lf 2089185) (lf 2089185)) (node (lf 3326231) (lf 7231916388498450808846) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335889) (lf 3424599) (lf 8117306065240637866006) (lf 335889)) (node (lf 15637881001) (lf 1135033558256893957) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 8043744288718243676218) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 828752499644497956) (lf 909387) (lf 909387))) (node (node (lf 2214731789) (lf 138547525812229) (lf 1044938478381236256) (lf 2214731789)) (node (lf 3288719405) (lf 981897974504865820) (lf 3288719405) (lf 3288719405)) (node (lf 15101206673) (lf 9298140911126400680014) (lf 15101206673) (lf 15101206673)) (node (lf 2056419) (lf 124809335242844) (lf 2056419) (lf 2056419))) (node (node (lf 12416393367) (lf 1135002771930857477) (lf 8117459201921619902512) (lf 12416393367)) (node (lf 136901614297241) (lf 9298086849239174463532) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584816600607743361050) (lf 1144052852273938532) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139105000128700) (lf 8117288045344570212364) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10625756950164750401552) (lf 1008919575154917454) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1441185969377509408) (lf 1008901980754280494) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 6510321697) (lf 1022425976996937748) (lf 6510321697) (lf 6510321697)) (node (lf 3211559) (lf 846761402273316884) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646745) (lf 3375461) (lf 7674566195271317061658) (lf 1646745)) (node (lf 1417261) (lf 963864884028997660) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 9298167921729048674362) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501029) (lf 1022424878693253158) (lf 8389501029) (lf 8389501029))) (node (node (lf 7674638256168252850316) (lf 119852807454725) (lf 6789149506826970382372) (lf 7674638256168252850316)) (node (lf 483379) (lf 1035947767908483100) (lf 483379) (lf 483379)) (node (lf 5973254165) (lf 8265123247394833252438) (lf 5973254165) (lf 5973254165)) (node (lf 8523800631) (lf 1022431477910601798) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627467) (lf 1035927978779656246) (lf 8117540271112959230008) (lf 12550627467)) (node (lf 103916399648939) (lf 9150593961442522431532) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605901) (lf 1022418279878557708) (lf 68725718605901) (lf 68725718605901)) (node (lf 1024097) (lf 855787292689154060) (lf 1024097) (lf 1024097))) (node (node (lf 6778363941) (lf 1035945571099918422) (lf 6778363941) (lf 6778363941)) (node (lf 918844288368394372) (lf 7600977392753112088630) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013430876934635680) (lf 1022424877619511318) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375413) (lf 8117288049742616723476) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 7231952420594004721684) (lf 1335431)) (node (lf 127005338427555) (lf 123154228609120) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 9371927874227233570870) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 1022438072027676698) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217707533) (lf 3391859) (lf 6789140497428692369440) (lf 42334217707533)) (node (lf 846771849111306380) (lf 837769590141796380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920481182758551566) (lf 9150548943038434689100) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718383) (lf 124807187726392) (lf 17114718383) (lf 17114718383))) (node (node (lf 83572884127876) (lf 819749699107340332) (lf 8560172045895129923620) (lf 83572884127876)) (node (lf 34638441930775) (lf 8043564137036567134252) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577650887) (lf 1008926170010091610) (lf 16577650887) (lf 16577650887)) (node (lf 66527500640313) (lf 6051198665889813790732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805797015) (lf 102263507681338) (lf 8560280150977884684358) (lf 10805797015)) (node (lf 4228309039) (lf 7896044228741662457902) (lf 4228309039) (lf 4228309039)) (node (lf 1135030266232520908) (lf 1022418280012775438) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3244301) (lf 6124994650483552600078) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3244369) (lf 8117450179329202356244) (lf 1351813)) (node (lf 7046832169) (lf 126452763508836) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 8265060181606887161914) (lf 15638012101) (lf 15638012101)) (node (lf 16712016103) (lf 1130511269347491872) (lf 16712016103) (lf 16712016103))) (node (node (lf 9961593089371192508422) (lf 3506557) (lf 7231952427191074488352) (lf 9961593089371192508422)) (node (lf 105015240155303) (lf 1035930175722176540) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396644407632502292496) (lf 9298276018015710412876) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811059) (lf 990893081346408504) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 1144008872278605868) (lf 7231952435987167510576) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 7600977387255553949740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 1135030259721994336) (lf 136904298930377) (lf 136904298930377)) (node (lf 1024123) (lf 7010456379322219577356) (lf 1024123) (lf 1024123))) (node (node (lf 12819030159) (lf 112159112331340) (lf 12819030159) (lf 12819030159)) (node (lf 17114325167) (lf 9298086850338686091310) (lf 17114325167) (lf 17114325167)) (node (lf 17114554575) (lf 1022407285298987028) (lf 17114554575) (lf 17114554575)) (node (lf 3473693) (lf 8117396132835138928654) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1187975) (lf 3277145) (lf 8117396137233185439766) (lf 1187975)) (node (lf 3154468899) (lf 1144040758115811430) (lf 3154468899) (lf 3154468899)) (node (lf 14698537163) (lf 9150548933142830039098) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 1022421580024102948) (lf 614443) (lf 614443))) (node (node (lf 5436088337) (lf 95666437472284) (lf 7305793446681575456800) (lf 5436088337)) (node (lf 3288702993) (lf 1117005965339246620) (lf 3288702993) (lf 3288702993)) (node (lf 745555) (lf 9150593980134220103758) (lf 745555) (lf 745555)) (node (lf 1859763) (lf 1022431477373730878) (lf 1859763) (lf 1859763))) (node (node (lf 14563877013) (lf 1144009971924451374) (lf 882808893406216248) (lf 14563877013)) (node (lf 1116994424628641944) (lf 8486466138791496826924) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14832853147) (lf 9372081032898448162936) (lf 14832853147) (lf 14832853147)) (node (lf 8523800639) (lf 7674584201973245181964) (lf 8523800639) (lf 8523800639))) (node (node (lf 2617548835) (lf 1117005966212005966) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 9371954891426951331886) (lf 13356277955) (lf 13356277955)) (node (lf 6510223393) (lf 1022435872601735188) (lf 6510223393) (lf 6510223393)) (node (lf 3457321) (lf 7969687075554907602964) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1006739467) (lf 3539301) (lf 7010555466210603302938) (lf 1006739467)) (node (lf 11068262641749675245580) (lf 1035922479140667420) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082829) (lf 1135009369001066554) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 1022435873809694758) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570207763) (lf 123154362794012) (lf 8560036937906308562980) (lf 5570207763)) (node (lf 12550856883) (lf 123152013983772) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257321074708) (lf 9298140915524447191126) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17114800375) (lf 1044959921408114758) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073868939) (lf 1135007170581987382) (lf 891820490975920196) (lf 120409073868939)) (node (lf 9224227824150620029098) (lf 1116987273641754668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402717) (lf 1130507969470382092) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 990895281510514700) (lf 3195139) (lf 3195139))) (node (node (lf 94569074278532) (lf 1135024762902249558) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163609419908) (lf 9298077847537477845046) (lf 112163609419908) (lf 112163609419908)) (node (lf 811043) (lf 1130517865746268182) (lf 811043) (lf 811043)) (node (lf 3506485) (lf 846766899831537684) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155659) (lf 3473719) (lf 8560027921910960783380) (lf 155659)) (node (lf 56628003282983) (lf 119853479051269) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 9298086854736732602422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971941) (lf 1044959918186889238) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 9597722763) (lf 3539303) (lf 8117396139432208695322) (lf 9597722763)) (node (lf 103915728511147) (lf 837765192095219740) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 9298276008120105762874) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 124807187660848) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 126452897726492) (lf 846777896021721124) (lf 14161191059)) (node (lf 837769598262853778) (lf 126450683117596) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106488855) (lf 9298167937122211463254) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 1022438076188426328) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944730714125) (lf 918836587491065914) (lf 972891881338503248) (lf 15944730714125)) (node (lf 139100906021037) (lf 9371981911925203976236) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369933) (lf 1022438071088152588) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 8117423153333391573004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3342663) (lf 936852086518841364) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1035951068658057312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286981) (lf 1035927976699265078) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 1130494776672829472) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 6494001599448057430048) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 1008906378532012060) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448519) (lf 9150566957436944203852) (lf 14027448519) (lf 14027448519)) (node (lf 15638077617) (lf 1022424879901212728) (lf 15638077617) (lf 15638077617))) (node (node (lf 10256777027746147745798) (lf 981879282806915077) (lf 7010591501604692099110) (lf 10256777027746147745798)) (node (lf 65425170161703) (lf 9371729710346070769708) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510288983) (lf 1035947767908565082) (lf 6510288983) (lf 6510288983)) (node (lf 136905641238745) (lf 7231790286609372577804) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12819112087) (lf 1135009369605242938) (lf 12819112087) (lf 12819112087)) (node (lf 69823216705583) (lf 9150422825756193669166) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114603739) (lf 1022425976594284558) (lf 17114603739) (lf 17114603739)) (node (lf 3293455) (lf 6789122473134578204686) (lf 3293455) (lf 3293455)))) (node (node (node (lf 581639) (lf 3391829) (lf 5903651740395191353366) (lf 581639)) (node (lf 12416524455) (lf 138547391594596) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 8043708259921224646714) (lf 1663051) (lf 1663051)) (node (lf 1117020816129196200) (lf 1022435873407041568) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13892968591) (lf 3441023) (lf 8560118000500578123808) (lf 13892968591)) (node (lf 7010555477762724118670) (lf 981896874993221660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448521) (lf 963883576666538062) (lf 14027448521) (lf 14027448521)) (node (lf 2007267) (lf 124807724630084) (lf 2007267) (lf 2007267))) (node (node (lf 3825410069) (lf 918829990421299246) (lf 7231979457584931782704) (lf 3825410069)) (node (lf 466999) (lf 9371864818334892130348) (lf 466999) (lf 466999)) (node (lf 1117012018962432152) (lf 9298276029010826690656) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089211) (lf 6493974566855176880140) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 1135019264605519877) (lf 1318945) (lf 1318945)) (node (lf 4228259873) (lf 9150548926545760272430) (lf 4228259873) (lf 4228259873)) (node (lf 2089175) (lf 1130504671472320532) (lf 2089175) (lf 2089175)) (node (lf 3244321) (lf 5903633724897170210836) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253509) (lf 3473755) (lf 8117504223624242528278) (lf 1253509)) (node (lf 11611234443) (lf 1144050653720461432) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 8486484160886587736122) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 1044959919126413348) (lf 1958059) (lf 1958059))) (node (node (lf 14026940559) (lf 102263507337244) (lf 7969885240535582031904) (lf 14026940559)) (node (lf 11879702697) (lf 117654455762972) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 1135020364117344334) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 1022425980218163268) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 963870384741597238) (lf 7969849224932702535736) (lf 1269787)) (node (lf 11585104751532957909018) (lf 981879283478380588) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 1022401787203895308) (lf 6510321755) (lf 6510321755)) (node (lf 8523849849) (lf 7010555458514021908492) (lf 8523849849) (lf 8523849849))) (node (node (lf 11476983971) (lf 1144027564110495822) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 9372080992216517935150) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272273) (lf 1130491477466808342) (lf 15101272273) (lf 15101272273)) (node (lf 3522861) (lf 6789122476433113088020) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 6789194534027151147028) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1117012562409111557) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 9150548930943806783542) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134568226422340206628) (lf 1022418280818081818) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 10403045515) (lf 3391851) (lf 990895282450038810) (lf 10403045515)) (node (lf 103915728511141) (lf 981880382318559260) (lf 103915728511141) (lf 103915728511141)) (node (lf 936861435992506508) (lf 8043708269816829296716) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958119) (lf 1022424879364341808) (lf 1958119) (lf 1958119))) (node (node (lf 7748434236364146507923) (lf 138547391594524) (lf 855787294299766820) (lf 7748434236364146507923)) (node (lf 1387139474911428628) (lf 1117019159478976540) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 12618104419007622332438) (lf 1144031961552814166) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577650871) (lf 6493893502061884063756) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129505521685) (lf 981886982274367546) (lf 7674728344649111994430) (lf 51129505521685)) (node (lf 138551150198956) (lf 8043600166933097791534) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709890977997) (lf 1130485979371716622) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211529) (lf 5903624714399380570126) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3490125) (lf 7231979442191768993812) (lf 1089541)) (node (lf 2751782949) (lf 1117015861950873696) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 9371981917422762115126) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498697) (lf 1130504672277626912) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918813498284261508) (lf 3187075) (lf 6789194540624220913696) (lf 918813498284261508)) (node (lf 34637770711055) (lf 1144014369366392860) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893165199) (lf 9150593979034708475980) (lf 13893165199) (lf 13893165199)) (node (lf 15973613744) (lf 1022431476971077688) (lf 15973613744) (lf 15973613744))) (node (node (lf 14429659287) (lf 94566926286892) (lf 990895283255345190) (lf 14429659287)) (node (lf 105015777091751) (lf 8264961094718503436332) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 9298194960918998990938) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 8559955859918876213260) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1564833) (lf 927853682350473292) (lf 1564833) (lf 1564833)) (node (lf 140200551866551) (lf 8043699246124900122670) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843415) (lf 1022438071222370318) (lf 1843415) (lf 1843415)) (node (lf 3227927) (lf 8117288046444081840142) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3539285) (lf 7674566193072293806102) (lf 1630343)) (node (lf 15637749925) (lf 139647037456484) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 9150512904345811009594) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 1044959918857977888) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3277185) (lf 936852087324147744) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 1117004865827602460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206733) (lf 8265123242996786741326) (lf 15101206733) (lf 15101206733)) (node (lf 2023651) (lf 138002669469776) (lf 2023651) (lf 2023651))) (node (node (lf 5973155865) (lf 95666437914670) (lf 7674728336952530599984) (lf 5973155865)) (node (lf 466969) (lf 927836087949836332) (lf 466969) (lf 466969)) (node (lf 12765696388745191374922) (lf 1135033558256894052) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1711436586065690716) (lf 7231844329804901122060) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 6509830173) (lf 1144026463994478599) (lf 6509830173) (lf 6509830173)) (node (lf 466993) (lf 981880382990008366) (lf 466993) (lf 466993)) (node (lf 6510321753) (lf 1022421578950361108) (lf 6510321753) (lf 6510321753)) (node (lf 3522851) (lf 5903651739295679725588) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1384593) (lf 3375457) (lf 6789122479731647971354) (lf 1384593)) (node (lf 12550758563) (lf 1144052852877934716) (lf 12550758563) (lf 12550758563)) (node (lf 51132458688525) (lf 1008908577824047162) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056363) (lf 138001327112230) (lf 2056363) (lf 2056363))) (node (node (lf 11879587985) (lf 113258757996572) (lf 8117540257918819696672) (lf 11879587985)) (node (lf 797232803100295312) (lf 1144031961552699420) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6241804357) (lf 9298276019115222040654) (lf 6241804357) (lf 6241804357)) (node (lf 8121147447) (lf 1130522266879852612) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404224881745549475850) (lf 1008906381149601846) (lf 7969885253729721565240) (lf 10404224881745549475850)) (node (lf 105016045559987) (lf 9371927868729675431980) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241869901) (lf 1022408384273760268) (lf 6241869901) (lf 6241869901)) (node (lf 1040505) (lf 7231952416195958210572) (lf 1040505) (lf 1040505))) (node (node (lf 6778298403) (lf 117656670470230) (lf 6778298403) (lf 6778298403)) (node (lf 6778593349) (lf 9150422830154240180278) (lf 6778593349) (lf 6778593349)) (node (lf 123709890961569) (lf 1022418280549646358) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457327) (lf 7305631310497920057364) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8117360107336654782484) (lf 1597573)) (node (lf 100617059377319) (lf 1135026961925505114) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489772093574) (lf 981884781036519478) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 65427989127207) (lf 1022424877887946778) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13624369291) (lf 3285391) (lf 8117540254620284813338) (lf 13624369291)) (node (lf 846773498580123812) (lf 1116988373152940060) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 9371873843126332932172) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 1130524464560963632) (lf 17114718439) (lf 17114718439))) (node (node (lf 204821) (lf 139646432673799) (lf 7969849213937586257956) (lf 204821)) (node (lf 169328146415636) (lf 1144050653250650140) (lf 169328146415636) (lf 169328146415636)) (node (lf 14564384919) (lf 9298276023513268551766) (lf 14564384919) (lf 14564384919)) (node (lf 8121032793) (lf 8117206980551277395980) (lf 8121032793) (lf 8121032793))) (node (node (lf 10478164982626875817996) (lf 1008908577555300359) (lf 8560280146579838173246) (lf 10478164982626875817996)) (node (lf 4228341815) (lf 9371765740242601426990) (lf 4228341815) (lf 4228341815)) (node (lf 1135030266232520908) (lf 1022408384407977998) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326217) (lf 7969660050658608447502) (lf 3326217) (lf 3326217)))) (node (node (node (lf 565253) (lf 3457359) (lf 8117423157731438084116) (lf 565253)) (node (lf 3288670245) (lf 1144037459110920199) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 7600977394952135344186) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 1130507970812559392) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1171471) (lf 3416479) (lf 8117360113933724549152) (lf 1171471)) (node (lf 97318524510375) (lf 981886979388424220) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412365) (lf 1144026463994675276) (lf 53331750412365) (lf 53331750412365)) (node (lf 974931) (lf 972878682836893752) (lf 974931) (lf 974931))) (node (node (lf 14429905047) (lf 1116987274514333740) (lf 8117504232420335550502) (lf 14429905047)) (node (lf 105015642742935) (lf 837764095402262572) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 9372081016405773746266) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531562716496056) (lf 6493947545257412608012) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12819062927) (lf 1008918475643289676) (lf 12819062927) (lf 12819062927)) (node (lf 12819292335) (lf 7896134300734210031662) (lf 12819292335) (lf 12819292335)) (node (lf 14698602703) (lf 1022401787740766228) (lf 14698602703) (lf 14698602703)) (node (lf 3195163) (lf 7674638246268285353998) (lf 3195163) (lf 3195163)))) (node (node (node (lf 598033) (lf 3473751) (lf 8117315072439892623382) (lf 598033)) (node (lf 1400875) (lf 1135033558861054054) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 8265105217603160948794) (lf 14698520779) (lf 14698520779)) (node (lf 909355) (lf 1130504672546062372) (lf 909355) (lf 909355))) (node (node (lf 3288473613) (lf 138547391594503) (lf 7231979448788838760480) (lf 3288473613)) (node (lf 3288719401) (lf 1008919572671741980) (lf 3288719401) (lf 3288719401)) (node (lf 8265082710607389065360) (lf 9371927887421373104206) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056403) (lf 127558584074344) (lf 2056403) (lf 2056403))) (node (node (lf 14563877015) (lf 1135002772535476270) (lf 7969930285327948841008) (lf 14563877015)) (node (lf 101717040758936) (lf 9371873825534146887724) (lf 101717040758936) (lf 101717040758936)) (node (lf 12765696388194831515674) (lf 9298276032309361573990) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139104999932092) (lf 8560009903114404757516) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 15100813465) (lf 1008919575289135182) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 8486511175887282241582) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 1022431474555158548) (lf 6510288977) (lf 6510288977)) (node (lf 3227943) (lf 7010456383720266088468) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646761) (lf 3424613) (lf 7969714100451206758426) (lf 1646761)) (node (lf 24741897609229) (lf 981879282806915100) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 9371954898024021098554) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 1022425978204897318) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 119855693643804) (lf 7010510435711887654948) (lf 1204243)) (node (lf 417827) (lf 1117012562409111580) (lf 417827) (lf 417827)) (node (lf 6241689621) (lf 981902373222563926) (lf 6241689621) (lf 6241689621)) (node (lf 7986798679) (lf 1022435875957178438) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111115) (lf 1035927978913873974) (lf 882809993186279486) (lf 14698111115)) (node (lf 103916399648923) (lf 9298167914032467279916) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398229021) (lf 1130504670935449612) (lf 51133398229021) (lf 51133398229021)) (node (lf 991329) (lf 882808890453426188) (lf 991329) (lf 991329))) (node (node (lf 88255274378863047984037892) (lf 1117010364258517078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 918844288368394372) (lf 8043699250522946633782) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859683) (lf 1022425977131155478) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 8560009907512451268628) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 7969822183543728963604) (lf 1597575)) (node (lf 127005875298467) (lf 123152013983751) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416071) (lf 1008906378800791606) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 1130524463084568602) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 42334217805837) (lf 3424627) (lf 846766900636844064) (lf 42334217805837)) (node (lf 846773498580074636) (lf 918834384642424860) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322920480632667160590) (lf 9298122895628379537484) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040714415) (lf 103366442049592) (lf 16040714415) (lf 16040714415))) (node (node (lf 10000416900) (lf 837764097616855084) (lf 8560262117887677497380) (lf 10000416900)) (node (lf 65425170178103) (lf 8264925065921484406828) (lf 65425170178103) (lf 65425170178103)) (node (lf 14430036119) (lf 8486511200076538052698) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543862660726840) (lf 6493920523659648335884) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805797007) (lf 1035930177802911802) (lf 10805797007) (lf 10805797007)) (node (lf 8523341879) (lf 8043618181331607306286) (lf 8523341879) (lf 8523341879)) (node (lf 138553297944780) (lf 1130504671069667342) (lf 138553297944780) (lf 138553297944780)) (node (lf 3162383) (lf 8117243010447808053262) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3260753) (lf 7969930269934786052116) (lf 1613957)) (node (lf 7046897705) (lf 126452897726564) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 8486421110491804434490) (lf 14564335817) (lf 14564335817)) (node (lf 15638257865) (lf 1022425977802244128) (lf 15638257865) (lf 15638257865))) (node (node (lf 81605370723237347941498886) (lf 3539325) (lf 7305739403486046912544) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 1116994970222805020) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396644407632502259728) (lf 9372062994310682837068) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 679987) (lf 1130524465097834552) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 1144008871808172039) (lf 7969822198936891752496) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 7896125292435443646508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930329) (lf 1144037459110953056) (lf 136904298930329) (lf 136904298930329)) (node (lf 1040507) (lf 7674539165976971395084) (lf 1040507) (lf 1040507))) (node (node (lf 1237135) (lf 1035940071326973957) (lf 1237135) (lf 1237135)) (node (lf 1144019321196298414) (lf 9371873826633658515502) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1794255) (lf 1022408384810631188) (lf 1794255) (lf 1794255)) (node (lf 3490077) (lf 990895281644732430) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253511) (lf 3342681) (lf 990895282181603350) (lf 1253511)) (node (lf 3959808043) (lf 1144040758250029158) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 9298122885732774887482) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 1130507971080994852) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 95666571690012) (lf 7674728328156437577760) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 1135020364117164060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 9298167932724164952142) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1130517868430622782) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 837769595174993974) (lf 972880885953790008) (lf 12416458905)) (node (lf 136351858360472) (lf 9150548925446248644652) (lf 136351858360472) (lf 136351858360472)) (node (lf 14698569883) (lf 124807858315334) (lf 14698569883) (lf 14698569883)) (node (lf 14093884496544902529086) (lf 6789149493632830849036) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87650737709102135901454371) (lf 1135020364117164037) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161584323) (lf 1135002771931299886) (lf 14161584323) (lf 14161584323)) (node (lf 12986944727638820388896) (lf 1022438071625023508) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375405) (lf 8117261028144852451348) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1812045835) (lf 3359079) (lf 8117360110635189665818) (lf 1812045835)) (node (lf 11068532859376786292772) (lf 1116987273641295900) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121509793849541) (lf 1144016568390025274) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 1022438072832983078) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 8926298140) (lf 6789194542823244169252) (lf 1812127763)) (node (lf 12282388643) (lf 1035951066443415580) (lf 12282388643) (lf 12282388643)) (node (lf 1531274456344330260) (lf 9371927891819419615318) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 16712130791) (lf 1022435876628267088) (lf 16712130791) (lf 16712130791))) (node (node (lf 981886983751221386) (lf 1135007170716205110) (lf 972885284268736580) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 1135001672419672108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321693) (lf 1022424876948422668) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 1044938477039058956) (lf 3227907) (lf 3227907))) (node (node (lf 94569275629700) (lf 1144031962022789206) (lf 94569275629700) (lf 94569275629700)) (node (lf 1630279) (lf 9371864823832450269238) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 1022435872735952918) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 7010501419716539875348) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286731) (lf 3522871) (lf 6789149498030877360148) (lf 286731)) (node (lf 56628540153895) (lf 119855693725786) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 9371873831031705026614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 1022405086678351898) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403029131) (lf 3211625) (lf 855787293628678170) (lf 10403029131)) (node (lf 97318390292621) (lf 918829986595848220) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 9372062984415078187066) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 138001327194160) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 136347495137285) (lf 7231952429390097743908) (lf 12013723795)) (node (lf 3825623077) (lf 136347495727132) (lf 3825623077) (lf 3825623077)) (node (lf 65426915254295) (lf 9371954913417183887446) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783927) (lf 1044959922616074328) (lf 17114783927) (lf 17114783927))) (node (node (lf 51129237069845) (lf 927843786880041018) (lf 990910677894529112) (lf 51129237069845)) (node (lf 12685099180) (lf 9372062976718496792620) (lf 12685099180) (lf 12685099180)) (node (lf 6241755165) (lf 1044959917515800588) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 7969930265536739541004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3375437) (lf 972880883537870868) (lf 1597587)) (node (lf 8486322024707362447494) (lf 1117015860944044037) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028805) (lf 1135007169977810998) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 1022413883174158368) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835723) (lf 3408249) (lf 6789149504627947126816) (lf 112711552835723)) (node (lf 34637904994319) (lf 100062269456412) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858267791) (lf 9298140910026889052236) (lf 114912858267791) (lf 114912858267791)) (node (lf 15973810384) (lf 1130511270958104632) (lf 15973810384) (lf 15973810384))) (node (node (lf 84023517546404981246148614) (lf 981879285692973100) (lf 7231952430489609371686) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 7527091331768779194412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 1117012562409193562) (lf 5973401673) (lf 5973401673)) (node (lf 136905641238713) (lf 7674512144379207122956) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319063) (lf 1135009369739460666) (lf 1319063) (lf 1319063)) (node (lf 69823216672815) (lf 9297996778346138517550) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843419) (lf 1022431474152505358) (lf 1843419) (lf 1843419)) (node (lf 3326223) (lf 7231844330904412749838) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1171591) (lf 3424597) (lf 8117261029244364079126) (lf 1171591)) (node (lf 15637749927) (lf 138547525812324) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 8265069188806141919290) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 1130522264463933472) (lf 909421) (lf 909421))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 855787294031331360) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 1008918473160097820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206735) (lf 9150548944137946316878) (lf 15101206735) (lf 15101206735)) (node (lf 2007251) (lf 124807858847814) (lf 2007251) (lf 2007251))) (node (node (lf 5972893717) (lf 981880385204600878) (lf 7969849220534656024624) (lf 5972893717)) (node (lf 8120639543) (lf 7896134299634698403884) (lf 8120639543) (lf 8120639543)) (node (lf 9150593986187843141784) (lf 9372063005305799114848) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056411) (lf 6789122472035066576908) (lf 2056411) (lf 2056411))) (node (node (lf 2214830105) (lf 1135019265209892940) (lf 2214830105) (lf 2214830105)) (node (lf 516145) (lf 9298122879135705120814) (lf 516145) (lf 516145)) (node (lf 2089167) (lf 103364025933844) (lf 2089167) (lf 2089167)) (node (lf 3277089) (lf 6789077440436839301140) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384581) (lf 3490139) (lf 8117540252421261557782) (lf 1384581)) (node (lf 11745452195) (lf 1144050653854679160) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 9150566947541339553850) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859787) (lf 1022413883576811558) (lf 1859787) (lf 1859787))) (node (node (lf 10805715085) (lf 102263641554972) (lf 8117459193125526880288) (lf 10805715085)) (node (lf 11879702673) (lf 1035945568885194780) (lf 11879702673) (lf 11879702673)) (node (lf 14698569875) (lf 1144027563506303054) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 1022431477776384068) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 963870384875814966) (lf 8117423177522647384120) (lf 50031738724379)) (node (lf 11585104751532957843482) (lf 8486484153190006341676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555817037) (lf 1022405085738827788) (lf 53332555817037) (lf 53332555817037)) (node (lf 8523849825) (lf 8117360102938608271372) (lf 8523849825) (lf 8523849825))) (node (node (lf 12013854883) (lf 981902372551442437) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 7896044233139708969014) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 1022407285433204758) (lf 15101272225) (lf 15101272225)) (node (lf 3359023) (lf 846764700808249364) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 7010555462912068419604) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1117012563281772634) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 9298122883533751631926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134550210374361710628) (lf 124807187480602) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 11476787339) (lf 3457387) (lf 8117423161029972967450) (lf 11476787339)) (node (lf 97318390243469) (lf 1008901980485435420) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 927853680135880780) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2089199) (lf 1022431476434206768) (lf 2089199) (lf 2089199))) (node (node (lf 1220629) (lf 138547525812252) (lf 990895283121127460) (lf 1220629)) (node (lf 169328549183524) (lf 1135033558256893980) (lf 169328549183524) (lf 169328549183524)) (node (lf 14564384979) (lf 9150621006130030886998) (lf 14564384979) (lf 14564384979)) (node (lf 2039929) (lf 7231763265011608305676) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 981886982408585274) (lf 7969876249829001691198) (lf 51129505521677)) (node (lf 138551150198956) (lf 8264961095818015064110) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103322218715) (lf 1022405085873045518) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227913) (lf 6051198666989325418510) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3359055) (lf 7305766418486741418004) (lf 106501)) (node (lf 3288670247) (lf 1135030260326170720) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 9298276005921082507318) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498665) (lf 124807187529760) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 846773497706709024) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 918836583665713180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 9298167931624653324364) (lf 131405532684431) (lf 131405532684431)) (node (lf 15570960560) (lf 1130517868027969592) (lf 15570960560) (lf 15570960560))) (node (node (lf 12282159251) (lf 1035922479140667397) (lf 7231979452087373643814) (lf 12282159251)) (node (lf 105015777091735) (lf 819749696892747820) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967257) (lf 9371981937213971415130) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521933496) (lf 5903633720499123699724) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403111055) (lf 963882479369502796) (lf 10403111055) (lf 10403111055)) (node (lf 12819325103) (lf 8265060175009817395246) (lf 12819325103) (lf 12819325103)) (node (lf 17114603727) (lf 1130524462279262222) (lf 17114603727) (lf 17114603727)) (node (lf 3277079) (lf 7010501416418004992014) (lf 3277079) (lf 3277079)))) (node (node (node (lf 139271) (lf 3359063) (lf 7969714098252183502870) (lf 139271)) (node (lf 12416589993) (lf 1117019159478976517) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 9298086856935755857978) (lf 6107521035) (lf 6107521035)) (node (lf 909411) (lf 1022408385884373028) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 94566925828103) (lf 972880884343177248) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 1135019264605519900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 981897975176052814) (lf 14027432081) (lf 14027432081)) (node (lf 2023635) (lf 124809066807384) (lf 2023635) (lf 2023635))) (node (node (lf 10268893333) (lf 1035923578652311557) (lf 7969876242132420296752) (lf 10268893333)) (node (lf 991289) (lf 8486430109994477797420) (lf 991289) (lf 991289)) (node (lf 12765696388745191374874) (lf 1144040757645852772) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139104664395965) (lf 7674566187574735667212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830169) (lf 1144026464598868044) (lf 6509830169) (lf 6509830169)) (node (lf 466977) (lf 9298140893534214635566) (lf 466977) (lf 466977)) (node (lf 6510321745) (lf 1130507970007253012) (lf 6510321745) (lf 6510321745)) (node (lf 3195173) (lf 6493947549655459119124) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646737) (lf 3440993) (lf 846764701210902554) (lf 1646737)) (node (lf 12550758539) (lf 819749693805658140) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 8486511182484352008250) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 1022421580158320678) (lf 1663147) (lf 1663147))) (node (node (lf 14027071633) (lf 117656670355484) (lf 8560280130087163756576) (lf 14027071633)) (node (lf 1466419) (lf 1008926169741606940) (lf 1466419) (lf 1466419)) (node (lf 6241853509) (lf 9372062995410194464846) (lf 6241853509) (lf 6241853509)) (node (lf 8523800679) (lf 1022438074846249028) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 100064484425782) (lf 8117459206319666413624) (lf 12550627475)) (node (lf 105016045559979) (lf 1008900881242652716) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369947) (lf 1022413881831981068) (lf 8389369947) (lf 8389369947)) (node (lf 1040481) (lf 7969822179145682452492) (lf 1040481) (lf 1040481))) (node (node (lf 55528357437477) (lf 117656804687958) (lf 55528357437477) (lf 55528357437477)) (node (lf 6778626117) (lf 9297996782744185028662) (lf 6778626117) (lf 6778626117)) (node (lf 123709890896033) (lf 124807187447830) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211569) (lf 7674566191972782178324) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 846777894947979284) (lf 1138823)) (node (lf 127005875314855) (lf 1144034161046044762) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 9150566945342316298294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 1022435873004388378) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 6125057710773940551712) (lf 7453250302387237781643)) (node (lf 792728653582860428) (lf 1135002771930857500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523106831) (lf 8043744298613848326220) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 1044959919931719728) (lf 16040911055) (lf 16040911055))) (node (node (lf 237589) (lf 139647037456412) (lf 8117423166527531106340) (lf 237589)) (node (lf 169328549068820) (lf 1144052852273938460) (lf 169328549068820) (lf 169328549068820)) (node (lf 119311441649815) (lf 9372062999808240975958) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121032761) (lf 5682263784414951669772) (lf 8121032761) (lf 8121032761))) (node (node (lf 10478164980977407000588) (lf 1008908580172857402) (lf 8560280149878373056580) (lf 10478164980977407000588)) (node (lf 4228341807) (lf 7527109347266800336942) (lf 4228341807) (lf 4228341807)) (node (lf 123160135155916) (lf 1130494775464869902) (lf 123160135155916) (lf 123160135155916)) (node (lf 3178765) (lf 8117234003248553295886) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155205) (lf 3490127) (lf 8560145015501272629268) (lf 1155205)) (node (lf 7046766629) (lf 1144037459715145824) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 7896125300132025040954) (lf 14027399365) (lf 14027399365)) (node (lf 13282196222757367775272) (lf 1022424878290599968) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 43433863553039) (lf 3441021) (lf 846777895753285664) (lf 43433863553039)) (node (lf 105015240155307) (lf 1008908577555300380) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523155985) (lf 9298194953222417596492) (lf 44535523155985) (lf 44535523155985)) (node (lf 974899) (lf 990893079735795768) (lf 974899) (lf 974899))) (node (node (lf 7896026202252887867526) (lf 1135001672419213317) (lf 846777896827027504) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 9297996777246626889772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043081) (lf 1035951066443448416) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121530463204868280) (lf 6789095450437302304780) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1269903) (lf 1008918475777507404) (lf 1269903) (lf 1269903)) (node (lf 140200551833775) (lf 8043708253324154880046) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114554583) (lf 1022405086275698708) (lf 17114554583) (lf 17114554583)) (node (lf 3375389) (lf 8117360104038119899150) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 7969786155846221561878) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 1135033558995271782) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 963872581550260282) (lf 13758980235) (lf 13758980235)) (node (lf 811083) (lf 124807187562532) (lf 811083) (lf 811083))) (node (node (lf 5435957261) (lf 94566925828124) (lf 7674701306558673305632) (lf 5435957261)) (node (lf 3288719377) (lf 113256409186332) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 1008919572940324942) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1022424880303865918) (lf 2056371) (lf 2056371))) (node (node (lf 10805780629) (lf 1135002772669693998) (lf 8117540266714912718896) (lf 10805780629)) (node (lf 136351858475176) (lf 8043744281021662281772) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832853203) (lf 9372063008604333998182) (lf 14832853203) (lf 14832853203)) (node (lf 1139548161054572732) (lf 7010501415318493364236) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15100813457) (lf 1035941170838618117) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 9150593962542034059310) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 1130517865612050452) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 7231817312605183361044) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7379454317793767374980) (lf 3457381) (lf 8117288053041151606810) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1008900880973791260) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 1035930175722520634) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 1130512369261789222) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 119855827861532) (lf 7231871364596804927524) (lf 1543675923)) (node (lf 417811) (lf 1135026961187029020) (lf 417811) (lf 417811)) (node (lf 1531274456747098180) (lf 8486484176279750525014) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 7986798647) (lf 1130522267014070342) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698373275) (lf 1116992772072472630) (lf 990896384243367998) (lf 14698373275)) (node (lf 103916399583387) (lf 9371954890327439704108) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 124807187365900) (lf 68725718605853) (lf 68725718605853)) (node (lf 1729451534465302624) (lf 936852085981970444) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 774711505958748292) (lf 1135024762163740677) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 109964384813188) (lf 8265060179407863906358) (lf 109964384813188) (lf 109964384813188)) (node (lf 827491) (lf 1130512368188047382) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 6125057704176870785044) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 8117396136133673811988) (lf 1204363)) (node (lf 127005875364007) (lf 123154362826848) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286983) (lf 9150593966940080570422) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 1044959918455324698) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 3473779) (lf 7010501426313609642016) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 927841584031383580) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 9371909871923351961676) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040927441) (lf 138001327259704) (lf 16040927441) (lf 16040927441))) (node (node (lf 10201768068) (lf 918828887084204037) (lf 7231916401692590342182) (lf 10201768068)) (node (lf 31339772698647) (lf 783720899873718316) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650839) (lf 9150593986731289870426) (lf 16577650839) (lf 16577650839)) (node (lf 136905775456473) (lf 6789068428839538032652) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819112091) (lf 1116994970222804997) (lf 12819112091) (lf 12819112091)) (node (lf 8523341871) (lf 8264979110216524578862) (lf 8523341871) (lf 8523341871)) (node (lf 138553499295948) (lf 124807187382286) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211535) (lf 5903651735997144842254) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122887) (lf 3293521) (lf 8117504222524730900500) (lf 122887)) (node (lf 89464347826477860678582308) (lf 136347495727109) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15638077641) (lf 9150503897146556252218) (lf 15638077641) (lf 15638077641)) (node (lf 15638257833) (lf 1130512368859136032) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961593105863934074886) (lf 3359103) (lf 7674674284960909033504) (lf 9961593105863934074886)) (node (lf 105015240155279) (lf 1135009369000722460) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396644407632368042000) (lf 9372081008709192351820) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13651140118577370775602) (lf 1044959920468590648) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3825410071) (lf 1144008872412823596) (lf 8117396151526836600880) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 918828888695078956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570696) (lf 9150621011627589025888) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007707) (lf 7969687071156861091852) (lf 1007707) (lf 1007707))) (node (node (lf 1564823) (lf 1035940073407561804) (lf 1564823) (lf 1564823)) (node (lf 4228325425) (lf 8043744282121173909550) (lf 4228325425) (lf 4228325425)) (node (lf 2089179) (lf 1022413882368851988) (lf 2089179) (lf 2089179)) (node (lf 3522845) (lf 8117423154432903200782) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384583) (lf 3359067) (lf 8117423158830949711894) (lf 1384583)) (node (lf 11745468587) (lf 1135043453861691397) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 9371909862027747311674) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 1022424878559035428) (lf 1958115) (lf 1958115))) (node (node (lf 9731956877) (lf 100064484048924) (lf 7969876233336327274528) (lf 9731956877)) (node (lf 97318524526761) (lf 1144027563506122780) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 9371954909019137376334) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 1022435875420307518) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563942553) (lf 837769595309211702) (lf 990895284463304760) (lf 14563942553)) (node (lf 1531963) (lf 9298122878036193493036) (lf 1531963) (lf 1531963)) (node (lf 14698504347) (lf 1022395190134030348) (lf 14698504347) (lf 14698504347)) (node (lf 17114783935) (lf 7231871351402665394188) (lf 17114783935) (lf 17114783935))) (node (node (lf 11208532131) (lf 1135020364721520718) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1144009971320258606) (lf 13624729795) (lf 13624729795)) (node (lf 15101305049) (lf 1044959918052671508) (lf 15101305049) (lf 15101305049)) (node (lf 3391789) (lf 6051252713483388846100) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2885787659) (lf 3408231) (lf 846777895350632474) (lf 2885787659)) (node (lf 11068532859376786292748) (lf 1135001672419213340) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 112713566560397) (lf 9150620990736868098106) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1130524463889874982) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 9060515868) (lf 846773497975144484) (lf 10134659219)) (node (lf 12282388627) (lf 1117015860944044060) (lf 12282388627) (lf 12282388627)) (node (lf 1531274456746983444) (lf 1008923970986836054) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 16712130775) (lf 1130522267685158992) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236565) (lf 1144014369836744758) (lf 990899682778251332) (lf 18143888236565)) (node (lf 9224227824150619963546) (lf 1144008871808630828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057741) (lf 1022425976460066828) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326211) (lf 7231979437793722482700) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 1144031962157006934) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 8043708257722201391158) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859779) (lf 1130522263792844822) (lf 1859779) (lf 1859779)) (node (lf 3359031) (lf 7231862348601457147924) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548875) (lf 3359035) (lf 7231871355800711905300) (lf 548875)) (node (lf 56628003266595) (lf 119855827943514) (lf 56628003266595) (lf 56628003266595)) (node (lf 98531217821732469624815622) (lf 8265105215404137693238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930162274341) (lf 1130491477735243802) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11476770955) (lf 3309929) (lf 936852086921494554) (lf 11476770955)) (node (lf 103915460059301) (lf 927837185984806940) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 9372080998813587701818) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 1022421580829409328) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 136348368306204) (lf 8117396144929766834212) (lf 12013756563)) (node (lf 3422855189) (lf 138546787418140) (lf 3422855189) (lf 3422855189)) (node (lf 12618104419557713788998) (lf 1035945568885309526) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781975) (lf 1044959922884509788) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237069837) (lf 963872583899070522) (lf 1044953873423073368) (lf 51129237069837)) (node (lf 138551150198956) (lf 9372080991117006307372) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389369885) (lf 1022398488803180558) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 8117540246923703418892) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3440973) (lf 990895282047385620) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1117015861816655968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352521) (lf 1144014369366769718) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 828750299010629664) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3449251) (lf 7231871362397781671968) (lf 112711552868493)) (node (lf 25841409253391) (lf 1116992771199516700) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448463) (lf 9371927886321861476428) (lf 14027448463) (lf 14027448463)) (node (lf 15973810352) (lf 1022425979412856888) (lf 15973810352) (lf 15973810352))) (node (node (lf 10256777044238889312262) (lf 1008900883457245228) (lf 8560118003799113007142) (lf 10256777044238889312262)) (node (lf 105015777091763) (lf 7600878308063751618604) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901719) (lf 1135026961187111002) (lf 8120901719) (lf 8120901719)) (node (lf 136905641107641) (lf 7969660049559096819724) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12819112079) (lf 1144016568860000314) (lf 12819112079) (lf 12819112079)) (node (lf 105015911309487) (lf 9371783754641110941742) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101255887) (lf 1022435872199081998) (lf 15101255887) (lf 15101255887)) (node (lf 3162391) (lf 7674566188674247294990) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3473749) (lf 6789122477532624715798) (lf 1237127)) (node (lf 11879653541) (lf 139646433263621) (lf 11879653541) (lf 11879653541)) (node (lf 5167996995) (lf 927843784531230778) (lf 5167996995) (lf 5167996995)) (node (lf 893027) (lf 1022438072430329888) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3506559) (lf 882808891795603488) (lf 1187857)) (node (lf 8781442908838841073806) (lf 112156897542172) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448465) (lf 9298122896727891165262) (lf 14027448465) (lf 14027448465)) (node (lf 2007219) (lf 138001998381126) (lf 2007219) (lf 2007219))) (node (node (lf 3825475609) (lf 1008901982968873006) (lf 8117423173124600873008) (lf 3825475609)) (node (lf 8120639543) (lf 8043708252224643252268) (lf 8120639543) (lf 8120639543)) (node (lf 1117015867454455960) (lf 9372081019704308629600) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2056379) (lf 846764700271378444) (lf 2056379) (lf 2056379))) (node (node (lf 2214830097) (lf 1144026463994478597) (lf 2214830097) (lf 2214830097)) (node (lf 516129) (lf 9371909855430677545006) (lf 516129) (lf 516129)) (node (lf 1144037465285902542) (lf 124807187431444) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3359011) (lf 7969669061156398088212) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1646725) (lf 3539291) (lf 8560280124589605617686) (lf 1646725)) (node (lf 12550791339) (lf 1144052852273938437) (lf 12550791339) (lf 12550791339)) (node (lf 51132458688581) (lf 9298140900131284402234) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859755) (lf 1022418281623388198) (lf 1859755) (lf 1859755))) (node (node (lf 11879456909) (lf 112159112134684) (lf 7969930276531855818784) (lf 11879456909)) (node (lf 11879686313) (lf 1117010363385823260) (lf 11879686313) (lf 11879686313)) (node (lf 981902380672499858) (lf 9298194954321929224270) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 1130517868833275972) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738707987) (lf 981884783385329718) (lf 7969876246530466807864) (lf 50031738707987)) (node (lf 11585104749883086422042) (lf 9150566939844758159404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 68725987057755) (lf 1130491476795719692) (lf 68725987057755) (lf 68725987057755)) (node (lf 1040509) (lf 846777894411108364) (lf 1040509) (lf 1040509))) (node (node (lf 8338730055520019054755) (lf 981902375437156438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 8264979114614571089974) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101206689) (lf 1022408384944848918) (lf 15101206689) (lf 15101206689)) (node (lf 3408175) (lf 7010483405318030360596) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 7231916391796985692180) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1135026961187028997) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 9371909859828724056118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134568224772871192612) (lf 138001327013914) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 13624270987) (lf 3506539) (lf 7969930273233320935450) (lf 13624270987)) (node (lf 103915728511117) (lf 95664222879772) (lf 103915728511117) (lf 103915728511117)) (node (lf 990904631520952460) (lf 9150512914241415659596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958095) (lf 1022435874480783408) (lf 1958095) (lf 1958095))) (node (node (lf 1946329107) (lf 139646432673797) (lf 7231979450987862016036) (lf 1946329107)) (node (lf 169328549183508) (lf 1144040757645852700) (lf 169328549183508) (lf 169328549183508)) (node (lf 14564384967) (lf 9298194958719975735382) (lf 14564384967) (lf 14564384967)) (node (lf 66528440295481) (lf 7674485122781442850828) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 51129237020685) (lf 1008908577555300357) (lf 8117450202418946539582) (lf 51129237020685)) (node (lf 16912982188) (lf 9150404811357684154414) (lf 16912982188) (lf 16912982188)) (node (lf 139103053766861) (lf 1130491476929937422) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260681) (lf 7010429358823966933006) (lf 3260681) (lf 3260681)))) (node (node (node (lf 172037) (lf 3408207) (lf 7674701299961603538964) (lf 172037)) (node (lf 3825541159) (lf 1135030260460388448) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 9372062982216054931510) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755017) (lf 138001327063072) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918828891447050372) (lf 3375485) (lf 7010555469509138186272) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 927843783054671900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781587041621250719886) (lf 9371954907919625748556) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1007735) (lf 972878681226281016) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 1035922481221517356) (lf 8117423167627042734118) (lf 14429642899)) (node (lf 135802505339063) (lf 9150404810258172526636) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901657) (lf 9298276025712291807322) (lf 8120901657) (lf 8120901657)) (node (lf 1121531563521802424) (lf 8117243009348296425484) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12819062935) (lf 981896874993221637) (lf 12819062935) (lf 12819062935)) (node (lf 140200551866543) (lf 9298077843139431333934) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843407) (lf 1044959917650018318) (lf 1843407) (lf 1843407)) (node (lf 3293463) (lf 8117315068041846112270) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204817) (lf 3408215) (lf 8117288050842128351254) (lf 204817)) (node (lf 15637815465) (lf 1117019160351539302) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 9371873833230728282170) (lf 13893214411) (lf 13893214411)) (node (lf 1007727) (lf 1022418281489170468) (lf 1007727) (lf 1007727))) (node (node (lf 5435957263) (lf 126452897726469) (lf 990895282852692000) (lf 5435957263)) (node (lf 1450033) (lf 1144026463994478620) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 9150566958536455831630) (lf 15101206729) (lf 15101206729)) (node (lf 2023603) (lf 138003206340696) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 1116988374025961518) (lf 8117450194722365145136) (lf 10805780631)) (node (lf 136901614297257) (lf 9150512896649229615148) (lf 136901614297257) (lf 136901614297257)) (node (lf 12765696388745191309338) (lf 1144050653250650212) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105000128732) (lf 7969714092754625363980) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6509830161) (lf 963883578881130574) (lf 6509830161) (lf 6509830161)) (node (lf 401441) (lf 9371927869829187059758) (lf 401441) (lf 401441)) (node (lf 53332555735073) (lf 1022424877485293588) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 6789095454835348815892) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384601) (lf 3514795) (lf 7010483408616565243930) (lf 1384601)) (node (lf 6862972516324592599178) (lf 918828887084204060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140365) (lf 9150593969139103825978) (lf 51132727140365) (lf 51132727140365)) (node (lf 1126030763894587562) (lf 1130507971215212582) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 14027202705) (lf 117656804573212) (lf 6494001601647080685604) (lf 14027202705)) (node (lf 450611) (lf 119853479051292) (lf 450611) (lf 450611)) (node (lf 6241853461) (lf 9372081009808703979598) (lf 6241853461) (lf 6241853461)) (node (lf 8523800663) (lf 1044959921273897028) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111123) (lf 1035927976698888197) (lf 8117504242315940200504) (lf 14698111123)) (node (lf 105016045559963) (lf 8486511174787770613804) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869853) (lf 828739303894351884) (lf 6241869853) (lf 6241869853)) (node (lf 1024121) (lf 8117396131735627300876) (lf 1024121) (lf 1024121))) (node (node (lf 6778331173) (lf 1035945568885194757) (lf 6778331173) (lf 6778331173)) (node (lf 112713432342723) (lf 9371783759039157452854) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709622460577) (lf 138001326981142) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 7969714097152671875092) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 7010591491709087449108) (lf 1204359)) (node (lf 100617059360931) (lf 1144034161180262490) (lf 100617059360931) (lf 100617059360931)) (node (lf 1646665) (lf 9298140897932261146678) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1130522264061280282) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3359091) (lf 6493992592248802672672) (lf 1155085)) (node (lf 846773498580123788) (lf 1144009971319816220) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12322920481182758551622) (lf 8486466156383682871372) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911023) (lf 103366441852984) (lf 16040911023) (lf 16040911023))) (node (node (lf 83572884127876) (lf 783720902088310828) (lf 7305793448880598712356) (lf 83572884127876)) (node (lf 1499191) (lf 7600842279266732589100) (lf 1499191) (lf 1499191)) (node (lf 14430134471) (lf 9372081014206750490710) (lf 14430134471) (lf 14430134471)) (node (lf 8120901689) (lf 5903624713299868942348) (lf 8120901689) (lf 8120901689))) (node (node (lf 10478164982626875768844) (lf 102261292744709) (lf 8117540278809540624454) (lf 10478164982626875768844)) (node (lf 8523341883) (lf 7600896323561772761134) (lf 8523341883) (lf 8523341883)) (node (lf 138553499295962) (lf 1022413881966198798) (lf 138553499295962) (lf 138553499295962)) (node (lf 3195149) (lf 5903633721598635327502) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3178833) (lf 7969876226739257507860) (lf 1220741)) (node (lf 3825606697) (lf 126450683117573) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 8043699252721969889338) (lf 14564270277) (lf 14564270277)) (node (lf 13282196222757233557544) (lf 882793496149786656) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 7010591498306157215776) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 102261292744732) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553310987325458780586000) (lf 9371981929517390020684) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 1022438074040942648) (lf 811091) (lf 811091))) (node (node (lf 1253401) (lf 1135001673023848492) (lf 7010591507102250238000) (lf 1253401)) (node (lf 9076653869361651925158) (lf 9371783753541599313964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043033) (lf 1117015860944076896) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056315) (lf 846761401736445964) (lf 2056315) (lf 2056315))) (node (node (lf 1564827) (lf 112156897542149) (lf 1564827) (lf 1564827)) (node (lf 17114325175) (lf 8265069182209072152622) (lf 17114325175) (lf 17114325175)) (node (lf 1794263) (lf 1130491477332590612) (lf 1794263) (lf 1794263)) (node (lf 3440925) (lf 7231952417295469838350) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1106053) (lf 3227993) (lf 8117360108436166410262) (lf 1106053)) (node (lf 3959791659) (lf 1144040757645852677) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 8486466146488078221370) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 138001327095844) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 94567060045852) (lf 8117423164328507850784) (lf 3288604689)) (node (lf 3288703017) (lf 1035941170838618140) (lf 3288703017) (lf 3288703017)) (node (lf 712787) (lf 8486511193479468286030) (lf 712787) (lf 712787)) (node (lf 1859795) (lf 1022425979815510078) (lf 1859795) (lf 1859795))) (node (node (lf 12416393365) (lf 1144009971790233646) (lf 8560280138883256778800) (lf 12416393365)) (node (lf 136351858475160) (lf 963864884968865836) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832853195) (lf 9372081023002843512934) (lf 14832853195) (lf 14832853195)) (node (lf 2089087) (lf 7231862344203410636812) (lf 2089087) (lf 2089087))) (node (node (lf 123156108083344) (lf 1117005965339246597) (lf 123156108083344) (lf 123156108083344)) (node (lf 5570650179) (lf 9298167915131978907694) (lf 5570650179) (lf 5570650179)) (node (lf 6510288929) (lf 972858890016981012) (lf 6510288929) (lf 6510288929)) (node (lf 3309863) (lf 7674539170375017906196) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3506533) (lf 6789194537325686030362) (lf 1138699)) (node (lf 59926403915789) (lf 94564711235612) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301387) (lf 1116994970223149114) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501005) (lf 1130517866820010022) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812111379) (lf 123154228576284) (lf 7305658340891777351716) (lf 1812111379)) (node (lf 3959873587) (lf 1144034160575987740) (lf 3959873587) (lf 3959873587)) (node (lf 1531274456747098132) (lf 9150566962934502342742) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 7986667575) (lf 1022438074980466758) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868947) (lf 1135007169977434117) (lf 1044939579771912254) (lf 120409073868947)) (node (lf 105015911276699) (lf 1035922479141126188) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321741) (lf 1022421578413490188) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 972880883000999948) (lf 3162371) (lf 3162371))) (node (node (lf 92370051022980) (lf 1135024762768031830) (lf 92370051022980) (lf 92370051022980)) (node (lf 112163408068740) (lf 9150503894947532996662) (lf 112163408068740) (lf 112163408068740)) (node (lf 843875) (lf 1022431474689376278) (lf 843875) (lf 843875)) (node (lf 3473717) (lf 6789140490831622602772) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335435) (lf 3260743) (lf 855787293226024980) (lf 1335435)) (node (lf 6715398561535624495238) (lf 1035951066443415557) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028807) (lf 9298167919530025418806) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 1022407286104293408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 7231862355198526914592) (lf 81000833945388945089052676)) (node (lf 26941189349415) (lf 963870381587218460) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448523) (lf 8265123241897275113548) (lf 14027448523) (lf 14027448523)) (node (lf 16040927409) (lf 1022421581366280248) (lf 16040927409) (lf 16040927409))) (node (node (lf 1237015) (lf 918828890909671468) (lf 8117360117232259432486) (lf 1237015)) (node (lf 30239992635415) (lf 9150368781461153497132) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 9298167939321234718810) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456441) (lf 846758103201513484) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319067) (lf 1116994971095728186) (lf 1319067) (lf 1319067)) (node (lf 34638576148527) (lf 837765194913890350) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101288663) (lf 138001326915598) (lf 15101288663) (lf 15101288663)) (node (lf 3244303) (lf 6051252710184853962766) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3342673) (lf 8117540251321749930004) (lf 188423)) (node (lf 11342766245) (lf 136348368306276) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 9371864826031473524794) (lf 15638143177) (lf 15638143177)) (node (lf 16712016073) (lf 1022431475360464928) (lf 16712016073) (lf 16712016073))) (node (node (lf 11745239183) (lf 3383707) (lf 7969822190140798730272) (lf 11745239183)) (node (lf 131404458762415) (lf 1144016568389681180) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448525) (lf 8043744299713359953998) (lf 14027448525) (lf 14027448525)) (node (lf 2023669) (lf 124807321976894) (lf 2023669) (lf 2023669))) (node (node (lf 5972893719) (lf 837765197128482862) (lf 8560118009296671146032) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 8486421102795223040044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905540248) (lf 9298194964217533874272) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007675) (lf 8117261023746805940236) (lf 1007675) (lf 1007675))) (node (node (lf 1564815) (lf 1117004865827602437) (lf 1564815) (lf 1564815)) (node (lf 4228325409) (lf 8265105211006091182126) (lf 4228325409) (lf 4228325409)) (node (lf 17114521807) (lf 828743701940862996) (lf 17114521807) (lf 17114521807)) (node (lf 3178785) (lf 7305793436785970806798) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646727) (lf 3391835) (lf 8117450180428713984022) (lf 1646727)) (node (lf 11611234467) (lf 1135043454465704056) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 8265123232001670463546) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 1022431475628900388) (lf 2056431) (lf 2056431))) (node (node (lf 10805715087) (lf 100064618266652) (lf 8117450185926272122912) (lf 10805715087)) (node (lf 97318524526737) (lf 981902372551442460) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134467) (lf 1035941170838798414) (lf 14430134467) (lf 14430134467)) (node (lf 16980582645) (lf 1130522266477199422) (lf 16980582645) (lf 16980582645))) (node (node (lf 14564139161) (lf 918834388467810358) (lf 7231979461982978293816) (lf 14564139161)) (node (lf 32439015923739) (lf 9371909854331165917228) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 1022398488668962828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114718399) (lf 8117315066942334484492) (lf 17114718399) (lf 17114718399))) (node (node (lf 11476967587) (lf 1135020364855738446) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 9371981913024715604014) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 1022401787874983958) (lf 15101305041) (lf 15101305041)) (node (lf 3440941) (lf 6125039689778361270292) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1812062219) (lf 3424615) (lf 7010591495007622332442) (lf 1812062219)) (node (lf 11068532857727317475340) (lf 1144008871808172060) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793849485) (lf 9298194943326812946490) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 1044959919260631078) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 126450682527749) (lf 7305703376888051138596) (lf 10403094675)) (node (lf 12550824099) (lf 1135030259721961500) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 8486511197877514797142) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 1022438075651555408) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 1144014369970962486) (lf 1044942878306795588) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 9150620983040286703660) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555702301) (lf 1022431474018287628) (lf 53332555702301) (lf 53332555702301)) (node (lf 3416479) (lf 7674701295563557027852) (lf 3416479) (lf 3416479))) (node (node (lf 25841275035683) (lf 1008926172224684122) (lf 25841275035683) (lf 25841275035683)) (node (lf 56630687899719) (lf 8265069186607118663734) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859747) (lf 1022438071759241238) (lf 1859747) (lf 1859747)) (node (lf 3408183) (lf 7305649324896429572116) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p37242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c52586ab257e35445218a4525492f6e076807494974aec65892bd17b61d0c32f8767256e4b2452592ab0d4a03ac31c87291c5e3b3c1e38ec1037a16ac2d78def1a16104c2818ec697b732c43a287430cbe1d1c6a88d2718f2290c522807505ca03bc5ed86a50d0e18e46a586ed244e2c1a95dccb1257a1d0c36486c10e5a190431f8e9d07960f347428e2f01d64aac3b38a43148a01d294bc8fd00e9383e36486c10e56057c3964cb1a57a1d0c39b865f0e8e32c43558e0f2596056c0af8351259217c42b0929705c21d9c63d8b7d184e0bc412b867907260d8493e874aa52f0d443a1874707764aec7604e0f8e8e31e43a28d270e86354495e83971d8206dc58381651c1d32c636486c1258e4a5c0ad815f0e561a8c9668cb0a52f1d0c9638d510d921b04397853b252d4b1e3a1876725a214ec96352d18d921b04395872f0d46056c967ce85259b0f3c71752cb8d921b04397853b0e864b263b392c78ee234ea503ca07140a01d2962ca19143a01d2961c2e9070d4b063a38386a57f1d0c95b52bd8e8e0e2295cc7430e8e0eec95c52bb8e861d1c3b38c7b072a2f7295cc2251cdd4ade3b392ab0ee2134469d52b5809247741108351002247ca958d2b10f194ace25e88572563228c41c52af8cd6197c8f98075255b011416652ab9492292c03a52a981c601d2953c1bd243207f419d52a580ea134494b4cb18e8a349c3a18d510eda34e42658cb10bbe15ac74952a3918a4a8693f9276a53f057c03a529d8b56165a432c6ef09b61534432886f101e231c1b286530eb54a6e34386ef244d4a6625f85c6a52f1db469c529585c24a4e34882c8a5230d94945855289bb13741ef840ca51f49e42af866f09ca138c131825f00514a3618082ff2495497e3a1869924bd4a2e408881d10cd4a263a187010d261d82943c8a710a14a160778074a50720744085281900649fe44a8880a457196c915880ca44b1cfc1d092248817102c310527da38222ba93dc73f0726489293ac74724e920b645788bf105948be2fb922ea4f3199436b855ea4ef100430b527586f21b1c3a85273849a0d6a92bc09b07da11d2926c4bf095d222e21c807490bf217c4459256a34b1d1c8d0837f234a0bfc180924ca4e3136c2a5478f8f1e01528d0c7470cda09ac13691a08a13136c28447878f0e1f6a937c6910d5549b6446865a88b7116422d48b18d220b123bfc77f116149ae17c923aa4d3099c3375267a49619ba932c8bf10b948a63a382f92451498e29185088a831d1c17c83a906f514f629e80710a811c1e3858133067d116e347866e88af116c22b80288d2b17ec34a840b0e0e1892930c44f23f1497e1d78760a4bb0ed43b0525b8bf617fc110525990ba222492bc54b0d6e196a92ac7871112196a929c4cb08c11e0e3c18864a4a31d1c1d68380a49f22cc42f524d88be1174014524b88aa114401451bfa37e217a924c09307c204240145247a466230a922c5fd0bfe00a2414c8951051490e2c88752a48305b40b88028a47f13642b5854aa47b030c13383ad059148ee3858133067148e62fb865b11161dfc460875aa4331cec90c52378e761d6c460877f1012096c91252358c321fa63f49233914e21fa918c25b055948be200861a90a7220444a8852a43309541ce82d10eb64864156522d8cb6218c915c895111948a61d48378a44f1cf412d83a302ca46f68de875aa44b0bdc1b0522389ae141a910c85d117e209290fc15f06b5487642e88bf115d486e44a87eaa4331fac44a88c4a42f012410f869723c11e3e449878ea42b0f642075213807208fc0ee81f6a4230cb41a9520f81d6075a906c04904820ae410f40a9806a0a3c054520b915a1f02904c10302021b72903c69101520224134866e823b00dc08e519f8e12467a902c5e70d55144628685110db9438687090e30836439a870c41d084e4382901c03702ae01d230fc5fb0c3e19ba900c04b07ba113c20651ff8bfa0fca86cd0d90836106486d50d9a1c2108486c44a989520f7420651fda33a47ec209841109460f6424451fb885a10bc244519d895246728fcc74704c219ba8fbc44f0cdd47d61168233212947ce024824300e9045e07f8116a3e303fc0ab8116a3df09748f6c4530cdd47ae28c85170db947a6025843300e9479e14991e5806a02a28f1c8b310f91f3645687cca3bf01248ef51e1847e01240ee8222a3bf088c0088074a3bb01241208224a3b71e1c457874aa3b31ce4403880f0f0e1e0c45788650a9e19243a551d784c20a64149837f010a039c05551d583e21e028e9c43d00e9473e8e7874b115e47463c38807112e0d8432b86bca39f191c32591cd8d7a0d848e5c89b114e202a8e4c0fd0235209e8d9875a8f0316141f6809b0bea183c43987810fbe209c8d7865908e9471e034853ea38b20ac32d8783111d470e26b85230a0d470645f8806a37f1dfc46051af8cf646ba8ded1b306c946ae2fa8675235546ee38586dca3731d14229855ea36f0e5c8d6481b8e82114c3aa86c50abd1e163c2881aa36b10dc39551b3918246c64598808a35f026c13f51ad85e20d828d5c1f10c1d0d5e3cd88ab106d0d561ab806f06a946a639e84d90ada152a8d3c3d9085a0fd245ec8bf117946962af86db06fd468e04d8192a343157c27184e50051467e2fd8697043a18928cec3dd0829466e2228401092d) (ReplayFast.packedGroup 6 0x1bd48e74e939c1e1424351874501da1344266859323c63a4c1e78e48a417015404e8ebb975e1e2a2b3c7450e52159c07684d1099a164c75d51e38ada48e23d1c7ef10d21e8a2b3c7290d4618e432086270bc6159a73ec96b0eca25fa6d6ce931b5a0a8c73e45678ce217d43a2856709a6164c8f1807502ba3aee9058ebb24731d1491c92c18b06327a91cc7450e8615f43b28ca6a41715b475d51e380b6170429f45678e8a1d0c39b86d50d9219ac32f8747097e482c023804500920cec163856714021d9450b4567a55e159c51a8a2313a626541d186870dda112c12d92388acf159c3b28a5b12fe26a44f1868304121bd412d844b0c32478c42f52af92b21d944a4529981ea048a905c7450e8601d429b85c69427346c665840119e125ee66e8d05101310046a045099c1e18e43208627148a32c43a287430e6e1b54364866b0cbe1b0428486ab10121cbc509897b1cde4abc03a853702ba4a6490552af81da1334905c7450b263aec752cea50ac615ac6564ea59a3e15dc6524797a4161e5a737c53b1683134403a497b8bea011c022804914d62954163833b0cfe1bb44aa897b04123a9430c4a138e861b5436487470722284c737807502a60ce45a04e6f872219ac32f92ae9013197c28486ab1c1e1904658866b10120e445098e6f06a201d4957c0e305921d0c3a38e85190e0e745d24e85872e0e545f14e6f8e861d1c5a0cb81190e0e4c6184a1387221d0c36a86c90e8e011c0248a6b134a0cfc1d0897a93bf229c40048099c1e142431c8641148a32c473788091426056c3a38387259d202632f85090d56131c07184d101da01647378e0f0e5218e43208627148a17d465887450e861cdc36986c90cd6202496089df06560cb40fd82c71682171c71c8be3170e0b4474249df901219ac32f89df058e088c013840f0e8a1d0c36986c9037a4aba960d2c11cdf383c394865f0a121aac31c8641148a32c43358e6f142603a4966829494271ca42fa87450e861cdc36986c90e8e01d48f48047142629ac4d28a550a3e19fc37689f909b61d6c46182f125a7229c968c89b0d794b363a287430da61b240fb8027003201d407684d1098e20242079211255f147c2e347f391661fca737c66b0e8e016c0ad835113be39bc11181dd07120a4a953c8a310ad4a8e3df92a191561e6a744c8a30f8539be335865f196b0b1c0df82c493bf1d0c3a383bb10133a241e78e328a13383c31c86410c4e291465887430d921d1c36086a30a121cbc65a89df00d205441a88b8110120b846b9c3bb0e8e0e2476048098e8e2e0417581fb10122d025c0c39707362fb2404c747070e3b0415e880896831d1c1c38b41170120262fa87370da61b24334865f0e8e38e473788091ae538e6376867f1c72147a752d2470eb539be376867f095e38e61fd875b248e185a6b9c747070e2d045ae48098dda19fc3ad88c5118222544598881101249dc6268b5118062c8612b922493bf190431c86c90d821cbc65a86a30c4e17d439b86d30cd2197c4ef82e5255e01d48f48391057a011c52a851f095e19fc3768d7313f1277e32086390d921b043978cb50d46189c2fa87370da61b24334865f0e8e2c8403a91e9008e01144d28a5512aa147c257867f0dda0e7412d82f113f2277c1b0927724fe2032590c74705d20e1c0fd8b2116822cd2590c747070e1cdc1cb8b4117022c8433f86ed04b6209e178882706c132d63a1874714d638e4737807505d232d2737c74317c6355c3a38c8700d20d4495a8c3107760e547374e398e861d1c1708cb5970e0e1c0fd8b4183e2395a284ce0f0c821424658874314d64aec5a087291969214e379850710a6185a65ac7430e8a34cc6a385630b2e3aea5a0ccb11c1e19043a1850914d64aec39486a30a7601d407385dd0e861d146998669091a3aec2b58cbc8a13383c39486a30c7219043138a450bea32c43a286690a1214ec29992cd1c724aec03a8cb505d2039c1728d2b0bba123475d83f9168138e637787370cd2197c3a380450096269452a8397095e19fc6b9c75b2546277a65ac669259a17d495d807505d2039c17285dd091a0fe475d8b410ad632d25d7c8ad0f2d2d0633f86ef0e861b5436487471ae638ac71c8d67078211c47198b41175e4a9c1dd4d738cfe1bbc39b83cd078e3a946b9875b08e223142d792a119213aee75d83cd1c914b3636a86c913f2343c03a867f0dda0ba41728b5d178a486410481fd181a4b2e19d81bd066d14263a285090eda347a284ce0f0e5218e43208627148a17d465887430e6e1b5436487470eda31c469f867f0dda142429b81531a06136c1cb875b118a230c44a88a71102226c30c86bd03fa0bdc19d8c1e8a1331c4517839700ea0b945eb82e916e61bb433f852124321d6c0fe82091186307c453833b066e214408f92bf0a12340a963c07505ca0eea95fc53700ea14fc17283bb02660cea95dc15d256f03ac03a4e0f99621d0c364865f0d821a9c352872b0e5a383c12680ef256e4aec03a8a6b0bc61db451752bb8d821b24395874314d21db42f18a2ca56f1b04364872b0e864adc3b387710bc628c295bc0ef0d821b24396824d1c1e01d436486c10e561d0c3b387710bc628d2737c2091cdd4a963b38a5a948b32c432f92bb148a0934913c6410d4d32c6364865f0d8218fc3528a4b88761caa522ccb10e86)) (q (ReplayFast.packedGroup 6 0x2714339844909b20fb42b5860910e222fc42e8889112e154432d835f0d790fce15c80350076383c3138a450e8a1d0c39b86690d92122c3b386710bea28544e4857107da0fca364ca45057200d401c8e0f0cd61a8c14a84b909961d9c3a18771146114262fa8a1114d2268c529893713ba095c376867f0cea112c42f88b3105e21f446084990c321d6c05982ab03fa0b1c4a944b98c7217d43a287430e6e1d1c28486730972284453489a314a624dc22482570cfe196c446889510c648fa25cc6270971159e44a88748a1327244de8983138a247c4d8867f04ae19c43b289b3098a26ac225856d23b6496225cc6710bea1cdc1f6858307e7182443988a7116a1d2a15cc5671962383c32f86ab148a142436982b90f4e1b0436486411b2a390431c87430e8e1d9c3b883f3078238ac71787291ace01d40a883511bc60e1c17092b51c460c8460285af18410fce3b886c10d9219046ca87430e8e38cc41f87291ace01d40a883511bc612e41dd803f1b1e0a7406780bd06ae0fca6b3c0c701ce03841f98d671b1e20dc03c8d79807a22ac3cd80b8907f1b043648d950e8e1cbc717883f258601d241fc7710ece1d143a1853b1a4215b42cb8e488573291470785090ace1b4c32f86ab196220fc1e682b892f719fc30b483f8f4e1b043648cb11c1e190432f85670d56291428486d30c7220fc39744b98e861d1c15e83ba87e712ec25c8427083610842318ef51dd60f641f9483f8e8e1dc41e3897b053a0b94170807502a20e1c7658ecf1bde3b0406c8427007e0af425d8d9f107e02f440987a492f71d0c3a3897b01c201d490182eb026e0d441dd92b91dbe3b0476d8dcd0082109c14580d9005e12ec72d8839045635ce451878d00a925ee3a1874712f601d41a88d7292f71d1c1748dad1af225ea6d6c2e90e8e37226bcc0e7018e00f46d68edf1af2109c03c84bb06ae02e26d6c2e9018e01a43a18747258e0cac0fd83871cd63b3c72b822b084e05240188da98976259e9588054857318e432087470e520ae403a82e907163a7215ccead0bb201a429b81530a76056415c82eb1b861d143a187370e8e1d9c1e38d051a8231cc6908e9d09b61bcc2b6828b239e0c1c72942b99d5a17643a287430e6e1b5436487470ece0f1c6828d4118e6348475084db0de615b415c91cf06760bdc610496190e6229c45a485782a201d23d3c4931962383c32f85670d56291428486d312c2215c31c92151dce1b0436486411b2a390420984ff081e009c3a186d50e8e1c344b38d9b1cee01046d4872f1dfa05242eb84230a62215445587a71b5a4b1c09581571bf24a646ea4dad862e0cb40938df89b5319043948533257d366e15c822092cf39041e38eda90af32c42498e0f0c72291428485670da6258420780250042104c32f86ab0c821d143a187370daa1b243a3896710ae03840628075057a0aec095833f0b56478a519c35100e9215e6588a451c1e14242b3865f0d561b4c4b08641092618e4209840f004200944b380d90bb213fc36086c91b2a1d143a187470e1a143c28d85ab0ece28cc6398d211b3606dc42b8dfd1c2e04ec0b2816703a236b4091485781b21d1421381490a62215c45187c31072074425e858902ca118c2cc8e1a9b371d143a3817b0381365695d89650e5d259e36486c112ce143c397496789fe1d143a3870d0e52259472285d3084e146c6f1803f027e14c442a88ab0f4e048c07d817b1c0d25865228e0f0a12159c369865f0d56190465886c90d821c344b0804312ce1cbc4b28d95083612546d48e451b1e174c0708075240606ec09b8db71b36378a73ac8551beb22ac3d34da98d921b043978d95092a106c3a385d91b520ba40708dc98716367a6d4cdc91b5206fc1e38ede9b931b24360872f00ea054409b92030e8e1c346e485310a060e246f74dc980861d1c42a88ab0f4e0e246e48def0a064a626cac96500861c3477e8e41083a05242eb8d9500ea480c0a88dd51bf2366e281853110aa22ac3d392989b2b0ba43a3897b87163b2a4b3c6390c821ca495d897b0a6e01d407089671b2a12541e68d8e92f74aec4bd8ead1b2b0f34720497ba576124c3a28743092a25ec6c780e10b8e362e29d807492f7124c3a185d91b161d9c4bd4d8b8a7601d407083cd12cd25ce93f886292cb056c95b4961a57a3b1a369c65f0ce218e431385f50e861cdc36986c90cd2011c022804b095e2584394851f1b2a4a94340896508023bd4379927710f622fc43888af0c1213b43a5431f8d021bd493b887d063e226645988990d7925963b389fc92c319a4022865f009612bc02480470e8a1d0c36a86c90d821cbc19d896112ca37e46c58df5092a25ca4b2c669008a197c02584af12ca36563a189738ece278a4b2c965009201144b3831d1cee12546ca49679d5a12546cd496580960124754831d1ce92586290897f12ce25cc4b0867f1cfa14cc4b284db0802214a744c49512c1159e52285091c1e32c474985669c7b07446d6ce890f55159e2b386a30c72190496b86c90e8a1d0c369866b0cbe4b3c02380450092012c95282c70a3e1d9c96a8a1713fa2564262856d1b5a278c2f684011c794b3e36486c10e5e01d40ad92cea5af1a8c0e192cf8e8e0e2496752d58ece1dc451a51e3a3c61744966c767247315b469051e38ee21d9c1e38d2118e6350461084d905e2) (q (ReplayFast.packedGroup 6 0x381e1c482989bdf1bfc46987291bde37f61938df98dba13546f14def819600dc01a802b0076462c8158f7d231a05040c48079013a109c3344de38752370c12d89a29b870ea41db89a314d21cfc17886ed239936de8e586bc9b5b429c1e7911c90ff00ec4a9806500ae12b431c801104420ae465886a31b6e294c52181f11b5a21fc49b4db7a2860a8c8964d6780ca015c2568639002208844a98a530d7e1b1c39292cb1b5921fe15c8cb1095a189c52185f5006a00e4351829504a609844d1873f05e20d8440388bf10e2182433989c50fcb132c1af83b714d1186e15c89531962019402b84ad0c7200441108a530c4e290c2fa861b10fe36dc16787e51ace1bfc4bc4db792a6018401a800d00ae00e401d86ab0cc61a3c14a80c5126e0b447d84d678d061bd4104923505611f96030806505d609c41678a5312a61a0c02b8011044200d4006803b03de36b43f289c51ace122c7d2844f018936b6031803b00ca25e41a98209068644926b3ca5311a6018401b80350056003402b80130076019c4e2848b089e277420780c51f7e3e4478683fd028206240688dd48fcb17d4339860910e221d445f88950fca211c157825b1346242c17c81150b0a1b7426a84fa90ff189c35f86c70e4a359c1e7887e9acf00dc01d8fe9061242e243fc9530bea018401a800d00ae00ec43f87e5117e21c43048673138a122c22780c5079a3eda43fc683055e0ac412d8209134625e41d483368c370ae44a98cb1095a18e452986830c4e290c351861b10fd32c61ce889b0df229a243fc5f5104e24dc33a82d104aa18241578871117e1f92413c03500720a54129826113461cfc8d6461b896217d4403880d117e225443888330c12192433989c5097e12644ee44ad80c6018425686c30cba1b2c352872b0c361e362f781d68c3712b401d80390c361e3472e461b895a197435286a71486186c17081f1126d1e9e0c4890a8f1b12b436186cb0e5619743528a4300c6019c1f689c509960d7c29f85c314d1186e41385fb14a6019402b801104421e9c469878d0c35209e030806504e20baa3d3c62d0f3708ac73f478d9ace00dc01a802b0f1a0fac1f686051b0a392c6ee8141031237523c6c037006a00ac01d8d7b1c6a373c777807902820624315920a8cd33aec02a461b8bf6294c030800d00ae186c1f68605138a36bc25f80c48c37019402b85fb00220884030800d007636847778e71018a18542528ee2895b290c15c861b0d7e19a443f879b0959142615b82bd070112b615c8a430c361afc33487a71b5a21fc25689530a1200d401c803b019e032405a8f591eae27741f68dc28a13019402b80110442294c00980670f1a0fb44e28db70a122914207478d80ca015c008822114a6209c4698037006a004c01c803b00ce3ff47ab8cb1022a01e4207878d092602e2256c7a714a6019402b80110442290c30d82b90d7e19a443f84ac9bab015475d80a29b9b1a3c26286a49b930c241e84dc3897e2712256c4ad1b6f04544854dad8f4e294c30d803b148600dc01c862d03de400c88c84f122361c9c1a491089b3f1a4413383a70599363e030806505d5359e01a803b019603247a586051ea51e6e34886a705c21e6c48544ad80c200dc006805700723e3428480c5095a1294352487f92f207c449b885105c2254c485811510fd32c601c803b21ea446430a9116948b1a3c25f86a490ff21fc44dc391073a29a4444c68d0ec121fe01b803b10fe1814815885f204121fe81a902910bf0ea41c44851806a00e441fc6a7106b198c14a482f9f3e0f1c7d6479b806e00e408a838f1ff11e3601b8035005600e401d879f0f36228c455878d0f2a01540898f191ffa0fb404f4827807200ec31583eb22311e9e30d86bf0d16188435284a30cd225e430d86bf0cd61a2c31080570026019c20685ab0e6e1d961af8a688e6f4a24287832b0e6519a630d86bf00c6015c009806500ce0c5c3348a2d0e6e294c34586210d4a131420683530a661cca39bc7370b6229a239bc06500c60c5c37a82ef0d7e290c2fa873b0cfe0d4c1cd87330a6627dc26b86bd1136229c461875a8cd319a430d46d3807200ec87891270c0a4492335c68b0c4519a62e483170d7e018c032806706a61ccc29f85c30eda29a230dca430572186c53486f90d1a1cac3b085210cd10ed61c8834107560ed44d189530e7e096c17883d106c2470440a46698bea015c0088013007200ec03280670b7a170c2e283b9076e28444fb89dd081a254c10f897909b61a243108a530802082442990f70c0a44c232fc2550559186e30d89dd0d1e1a94262835e8c371db451686850e76290c2fa86690d161a4452989530dda0e743ad88c511862254453888110a2186c39585330cbe1b4a30dc6ff0cd625e4104861a8cd31db451686850e761a9425884cb138a11143348497106220d4453886f10a2231c369872b0dc61bfc3ad839b12f11b4e290853313ee1b2637792228cd30fec335872b0c4214cc334466b8df61bf4334ca530cbf10044fb4509806e00e48018fff0c2a3fd225cc73b04a609844d183a3104d0fce43f88a710610d7e3b68a2c85731d1c32f86690cd61cdc3a18745148a383c3138639057200ec01c803507e629a452986ed0cfe0d7c25886a3052a12e425f848f0ac214221afc74713461d145088035007617d439b86690916) (ReplayFast.packedGroup 6 0x288426986210cd61cdc90047eb934e29644ab825b05e20d8434586210cd6187c40686a5093a07f444a89e10fd61a241564dc9806e00d401d90c71ee640841e6818922b20cac3358900895b12b41d48329071232c244dc0350076186c221866f0d1e1a844f0848b113532c601b8035007200ec14c90d122fe40a47bd866303121dc435284f1230e178c47b44ad8c0a0ea40328057002218441108389095924de24f800d0026168c929489b888a272230dc9a712ae096c17883610d0648aa256c611006a015c00980390076019c14c91290cc6185435291790946103a194c329148612b41da861a904f07c4715461b926e00e40f8838f1ca912b619486cb095a18e452986271486015c00880650572254c110889b0c36209c49b89c583e236b2413c9530d061b2c33286670c4e00d401c803b052a1a8c24589c506be268c41383a91101209e48583a908c9186e031806512f20d4c10483431ccd119601b80351b9635dc0c48e3086bf19cc2fa873f04b60bc41b08807101a22fc44a8871111a182432d846908ca35fa194ca4306520ed434884ad0c72294c15c835f126e19d431385f51c56182c4bc887110ea1bfc92e8e1b117e225453482cf100e21ec3fb873b0dda19fc30c81fd0c360b141298267236e268a30dc3a713460f2c25cc2f106190d7e6f7832886070c0c36e432980ca015c2568639002208844a9832914a6189c5218039057232c41af8dad126e186c37f84b911020e24885461b80c600e403288268973290c256862712a617d415c8cb11b5a24dc01a80390752268c39f825b05e20d8440388bf10e21fc4306860b061a19cc1a089c509721bfc01d84ad00c600d435184910c361cbc303c5eb241d0d7e256863914a60ae44a98cb100ca015c008822100c6181c1af897906a61f96104834322450d7e52184ad0c72294c15c895303e224dc303868300ca015c0088221065200d401c86ff11020d7c14a86630fc9220617c8261067e06641c046078572254c65884ad0c72294c3418627148617d44408a4303e224dc01a803907520d7c25cc38905350d7e15c89531962268c39f825b05e20d844068895111a201c45f88150076290c0f88937095a18e452986830652070c31385f5006a0b3c34f86a31b920f441a0835f1c1e181c25c435f807600dc30d838920410ca65218329076a24dc25686271bf20d7c71589789c5f3fec84e81891ea938ae33a85f505de0d0c3058e23861a128643a88950fed0d7e6fc8329076a1a442568a43001a004c15c86ff1c360b3c355925d14d2388c17c8267074e0e0433782c909420d7c265817508c1388e01c8387079e426a70dc9370cea189c2fa860b10e6229c3ef827b04a6095c4d18e1785f20e9c6fec38f06f137e61948def876a24dc0f88a429bc706d41664dc384ae49ea469c73b0cfe1d6a1dac03500720b8412e829486530ed40328057095a18e4008822112a6294c03180390652209e4bc835304120d0c8784329948612b43138953076a36b449b82b9196200e4194882706820f2c4694dad8bea19d416882550c16284613d89dd90e6229c3ef4827806a00e414a882704c2201c4d188bf05e21fc418648d3a12e0f3487d43298076290c15c895319620ed40328057095a18e4008822114a617d4030803500720b3c35182eb04e236b446989dd065219cc4e2848b0cda0a646e18a1105f20e226e1c6ff006e00e43948dfd1ff613c488949dd807200ec84f90f5079a080c6f7910491a71bfc4a986830bea234c01b8035005600e44ee8a110e52370c6fe90f31ff642747aa91132222080c0a0818901a2108c2368dd49b87254c01c803b1bfa443a6d6c4ad0dfe019402b863900220884363872525950ed6256863914a6254c3418627148617d415c8cb1076a22064bc86f50412186441ac881112a200c3d3465f85a2197a3d3c2ef06860c921daca43076a181c01a803903e224dc3d383291069359e33186aa8653186c3d382b912a632c4256863914a61a0c03280570022088401d8a430bea00d434f832914220bb417c89a30e7e096c1b0880d112a223425cc65b0886122c33789c5050611a42328f7486531bfc4a98a530c4e17d43948d670ec229a439d86ed09720bb436d832905f238e44d189f704b60d8426b8db689731d84534806500ae0044110833f14a61bb439d89530d0612e43378443102e268c12d82f124560d826b3c6ff12a617d46fe47a78dfe0ae44a98cb1095a18e45298683148617d401a80390d3a1a8c14a87e50f4e254a3f2c76114d21bb425c461b8dfe0ae44a98cb100ca015c256863900220884529803b148617d401a86c70e4a0cdc1f689c50c361f942454835906a1aaa508c6ff1bf20cda4eec2ed05f2268c39f825b06c20abc43fd21b1019205e0d883808f4f094c34183b71b8629a435984b88c37114c50884d91bc50ed615c89531962019402b84ad0c7200441108a530076290c00980670c36359c43f83b50d5636b434782a313ba103c8a5849522910ed64a9806100ca0b3c17583b5006e00d401d89790412401c7ae87a7214d0ed613886270bea00dc01d86ff03de383c6f78fe91c6e434c1da8dc9060e0c9c53488170dba1bb445384d525a1383e37f80370076383c815830922bd383e2fa8035007200ec6fc82ed05f2268c39f825b06c2201c45f88710c1219cc4e2848b0cda)))) (q (q (ReplayFast.packedGroup 6 0x19fc30c4ec184ba038c07482c723c20a5275dc3dd081d3ab636186cb0e553aa613383a705913a860228049058d1cde2fd821d0e6d3a7639e873f18cd3a4e33a81f104f539f617c83a90e0d39de39e873b1a65102e37e868f0bf618e42054e6b8bfe199c0fb82949cb717d42fb8d4a9caf0ba42634e2b8dda1bbc687473586a238aa399c7330d7e1cd2729cd8b0be139267c190330312435a722c15d03ad362e29c8d8a9bc7378c566856f194939060be81891e7d38e60a981510e5d38de29b851e9c671b3c3638e2f8e561cb40af83529c570d3c03a4e1b8dfe19041a7872c9c2f3d247f3818f21ad383e7c7902f092a40b26fec19f0be137e60238049067d37be7ce8f0903063e2a6f1c5850ad62bd26d6c68f097e1aaa263c68f098e1aaa4cdc6ff06a204a419c44c38d1e18fc26186a4900f17dc34186f5041218623c3c787100d25c62fd873691371be44444817a3be378a194c6f924bd015e1948057076a1ce415c88170ece25c437c8a490ce2226a4b8c76712e20ee44444971876a292439c86710ece226e4d3893911360bc40f8825707820f14186827b12371fdc3f0c8950fc1226e4d3893905e207c412b8361100e22fc3ed87f104f60f2c186481780ae0ed415c8267102e0eb444d86cf1bf9226e02b832924be226c02b925f04ce0ca41da82b90ece018c032835312fa24e44138dfd0c4e1b1c396481780ae099c1da82b91c2d06b601a803b0996124202bc1ad00ae0e2432e866700c200dc01a8039007601947618dc70532205c17586a70e5213c4766482d889646a23f2c1831c09015e0d683290572015c3b386cb0bf620b43f24817806e00e4400cdc71caa0c2474c4057835a0ae402b806524b61b2c33386d90752205c19f42a9a0d23f840c18f42835b0ca43b3805700ca00440d6821f0e6e0ae415487e50df2246a3f2c06300ca0d4c02b8011043e25f44ab8a4914b21b4e1cc82ef068617d434186f504121b4c1928627100a186440e88828553015c0328011035a087c39b806306a60ca415c82a9100225f41dd895714b20e643f2492f8412448a400c6f911120e442d881b700ae0194008821f10021dc44a3480180c601941a9873900c200dc01a8067100224bc1c48971068640548908937041224024b8c8dd0b0225a2400c8af100222fc4b8899b100e32c612d927a925f1ce43a587710ce24b12400c8b5115e229c45f8801100e21d44ad86f504121e9a43ac25b23590aa602b8065002206b410f873700c60d4c15c82a90df220b61d888888553015c0328011043e25f44ab891114b20d0c10482a88e6f18e437d866a855300dc01a9005214a06247ad41ad835a1d9c19441ad85721bfc0d6891b149206b419480610072019415c85f50ce220b439b82eb070e20cc43a81f121fa07c43b883c505a2251c154868d24091cde15c81ad0dfe1cdc48dc1ab11112206141866e8e6f0ca415c81ad105a19c439c8957134e096c178839506c2201c45f88af0e96158401a803900760e2448882990b1219b439b482d8dfe018402b8011002600e40328067095a255c41682eb127220cc0f882d11b5a088452c862721de1dc435686151462131420790fe905b0be437f806300c2003402b80110026019413083a911020e0411081d70c721a2c0ba86a523f2132c2628460835b1bfc19482b9035a20b444dc7671491223641981fd059e0ab2416c3b7111106b637f832900c2019415c81ad05d620cc41683870ece018403282eb0ce217d401c887503e2426c1e790fc90eb0044006826f0e7224e448d8917125e1a3412d82f1072a1a0c3378361088648aa416c4ad0ece20b242ec68f098a1aaa419c639105f1a2c353482d80c20194175803912ae24e416881f1071e43f2256c3ab111106b6194876705720ca425681ad0dfe20b44448957134e0e54154482d87220ae419484ad035a0edc154c6710bea1ce44ab89a704b60bc41b08807117e21c43f888af0c1e0c4c279874a835b1bfc13083a90ece0be41c088890ce217d439c8061001a015c008803900ca255c488861102ea28542ba874b116e225443a888d0c16189c0d682210d16188430f86a5093a110c06289e1105e1a24154865a835b0cfc0d6882f05560f1c84a4611806e00d401c8e2e895b0ca415c84ad0c211fae26d854c8c231bfc4448611105a20cc39c876710a20b3c444803b12ae269c1ca87eb050632c48bb482d8dfe222441688338c721d9c52c482d8ece098417c8381111219c439c8a5912ae2174488868b0c42187c35283fb093a110c25889e10d1205d450a85750e9620b424b461b912a20ca308c6ff111218443b38957134e226c1ca88510c4e186a6e4c39d072e24fa44dc6710bea1ce401d8957134e0e5444d861b050632c630291728c23019402b80110c22088417c826107021d9c42ec16305f219c439c89110e0e05d44fd8a1509b615d43a588af117e21742a644ad865212b431c8cb10ece0edc52c4cb1895a189c1c883290ece0ea41db861a926f24dc7a3818320d924de0be81891e6d186e33885f50e7200d401d89a70c36255c12d82f106c2110c40388bf10e222bc304874b0ac2119c39bc48f139112b619482b9095a24dc3028851059e0e4437f873900c2019c1d48737196124de42882cf07221bfc39c806100ce0ea46e4873785061d9c3b887eb0d1a1a94337849f126e) (ReplayFast.packedGroup 6 0x1b3c1c0525985f20eac92c925aa42319cc908529585e20d8a948c3a7251f099c1c05281889211d293cd2650f6949de36f872aa4e33bd41bc526d87061d42931c21d067d497604b848aa4b71c141d58760a4b3198c1c0525385f21b728b9c52122e5182e0f8860aa4871bf4395523f85de4b4a91ec65906d146768ce8750913f1c1434c889ea46f0bec110523584ba0a5a915c25d0591486612e866ea42f07c4186521589b21532908c3ed0c1d482e22586890935481e1b986dc88af115c3374843908623028dbc165236d481632a854aa3ff210c42751fd810600a2432c16510c947c633b90f0a3c7082415651df8dea082440391dba5020c928ebc5f70dea4b4a763c6891d8d47563e488aea39f01cc0378546a39b135c93151cba516153a8e4c657224146f617b8362a36f47641b151ad8ff61af28d3c2430449467635f86c70ec2198c1bc519b80d2151a8c6c2f106cd462e12b8364a30f1a6c337518384c20de28bfc08723c945e643191778ace18228b9c6270e55457e08a8190a29307840fa5143822a13ec3a58849117144c607182c8a25b0f64206512989b6149c88e51278b221d3a892c245043d448e13382cca2431e0c3ec511d87da43d288dc6df1fea10fc3975119849a0d4a889c78b0fae082a888c507250e2182887c2311ae5442e0ab8118a1ff099c1bc50fda1e2153a87bc5d90ba6438a7cfc6731f3d43d62b58fb110dd43ce460924f10dd43c690e874aa1df19e43a550d3847608bc45050d1824a42b66fa877c8acb15942248886a14f1594801509f8c12426e27a9095909221da821c58f0e9d229e25988a6a06b186c431502989b615c4801c4490a953ffe12381fa9feb1b7c3964fbf89b23ede225854a9f6313d47d6c84510c13e9631386089f3f0fb43044f918ce21d2a765c25b06d120c641892870a0d3b1e12a88729d830f64208486f889221ba18fc5f7063d37560168dd49cdf1d149474e418e7e4a4271bc3a3246d366e3a391d692f71ce48e742df85be3b02429c5f710a525962678e6e90cb1cfc43248bf806a481a459c6f324ed22b634392189157012c8fe47818cf61e02453c6812335228e23b8eca914317dc76344ad8e8612b244fc74324b922760c58e408a131d1c28448758e7e21d244bc03f253122562fb897a912701246cd4891849a25923f5c73b0fd5223e37e8e36910f1cf4938487b82a24842437c73d247d0d9639f83648c1317d430446178bee185a0f9c03103e5028601680a0813b00b404e409f805a027a051c02d0145049601f8124824700fc0914127807e049a090c03f024102de01e80b6817700f405d40b9807a02e205ec03d01790836020820c841f0104107420b8082082a108c041042110160218404880f010c20344038086100a30cc5f70c311f7645987dc908722cc42147c9917e1f223c8c8bf0f21213645f887a907722fc42647fd917e1ff23eac8930fa91e8644987a0903f224c41d481d9126207a3bdc8a30ef51f4e45187d28f57228c3d54793903a1e4a402c81d10091fee40e87fa8fc720743f147bd903a1ef2424c86f109120ae437882a8f7721bc3dd4873912a49b211ec8950479076e45381da8feb229c3fa4845914e211242dc8a710e5204e409885a9047204c411486990d2221a3f7c8690fdd1f5e43487d68ef322b43bc47b3915a1eca3bbc8ab0eed1f3e45587ce8d7b228435e47d9913e1af23e5c89d0d791f2644b86bc8cb7224432d47c7911e196a11ec7d90479076e3e481da8f271f2c0ed47918f8e076a02ac79300a91e2e3c880548f131e2c02a477d8f120152005c77d00151dee3bd800a8ef31de40054f8f87da19cc23a8097053207a43074f8d87461a1c39d816504b646f2408c811103a23243ad43618e7e0d821b4c73f06d10d8e39f836286cf1cfc1b3474b8e721d2a3adc73b0eb5153e39e854e8aa71cf42a9454b8e7a152a2a6c73d0a99154639e85508c1717d4305460d8bea1832307c5f50c1d3e2e33d91d49d77012c75d489b8e86226a444c743111119ae2fd866a85731d0415c44dd809613727c1c25d25293df611f92168153039c0544f7b8d3648f27b9c74124853d76025919c8953012c2544f5b806e47c208bc037022d087e024821e8443012411042238092088a113c049044d10460258410882b012c20a440f8096103a206c04b0819104e02584128ec31d0c3b04225809208921c0c7470701157e3a2855e9037163c40d40af806a02ba055c0350155079e2ff81e687c717f41f1411b806e046a062c045018918962fd86249eb300dc8e44135808e04d2056c035015902c601a80b0823300dc08c46238bf6188a310c5fb0c4107d601c81f483f700e40fd41f7807207da0fcc03903f10fc601d83f087ef00ec1fb43f580760fd21fcc03b07f10de63a3837886f71d1c1bd437d8e8e0df21bfc74706fd1d563a087548ea71d043a947518e821d423a7c7410e9d3a7639c8e9c9cef1ce473b4f578e8a49e27aac04924b53d2e01d91fe9e7f00ec8d347778eee002a047c08f0cdd3cb620885fd07be1b72786cf2d1f86060c8214efd8dba042c76f4ed99c62176476c4ef58cce09b413586dd1dd7137c27080289dcf3b9c86585d321993b9e2ec85d723053b7e3338665012a491276dcedb216a0f2c8564edb879a0f3c89a4ecf87c2118400e84e69d97127c2ef84d29d8f)) (q (ReplayFast.packedGroup 6 0x1d5c3a08391037a06fc0db875b118a230c93f87f513be284c0e281c726d60ecc5ce82d304061df46fa83cd062e230c3fa8ab5021e048412c4203a4fe1bb4316820303de434c11e42d38dda18ac44a83fd07fe31142e08c52847b0b4c11e4259956a377c6f5817d06a204746d841eb84b2081c0f582f30f25043e08782f5061d0f9e33983e7088e11d29b5c391132a2644365865d0dae199c36c86c317ce0eec1778343064a0c3c0fe810d058e0a3c77e4a138bf631b4376867f07221d6c46487851186277c0df87570cba199c5098be707760bbc1a1832505c207f41634a13837e06ac6c683910d961b642fd85ff0d860ecc70d8221173a4b2c710834105460f422dcc3830d9619742dc8c730ec217ec63685ff0bfa0edc1dc85c50b862f9c1138b9d188a10546298209080239ca2dcd38f0d9619742f985fb14262bec58087610b724e6457645b98d962be42fd8afb0bfa1b0c9b585b50b722b148da8ae1082a2b4c9d3c3ed08023b8a9ccc39105e21cfc1db83b90b862a8c5468ae10dea21d426d8db694274e3c9cc81650d9619742fd85ff0bfa1b0c3a78a13274e1d841db83b90b7a17142e18c11044e2f2468d8415041239ca9d3ca130d9617ec2fe86c31a7634842db85bb0b1e105465791b507da3b8a509c5fb1426350469085b70b7634142008cdc942717ec2de85c50b86284a9ccc6cb0cba1b5c36c86c30e824e643b081bd037e0edc0db81ab0b8a38141e68e0b274e055c038806300b601a40858efd248a0a3c35580a509a54e9e32e8353274a093435353a584a20d4a9ccc6c327321d3a9d1ce1d1e0e062c0c68ddd1b0a4e8607f939d810a49129cdc06b01d603947355399a71e1b642b0939b274238149cc929507220e4c9ce8c2101be266c0eb53a185e24e829cdc2f127364e869d083c725294e8640587f5022a0f34187539f879a0f3c1878e8703120a3c6bb539b8ac24e3c9cd819d03364e749cc9294a73b197436c8393072a30845ec899b241e48aa9cdc56127324a541ca83c517b20b847125399901e1eec8af53958d861d3a9c8c86725060d8a9c7c3830d9619743618afd18de1d3c2b0938f1a8a1d849c8880f0f064e542de85c51a3a33649cbc44b0a9d4e560b293938b7a34729c8c39110ea0ee45ea538f8bf634f432e86ed072e19fc3ad88c5118249fc8d8929510ea05945ea8d1d05c216dc2dd86a71a02336431388b2a71b090c111538b83ba07d29c4c0e723c94e1e17f826b06f1449631291250c414e1607380ef09150fbe26483ef09154e0e350866ea70303ac722537f849207ea9bec1b706fd4dee07786a4a6e74dcc54b536192e220cc9bb824126c14de636f926ca6ef1a2c31c86a4a69f4dcc54b85b107622a3444d934ea6e74ddc9b951f18dfe0ce2814d0290ae247c29bbca85152b1d9c54a537583e24d629b9c76d15194dc626586a4916717dc459536f8dbe1d422adc6db0aaa156c8d08380a6db475c430536b8dbe410a9b4c6ff24a54d9e0fe88a0a6cb02141be52538e8e494a9b1c221066d4d76932886e950b2a1436f935d15254d8607782eaa6bb16c49ae5179869a12e27d2c2f906f12a1654286270e9e3e948bc8a92a6bf11cc25886a4a2f3177c9af86a4950b449c542874f0b1a2a2c2b09179151d4d7e346935d8ed62a5a8bcc44909b219cc1f69178a1eb21cc3e54fa5a24e2a147d283ed151d3e968938a851f4a19cc5474fa58e9e16345458561224e2a1422484d90a9643d443187830a42159c4638fa50dc61be437d86ff152e2a44540867f26b70e6c3ad4fa58e563e945475359a6160bbc8d65179a2f2152a9abc56710c54d563048473105720ac43b51b587f210e48da535388720fe29a8c2ef0f914d3e3b98a92a69b0d04290872ea6971004429534984ae0d829a3c1dd043d4d160ac853ea687190402b8074a6831c8c38e86dca67f0aac105533d889e1a6c90c47a590461e9299dc66109154ce623f866ea66f0bfc135837ea66b055408c53338c2a0832998c66d0919028e0c480a28f63208c3d847ef8f161fbc16d4bef873a0e541cc8beea65f01cc0388352a65b0484004820aa63b01fc98e92fca657056c0eb53298866104a993c661091935e603f8d788c471c2434b821d0c450cf623c866e866b0cf43678334a64b041c042837302f54c8e93f87caa643041c36e531f83c207da98ed31501414c6e04280aaa6330c740ec820ea62f01e405c809f262b2ebc3ce40bb80f202ea989c50f08194c4636c86cb06754c3e12381f6a61b09240fa530b85de0d0c18653098dfe0cda445c03b11154c1e21385d501b236a2982c0c307754c0e6db8874a6030bdc4bd50b1819a032c85852ff82ae0d6a97ec07f01714bee06c80cf1f414536213842122994be6017803300623ff241ec86910794bde7798e790c2a3c1297ac78b10d218da979cd450c5234ea978c32d02a20d62977c10b00510abe12d82ae9d8310b4760428d851a07d2976c2bd01c20baa975c6710cf22d5a974c03b006a122a973c3fb0a154b9613092dd24d94b8e3a382f923754b860ac811ca5bf09841be52dd8d8e0dfa96dc09b032d4a4617c9290a5b30c041bf52d78a460454968c4d709ed4b3e07280b0a58f1a1c3ad52c38fea0c3a95fc7f525730d0c95bc2ef256b045418751d785de475a958c2f906714a9634286ef0eb54a661d7826724be) (q (ReplayFast.packedGroup 6 0x240c1eb81591df90d7e2ff85fb04421b2c3618b0306be2404481862d07ad2c0e36586c311b2236c07c862d8e6a38e4984872e86bf0bc4313825b072a1a0c1b0835f23822054316931106821ca4445c3d1106b175c2ec8efa8c5b1b2c33286c3008e38e444580750916239a0e6c5ff0bf6088436586c311ca2a0c55c88e300ea38e42f981cd153117ce37a8399100e082441a42af8bfe19040fb863f0cba199c35582af0529073e320863f0c4e197447d8ab705e2073c3558e6b055f12149b385bb0b29073e47e85fb160623ec36585ff0d860ba4170807504422a3c71c825b072a0d84406927f100e2a940e6c35126210206365865d0cce17cc2fd86c304e21cb439586a50d4e0d0416e939f02be047421d82cf051e0ba41708e2f01f20f5c341862d072a21d4406921b055e073404088fb252d073618b8ee11b0a392c6ee832d039e073470180f5024201e43d4936b975e0272316c8e511c6292a040c39501010f5e480890300e903e646c88db00e90206178862d0c561cfc12d868310ea203440591c124361fd440a82ad055e0c3c18683d10082081c309802f0282180c0e792d310e61e2407c83d701021de2913c10f07061b2c32e85fb244e2aec585876d16261d841c8936b0d4e0b3c1708a9304b61a0c43a880d24360ab410483b7154d4dae2fd8b0b160a19743328627258a190c21e84390d560a3c170848b15262b2c341835ea58b01ac03782e704a2075c10152278706043c0e59227258a19749b5876d271e30bc9cc939f25fe04546da539f85ce0944353539984060a2c1738259142605340968118a71f0c5c1a183551c514dae32e85fb05ba25ac9cd81d700e201bc0a7864314261a9c17083bb0eda30bc1a183931d3d4b163b68c84a44f1b2c32e876121a6489c1db81ab06aa2fac1a18e28a44f17ec2ff83b7077206ac2de81bd06aa089c7028de11c5238840b2831d1829434e365865d036e1d8271bc1b51f0538c618e8de0944700dc9d04a138d961b642fd85ff06720cec1d98220931f398c6ee83091d7925ae030806303ad16e60ab811c821f4e3c08785b892933af41e48e9488cb393c3028ea285eb391c75b83c91d210b7617a815b00c2075a169cf0703024e8a087c10f05a60b74232828f072e3a1c1e583cf1d3e0bd471844658cba263c169810f0d961b642fd846521a6284c5118df9129225ac376867f1c6d434e16e806b05d239aa509c465021e0b4c16e86671326284c52583971c2338c41e68e9e9497057c03a824d273d284e16e86cb0bf617fc3618ead0e5e094439a8221072e284c7368afb151a08245514a13872e07aa4c9c6cb0d860bd4722872e85bb018403181d705b9119616982e10cba199c14a921305890b7647b839708c90b4e33385ff1c220b74169936a85bb384416e8993021e1d5c1c1865d0cca17ec2fe83bb21a606fc2dd85c1069e284c2088e6b095e03bc52587349c230b744c986c30e9e1d5c1c1865d0cca17ec2fe80351c220eec86981bf0b82104425780e9090a02ac00a87349c230a3c16e865d0cce17ec2ff83b301860b1c913822285bb264c361874f0eae1b2c32e86d70cce1b642fd85fd081e384416e85c7037a06dc28f92e10b2a042c9628035051e02947509244a58b0b74361874f0d96264c2fe859507ea38441d986650cce17fc24582d303ee38bc351829485bb3844361874f0b1e4b149cc82d38cce0b4c16e939f84920a529ccc6670bfe4dae0fb82e105294b164c9865d26d538462fd89930bfa103c1c8810f0d861d3c3ab83830d96197436b8741077606f40df81b721a60d3c70883511d5a147c2e3858f023a4b149b5c28f0d564d9e07484d2a58b189c2ff81f70d961b5c33386d90bf61b0c14a86a305d24b149b58efd1442251c9b389b2a6d717ec5118949136a4d9e33f835e9c230e0c3ab81b7037e06f41dd8993021e1b0c3a786d70db217ec984811d0a7e384408585b70b2a12145098a4b1dbd284e51088f7128e284c4ff50d387061d5c0de83bb0d961b642fd85ff05a6434a984c6cb0db217ec2ff806f02be434e110833a9c2306dc0de8993021e1b0c3a786650dae1b642fd85fd023a042c29f85b70b2a0fd424592e9014a4914525ca2311f225245008a138dda3e324c9c65d131f228431f86a491431b2c361843d149505ce0b9816f24891e4e12481f6888f0f3c6de43fd8c0a0c32169c6c30d961cbc7fa806b049e391410142599c52387c1848db48407080c11ece2907963892101c3cd079e3a020f5c2f51c620f3c743828f1aee05fc0c48e111eb6372a087c38318d6264c4c789910bf631b455a820307fa231446188c9105249fc3fa82d304b2043c11e8e9f05ea38c40e3939f079e0bbc7438be7051639640e281eb03de1df217ad39b265508f61fe88c524fe17ec63686cb0cba199c36c839d07362e745f3823d069e0bd419f81bb05990ff62fd8c6d0cfe1bb43ad839d078e0f145ce8f8305c20f9e0d48e2483d726544c9898f18d626442fd8c6d0d861d3c2b086cb0cba199c36c85f3047a0d3c17a833f036204b40dd92451dbe0b3403b80a5012e2e7461c81eb07ce1dda17ac5fb18da1bb432e85ff03fa0884450862705e70b84353423d8dda1b2c36c823d1fe909662fd8c6d0dda1b2c36c834106863fd45f3823d8c4e4d9c9844203870617ec636867f0dda264c4c78c6b156a) (ReplayFast.packedGroup 6 0x125405c4333866648329e5c2a3016d10161ea861508094f2606e91e4a78f0e5443a52c1876e0ee410f4ea5a78e3a942bc92c0a78f15b47524de39bc615b42c38583158511e62818122850303a423c8089015909e613c864b05014f163eb820ea78701b403583f5004e07da9e0c1590231471e03691c6856f023415b80c4a3a703bc8e953bf80fe02da040c6c301021d429cec5031c05028e06880a2847b08f49ce53bd808e012498853bb98420e4c63953b9819636929dbcdb5028a390a9dac13901ea04829d9c6cb0db2069c0d0833e9c2b36c477784211e011e6e70a879b1cc54ec60a481411bb14ebe706817f1ae94eb601c803505314eae06893a980f60272987c5ff261d4e8e0ac8546a737036c0668da4a5f306a41664ed99b8e0c2472a4eab890a02aa70ac235046239326e8c033006239726d8c429084a3b925d6cdc702fa38323e6c0d101b235fa3e0cbad15f9111e5648629158d08f600a8059015507ae04180c4839b10c40e6408183d6020436185dd0e9d07ae3e681eb010217243618271224e16e4755823d1bb205243e08db3088e18bc6af4447851e111a3e0c3c7036e372a1afcdd10a0636c211ec35f02823b6411e818902fa360498d8e14847b09c43e08e15079e3a3c147823d1b011f0698d8d8101a207441e387c11dba2ebc0d9809d00f2369a76cced904e24be276cc5fd07ee0a3c2788ed8a5f305042fe83f709e235ec0688189078e3b543178e13036636840e8807926d61f0284fc873101a0d9a76cc3cf1d150d7e32e835f021d3aae2dc85fd07ee3a9e7218e3509e236d250dc06b00d20d6a4c7c07100e60d6a4b5c5ed0e9d259e030939a9293372c2788ed4906b055408e41eb83d61f3604086318d8617843a741eb8102172436585fb0bfe17f436181eb1c52449c1fb8ea3006618c454e8e4f04060a3c12782e10d461f346b882211d564e8c39780d11cce108425e92e1008208ac41c8dc1028235ca3e6cea3006617ec2ff828f049e0b843518d710c86088441a8eab2746034420b8e671d6212f4020822b0292259a318c6c30102449c2fe83f703d61b2c32e85fb0bfe3af43968dcd0d4a1a9c31884cf05160b9c170840f08ca08847538d490c2a399a3cbc0ff023518c632e86c30d4a1d3c2f48f4a8c5f05fc11e41eb8c5e07ac04083830d9617fc2fe86c30e2a1d3c893872d0b1a0fdc318811d023601bc07f81f7079a387c71a8e050c0a31dc58281651a4918c610183cd05160962317c1eb079a392a11ec0d100f602740f9c79703a107ae0f580810bf61b0c3a781f30c86093c10141f38d861b2c2ee872e83d701c454e811d079a0962040c5fb01021c340f581f30c5e18c47148e4b047a190c21f87171c8508f60f5808103e618bc3188e4b049e08f2318c70d0bf617fc4b5939b03ae01c4037815503ee190c4c7462f83e607ac0408627069a38a44b5939b1c8a3d2a16ec43507ad07ce0f582dd01021c3410381f31c95081e2fd82510c8601c41ad41f38e1a1974389939f243e390a0f5ced901021c3433385fb0bfe09c49d48949175a07140e3909f26120a5412692ff06b601c41eb92f903d618a4317863114361e2417081150f9a08845e88db91b76081c0f953098bfe1e4a0f5c5fb14421c341aa876b078e35041db81eaa13f020476c8949175a4ea484f92e1069a35c40c48dc0975b17ec57d862915f125269d48bad01022524984870d049a4bfc1ad8ddd00e2057c78283d709e23bba4a4c6670bfe0a543c98948a7532eb414792c58cba1a9a654d1c10fe12eb676c80810e1a197433285fb0c4e4b143218071087a10e41ad86ab051e0b8424593ab0d9619743b085fb275232a45d685f3076e2fd29d5d3a90ed632ba9d4c3cd27473aac751846d1ae14e8600e80aaa733181471a538f8276048a984c3cd1d794a5e021803f1be5489e36586d70bf617f428f90d38946103a7a5cf4b213f1c4c38a8eb09e973af438b8f049db31dcc04048358cba17ec35286ab05ce10fc32142af906a0aba581c3670cb2154254ec5ff049607da548cfad09ed264e33983ed213d205640a8e3491b338d42788e42911736d42eb8dd890d3136c2a6410f85d21aaa040d227272a043c1c18741010120562ec8ee487af17f41fa435f80c201ac07480ef1cd50abe71f85d31c85073e434878a839b17ec2fe850f08210206365865d0d8602040e581cd0e5a1cac35286a705ba4e7c0af843b25c20a3c14582e91c96387c6da8d650eda060c70290d32556181471a84811e95073632e8641039a01841748e6b01d21aaa0e6c5ff0c8207dc31f81cb0cba199c2fd85fd04e2073470f8031039e080c35582951c4a1ca401a8485015608cc72183f1002a020c71a873500ea36342118223026e00f40668e2105461fba0e7c1cb051e1a8c6b28e3f0ba6390c3948e2907824b8476c8db5030606dc70241cd92d6264a040c0810c4e18fc32081cf055e0b3c14782e905c21a8c0e6835f07ad18b617b8393100e096c43e91b106c10f5e0e686cb0dae1b642fd85fd0d860f5c46c8a911502236c07c899306860e4c71c8ed90776170c8698411151217140df8a871dfa10040ab8ea687af0bc436586c304b60e541b0880d238249fc40a83d70e5e0d0444543d79c8a3b641dd85c321a617140de81bf07ae17cc3418a9f11662a721ebc6cb0dae1b642fd86c31202))))) (q (q (q (ReplayFast.packedGroup 6 0x543695181d083e701ec068817f03e5542e1de83c921ad5426017803309f552f62fb94bca9830efc0c853a1a9160d54a60901d02c620d408e811b1ede01a49d05209a412046aa3ac2fb28e90c0e0128027060509a642487f884cb09a41328028aa0f425430755058e7e0bdc6e186f71b6d540e0b294feaa030efc85954ff872a096c1b254fda4fe22caa7dc4f121d5182633a8608a9f30d34a6b54f7872646f2a7ac82b250153ce1ca94f184b653a2a77c84509f553b627a94eb90921f62a74c16529a6539e9458364a9cb1a0492a52818ad64a02a71c2fd005145e612b827b123645e2a70d24f2362537e2a894dd8cb20d92a6dcb030fe1536634d84590cdd535e17892b4a9ab02140bd54d382ca45c2581d26523822c0aa68c10902f5533e8b89279032953368ae85b9204d532ea2f9170a993090c16154c7a4ca1542a62c17d21055276a4e880b2987154432a92d2a983420c3cb901ca97f52748b854bd8de64b4a3f4c2ad0fd21862a5dc52709ed52863cb9014a93b1cfc430886725a64a0c32b8368a2e315aca4e5019a94240648b854b989b215bc2258550a96f19b414c54b5889e1232a59d4830fe152c64ef87a6a95f15aca4954ad81ce0baa91fc6eb247d09f604d867b04f952ae037806905d552a68138f790312433aa53c67b10e5529612682eaa947063c86754a1a2e213bc2799166a0334064276901aa93f112c2a9447d88fa19ba947c3af251d524e1f69493293b1364a4d4f6fa10643040bf8f6e9f1f159c4148f8ea93711242a85499a7a202aaa4bd15b09e24562a4ad30b1555524e9ab860ea923039c058548f8cc21222a46c24d06b150a621b83f49c935234a47818b1c9141a61d394289c93523c0c290689c2f392470b818b031a3c82a47cfcd03023f82a46d0b3202605f483d548b869a0d0c617548998620e645f1440980961024014548784860882a42c0e9284d498e3849262a9073ae475a87c8a2e345c480e84f122d152062c2856f194d0f861f084e6a8ff1b6c1b9855ea8fb455480984f1229d51ee17c83a9070151e61708f7aa4a3099c92840af810a02baa3bc25b05ee0824401c325055a486c401547584ca085c0f354738436079aa38c25b0d06427aa37c8890d7e1d4284fc73f213d51b60f89349195245e2a35c2d104aa3a4a8d7c6730bea07c412a92550fb646ba403c20923b618a4403542d8d22097417082c524260a4a7d2c2611f49223644689708c47467c31184330819508e224857121f94d96057808726c949d613092749683133c5a0534985e24d229a1c63f268549c63a39270a60f05249834ef58e8e3bd2796c04b1e5938f607d8e3ca79701fc9e554098276502298ec0c9263946de2ba91b6824b04fc0924bdb808e2f6aa05c48528594f36067940aa667033c9e64405884a101223cc13f08f108f601a823ca62f032498b45f984624cca0edc5f903b51e462fc87908c3b10cc30e53dd88aa508a06ec0dd27b94f3e2f193cea8d310e41f85401848a50029eac5ef27a90fbe22883eea75705fc9d548b38d0222ca972c38325c902ee06480ba851b161c8774247848e0a32858c0cf21614bee06d92fa912f04e444b48958dda2252449c241112512b638284ac95074d3c54153c981064f229a3c23f268d0ade07082b683d703740f5512d886e0f5a216c42d22593df60ee8f7ca8cf1a6c06182cca46b0b8491a54658d1a518e38283b70ec151861ae8384a8bf4a2c1b3545da37e1d6aa2dc4850d554a7e126929ea8b3091c0fa47ff91321ffc192520d86564832a2bc42701b61df2a2ac0e90161049628180fb0249514e01f813f1ae55146039806d0d220baa047c0e1018a0adc047461d8c3a103aa27c69b095d51360739426a89703b40eb544981d2121498d543f8bde50faa23c01b07e951160ac940f0231510e3318292a883506c576857915e950fe0768e44a3a7093c8e9409381260244337543d804e07d2a1dc68f23ed50e617893c719520c3a5edc14f17b550de34c83b90ec150d62228472a8671b7c89354318e960bbc8ea542f8d8a1b3439742cb885e103a161c2cb0cc60b0a357c6b10d5e196a660c5b10b863302a16c745010a3d5c9e8542b8ace183aa14c2f921fd040e0aa8119022e040c2af5427810a4792a0dc5632835509657685871a3d508e052942184c60252a0fc5870b062b12a0ec19f0abd506e2b7856d15fd50663c788590a614c862f186ac82130424990541380f2504aa0bc5e703ad5056037806b03ad504e064809ea8230764105540f802e003c0ac843b00e907ce0f9809ea81b10c403a540b80fe4f32390c7210e4e48223e2c78f0f8a0742755c0e91d5550260be81d0a7db060c03d80d50cd24fb2a03c125280b1ec420354038ab2165a25dc01d23c90d5e1ab84baa803187411153ff83064faa9fec43907e94fee2198410a7f315642cd53f7890e02aa9fac15f0e5210fc2a153f381ca47929f8c3d9085a0fc29f7c4370a7d4fb606a846d013d4fae03d809e9c7b04ec71e8122a7d3094403a53e78e0a1d829f2c079019202e29f1c5d903a14f86218840ca7bf0984914432f810603740554327865e0c9c36e53dd875a07aa9edc0ff27814f66007801700e94f5e006801500e94f5621d80ed09a54c4e21d84a326254f4e1288642a7a3021c044866ea79f10ec0a985130a7d4e2e11f938aa79b) (ReplayFast.packedGroup 6 0x53e43b585b518e553e6a7c8377294209943b5956d069a55d45ec9577a8720454580557581021d1412e869105c2536435386ab087a4d9c269829501c6484c16354e385f6538a9ddc397277553466cd954aa943366ca688d9b04ca5282ab7d45529221aaaab6c5b52a95559656283ed15f1550e1cd839717cd406601d80372031478e12a82d123c554662c28afea9f316d41bb54d18ed62dd2a59c8bd0fb552863b59169a2d232ba8d0c17d2049458e04d8f709b3716f41bb4c9fa3824d221bbc76b06ed1ece1cd8aa28b270e6c1ce8b8c86ef1ecc1328c9f0b2628c4690954b0ad645a45ba838325ca49d40b183771a76458c6cd516996023e2c69d4593993e164c2b584d90e7a1ecc132870d0b2a1a34256843506aa0d348b48eb507da306ca8c8af88b27164c64f87b304ca46845b0935f870648fe2ca8752a3432bb47c58d188b271dbc64f87b304ca1c3475285931a3e12b439e84d9069a0d5460f8eb5247e2184437519787624a228b1c1e90ce6524a64fc7b304ca1c346578c9f09b212b45fa8355069a165456286eb25720bbc2b794b28f671dac3d9956c91570ecca1647b38f66099461c8c5f2a8622a463547b38f661d248cb48a98ce60fb4224868d10de218c2b3882911523e7a21ad35307f210d435248a98c4e4d7a3d9d54b28ca1dbc60f8d1f18e222a45518aff156a1ecc57642658ed6458cab291a10b1e114c3a08265069a1c341aa88ab18422c0408a92b90fee1f84a50838316ea410c36186c51a76157ca35837517b21a4433754a1a942206a8d0c76b2aca458c2c7845304ca22ac6108c730726410c3628b010abe53e40b187f123824a528b1c76b04ca22ac6108d210e7a136458092b90fe24d442fa8d3aa06305d49284eafa49e4812454c4d902ca3aba132c76b04ca55bc4558a35146234141a6954b160204544548d212a4205d42c791a091531ba429384d70ade13dc420884924ca22a47df871b19ba189c5224dd7a2c616e481842658ed655d4386956f0a7a22ac51a8a311a0a31ccaa584d70a4e1ba439f82f1293a1d043488b0129a20454a7c8d210fe2114c2c782650f921e5c6eb55758ed65594386956f0a7a22ac68285272aea114c2c790430d8a2c042af81150f2e06dc81855318e7e46c4a985575915655b2132cf5704ca157a979d2f31a8155ce384866aaa7712fca9d94b4aab71a1caad557185f20e9caab8df9248955be2db956ea3df1d1434891eeaadf1dacab782f92aca22ac3868a3116020454ab883911f4a0f141e38e7d2476499c1218a1b0b720d6c175815b1fc155c66908b010ade04545188a3505f255ccab88bd8aae71d041d3929120d21e5c6e590332aae1d349719249042e39f2ab8c3a924763e9450d85b916ea5294168900caadf22ac3b5956d98e63484a688b00aad746fc7db55659156552aab1c39d1739499e02487470d224a44133821702da54f4933555b8d0a2edaaabc69124d1552e3b5876f1a8d53963489218a84b506ca12549d872e0e545ec519d84820baa89dc5f708965392759c527203505e63a1869924d105de0bc817724893abe2b7949c915716f43b7868d0e1a465ca3288ab06aa0d34759873d09b2170c29e95570a4e3abcaa583b1233a1d848b183830d9e0f141e3913b217e067c075920f251e01bc175555795c2301c2b792b90fe249947df8cc09d670d3438683550b862bb4608853d19e24ae426b85270fe23abc7599350a32f1c341ae873f2aae465c26c85c328ca14f41aa834d2ab6149c3748eaf2ac6559417b92d3101649ec12d8a8d2ad30e4cab3c16525295596a688aa2aac70ee4a379163070a0f14170913aaab7534457051978e1a556c2e19465069a0ee429e8cf106aa3044293839322c522ae3868d1f0b2e506c63885c3076214f468192890a4e171469f88ab19b610048cb556182ca3902aafc87517ad55766d68753296a0a3c1c2555baab60454576555b979255661a69438aaaf2bfc38685971a3e506c26c8165293a307c2e183b72aae14f46818bd70a4e0e548c85537aa6e0e02a98d53111311ece26c856d0f65099627184e504ca19baa5ac4bf296933062e28cc0aaaf13642e285c319b6340c7df85270dd244441fd8401233e34faaaac4bf2aa7113c2455551886a0fe2a6dc3ed18d553462b7816509b20bc4a6d94f89f4b0e0c7d2549d8e7e1bac1c982f7293a53da049c09329a1553e177954da35a4ae2aa5cbe7156a54669a882ef0fe25462aa4c7e310cd4d463759350aa8f158c7df5545810248628e2d1c5286952fe26c94bea23b136488e5543aa8615dc2b58c5eaa8730e42b18c36a977135ca5d554183ba0a52098c13109c2042aa9fc629196d1ece1c987b2aa7b1b2c17c83a928f605c46fc816d24893bd63858ef4aa774f242575539869a2f8213ec25505a209f2a8bc2f72a2d54de130838eaa6b05942a8553389ae52f2a98c6570d720d82a8bc4d72a2d1e563bb8794aa5f047c0fe833e86fb0e3c1be513daa0244f2a96c56d242954ae2b6854eaa5315b42c38af6aa4f060c7a85525822a40caa91c3ed286954860ba947aaa3f252476e551d84ce0eb41be551b8df61882a8cc3432569545e37b897aaa2b05949cb54dfa382499426c816529bd544e024804b0c4954463368294a603082c3eac7d50f591ece375930082d71ecc0b5550f82c64a42a80d501228d)) (q (ReplayFast.packedGroup 6 0x1af465988a58b0a4e8235ecb090b3e5764694811d1b7d13ae313877304ca0bbc74b83f9062e1c341aa8347068a1bac31481f10cea4c2c3fb87fb0ace1f84908860f28d613ac65b8bdf0d224dc2275c74f0d7e189c345866b26e24e2c35e84eb220d1c6e29382ef1d2e0fe41a383450dd6394438d88a50fe64ad455f838314fe209c5844e5185de3a5c1fc83170e1a0d541a383451ca23a6c08a955d25693a6e26b84ff0ee6099417783470dd62afc1c18a7f1d3616442c68acf15ee1cf48bb4e9b9d6a3ae49ba8b089ca3189c26b877304ca0bbc74b83f9062e1c341aa8347068a1bac2b08e9b157e2c241c185f50c5229fc3a78b0f03e21afc33593592716394274dc5610c4e135c2938115256a16143fc87fb109213e41f286bd099656d235ec627187e32cc1c185f50c5218143a786bd196e394435f938b0cd53a5e1a38e970a4e135c177876f162a045495a87f9109252ec27c85612b9a16141f2959b197a132c22984889d2f3a6c74b959a9d370bbc1a3873d09b21dbc58a92b50fe24d442fa8d509b7f136439e8115256a36fc8d64e979d2e1dbc9934e978ede34ca274c59f18d10fe61fc83170e1a0d541a3876f05de2c5495a8e9b1d2e1fc49a884d909ae34cc2db8d1687f357441778f6708c60c5c3868355068e456408a8e9b1d2e4ad480a87f125c220d408e811b0f2e4d448ad90b500e201a400e907d09d205fc1fc80ab1ed5456617783450dd645642c68752a2b32bdc55f87cb961217d426c873d0f961f642b3878322e2058c972921103e229fa7b3cf670ee609947b98ace9ecf0c5c38683552bca0d1c177811522ba3a6c80a8e97256a4b8441a811d02361e5c3f8915b216a01a409b801d20fa4d4429681f309d23d9c9fb9158abcb15843a951218e7a159426d9120abc7494436c928d2aad565e87781f12b2e22d28c3c267230d578626d8fb6abbf01c40eb55dd82ca15a49cb55db8ee62c02ac4c69104ba0b84ac455d78cd24eaaac4d589058d57562248872a8870b9ca21559b8ee6552a89dc73d2275555e3a39556a9470624a5151ed8e8a47b29e5c0cd279555163a09544aa7b199ca9e547385f651ca305c6750c1549d61c1927483c307843c94e238cea182c0f88e22a2ef2bac58484d722ed56363399434aabb09a4a5d54d385ee563465853278b3e345a1a2d5d5068947262d88264868b575c8e4876b15ee0d145b58dc310161fd4acd43458ed62bdc1a28ca72b361fdc3f88567238232c45e7869105c21a9c3138f9f1a51472626c83450ed61bac17b873f264e15ac8e491771611472626c873f02ca534c8e494caa64f1cfc6cd8acea35310ec26951778bea53b41f6867322ed213e26c856d240a1d2c323864925a621848d44345aba216c43b783448c4b132c2468491264e11449fe9370868b57441a2876b0dd60bdc39f85a515ee34a4acd85f50fe21f242d595ca868b574439f86eb1b3613641a2876b05ee0d7458a8591224e0e4c35f8b092a6217d4427955d0d7a1ffc56e85ab250607f457593c70a4e141c54b83fb08021a443128b0eabb3132c9b886ad0d2252aaaebc5b12ba157562d295d0aba7132c355465790c2219c96992830cae0d9aae8c77304c9573e67c856f15d1573658a856f1a65572e26c84d719f550d61f69434ab931e1c1b055c780d2134a8cdc06d2335471622291c4a86b12cca1a55c584b60d82ae1c2e10d51570612f821ea47b46c4927923ca5f306ac97c42f38d220bcaadfc68f095d56f633b8671158d115e3478456ab7705941b1523da47a154aadcc5f50ce61cfc343825b10e556deacb880aab431d04ad055b5a91e4dc2879d0f30eb555aeab594d8ab67097434882e1058956c694188c9101e1e0c26d875b0ca2154aad7c165237956b60b2949b8ae6526a8bbc7cb0e2645daa61c165298554562b79514ab370bdcacd55ab84ba0b1aad4c6610d4d569e26586aca9db17d41f694ecab4b098417551678a4e459aa9dc44f2a75568e12d927cab431a6caa2559fa38221d2aced04308a6163c36281b70abd566e1a292b4ab2b005caca5599887a4d9a93ec36124fa1d2aacbc7f50619565602d8118a92707c4a495593808e01140e05591807600d424752c3a58622d2ac7c6bf1111510e1249443273d5636104880b13be0c926cdc56f1b3545a68b48b74ab17136426b8cf0861f04543e4830ea40b22d445792d324ca4812ac4c32f0529561e2c39516ab0b10f42695583a97a230a187c7f1061d529e39f8257088a529a13bc6b904e609dc4395581909213daabfc9dd1d2555f6775851eaa771a3c25f953b2af73cfc2444ca985e2095c0f8836719520c4aabcc1f11ff155de96988610a9555d627b8fad0a9555b605982cca9f3470443854d98d0a1d6aa68d22d272d52863138618a8e31d2c324952a9b37136408a82f102ca366c2a886590caa36dc1b353bb8cc60a5a24cc4b1093145ae83493870441366e178886110ce1e0c42287f5250613dc18783670e22195c3ec4623a4ca48521bbc5f728e109961bb94a104ca53441c192e50ab21d4a132c2651b361dac63942658e1a53e429e94a106ee09943b58d9b2a96341404084d70a4e1ba41a682f12aee2f6417086910c461a9c9dd86272a62229438d46239a0a1d1412e94d905c21a443378cdd0d561a9c22e843d0c46134c2068d41143610048b554f986ee) (q (ReplayFast.packedGroup 6 0x35145ea86ef2ab924be5ea901516e21ace3f0946b1a6d0ffe0e283ff24b20d521ffc1c507fe496460e43ff876240545b88bd505a205e418b8343226e22243808d3d23ba24ba10ccbd5038a150460e9337202a2dc41688355068644d4a2c8219220507160e29580840b1fd418a41c7804e10520e2c6b31a8a0ec457e86b31a8a058c0bc87471452289466c8d4320621b8c36587030e021c146808d3d183a41f4346946f033e0dd41aa8ecb0cde0d0c4308f5d216e277c8b08775038e07143d383ff119608143c7507da0621afc66c874f1a8540c635988891a89336657e86b31a8a058c444901516e233643c188b9051933663818d0109b615d42a646b399b22bf22a7d265117a153c2a686510d661d6a66cc163202a40c4221844b089233646558dad097e5134245848d07ca136408a856f20fa3b2a818d01516e205e48188cab09b204542b7855310c2219c3c188450fea1ef446384fb032206541f283cd012e555495a8cd90d6a5362818c5730136468c2a783cf10c61f8413c821983e234da0bcd01516e21d1c5158a27072257ac5ea826702f20be4948816315fa0864818953d02da34741e3955708864a3c8d18cab24ce1c1c2e351a38ae6153c93c91a2a51f519c10b8456843357ac5ea889f02f330741aa8a2714560e6c6a295eb17aa2bf480a95e9251e05c40b6924502c60d0c2e18d010dee16f468e84db0d32099c1c88b710b8a067c0da8cd905920b34225938903fa154c431927f2bda026c65581792496086469e922f8d0248baaf6c3c71e8957a61cd8d452bd657a45ea55eb873a35141cc84ad183957a6367925ea02b405469b55e7822a0c4a96cc11b0f2e4b62af2c5890cee1d2aaecc74928ca229280ad0150706350c3388afd2bb234742ba874b115e4994af285c31a0257842e28cd8abcb40541c188a4abb340541c185bd1149405657e8747022a576436386cf0db2482480a55d995fa0454130837f0f2e40561309229183a0d541a19014ab6b0214014558182ea3472abdc74911495576343839d0eb53b2e2b0921490231aec35983a310223b2aa97d52f07263072a97c89f072a2f52a7ad3511a8a148c68a517ba04a13cc8bd54ef8d1a1a92a68c3b11111520e3459124a8bb10cc2074ec78bea3b1a415c6731f3e15dc415545b8996114c2c58488810f198c04380a928b550d635286a701de134aa04c44b29a13f067d585e51f81467607082bb23394fde04d84e8a7d3113c06184bf2af6513a13dc27f01a609ea9d0c5770af62b329a8c52d04c94cb6437911d10c61c4c993c5671f3d3b1e33a8ec6a5a31114adc482b905650d2951c52325a1489634891ed85c2574a5c7c5e10abd0e865c783a117454736a97850aa35b0fb48e2482d905a15b487844758aee135c23a517789b20fb42b584fa88eb148c27a41cf889215ac26c867307da1cec2fa8ba110de447443188610ace20a443988451f3e11d4239867f09f608d421480d5028a073a883c3ed29ea48427b5c73b05ee36dc9124f698a46344a7b3c16323713a6e2c18f9f12c21d2a640d4fd10c531fe34891ec842756cc17082130d4e31f6355843d0c8531d62b68aee98db026c7b44c638a2614f262bd45d0fd531260f88ba0839f073c31a4c3b822a026ca674ba190de4d5c9084ab988621042435c43d27d10ac61588c6d1ed60ac46368c7f1d36315c4358c6309b61dac63e86df28661d3c61d856110de2ae4430884517422fa608a84fa97430fb463a486b8562169463642b18562318c3b685bd19010ac674d8c570ac6148c158877318f90ac67b38e9b18ae136c55c868d28ca171437c889b17d23124a1b8391037e06ac37b95e11742218c43092650d12072c90d928710d6176c8e685070962125435286ab1f524fd41678fa3063a0ac263fcc7f220e1dc463651598aea5782883c7671ed716c46404e9b9d3631d275cd35d10493a6e7b58c6d1d363dac63685c31902441c36f8eb8a20f449c3a78c3b0ac216341f68ab918c6045443784d920fb53bc4304f6b8b863d9e3b68c809523551c08a84d91521226617788989d731dac63e4eb58c4e3e7a74dcc7f0b521d9c6404e97803e008c0bd4e27818612ba159c24103c60acc10f4e098f561f4c9964dbf80f202da6b7c35b0e420462452d59b1a861d9c6a247cb8dbe1d3a38dc43700760114070929e8dd70a3ca2644eb8196502495193be89d33e7c1f694f487f30bbc74b83f9062e1c341aa8347068a1bac3b982650e3613ac3e584e9157e2c241c18e2314fd13a695a87f109d213642b7948289d335bc71188a5070613a462e4d6f9a52167c68548a596be167c5b547cb85de15842c8858d0f96045495a87f70fe21fe43f087bb114a31a4653838316d6026c13e8197179e0f1c348956f075a3da2452c73d09b236fc3e48835023a046c3cb8e091c4e01a400e817f015635ba3e5c2ef0f962afa275c3451d2e1dcc13282ef068e1bac38984eb0ac216442c688a51d361f2e56787cb15ed3a6e08a92b50ff2212427b84fd09b2329c728c3ed1a51229655f8c69022a4ad426c86bdab021fe2275c627068a0fe474b877304ca1c3418b84eb07062afc63d81150c5232043459371114a30fa275c6270ee60994386831709d62df453f8629022a2e0c3459371114a2d0a275c6270e361dcc13282ef062e1c341aa83470dd613ac5848d0b022a) (ReplayFast.packedGroup 6 0x1c2c17c83a91bf249ac0998541245249c413586c50e4e147a83ec3a924d60be44cd85ab20fa170c2db91331f4a04746998d470b2e506c58a8115039640cc7f883c5265603ac8095133a4ce16ac2e19132a4cf39f41d4926b0486184417c85ab0b8654f43858df90b6e1d1c933927d02c645ac2b085970b2a1b7c77a8d291a762c24a1d81cb022a33940c892792a8d499e0f883a924d639f4121926722d745ac96e9068a2d74d848b592dd8f960e3a93ed25126c24a3a933c5611cfa0ea49c5926b0c220be44cd85ab0b8654f41a0870b1bf216dc3a3835d023a165c2ca86df24ce3bd4a3d943b02c649f408a83151ff61fe41e387bb032144ce8998b74a4fb2bdc53f8b0115ba2a0c584873d089649f4aa3528fa4a20864110524daa6e0dea135c16d02e2184473e83a924d6090c1ba826b081245aa8ddc7270a2141f62d585c30b6e1dc46908d3b0ce217044168cdc8c2341f483486110e921d92485c76f14c5184673e83a924d6090c926928f0b8646ec0b183a90c22242c4888fa50eda235447d88f703e219d4a1994af11cd18461d4926b0b8616ac3084765876a0e3a308c06126561d947d28a190c2224e494ec76d124d2866524876d143118460f8929d0c214b0e1028860a53b00dc01c83c7022a3f72947c5c30b6e28542d5876d13fd2a462bd8a90a4fb3b1c431507d875249ac73e824320fa4936031835aa47b298c3b78a68a28b1dac3b38a5ea0fb0ea483e8fa500ad41f683e923d0dbe451291ec5b72539451638583a9002239f4935824304423d5491e5135878e451283ec3a924d6004473e824304423d542db870b226a41f436f923da5c618e4345924ca0fb0e3c6f1907d245144d61d4926b002239f412182210d160ea40088e7d24d6090c1108f5500c20be43a391a3247a52948f586df071e44d2926c5170c4144d689a90b3078e451a8ddc061075249ac17c813324a246ec91ec5ab265546ee030800d0b8246ea899d1330ee62e128ddc0c5038144ce8998771170d44ce73e83a9271624e4a9e82f90b6e2dac935834103fa1c2c6fc86df25c63bd453f84d528f6072c2b4816302e20454775819128e651d43dc87b717062c8c93f88450fea1a0c27b92b50a421ad4a50872a9f834b0c3a549a5a9c646ea4c6c63f0c8201d24c3c8b305612506347804b008a113c926459f928226a42cf805b00be26162e1853e9283167c3b689948b3f17744a08985131a167c02d805f0a861f2c4d2858711c926164a0856f11c9257634987012a2525064a085af130925062ee85e300960124290923d0b6216ac2d289a9130e263437784db1f6e55ac43092870a0e10041588fc1092a44cc19082ab12ba467c4a04fc1808a0f1c7e0523d80960114023906120c612547cd449f8d1e127c35251a38c72546a24cc2e11f061aac0598498a31b057c29f51618de20e6c3d351378e160bec36e5135879e0f14862510380965032857c2091a8a21f48d88cb0a0fb19b4ac850798aee563280ac57729d9350e0fe956c9a7b286c99548878896221c4b98d449a3b45f481384f12309340646091b110311e1e9e3878728d51ffe17783430ffd0ab634182ac99571bbcad8430f8e7a13641874c6f8706098496e8754835f0cdc0d7833a95fb112caf09035093528ae0c48f7086d3136cad8923d06d2230435bc6530eb51ace26d949e82f334f480a8d430d6e347435990430d6e347435990151a86163c57e817918de1b148dc81630f2e0bc408a836310161fd495a819f079a56747f346b395fa045465585850d6e34743598849145613ec26b85b71a0141de16f84d2a06310bc20850158d6e34742de957a9ec70bc493e4ecb8c4e22ca6a2c6f3245d34f635b8d1d02f231bc1cb85bd1a8934de37a94d298db4d248d992a48d6f05e46378afd02ca1acc3c186b6983b136496948d38dda234a5eac3970dde136c0b285532b6253725b8c16523191ae60b286b78ade4852358c6b70d621ae44bd4a2b87da34da514c5fb0c8524be94482208d6734dc407817918de24bc6a186b3278e2f541788afd01021fe451491ef1a3a4ad41e095ba94531acc407817918de4f1c5ea82f30c4e21dc7cf8caa925f05e4637880f125e49ecaec8c1c925f05e4637880f04b62f5457e817918de1d24452889f2a5e3074ad7939290ff19e445c85750e9515c633985710e951ace4078b7102f231bc6e18c1d0d662f5444f8d4510330e5c9a446b3901e05e49e38c6e855b0e7c658820910fe0ab21ffc2f12b6e21d2140c24b03e9086617f826b070105e60e28219252230741a18355075a05e480a8b711456289c57e95e30d2232acab78c6c843305e480a8b7117aa0b4449783a9183a0d0c10c83d10d66206210ccbd504320ffc49783a9183a351480a8b7106da1a1c12a817906861bc416882ef1006082469e85fb0e8e1a2c337835514523b2c35582811ec13b2e10c8bd507fe24bc1d48c1d15fa1d1c0e2901516e20b446a286f106aa0d0c343825502f20bbc40182091a7a17ec3458a291d9605f4a558cd9023a3c72765d0771e6a33669e880a8945324bc1d48c1d17aa0d0c57e901516e20d5416881c5031205fc83b8fcf144b52ac08e492fa02a2dc45ea82d1038a05e457e892f06aa286ca3d94a5265609b483c90af23ca05fc7b1492f87fe35145ea892f118a2894680926b183a1bc4aae4a2587fe)))) (q (q (ReplayFast.packedGroup 6 0x28cc5be4ed38bf64bca532c5fb14ca32ca741c6271cbf19743524a138bfe51620a7d32b03ae053c0378a129c0f397c6b4846d1cb911be6bd846f1dc92cde03685fb00d6190c32e937b00da17ec035864325890ffe90782ae835f039c8b54199966e06bc1ff8199258a039c14786eb294a4a441c541af835e3b4a59bc3ff006a54f41c4819904a20ffc01a8341040e0d4431f8b37059e039c76c873525560b8449e8c7da4ee26a259bc19926120ffc01a865d0cce0a4c35580e91d061cd459b82d11d4225621ffcc7d07fe381a6bacd751d8611b47644f638d961b5c36c86d10d8606fc0db8efc9d8b19c474d4e07833206bc3339309040e381c1c38ed287ff31f40cc81af26120d3c1a883ff1d8a09c41c38ed31caa18fc0f892aa9d8b06bc0cc8c7d26120d3c1ff8667166e0a541708ed91d8a29ac74a4ed9833206bc365865d0cca1b5c2fd87291db21a8c02380450096296c4ac89a9095e147c9e389e313fa53f44064ec598fa06643339309035e0d3c1ff8b37052a4b5474ac05714d12cde0cc81af127a0e1c76c8ed287ff0d0432e86671d2a0ffc14a83871d061aac1e780ed1c590ffe07582e505d20e1c5918b7d170e2cdc1ca825b0ce23d8c1ff8d751c5a0634a204e95818e01b438686cb0db21b442fd86c304e20e1ca068ed31caa35d4394803104ea3b34741877101d6038407782e51c5a36747648f55029200f42138e690456506498384ff092a3cb47624c7d98fa0184a9e4e638cea3a6a63ed45d033206bca698271294a398c63e82d129b931f632e85fb1d2a094463e54dd97c61dbc5f04e63833209c4a5281af26120d44a6e895712b22f744c68e62a9bb06641a8834f035e0b44a6e8e950c7e4aaaa6ec1af1389534e0cc86672a7a00e40318939052a015c939545da8ba54f4a50c3b512715176138838f20d149e619b8b149db30d449a140e381c61aaa485c0ed0d55217e6b28e2504ea387a19bc76f162506660cc820312164c4476c890b0d961b641c7828f28ba217c19b47e58fca36d275fc43f14510cce1208f54833317ec2ff927926225284120822105c20ccc1c5819925210cce93c94a10bfe4c441998e9907823afaa06d40d1ca9528693c93110d961b640d18336a74f01b40358a28a4f34ef436586d9294249e432e86a70d5610f436585fb0d864e9c122815d0e5e190aa50d3bd0d961b6419c8337029e4e9e32e85fb0d561a9c21e80ed048a4d0c3214dcb9cb23a7c1848dcaa2d71974355490ba61e242c32e92c5049645aa485c90b0d961b0c3968039277a1b2c32e85ff0d8618fc3208281021e1aac03a8e392621242ea4f93a71215527e36586c30e5d242e36586c30e5a1a8c10141af8d961b0c313890b0e5a06ba9d3c03908764ef436586d901da057403a823f24f914562fd85fd0a2a1042726ce4d0c0a39c20d7d49f28e64c3ca508e55121651cc2fd93a7035e17ec9d3953ca94317ec9d3953d03d2242ca3985fb26224e9ca5081af87164ef436586d905c20b9c1478f55035e0cdaa50c1e91db33a647ac8ed8a8e7189c96253a794b218a45314a65aa7e32ea485c6270cba242c3534a33970a18a45c1490ba8e6093451986270d96197436b85fb0bfa1a94a508a651d5222944858d55098a2d042679371081e33b40af815107e232ec28f93a71a295286a39949f8bf63aa46a74a6594b618a453254739466189c96a805728e54b5632e92d50d4a178c75654738c4e29a632e86a5114203bc39a4a338c4e1b2c32e85fb0d8635445358a691aae18a46ac86a50d4e386c39688a101de28ca988c6cb0db217ec2ff833911264c429ccd3991c3d06be36586670db20a54a2e82e105ce0cec0d7812d03723b7aa2ec667052a0b841738f54a88329fc0f88b08a81b35440f88b86a81354f41c24ef19de23b8c2368d7ca7270204a1983ed1685398e0f88e62a5c717ec2fe945ca5bb072c70f41af8d961b642fd85ff044206ba961c5ff05165162954d4bd10154a3e12b82f107920efcae48e92a4fb0cdc93cc1a3067549de178825703e23a4c48d830ca4e338d46bd8e1301a20504aeb526b86124432933c76b02f11266348849891b317f4725872927fa2362914c115122145ae355907d887a28a277ac11516253aa6754876f1aad3aa6314876f1aa139f65898b090c522c3a6fcc53324ed2dbe08a8b148c47198c353426b8d223aa210dc76904c907161d485c304d639f493582430b6e0d6c10d85ab0c461dac3b681c48c47058cae881c51a622c4c08a85690396064431187b4914b22943b6959b0ee2356258dc26d02e251ea3eec5f70d02502232fc0eb2949153e21d92a884370ea4935815702be184473e82430e160be46fc813307024a3c098826d0435137e2bd9440881309940bc421b8e16086c204957c84d70ea417c85b7133641f413582611f4a0474a3d87670eda16ac57f94250b2e045481983c7033e3fc2135c3a91cfa49ac12182170ac245aa10bc61105f21c2c1d48df904d61b7c77a953d0e8e39f4935899b0b5616dc0fe907d27160474971947b09be05c42708029042e086c3e585952876058c26a834106ba1db4aad854f15062f445e48bb716360454a5c81f12585153e1ce865f0a9e2b4c66a8b49022a07c47fd454f873a55ac2a786ed0fb634d4a358b6e8cbf2d8468c865f28d61f743f351338dda55aa135c38f0c22) (ReplayFast.packedGroup 6 0xe3c893949089d717241d681b7070a36746e38ded09d638320d9c8a1018214bc31f872904a2189c36585fd0d86255c6ca93fd05ca0f1ca8f81bd036652b47b148a184a202640ab83528503094404c8281103f01a41a94281853a0304297863f04a21b2c361920305d602049a180571c72056c0d9c7290c4e17f417293fd03660a02172c8d91b6906ce1e382e51dba06cc76642e5929213c47b1828f1b8d0a0671a8ee9078e252476181b3851e3d8a060c52f0c7e037439485fb013217fc12882230cba17f435595d310ba13441f892e3018206cc9018281103e22841048c2712fa0b945fd48a18bfa14bc31f80dd0cba574c1f882510d5613442fd80990bfe088c394885d25c603040d98d4d14b20b9465b481f8bfa14bc31f80dd0cba574c1f882510d5613442fd80990bfe088c394885d25c603040d98bdd12ae2ec4172c98d07da056c74582c7879e38d2140ce791ce213c46dd41b3813217ec023897f14b62564913820913fa39e46f385031ce50306128809906a617f4297863f01ba197436b82510d5613443338ea1240617ec04c85ff04460b1416386cb0db21b0c0318e390366030497740dd8bf602642ff82510446189c32e86670502207c69d8c2111422a744138b7501020b841498295058e0cbc1c48dad01b9038e32e866705ca038c16348a1850217ec04c85ff04a2088c40f8c211a76189cad9882716e9207e140852f0e5217ec04c85ff04a2088c450865d0cce0b14351881e91430a042fd80990bfe0944111865d0cce228435181bf058d22862978729055e45ac415c0eb2655207e97c82ae8e93026433386d90bfe17f44ab8b9312b20e4c5d3924107010a06415828112b22f644ab85fb17be2f7440f85fd27fa14bc39488cb27f62f1c2918ee91de60fb42008bb10e922eea415c81f0bfa4ff42978729013217ec6138c2112fe25f461588cb27f6303c2918ee91de60fb42008bfb180a1d2631f84bf10560aba140c81f0a5e1ca42fd80990bfe094411186270e9222841048d4d1196344429187711aae02041408b8303e23982465c72903560abc21e81bd244d22860d587748e9302642fd87489057094436586c31b2a45aa40fc52f0e5217ec04c85ff04a2088c31386cb0d860d4c0388e3902b6055c3a482af11161a8c91387751142207c4158bc6914314bc394888b0c4e0264607882b91b2148c1e79134903f17ec1048d110732148c76e47759cf2175c71047499a822f642f98c208a5f17ec12880990c8601c41ac41f58fc609fa0ccc60b29f24d2204cc5ff0332020404c86c31c3607d4365865d0cca14bc3a493bd2622446c396872f02a614541eb86a30eea26349c280e701c20b9425781990d96446c1eb86c30e5e14542ff80811c3607d42fd881f1a9a33946598ef1080204cc685481f8d961b0c3968627103e1b2c361872d0c4e1cbc5a18b5325aa14cc4158b74903f27140f88e0717611dd63328035149224e497481f11c0e27223a4c52f0bfe066404080990d86386c0fa874f0d96197433286d106a225ac3a486a51d5a228407785e925564f5c9ec82eb241e1dd440f9571122207c496e481f86a2197435288a10d86386c07792ab12d60d041678c7d14d249dc4d347758332197435286c30e9e3ab42f48a31146a29a23a4c52f0b72066404c863f07ae199435180810d86386c1a8877509161d441c287290c4e25ac3a785610e9203ac907865f25561634948953d0cea058c4e4949314291dd607393d723c91d26332848b03320abc2ff80810d86386c0fa870d0e921dd4465881f1466264c46c4a339abe37646e78dd301aa11b421384bc9327264c519818909e23602519cb0907da2b3a4c9cd7b1cba0624a20496b86a21b0c0cc8e1b01021b2c49c893d16fa29a4351863f0e5218c46ca83d7055e039c5ba9393023a29fc6bd8dcf031238d242fc85f0fbb0f3c7458e8f09e236f2297c1990cba1aac361874f0bbe14ba318c939127a2632297c19901021b0c3a8852f00c25022297c09903321974353863f0d86386c3a88081029e080c1a8838527b2442c2978a31146a2632297c65d0d4e080c3948627111623640e589112a7902660cc8b37013225ac0a78ed8813306640408a130c6228cc04c95db162509ce21f8ed283db1dcc589409983321b0c3a78561010217ec2fe85c9224e16341fb890f162629fc57b8b0f159e2c24489844909b219ec1f68f9f132613a472e935510e2109c297809904e607b489d8da88c6306643618e830e9e177c31881991d0625ac3619127166e0204058865d0d4a093c76982eb00ce10cc6bb953d03321b0c3a7858d0ac217f489383f7010216ac2d787dd25a91f963f28db3831205fc6d94d779aca0f1c1d98d768c6306643188e82a5ab17ec5c18b4316be2d4c2008ef08fbb17ec04d8cb3187e32dc6498ca70cea1cfc12b81650fb925ae32e86c31db225ac3554e83966e053c7418ed98cba1a9c355820304a241f2741cb37029e28cc0cc80811d061a8c72583cd078e3af477083b329493a0e32e8e830d4a3b4e1278a289d072cdc0a7865d0d4a10fc532c2af08110b7632e82dd07ae10e43524a33966e066404085fb28e6284c73e8e831db228cc0a78ed303960b749cc4a338332020451985fb1cfa17f4361912729220fdc53283ed013635ea76cc1990d863a0c3a78d4f0bbe1dcc7694a338bf6)) (q (ReplayFast.packedGroup 6 0x10041074607849e03ac36586c314521cbc9a186070e9d1f5612786cb0bf617f4361841714521cbc351815d1dca106c77193fb0a66483a09ec7d5079a38d40aa813c927b010472e8dd103b2444a485c0cb102b06e46d04515882e252420f85151dc51f569878dcf0612397209ed30f1cba0c246e781d91eb204646f880f3063a04f410587d502411d963b2870d1da610fc38b8ee88f470e041c247658e2a3bba3a4c083015113ae9618ec287ff3cb4771420b845e0c7410542e387362e22071c5fb0bfe0a7415582271ce1030606580d71b2d026607182e301320ffc07183910e92030433386d906f21d9459143ff85c60e6407140c185c6038c060809987260262060c0810bfe07e41ff84ea8133038c1e082e301c60e4406080990cba199c1cc83c7078a2e9c7148e811b3a0b3473381a10c630c846f544eb85c6038c1cc87a287ff199c36c80e307220e0417180c107fe29a449e893905010ffe5248b2285c713ac04c83ff17260b8c04c8631186213ac07183910cba199c6ce83ff17260b34070897d12fe030436586c30ee21dbc6108a33185d18c604c84eb184e03040408b311426296c1e080e289d7038c1c880990cba199c1ff8b93058a356c35343ff813225f44bf80e30722199c36c8bef05020e02071c0c10d96197436183ff040613ac4ac80e30e5e242c72240e389d60264071895918421dcc61744eb8132038c618809901c603041ff82030d96197436187710ede30846178cb50d550ffe04c80e312fa25fc06086cb0d860ffc3a88e9918621dbc1e68c2f1c5a1cb4320863f1b290ffe07180990d8613ac618874f0c621a8c4ac8c21102a3b4c038843f07fd205604c80e312b23084361874f0c621a8c127897d12fe309c06086cb0e5e18fc89692bb102a27341f68bfa939b030436586c30e5e0264071897d0e9e18c4127897f0c7e4aec896895918421a8c96189cd155605640e5825892b31b0c3a786310c4e02640718c2701022cc433a858d224e30645fd93f7155518c604c80e30bf630ac61380c10d961b0c3968c2f0c523d2c75e8773079a30842f58e4a89d7026407180c10d961b0c275872d0ede30ba275c09901c6309c338897d12fe030436586650bfa1b0c313824f0ee21dbc6108c2f0e5e362c9fe93851d362fea1b7c65d0d5603b49a140e386de2cdc6bb80e30c6229ac6bb836f0d961b0c060872d0c7e093c02b80e309d602644ac83bb1b2a3842535c0e309d629ac5d3834517c129ae0718d7706de2cdc318c2e10715038e6bb84eb01c622943188be30ee22f62318c0571645038e6bb836f0132367459b84eb01821b2c2fe86c31b761cb439786a3049e18fc29d93fd139a18c45ee80e325552736332938509164f5c05446318d961b0c060872d0c4e18c45f18ec5176118c606086cb0d861cbc29d872d049e189c02b80991b3a038c1708d8b0c6229ac73189cc9b7735dc2758dbb247a374c5918be09ba703042fd8ea9068e3af26ddcd7709d653741b78ed300ce2c8a6cec5fb0bfe09041114b23964601246ce49fd93fa38a26cec65d0cce0eb49568b22996b17bc3974b2385021b64928436f8cce19741b78cb50132356c962408b806e17fc2fe808b01fe00a21b7c4eb06de1e8e5918bdd018217fc0fc8a6886df36742758d7717c62f7433885fb0bfe02641138b37018209c454b82ef06863a7c7408e6706de08b47058dbb1c52069c6cc80cd27961e8c16d4dbb830205f47e04d9d813203041dd8e9f07963a1a6bbc081018217fc0fc83431c9e13ac6bb8e9f166e02041d683849aef2f740f88b229ab717ec2ff8245044531f62f5872e966f03041a18e98953b379c70186151be528ce6c5872e93fb38c471044eb81320a7427583bb01820d0c74f44eb8182199c36c85fb13fa13ac1bf8a33041235345878a9d01020a3c6ab867105de0d0c7058d71030e060c7e04a9d89d627f436c866706fe4b0c51982090bf635340608b8314d30d0c52dc1f11c9d28ce36c866709d60a741c085fb0bfe026411380c11cce06ac1e68e2089d717ec2ff8099053a089c2758e6d06de39a2275c29d013217ec275820914b20a024fec29d013217ec4fe84eb0412296414080c10cce1b641c08a331d020c746f481a3040528ce36c86670702030415183431b32069c10149fd8bf617fc04c829d044e39942fd85ff01320a7411380c10796399a4c9c6f50d060e7ca3b496b9c76388430a8e4a929310942158ee891b317ec2ff938c9197232c58a85791601232e2bd85871a8d22862078ee28a5f39842788db88a0335ec6c084f11abd030606080990cba1a9c126831e89d725fc52d820912b10c7e36586c31c5e0d52172d3991c950a060b6817124890376245859a818314bc39485fb013217fc12882230c4e030435180dd01321b2c32e86650dae17ec0238045009625fc52d84af0a3e278c4fe84011ab639cc7798df30a020c7a06ec09904a203740d9c15b06a5037614088a101ba06cc2978627078e0b920d9c52f0e5217f476e93fd129103760d9809901ba17ec2ff82510446197433392f881bb094404c80dd00c60d4a06ec5fd0a5e0374450872901821a8c2f893fd03660af42ff82e10bf60264128822301c61b2c361898d1c72232c1c284eb1c59232e36586650dae1b6436886c31196122c77e855906de1d442cd48cb8cce1b64361944d06fe) (q (ReplayFast.packedGroup 6 0x38d2051c0a31d46050c16380e31ce236740d29310858f3a2c051819d87963a8a09ec0a301770f3475140a381463a2c05d82c681bf19cc9aa40bb833e037a051c0df017604f406f80a30312062c6bd94491dd902ee06f80bb1af61bac761413d833e38d205dc0df017603440648e350336368205dc0df01762ebc09e809d00f206d46d0413da612397405186a31dde08d4107802f03e204f409b815f1dd2252438992f4827b4c2472e80a301de093435181f11dde08d4107802f24e61c34756878d1c6a050497a88fb0279037e05180bb175e384c16d8d7b0306067474586a31dde02ec5d78e1305b635ec0c1819d1d16093406f8e3502b6028c333831f06a6013c0a2813927fe4ea47748df108c609c49ea8331065a519c32f419d81a606749d4431f81be38d49848e5d0c4e0c7c0ad8e1305b635ec0c1820f01762ebc017824d24e60d4c38683ff01923684022841101023a52208d19d27650ffe11a93a903e24bd218fc0a301be38d40ad8e1305b635ec0c180bb175e014c9d48271033a3b0c74592c3049a1a8c32f92731cba0d4c7778ead03e204f444f85ef1431037e70982db1af6028c05d8baf275609c40ce8ec31d16093407786a301bd0b6e18f82da841f010410788d91ce10c7e05180e9265617bc2f68ee909de3bb216dc0a301d23b0c1638e8b049a1a8c14780df85d60c7c94883848147028c74580df058d068e9df8da081bf037c0518e8b07fe39c40d58ed50542197433382c502b6199436b81d70bc23bb4244941d1bc62a140c2818f1c264c6c6bd40df81463a2c05d841f175e039406f8d7b1b42067403c809d0306067c709419d8bfe09c413a930d1cb9028e05d83ff1ce2107c16d8baf005e028c6d084111af601e42758e3502b6181c0ce9413013a11bc1388eed1426197c72e829d0456483c0d185eb1b7e37c477494530f3d06760c1819d1c25181e2758e3501d6056c0518da1082235ec03c80bb07fe107c5d7865d0cce0b3432f8271013a063c0eb85e11dd913ae0518da1082235ec03c80bb07fe39c420f804105b63b945d7802f028213ac0c48e5d282608ac6b987c30f3e02e425981d08823028c6d0824d07fe39c420f804105b600bc32e86670bfe1b0c12380e71cba08ac761828f0dd60bac709829d059a01fc2088e35028235cc3cf80b68823056c0eb92cf075a449c1c540a3882200bc1ff8e710176107c9848e5d04560b6c02086071c6a05045d786651af6122c31a8271010249c4051846f27f23bb231ace5d0456038412682eb25da0a7476a893d062e0c846f88151291a226c1cd80988c0f0ffc0ad824d27660d4a20fcee501b6033c06a8e8b1b4235ec208c7491d850ffe16d8ee504863d541ff80db019e3a2c15d8da085b7105c16d43ff87fe23641988df102720cac76a820f005e1e3c3d6876512fd0ffe1218f55053a17fc1ff87ad0f42104474582bb1b4236fc05e8d7b092612541238ee31cba4b8c11a8eee882308cc9098e5c81771ea405d83ff8c0e236205dc02f1ce2010420880bb1be204e43c583ff0f12107c3ea8ee4883f02ec6f880f5083e1ea421d842f0c6a3ba23eac0db01b23a2c71a81b3849a06ca20fc0bb1be21ea407a86cb0db21b442fd86c3083e3ba49138f2d0c6b11e4771441f9ce202ec6f8878b0f520ffc44286cb0db21b442fd86c302be1454777889709fe3cb477185e30c2a1514386863487ff17ec2fe841705b60ffc28a8eef083e434c771451584a21ca483e43ff882e1b2c36c86d10bf61b0c774841d244e0ffa16dc5fb14663b9205dc9cd1daa02ec6bd885f102902ee3ce89cd1daa256416d8e8b0a2a105c03380bb02a21044a4680471ce201043e8802f0bfe091c72e81d9045608344c68eef0c2a3b8c218842f1dd23b940a287d50f11217e3ce89590fdb03246df4515817609340a8804700ea068c0dc80351c6a36846bd890b1b7d02ee2fd85fd00da038407780e71b423b946bd80bb0926125445042db939a3b5416d80d714d10b6e738822d12b2273476a80410fda04340178a5b166e0b6c535878885b70b3c0a88047082e145477782510e5201d40d18039006a217c16d4b37939a3b547388041005e17ec5358789082e14549e98eee94d70504534c1a31c69296e030806b00da0b3c8b58bdb058d25664e68ed51ce2256474582a3102928ce2138e151dd21ca49e949cd92b225fe1e28e8a92b309340a884111ce20104442802f06b2256477287d512fe3ba40a284270f161e224bfc70d039a1ca47718eef1c2a1854118863492b3054412683590d464cbc0778ead27b2144c09a47d581b2033c71a81a11b4110467388411065a3b5418b87d10f164c2472e81d9267e06ec6d0478b845608b472e84eb1d15104618b87a908211d9612685fb0bfe088c303c331062e10469da8df0841f010401f8e71066237c209ec9491b62107c07791031dc5038e09e820f062e0c740718df0841f1d9410740e38346068476a80e31b41083e1a081fd0d961b64361820f0e5a49f4777865d0bf617f461486151dc61a942178411081e37342df8179045f1db404c420f849e1b2c361820f00e2018c02d8d951451083e1a0865d0cca083c30386a3008a012c9de8ee51b4212bc7448ee2841f0d043ea84eb1cba07646e8822f087a10cc21f8ee51dc63ba42e9820f019e06a46d0420f80821e2ca0c8da90fae) (ReplayFast.packedGroup 6 0x30404187cd1aba1a8c09e8d851ad603cc6be83d50c2a068c6b081b51ac603ec0e181c9080e1ec49c741c981e635f427f85031b02178c21d93448387020c06881a31ac2014c3e680cb1aba030409e8d6b0d4636140798d7d0c2a070c00083d5008a031c6af81c90a06360421d929f082f4c3c6b88319861235a20e4d405112d070e00085fb007228e43028d688347020c06880cb03763572041c0c101b2020c20b87491d91020e2ff80c1048e032c00086cb0bf61b0c35180831b5e364430281211b46072418c8da7094601246ce88930386068c3988d9908f21c646708401026634220e1cda7038600042788d8714460702251c0cb01060c646d381211b46000406086a31b5e17fc1238d910c0a1b2c2fd86c31b261854251872b1a91128e35187131b5d11e66d38daf0d9617ec36187311b320efe38c8d488633032c04181211b46000406086a31b5e17fc1238d910c0a00d406385fb08764f3c6c483191b26185451d929f2622366418e8c228393032c0418121018217fc1238d91006a07249e78035010617fc06082470196364409081c91b4e00042788f591b0d072624980cb1b46000406086a31b5e181436586d71b120efc21d84c11b4e147c2818cfd03922b8a1dfc0cb1b12000406086a31b5e181406385fb077e369c91385031a0e27b430a8d931b3a0904278931100ea055c6c343bf8196362400086050182014406385fb0632364c2028615104228ec3eb929f2632366218cc0491b3a4a7c988412189460b2a079c4a50595020e0da8045006a020c92280c1027a1a8c2ff8247009a031c36c8121094e031414e8509077e0b2c0dd80f30002199436b85fb1bbe37946f38df3153a3aac0ec83d50bf20ac42af83190fa10b2e2fd85fd05950efe06081210d4606ec7014319800200cc2fd81d90c0a1de40b48d228243020c0638121094e031215ec3d5080504860608083008a00d492286d70db2047c08582bd077e03cc060813d008a013c063938f024213fc196831906420c7476b8e9f08f209340ab854f1db90c660798e6d1ce60c6423c8e671cf20934a0743bf81820af414e80830152011409e85ff048e01443d787d7077e39a42ff8247006a01440638321063a396474f81d9049a1a8c0ab820d00ea3b8421786151dad0efe3eb8e6928223952195d3010241030606b80d9018213ac746808306563aac748432b81ae030406c8e8d094e035c06c8e8d000213b4747843b09e636f40ac84eb0182031c01a80830cba199c06281bf1d0e0b1419583bf1d011c5e0bf93ea8c6b12dc0d192968657197433385fb0bfe090c110822323e60cac07791308c6338640be8dda81fb011c07e44eb81ae03446b644b780860104739419d833a3bda237c1471d6108a61148f550f351076a8693be882f03649dc42c18d961b642fd85ff0442088c160833887ff3c149ce8ef883f3399c3188e9e8337199c2ff81f903360a5a1abd5cf0b0e15b456f433180b6075a18fc6d70db2042c16ec6eb1c5906861289202833717fc2fe8045010600a436b86d90342066c085423d8ed62422107c76715d108060d5876083470cc446c419d9e06140c6ff412789ae13ea000c2dd0001038e25b8d79106d02ee05d8ccb0aea336a05dc5810ad23342051c0a3192215d464540a38ae61624668408b8cba3b4c35540558bc2075a000c0a31b9e022c70980ff00aa0004776819d0cca17942f18e35091213ac11e80ba8117022c6d08055033a17242f285e3039a38d47728ee30196106c9e6849506ad02ee6bd808b1b4201540008eed033a178c0e68ee508de3b8c24a9316811701540008eed033a17240518dcf008a022c70980bb037637c42f28e350276038c6bd846f03e5038e05d80010cca122419740bb80aa178c0ce405580023bb40518dcf0176007407f8e1300aa061c6bd8ec30b7202a407140559dd2028c6e78f591be201540d180bb01fe384c00e819d024e179c71a41a389fe140c1ff4127833a172471e80c701a235ec26580aa8177028c08d8dce80ab000402a85f103390156000866509123bb40518dcf0d86040c3a78de28003067400085e11c6900060ce80a31b9e17ec2fe80551c264f6c7748001082e109c20e8ee51dc613142074001833a00042ef8ee48003028c6e780551c264f6c18f84b10146373c2088da101963ba432e81b11be202ec0518dcf082236840d18855024e37d400081228347028c6e781a31eb63a8a093c03d0bf617fc42a8859254237d43c78127024608a418b8003044602dc1008e7080ab0c7c0ce85df0bba3b94774842701b201540d18ea3014616e46e741a39dd23b94213819d0b92028c6e7865d0e2e14c47ac8df1017718d43524055817621549508813041e4c2472e8dd100aa08a411582331ce23a2c7aa82bb053a068a18fc0a3063e373a3c5c6cb0dae011c025851e8ecb01148fe44eb8146373c0c68ec31af61bac7ad8e8b07923a8a0cec0a31b9e13ac71a8155241e3a2c2dc819c8cbf199436b941c8c6b17ec2fe84ff0a064fec7714607890a16722a2c159087615122f7c43b274503f607e9244888f17ec22345ed82aa512a2f5c48528a913ae0518dcf0b7202ea20fc57f0b023292208c04501150ffe771832d8bf617f4818431f82763d646f842dba6a214c2163c5ff0bfa00d4ada413d84820aec7aa40e3833a3a2a051c0a3027a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1443b88abc8017030455d876b0015030636f8abd01821d9c55f40c1956e1b7c55e86710b4616b4559882d155d002e55f85a30b521a345598ab1156e1c3436186c122521b84556800b01823dca028c6df157601443b58abe80a31b7c55d805104ca002c3a98ab70d861b042d1868d15664cb455680c1aba6336431240518dbe01363b98aba80171b7c55d800b0ee62ad2005c6df15762adc2c6859115664cb45564009809a020c0058de10012031c00083e50cca03046fb80cf1b120cbc9e4848903ae055402840c1809a020c0058de10012030424292cf01021672060c00b1bfe01340418de1009f1b0c3a7819a809b020c0058de1001200041f286650bce37dc0678d89065e1784244400b801601342f38009009a03cca2a84852792013c06080c723ca1974a0586c30e9e0492027c009009a03cca2a8485018e479400e804f001600042ff82470d464c446ce8e4503864cd419682cb03f23adc2798dc081e7002c0638e4501e60204027804d0016002436585ff0d86070c196819b1e06057412386a30e6220d41af415d80160204079819b02ba0134004816f0181066e33286d7283a04920b7c667052600d42f6819a82bb03cc040800b00120a3c32f81251d2203340d48daa824b137ca1240f381020024303804c809f002c063804f2655030674880cd1b55013e02685e70015013600580090182013c063804c8183031c00083e50cca1b5c24492cf065e4c6c040855f1bc63bfc0678daa809f002c00480c70cca1b5c02792cf263602042ce8b8f0b35013e00585e1009d014e147838e809f002c06381d7009e4c446ce800900a6002c028865d0cce4be4a55405180b61b6401a86d7010202942cb924502de042a027c0530016002436b86d900a2013c9e4810b01021784a014053906a002a028d39b1b2e033c746404d8bc24caa005c00901060304041815d1c0a03ec0298009018e1b5c36c800b002e007408591e5009a38940d38051087a068416a80830012014c0ae8e0501f6002c36b86d90216031c00e91e5009a38940668d8d034e387c00b8051039238840ec80f31c7638a44fe820b0fae1ebc09292e11c850146041800107ca0b9402841c9887a091490182c080a3020c00486d70cca0074755855f1c8e161c63a8e46809b00740548e2c8017020c70280090bfe013c6c680cd00fe389412386a31c3e0134090800a809b17fc02785fb11260702005c001010638ec1ea8e4b009a01440198e2112d60764005877910461f4420280b5041905760418009036a363406682dd1c49014e004808300a6057471f80cf01b63634712804f08220c7a0aec009018e014ca13808101060004a248e4702ba03fc0d1c4f31b69057604185fb058e013c024804b14aa36344b580cd0d463892029c009010600041f285ff0d8605740d1804f1b1a033471282470d460b94029808128aa12143a740538d46048402941a382ba020c00480c700020f9433286d7003a479475580811c8e157c0e483bf03460b94351851504050efe00084ed1c850726041801d018e47940d3c2911c59068e5838d270ad2178c69c415d81060024060ce3f019e036c6c68e250e9238b2029c5fb0bfe352c0e0889312d5013e01a85ff0bfa1d92004c0c10012034c0648d9701060f9a004c1a302ba070c19681c90106031c00083e50bf61a8c0d38009062e36749958de11c86392c4b58e3b0a06341c98493988013069c0e480c10192020c0638009027a4cac6c64009834e068c351815d03860cb40e48083009e014c02880c700020efc9958e431c4225ac71d83d50a06101ca03882100124f121dfc0c10192020c6f081a91b11069e0d186a302ba070c19680c10192020c36585fb0d864c443988d9d034e11941df8dfb1c0637ac54e841688cb1b2c36187311c5217ec7218e4b12d6105e38c8c28877f4c446ce86cb0d461b0c39881c3065a17ec7a58c2918164bdc28181a91b45069e9888d9d0d46070c19689fd034e0efc9618ded063a39a21dfc6cb0d861cc42fd81f91bf6380c54e8417077d07e636586c30e6211e423241a7a62236746cc81a703f111e600083e5063a39cc73f8e4d0a061c6468441c38d961b5c0e1851e86bf000429784f126a237741af86051a111196758831d1cf10b2e00086c30d961cc42fd852f08ca4bdc1658f0488cb0004278935106be302a0d1c0c1019203540418e3f035236920aec1a301820354041815d1c7d0b2e3028c2282bb07240ae41a3818e072472282ca82bb05740d1441780020f943028e4d08ca0c746f242cb8876030406980c90106031c00083e50bf63634712804501e61a8c09e8e2112d60b2c94f803905ca28e2165ce4b1bc21b2c2fd86c31c524c44396831d0e2a30a20e4c0c10392178c06a80830bca38fa0e4c6cb0cba1b5c0e4851f0b4e0b2c97186a48393030404181c9082e128c25284790bce3782252c5e71c85128e00083e50cca177c247447981a6032404180010bf6179c6c68e251c761a8c09e850312d6325c1f68d06882f030406a80831c7e178477d800109da3bfa0e4c0c1019203542fd85fd065a10542558da4838710bc91341a3818e075a060c0831aca03040d48d5c818303040418d65018e033c0668d7f1ada179c0eb8d5f02b6105a060c0c11afe033c6ae808303523592060c0831aca055406394168107014c00080d10196) (ReplayFast.packedGroup 6 0x75c4c881150a1250e44ff817b079a05947e5429f8a5e157c07c839d0a9e1f2c2b09379286611c4473898309b2059426040f981f21d5c2978a1900c601840eb876d11ee00ac4a3855f006e00ec1f68f8b022a249c7f49379079a50e44c840f98a5e157c36f802b00c601840328067053e0e746e4894b01f249b47c58916853f14bc2af87cb0b1a1584015806300c20194033829f129603e44a28f8b022a245c8bb93791082537c49f429f8a5e157c3e5858d0dbe1d5c0158037006a003c006803b053e23cc502811507da3e2c791902b124a4de40bd898b07763f54a1c86ff02fe0d0463e8fe8853f1124343852f0abe1f2c2c684630dbe1cec0158037002200ec032830524da363c9b0822108ce045423483ed0b06401c14f900e88d300ac6c7892b05a211a22c1c4490bea19cc8bb88490f8d119e343873b11aa23ec12a82d103f319d40fc430589b21124343855f0a5e4dbc3e586df0e821cec007800d00ce0e140bd8467060a23ec48088e30bea19cc376825b05e243d2182c01100ca00ac11084d908921a1c39d8037006a00e401d811529e6266415885f50ce60fb48bb86ed1faa3c8c7fe9007108e2104425817f10e61f243c2829f060a0f422afc52f0ed61db401580370076253c4838179147e0e7423589c107da16147c58115126640e481083830b1a267c12d94e91419153e0158d8f0a5e1b7c3b6803500761f2c9b085610a9e26cc51085092aaa1bb44ff830713a1153e2b0852f224e11c442e89bd09b244cc4d5452f80ae451227dc3a304b65582274c56f1f7d11c62c8858d136111ae2c881ac88d300dc01a88fb1372045404d8f1a88cf1a2c31c88330df625c48d1937705061cac30f85e9093a11dca1a41f58cee17d40f8846b235607d487788b70fc211a443941f588ce11c40fa865a88d719dc438887910b649543f188b504fe11ac877446988d209fa255c68b2345128e2b6867721e221ba1dac11511cd069e1f68583034d0cb60998334860f1364ab542c783963fa210bc8bd0fe1069e8778961235500ae0d38057058e1db40d3875700c6018401b8035007200ec0158509286627fc50c87cb09b20ed4aaa8561253a27440eb88f71f6e21843fa81f1022a3f741e683148057069c36f82c70eda0ed43e587510ac200ac4dc89b3123e16344d884d9042e257c378839b2ad626ac6e68627104d085e473891f1372069c36f8037001e004c01c86ff070a07c408a8db9042e139c929402b834e1b7c3a887cb0ac20ed4163876d00c60184007801300ca019c01583070b1a0e149488163042e139c9b4800107da24ac47d8c3b140d0c1e1da82c70eae0c1a015c1a70f960ed4163876d0eae00ac2c6830791ee28647c5929c8057069c3e582c70eda00ac1838595034e1bf436f80630a6637e49d2872e860f069c3e58561076a0b1c4b189eb124227a44f386f1073619cc26c956b11da273c04d8dcd0c4e13a2015c3b5005624945028f8b11e500ae16386ef034e1f2c2b083b5089221bc43188290056237448c896d039f19ec92b402b90de21843fa8863105211240d383b50e1a0b1c015839b21e6194c3228307065a23340e74307834e1f2c2b08307257223ea183c2c70e76495c18343a78df618e4395432d876a24aa0d3c2c7065a0e9c25584a3138224cc28481a7141a241c4cf84d90ade05941cb84c185e210421d3c4c109460194031835b03e200dc01c84fb0a5e267c48381151fee0b741e083a71ff514be13894608a2b1bc47b54509806a00ec28444c189820b1a284c4530b1e123a27dc037007214247fc432d89560b1c19684c18ed628fa196c4a3065a13041f6806500c60d6401c803b05ba07c488244c1858e1cec26085150dca0c1c260851509f628147c583b5124913ee2c282c70dca1cec4378861108a13ec6cd8115133252ec30889ea89f721bc4308845022a45da183c8fb11e617d41f684d910de15ac5d08861108a4b4c18384fa8a2b28fc50683ed09b221bc2b58861108a13ec284c115120d130628484c10b0a128c4834509858e1634275c76d0811137e0e58906898300dc01d84a3147e241c1f68115207112ae8a282c6894b00fc86843fd87fa46aa251c76b058d11e62fa92d288cb3fbc7a7818320e5105e33b942285bb0d341a18974858f0b1c20382dc88234e442a644078df250da202cff12a4e41d21f3d0df29f63fc216ec2c705ba528491489111492018c0308037007207c47c589c9286628c40eb81cb1fb90efe0b28ca885bb015c163c2c705ba269c531834d14925284a3683c524ed0d7e78f8fe502fe3f4218fc14720350b7616382dd063e16c40bc431fa3920b763b9889f0d32267c4ba831f0b7e27cc16e877114bd0c7e4ec889f12ea0c7c6e1832d876a24ca18fc80f0f06551c2de8a0c85bb28fc2fa82f70e7e135c37b8523202a54144e08933089e551216ac6f30a460b2e2009222858f0b1c94c82c705960ebc13382d4834f0e0c0d342d58d32018c030806500ce4a2440b42cb8d32496a163c20d0583298c031803700ca019c1ad9229069a18444fd85431d6508364be83f914c5082e363923a83f317d492a87db1d250726abf860a83870fb48d541a784ba4eb20d0c049008e1b6c366833e83370124022866d0cc20b320b7c58d0f9505760b6830124a103ce3a092bc81830bf40854051850a45fa005c00b156a)) (q (ReplayFast.packedGroup 6 0x1c5644f892e8dc3003421d92848da71ce442746c18e7a3072230c461268d07d639c81f48cdb0bc4ad143698dde0da232fc6732a45196e3778c568ca754a4ae6463b8af64b5a310c747230d107e2b4841e8c2f17fc89b46118d0e20422bcc579274117e633991068be719cca5742bd88320af22dfc0e5265504c617e81308b07055c0ac87328aff1ce4a18457d8e7a48122afc573299d153e37a88068a5f1cf46cd451baa165402284c5872285137e006843f049e4aea14bc46d052d130677a8b852af2353a254c3c7078242d20bbc00d02ee3d5a23ac6df0ea911c643793571f3d11ae2b29035114d119e5228dad049e12fc347844f296a122407383e500024984aab82ea88c3478431c82f32715107600694e30e0d100e25589710bf60ae4419937700220acc900938287e718f441743d1801a21aa16ec22d007e04fc21587ee8173032c20e40078f42207405c800708050b0638581330a3d0a9630b83f3092d0a7e19a923706710a6e061869b075a448a14bc0d10e2d09be017802d1e2d099615282a3225d077e7da8faf05423ef20e4c1c91a8e15fc58a41c98afa162458041ad859e1a9a07cc2570392388c1de8198817b003436a928d24d1019e010802502f5019613180a50529018e09f812280c30a6c14b81df03ed015e0068075253e093c396403b801a03bc8e9929f0e5900e6006804710ad00d60678495017900ae2b690fc80231a2c264863b0d49003e3318298801b0034007803b247a00ec032806306b601843b780350072293c008802b0442253c51f86d328ca25d201cc02b129e1a34008806500ce17ec380866b0c4228fc10f8039116e22bc3f091c128d64f1c499899f23f20eac17c84a90a360ce201ac03b00560194031835b00c21dbc4a78a3f006a00e416e88af23824f1c256899e806b00ac3b7894f00ca019c02b8643126600e401a84df0b62289a01cc6710e961dc42b08a27035a168c4e08571141900d6015894f006a00e445788bb23821e149e3899f04c20a5416783d107224a22030c00d148600ec0068a5f00ca018c1ad802b12a601844d193c710160bc439f826501f227da132c6e909ae11e207cc00d0b521dcc5164061801a00ac4a9801100ca12b410f89790da6465c5294057805600e413882d103e2363c87d403b801a015a009c0130ba6175c7f64013a07617647f7400d80260a7c07c802b00c600d401c803b00ca019c0068d8f26de1a3404094b706b647e42a382650ee6253c4cf8061292e50e2030c01326de0a7ca3783b705b90036009803500720a6c14f874100560184006801100ca019c9b7868d0d560c14a37875320fa228c33783b104dd09961328a26855b0e4c69b4037831205f47994013853e519414f802b0022004c03380370d261c0489285c50b86103201bc03700ca0b0414f80f900ce190c34686a7059e11841568999133e256c15886290be50ab615689690ee625d2230c0f90056251c3b9894e855b09d45278773144109d612d82ac806f019403182c106b60a7c0158011006e1c1492d82f907561a4c9b1403781f2018c03081d700560e0c6c7806505820d6c01a80390076019c230864305ba119c01b90ab21323d1485c82750c0a24aa01bc06500c60b041ad802b0706363c07c806103ae019c230864305ba119c1e78037006a00e401d900b1ec244e487d81890c0a23ea233d0c3079e44fa230c065005600441c18d8f00c60b041ad829f0e82018400980670bf61a4c3809289224a0db4355866f2626228c16e9018858f0ec444d42c1853e519414f86f90dbe019403183530e5e03e40338984853f003c07c8a31053e1dcc531429f801e29241608a150a120a7c07c8a3100c6018401b803b1222075c91482c68583003c01a803b05822724230955513c1118639e800f01f228c4524802b12ae551c225886310ce3b1c941893926f24f1c4d342c189b2003c07c8a3114921b7c85383ed09b2158c007886310c2159c4228f9f08ea13d431389fb0a42490a106d0792442551a07cc741001e00ac006801301f21b7ca19820d0bea1f2c2b0858d058202644ab89c9053e2854339873d08e237344f084610d1211ac25891c504a609549c1846688d74ddc2354471841a03e4a19800f058227243e5858d142a189c7cf8877109248a48bb446b801e2964015895713c20ed443786fd0dfe218c4fd897d24fe11a61048d44876b1774437872b10c6189c99342c181f21f2c2c6936f28661d04015800d00261a342d685df08c21aac6c7808111010836007806500c6018403385b1255503e6007806300c200dc032806701f24aac51f88fb0b5227ac2a1852706b604541a6901a81f30834015800f12ae168c4a2846b01f2250a106c00f041a298c2d18a0d08d603e44e0420d801e018c01b806500ce11ac1ad820d13920ed42d4834d0a863acc4d6420d80ca018c1ad800f0076019c10689110b520fb41a6854322ce23b2106c469058203e4007820c8583003c1f68471041b083416089a688e3018c01b803b00ce11c2234c063006e00ec033839529e20fb423484718b4616a42a189e7022a149c81b4469801e48a4aac4467801e1a9c428868d12710c1634686a6853f003c1f689c881f315ac454400f8a5e1db4015855f01f2003c4a394331285003e297855f01f20e742a793790eda018c0308037001e003414f88f71366) (q (ReplayFast.packedGroup 6 0x1d6437286ef0dda1c5c17c81c5102a0ea44cd89f10ece343c36f8fa526d22b945ac855b19ea1abc9488bc10d0e0b4408e832b022a325c8069433241e33fc0e58fe68d5f1bb437786e50e2e07143b38d0f15ca0ea44f888150dbe4da42ad8cf51f4a2d640b1876d19fe50cc64b809b022a157a195c255089209f433d87e30d5d02de95a81152981001623891732239000e1168e090f3e02dc00180050655213e40894c8909b05649f7484987464b1a3fcc4490ae6152a3dcc89911811ede36f863910664ddca898ff50e5610ec0af803a8f3b05948c546b7918e203c1b186bb0d6d141e37d84ab0c720fec39585210a0d182637d863910661cdc3048e2e8f1b0e0c3a3868f089e12fc5228dad049e0bac03680e1270a17e425783d728760dc48f546b788220d9435a86b68f0321043f8811529ae4d3427b4717838a3432325d4e7272d00ae2b6844b00564e5c325945e82d705ac3ce466b8ee233ba056d3d10159183610a863d2ae5182612782410cd512e60f8928f24ee12e41e18c9f0fe117e6227938501c23b0425745ad8ee634522d3c7711a2d168639e95d4861711441f14269805a00c4019802f20023c642438ffc840b081413485b10ece00c4019890f148e15d4338860f12c23e42183c6f90e5d09e6124835284d30814134858711e21d9c2d1890e84d308142d28279116a211413442799f22280a134c033005e169a102c20504d216945058279126200b401885ad1ee60e0c482899d0ade168213cc5a514160c1c530802d006200cc346830b137e4dc4ae98627059e28f430489dd04f10c2e016803106150c1e2d28a0b005a00c418385ad937e0c2e2fc8a3c860f164451e830b0cea21444ce887108ce499448284e913ad09a61839433005a00c43e5858d04d2247449185f9125109a63e5858d0ac250cc0188033005e4de4134898905e20c4c3fc88490b4f049c2d589e484d300c401785a704d223822d3c02d006216844c085f9132d1686016802f02ca1eda183c7cb0b1a1584a19803100660c1c4d784d9136e19d430790952a1113e61cd956a860f1f2c2c68031060e23c43c08a02860f19ec01680331d724a02102ca5d040a0c1c49a8a41006200cc33a860f212a13e2183c30711a216842d387b105ce4c822d3c4d105d21ab22d0c8d10a7616844ed853313ea135c29086270c82209c38b879b021e1a3453345a19cae209c6e6420594ba0c1c10285a10b4e27d22d0c4d70b5a299c376873b0bee00c4019802f14823734313860d10e221dc3e4884905e2049c4d085610b42119c5078ba113850c4633f86ed26b5081618389db0f1a16ac4fa820512ee29043dc87f706211ee637980310066159c93f92110c1e48bc4e186750412569c49a82e112a11ed61cd92a4862300c4017834305de0c42102c3070b5627d43c686f311a200c40178a410e660d041a8834f102608143da89c3242221e43fd83148f6b4dc4a77869114ce55744a84205806200bc10288c28f1b290431389db060e1e34438884d116616ac4fa478d8c4e00c4019860c8ed3074c0ea80748e2f19fc9a543a5874a1c5a27cc033005e148429984f909ae27d2134c2f104d10c1e4278a51060e28243b48a1f0b1a1ee43c6876b14ad1da647f857b060e28244278a510f6a26ec2c7878d14ae1da43dcc7cb14991ed642a87b90f6921560188567242228da3dac8ff005a00bc0e581968f1b28dc1838a09109e29442d18a1f11fe233c0168031006600bc34685b513de15ec95188471096159c3de860f2422065433a89bb02c624b4229858f0f190c2e178802d006200bc40c880d10161f843fa827907960c2a183c3070ade23fa183c30711fd09a626c950904d20c4a183c02d005e0c1c325864910aa0ac40b281950f6a49948e085510d760d9a42ac30710aa24b433a8a3690ab213c528802d005e4b940b187b6860f00b401783070f6f06543db884509b25422183c30713aa21542e28a5690ab21544f7876d0b56287a42ac16302ca0ac442a896f07361bc439e803109b6217c3ad864d26b1217e019802f118621140934855909e2944016803125221504a3d81c5129a0e0c12989ef0d0e0e74496827f0dde52cc3ad430782c60594158885514ae0c1c4b79291038a25344f78859873a136c377956a90af0c4c48d827e860f1bc41cd830690ab2154af085c313dd2156018803310c6159c3078a36909f215442c88570ece295c2d1884e90b319c451b485790ae22dc2b38851146d215e7c88a3690ab1dc450f4851806200cc307484f941215d447f48318de61004340844b09b620c424b40fd827e05147e4400d801a03f2417c00d16450a060068280904f00344c64823801a440a410c00d1349207600695e288af003422b4817801a538a40ac00d2a79204e0068b409023003494f42d3801a0b4a0b9c00d02e5201e0068a4a8ab700342ad47ef801a3baa3ebc00d1cd51f560068efc8fa3003476f47cd801a49223e3c00d1ca51cd600687348f6300346c547af801a36523d4c00d25751e8600688908f3700344b2478d801a39ba3c2c00d23491de6006924a8ecb00349224749801a47ca398c00d23d100a6006802880eb003403a465b8d0e196a38bc2090e2d0e861d083a507462faa38cc00d0daa0c0417f826108ad1c5e6a2924725491a6611291a7048a1cca349c5f51131088634c86930441) (ReplayFast.packedGroup 6 0x50418f424b8e0a0eaa09dc141027508fe12588fa83bb08fc0ee42dd80620b7201dc43b0075084e3488212930701c46b742a58d020a924c0c18102fe360a154d3d10551224628981c0858b2244162497f8e8e481a4bec74706e60a0436e42a9855247924b6cd3f0aea346a1d0c3a112da32141cf8c2e92db0e845f0489d847a2452248c4911fca25b481344918922433c0be908a880b101444e897d1e62063c7e5497d830e061478b40ff81fe05ea4b2d0ed079e455a49bc1e70ef124c649b90ed12623fca06cc74f07110196032838481a7034c06c494d929a05fc0be8f1c927324e47eb896520e124e649c896502fe3c9249cc9391fd925e6035835292d725ac86a449192da061483644518922123422883f485530a243374037806e0aa24bbc44f289d25d621f872c92b742bc5eb49238d861b6436b87d4913b22742028181031a3c52069c0d701a5097e12f829481b7248c06d47178e2e4d1c14a426584ca256a4a5c94b219d045e073805682030464080811692af125498e429f913e0a7a132c26512ae3fb24b7c28f29210996132895a81c3038402b4951977e10045db440592a210124add091207a05f48744265831606047eb41df84ca077c4ad914692db062c0c08fd092d73dfc0c4902e92d30e2c49e4963a25a25824a7c4550129252e4a58f7902fe422a49bc937208206247c449339266258c0c6818b1e3500de4a7803702fe3c6a4b2c17d03123cea49ac9351f29258e7b28189202525863328488891f1994247495f84da00a24adc2ab223d25662ac85988bfb1b6436b85fc92af0614838495380be016c29f454380da01a42a14221878645920eec1dd0441254644e8fdb02fe3ca24a7c0371f99253679a81891f9d1f963f28d651b66357c0be8d62929706340c08f3692933cbc0c48fc884cb09940ef44af839a12ba499d0b312663f8208bc117128f49341c449458cce0a62142c2850cdd250e24480aa927f408c0be9086927b24f4a54818b031a3c7a49ecf4729463f92218c43108250a1e143866e9273060c7a649378316063479549358312062c7894933831e3d0a498c18f1ea524be12b909e925b17d42fb8d4c87570eac958492b860200a23b2c02f006200b478c43038606103a14fc705053d17f60858764860717f41814927807e24aa491c0d7124d036e49380db124524ae020803d1f31249601f8924925306c428f4925807a3e5a18fc8ff063d233e02288ce81b324947d080c91e85032e06580d901aa033c78440d99e9a03247d340cb81a203640658f0e924f42c497d8fb2924b03440658f0a8273050409c4923819a3e9a069c0cd01a63c2209cc1450272413209dc13b02923f1a03bc07726d524863b58cce923f10849f647a58cca122a15ec495279a1e9415e435f8482087a151c93706bd000e151800286133c5c7a283091e8101e603d80791f3924768e38e4492332a348578aa2922f1db457b49118b622afa485c77907c70f8c01446098c124d823dbc4db22225782310c82f0c411bee37d87b6920f1de48fc490587063dca1e8c15b01da0f4205ec6d9017924062b6952d243a43ba47fc1450292052c7f144af8cca197425748fba87a51a247bc1e111e70f6c36e42bb8576023a478c1e7005123b66858f8b19391a6e34d8e2691cf2bec8938ac891c73f4c83781891e7123860f2822291bb1bc437686ef181123660e080c30b8d2266178889891ab3e142ec8f4e91a3060c0bf8fe6919f038403a48cd8a3e170497148a9808e012419a48a18ade221a44cc2ef17cd2246024824500e9221e17884d902ca2c0c3c0412789ae53ac0934885a37e53622d4c5a92189128690b84a1235521de8ee81e690d70d047fa432583fa1bc4192485f82ca136c20843fd85e206649a48627101a202c39985670fea0d041fe48558bd246a2429d0b7213a0c247f3436185e219cc7cf83ed10e24d548e0865906c120c63e487808ffb4f5c9ec817a80e701cc037853e8d6f1a143ad92a511a61bc460446958c0a109497a43bf822a0efa2d4ca2b203d0ca61948b7d0ed61d9c3b68b7916f61a545b643298ffa2c7419485a90e062db492f8b330ee61adc5bc432996ae20c45b185a316da1ff458e885316f20ca435b8b3290a720c45b185a310a920c642f84db0ffa2c744358b77286e171437c8b4b16f21a04200852b1062214c258862729dd21ae3fe8b1d0e0250da3fed465165a16c42e185bd16da2d8c3b987fc8d6f1dc435b8b7a90bf16c45b648558ee62db21b2c25b07460d9234ac6b7166629dc3e586df2866163459e8b630d2a2d5c377886f10c21e0c3fa88c7257255745968b1d102a0574aab83e126d11a563e5858d16c61adc599869514ed1ade42a8b6310d62df442f8b6d28662cf435b8a7690bf21545b1885f10d71c3437c85b10d1a170ca1b946316da2c743fe8b2c90ab21542de8b7c90ab1f2c2c6885490bf1db45be48558eda2db23fecb79053a2d5c3b88b7b0dbe1d3c2b0936116ee082444385c516951ade2b78165072e45c43c186b68d2b15bc26c81c5165a0e6c37882ef06864ae4ab5830f0fe22d2c2fb87fd16ee45840fe869481f30bc407c4243843e090c122872c90a30fb484d92108f3f1dbc0bc475985e211e21edc43907b60fd238bc25d2b811abe09f85311cea018a328c37f266e1b6418084568c9b194432695768657)))) (q (q (ReplayFast.packedGroup 6 0x257ea1d85c68a0b141443d88910a09252631f89889123172c2e890cc90f746142eb90ce8f671d9c6394505912224d48c290cf079e0f341e3914122ba45d4126887b20b614146818d1f1a8e219457f45058ece1ecc68284db0a0a0bc44bd4891912224d62888c7291234b346818d1f1a8e0bc41cb836902ca2bfa435c29d01711ece3b38d208d531ecc58040f1899a03c22cfc949209d14de144833d26cd14d649a8faa8a3731cc1a28c208a1b158c579440b867a1aaa1ebcf5f2012062485443878ed62c521b7c0a7099a267a119ccaf01362dd2116c239046608b487c42218a3608848604311821608644af838085eb2afc1a28aaa858b197404586a48443146c110913c857b41d48728fab21be0af4874422f84ba0bcc34882c482ef10fc21d86a8825f10fc21d86ac81c3000421284191df1015e2db817701c204bc00a805900ae02048f2853507ae19942ca848b00b2391400b8537023200548f2805d0dfa19742e18099045e1ca435382eb105e05ec3f2876d11f108be361872d0d461fb2097c5b700ae0384097939482ef015c9ca80e0825f14d407083d70cba199436185370dfa1654286899680af0384000822f00ae28bc50e867107da26d44a089d3105a0c4450040578a6a038429b86fd0b3e015c2d98177070e0f5c32e840b286a1ca41b7820280af04942cf822f0a6a038433386d90d8614dc37e84ff05ea4e041c38057022e391c1408381018e04bc70c8dff130238f217ac1250cba1aac353943f0e520bd23f6c65d0d4e19ae39482028b3f1674070853507ae14dc37e840b8cca1b0c205850da70a015a205c65d0d4e1aac266934286c73bfc2ec8e4686231d9c2da8098845f03842e1822e81c316dc18880e106c64e043a386df10d62242070c0e10b86143429a8537062203844c5859f134214d429b83111316167c3b380e106c614d429b83111316167c0e28c1f0de22dcc26c85c31cee19ac2058e5b26ea34e22cfc0e106c6170c2cf8d208cd703841b181c5183e0e6c37884d919b60494ab5459f8b8607140708d4718422dd42b690ef116a1fd469d81f1261514463b38c7086c7143c25580e10b82170c288866b0b3e28044e987cb0b2a118c2b086df06c62692335c3110a6e14d44c583848a23038418885370a6a165c1c38015002e23e40bd80a902324e042024363872e0d8a286ca2f0ece28d2070c3110a6e1bf429a866b0dbe03844c693810e8e143428987ed0a2119ae2db866a935f262c1c7499d89b255d21b8c30106e2115a335c5c1131a07142e181250a421db44ce866a91231d1c29b86fd0a6a038444883730a2126ae0b2864a931b170c3b683110a6e14d42908385131624542e0898c870f0e1c4c5c2e705d201d2435c36b0a210c462e183108fff11148d746bd87da34e235dc6610d550c462db86bd0e7621ac0e285370a420c443e583830b2a20cc6d686bb0eda335c5ff8ccb19aa2d242fb86ed09b24dd235dc7cb0ac21db435d8a0118222bb45b08d19132e4ae434887f7135e2f2235dc4d91f7e218442287f509f2306c55186bb165513e637884f886231af4435831113161d9c39d81c5183e336c68f86f10736102c7bd84d91a7e2f5c2fb87fe93171db435e431190d620cc35e81c50eda26840928fbf0f06231c3b38c1f062234fa35ec86b038a1af44c587cb070616544198dad125a33946698c0516a626ac674498b8d7a21ac0e28e771316348466e8c2109b2102c7bd8d4117b226ce2fb86f507321ffe10487fe93171af42e0866a8d7b21ac0e285370a421af43e583830b2a20cc496898b1a4230845ba8d411a7626ae39e84d90dea4dd24c5c833131626ac50b8c1916d634a457b899706864adc34887f7179e26be3f0946a93571f2c2b0873d09b2551c430884509ee04548eb8aaa8d7b21ac0e28521024a26ac6908b011842136435e49ab824a21ac0e28521133b26744d58d331a522bdc08a82ef068619c47e049ab89b2551c430884509ee1dc45b7498b961e2a44696486b8b6e21aa473c691017e48aa435c98b07121f2c2b086fd0dbe14dc4d5886b0b2a36b45698ccb110e3112435c8330f96158436f86fd0b2a118c4d7839706c62bb450089970d222f2443583848d6b0d04a1c436389b23efcab588670d6a1bb4941836302ca239a4d7c8330f96158462f82b109b21bb4ab5839d173a26bc1c249ab8eda262e1c4898b134b31cc69087cb0ac21b7c37e88871601262e1c487cb0ac21bf436f85370a42262c2ca8dad15ba334c4438c4e93171f2c36f86fd0b2a26941c289af1356285c57b8bcf10d7262c08a886b287126aeaa389ab1363219c94193c6935f1a44aa289ad88ee1aaa4d5c8a1152d269eab48b92934b31a45488abe9347536c61c49a18ece347a4cfd33b0d5526763b88c30933313647d895469317209c26680a71316043a35ec1150d7a4ae24cbc6a70d56133441349918b0e0a347c88328909346cc42441a794fe2b3c0d38b088d7704540f884f70d76579a4c6c9e3146a2a442db8a1693174cec33193c305292626a238826863335c418c8d5e8fdb25fc1b581c08fa3504c98a87ec81c3011407042b588aa03120dcc2b5057e19ba097c047025e06e43e849858ed62b62091c897024603ec7e648fb912e048c07d8fca800f225c00387ac902f16dc2cb4719902e0ce21d5c6d90e31073e2c281ce863f) (ReplayFast.packedGroup 6 0xa8a0e6c0c10e8e05cc48e8953238e4b840e685c70b2e1a3c4bd8467080a526414787ec839b4b84039895304c251ec48e85bb05fe114c40e8403044a07343c2840523720a44a3f80a509ca138c47841cd8b760984a3d891d25c20bfc201843112a62074aad845300e6202429085610aaa07343f291f906161a8434f848b1c660f9492683910eb6230c422811509f90c2e970891d12a616ec17f826128f6100c2188555039a1f9403991c70e8e04bc14a88070a22100c0398953103a0894097853f02a604dc48e92e1006e556c4048e33249a0e440df875b01a6230c3fa83cb256e27820e6c261090e1214052830b039a0a3c99b892b06fd073635586ad0e461c740e642ffa38e254c2ce89a123521e14202828f1c921ab439489e4839b1d1c32e868b0dba10c418082ff121506e64dc8d02818305cc48e80c10b8e0e2c3a087cb09860f8c2ca853f1b5a113c25f815329561a6c46c81cd03710f8e3e5936f0e8202042ca8dad050650ea1c5c0c10b8e165c1f1953b123a05cc09291c701620e2c4a543e38182171c2cb868f02e624748e381250572130c29f8159080a12441478dad29320bee3188e4681831b249b783850d9216ec8e386df20861f2c42a93770aba10c42aa855726de254c3a28173123a020497094e510f6225445f88d1037a06fc1dd832701821bfc7fa86dd05f650849a983e2917f5274ab148958b76155c3a294e52ab6471c42a8555051e26ec09786ad0a7e189c9a0815305da07041c8875b118a23042b3927f236222544a895c518723e7c635487b85620eac5e946c9923a05cc36492e110930e2424846c990920e2c2ce8561238e16ec0b9891d25c20a8c242917f26ee15743648c7f175a38b21b4c8c311824a1c3bf89911a06336c69f840106d121262dd8173123a16742b092e107120a8c24293770aba1b243cec69105c21aaa364d55b0d921d9ca4e8c708d931d6c46091b10efe27744d2455d8dde1bb467f4511a63e4d021f0c073238e2134a22848887570e8c424887486d31b246814365878a2342119c0c510f507261c192de82e705cc58088f903922ad43a381750502171c3b38aff26de1f2c1ba943b0b2907260b982f116022b840b1839703920da457641c98ab21f2c26e417382c6254c0b985c70d1e08cc04c8d210ade485443088670fea1ef494181c918e61d1c1b28b7512020f846a34233923a254c8e381730b8e1a3c9ed82330e8e0a041b2942707560f869b787cb0b2a0dd48fb43aba8060e3c49e4365850205b43a3868f075647e41f09341093d08ce0b985c70d1e06d403382330f961bec2ca8ab9089e12fcadf423382e6058c119879d0a2108ce0db8173036a058c7c189eb13d907262b780b785e202dc94a4173a7b6471c4a981b702c624743a285590b7605d42ae81730f9608cc0e48c73119652741c491748467539445f8968839314443b383971a06336c1b28bd6815f072411980af1ef127beaae94b304f91e763b383971a06347c5b98cab0f3927b662f8c7118a62e742ba865a93d71d9c6818d1f25362f5a1b2c365254927a61cb956a8cb70e7432d48e395c22c04377852115a646a4952937711862bec94382ca91a3238c4688f4902fa3c824f3cfe31e8a060c83549e5879e0f2c86049e1879e0f2c7d19047000642921b2d1b306c9137626e8afe93bb3e4496449db8bee4b4ca5e86ed1a092216377888517a9276601393e093af0bdc8db46618cc21a924eac57513a710043db49d1a10a407c0c18f70939f2f641ca8c72939b34840b28c72939304ec09c8fee8a5b1dc429647a580020f943d2452d8a5a3da24dec5d71379270e37f872f0d8e0cea38fc7250e3e1b724e0c5d3209526fe2e98fa6937b174c83849bb8e8a155c2dd94e503d526e666d8c1f17ae0e9469f49b791824a9207fc08501fd13be2778d1c936b48e46a349a5aabe31c20e4c1c9195d2686a0f9519195913be8bd84ed09de40824cfc52315cd265e074899728a9069e0d38b14932f45fc19e498d8dde1bc454f498981d24c6a3aac5231a2d0e1e1c38b10818f262406386c30eaa04947684989818e05cc7ab49358bae3c0a404c6ef0de2301a3acc6df26d11af682790e50a0643aa34ac2f12a6114163b58cf689731cfc3ac40c78ea6031c34a84b889bb1d9c58044b98a0a24d44c4850509ba433c06386bd16ea12e469d46bd8ece16ec681898d19b513762828935018e16ec4c48505114a1af43b38d0519ba2024216917d1a763e4445791c107da32bc22991ef23f62f6426e8f6729fd20268c084ab10111af68c28d031a8e0e5c8ba81bd036e416c35e850308a646e48c091fb09b91af66818cad0a06460421686bd22f9262628289351312141406389970ece232a4cbcd031a8e26342dd8cda931b2dcc1cb8c6c9313141449a88cb0ece031c2dd85051a06351c66d8397254a23048d88aff131a26240c090cd218a06f48248503219210b427690c6931b058c0db81b529fe3e0c5eb4989a10a53fc8de8bd70766307a4c0c8270e55133626684c900e9224603895c690f70eec0e0469582ea1e12282c89110f5116e11a869482d71d1422d40c7824a14144c085c70926433c1ae83c7079a0f3c8ba915d228206f40df81b7075a529482d8fbb2116031c07380fb25fa01fc4a5816a930325ec2e340ad81d202b24bdc74704c20eac32881b72305)) (q (ReplayFast.packedGroup 6 0x21843fa86c088a722940b182610e8e114c3b38d03145e347c37782812876336c35986850896218c3c1861b118e55749528bd707221262229cea50ece340c68f865b17ae1a44170947905e61aac31f84d3075a239a192c67503e229146d68627059e2844305421b889648b4af041b982d605d40dc85bb25ca11643b581790dbe06843e58609043620bc2ab95568437202439d821b177e2edc5c68bd309ae1ed417795828437557446288c30fc21fd410d827d25722fd210dd2b9165506e60b5832508a60e3c0ba821b02f2130c22993610b7615040dc44538986086c0bc82610b76548420181b8864b05ac0ba85bb0e762294192838f2a3a556c3b38452864b098435a952110121d9c6818cdb17ae307c1ce955d06860bbc1d288c31a7e277c19289708d67340c68f86b319b51ece36f936f26c21e323c2c4590e8e0204130895e805320bc0ae83ad0052555a3a2c82f02ba0eb4aab938703361de2360d2b9183d1ad60ba8747105e05741d694e50053086401444e39a3e28bc3a380c102c6154c2258cdb28760dd4063c19f018d047e08f92e6817b1a4475080bc898720bc1338c7e81c7033c071445f8eb6230c4608eaf0d811176a43833e86cb113c310402988be117401441a1875220543ac81a10ab500a60cd802882d703041b2816b18e6314c377840926de130c1c287cb0b1e317c36f83a7056217dc4ca87410102138c5f388990aab0d0c18744e38dfe1cbc395834106a218fc187898b13020bb4479836e898731cc20486df0f96158426b86ef0e760e9c15885f709861bfc5f388992a99130e61c872b0c4e31ac4d18f9f212a2fa20b5c4e302d60d9469084090dbe341426b84c31141138e0b583650182499c36f87cb0ac20e9c2ae839709c633c467f958b02ca19fca70851591821d6a271c39724ce1b7c1d3855d0f9615844328d1b0bee562c1cb873f05e213f43e485550dfe1e020b5c365018205ac68284090dbe135c3e58561074e35042fb86f30e7e0bc441884c38e7e1b8c37f8c21072613f20b5c36502d611662c787cb24cd05ae1b2816b08124dbc1c280c10dbe0e9c67f8741010204542718c0706860ab45df94e508b2130a271c6df01821bfc31b872f0d6a2efa0b5d26706ca0f841b28741018202040b594e508b21024261c2e101021d04a7286910dbe0e9c31b82f309c61aea0b5c17301021d043b581790dbe1f2c9b783a70ac2135c3a287850d1e11640b5888104a6188c35586270962130c2fa851506c22fd23c2c4d70dde1cfc34d84fd11824a945ff474589ae1bbc37f86c9254a16ec3368bb68d93230434dc4d70d2919b6acf87808caf100415246378d220ecc1708f8311ce030c355958505e518c626d85370fd518b617885368aab3044603954302ca32acab345378e7e195a28dc1650d65144626d95ac88eb1184a88422f87660b84473822e87fb036423a43658182552c0bc83651a06351c63886ef0e76135c1cb83fd183e13f617b92b923a21fc21fecc7107120bc469c83fd08f22dcc40588ab2abd0d963d9954b02f213f43b38d0511960d9227ec73907124b242fa867109fa22ac39b87671a0a350426b899105e21bcc8ea44fd82e61d9c5ec88cb0cd9138e31f907689872f4460d862d1a6912160fe8d4488fb135c99140c1818214f2233c94d13cd0aa614782a90a6e1aea044c0b123ca265c99c847d01121222229cb73195a336c5eb87ff1a710f8e13395a485ff1a440f541cd8ed6146a0b9c8bf139d030629080c10df217140b9943711361f2ca3281cd0762158417f85bd0b8a0f8c6608cf118a6301c2258165239655a21f1c177188a317c5f382b10dee274a1c5c3951c8105ce06085bd0b8a148444d946507220ec41dc81cd02e60bfe5708ad315462ad454690af15f5073644d897109564f840138073258105ce05d8c53188a2f9c62f8c7105621bdc4ea40bb817633c468189d7180d02ee0bb8173017625b42ba895b183d05de0b984db02ca1534433928329fe53dc5c6417398222f2468d90af199503060b980c1160223e457086ef05fe1b7c8e3936f0f9605dc1f18609039a16542aa838b0d5210a640a875887c703045808ae10dde0bfc8e3817707c10e2e17f87cb0182471c2dd858f11c505de3e5874101024de455a83ab151a1a4417094e502ee228c35542ff89ba030617f87cb01820bfc1c586df146a05cc1f1936f0c1207348b443e387160bfc1f0c38526dd0e2e17f93790f960bfc0608d0509ae471c3a0809918e61cfc1c585bb0aae163c42a94e517b24ddc6a082f1278e276c405438b98e6158404c85c70b2a34844e6933d242a2f64433928329fd0bfe0608d050a420bfa1b2cc210726545a17fcd4711960bfc7c88d3a85ff135c45a8845022a13da097c78311723e42060c173123a03043a3812f0dbe4dbc3e593790c124b844a991c700e607342ca80b10b76155c2aa87e510aa555c17580370d5a4d041b58364839b163c40e878d0b8d04be0608173123a07348e3807305fe0e2c20281590a7e04640ae82eb025d0e2e0b980c1039a0bfc8e3891d0162479404483e1071e12421b4c4290c6e20f425e42ff923a165c2ce855706d20bfc03991c7109a511424543698b2e16ec4a9859d103a556c8e3852123ca008458d93e1101212ac1c5839106d21d6a1c5d17f06f906e63b381b886170e3c76d42ff871e) (q (ReplayFast.packedGroup 6 0x17dc26d8fb715fa086c43180b304a649fc24282cc814703040978b810146331c60686f12ad246cca6c40a397022214051412f818204bc66383970ed6344c39b8e2b071253644558d0116b904be34d80a382ca1a441cb88651956462c05191ed16a1030667c8cd10c16319c1cb92a5118246c4462927f0182305c5908b6905c20bcc41984e28183319c1c488ab10322da2015c5a50c1a16943b3816b02ca04bc0608cc9181e0bdc01540c182ca15d48ec9569018104be0b581650ece04bc664844b08be1cdc68883890bee1a0445592eb05e224bc5af412f8aea04bc8ac8783117221fc7c8817683eb1dbc6a74177871222ac194412f88b215d439b8ce90de63394178812f1f2105ae3b385a519f6334c0b58177183105ae32583b30d221cdc69683890d0234a4a168b6b04ae03e40fa862726e2329a063c0af0b4a031c0b58c87189a2e946338c5b09b61bbc1ce856f2ad505ae06380af0b4a05ac5f18d1719de34cc28d88672506540a0b5c16b02ca19546638bc50896184427d46558dde195434dc51b0f06231c1cb92a48cab3e345dc416b99f21bbc0b5460b8ed634ba271c627116634aa063c0af0b4a031c32a860b0d36138c2ba86ef09b61d8c6258ba3073a55aa34dc76318c919563b3865502ca15d48ec876f2a062f8232ac7670b4a192e3b78d30818f02bc2d280c70c1b1d9c305cc6918ba313c2ba91590f0622e47c88c7a818f16943b380c7178e332467d825b0aea05941ca864a818f182c30680c70aea05948ec9503134d1836306857502ca146c8ec878311723e44a818bdc8c1b285c5e7839509ae161c35881291a5a1bcc0e940c7818e3062305ccd31776540c0b2857523b115f61f680df8d220b8417986ab0c4e12c406f455d8ed6320a2aac3ed17d1074e39f82f1260504a6306863926ee204c3cd83510252074c2c181608a2b0fb462344e38ec6316222fc76f1a2911663b78cec851b3b2c39541778726561a0b5c3ab179904be4579265116a1ce426d85752985031e0b58bce818330646028c270aea04bc8ac40af815e1714057845901762b4c57080af156a05dc57d80c1018d05de057868d09c602ec0578aff08be0edc1dc8aa3151a32c494188bb0f3e02ec05784030b7a2be4562857115d903061db83b9123102ee0578459015e171405780bb018205dc62285bd0812317c629868d051a1bec1584177815e02ec0608177081113761708f832b66539419791e12a2105de28a85bd28ca226c36f87cb07720c1c2b0834102ee137460345158d1a138e37d8408851b1be422584db0dbe1cac146862719010a36146854a88bf4a2405740bb817602bc22cc3b1018d02ee05d8c7108b234fc05785bd1a3e059422f8c1f05ee17146818d1f09b61bcc29b86b288bf0edc063c89b081102ee05780bb0df21e7a05dc0af29a202bc22c80c70ede05e444d85c507220edc1dc80bb18a6317c2c38c4517ce117c4b995e089bb314c67f82ad177d117e15884691739116606080af0812226c31c85bd036e06ac1d883b708061ccc2cc85b910910e7e8e68d4483731bdc104839923b635120b5c39f2b0d031e2de80af82d6031c0578b0115c21bbc06084090dbe1f2c1d384d70ac22bec33f81b915da165422c8aa30d520bbc22f4459a6f229d436f88f9102a1bfc3958af90c4e27145468459103906e605780c1018e102436f83a715f617dc57084d702d62c04377873b0b7606845698aa30d521ee435b416b815e2ad40638b0101821dac0bc86df074e2bec580867f072e2b84377869b0a29031e26e80af818e05ac0dc80af1a0a28d427185550afa20742ae84088afb163c3e584088aab0e0c130881b0a820dfc69092d918420bb408a8dc50dee1552271c0c702d606e405780990e8e05d4204936f06ea257a146c5610f9506e60638d4703722dd433c8d0502d60a344da874b09c615f43058c208afb341469084db136a1bdc177857c89c726d46908d4716ea19e43a588af24ca136c0b1854c851b351c0ba828d116a138c305c2f907524932271c4d70e72308437b82ef08f234ea0dcc16b04c2031c6a38d05037234844da84e328f6308437b82ef0da5138e6828d2109b6351c0b1854d0f0622e44ee44538e9615fc4578655298d06e66a382610e7254844658c2109ae045437b92b906860bbc3f88fc10c8e1f22057c0c722d205ac0579379081102be063816b0372138c2cc8caf071e02bc22944e3995e05d4229cb751a8e0e3caf2951d116e2f643f0827c8373031c682816b195e06e469090291a8d06e66a382610d6a54845ec8c210dee0e64af288b513be1e9c0fe82091a8225c445240c782d6138c36080c7033720bc1d6955703362072063c1b9018e138c0b584530c151b060b581b9018e138c3b5817926de114c3a383750c1620bc4af460b8ed605e42aec7b30b8d138e93380c70372130e2ca87ca88b3555c36f87591c361f340fd947488a705ac06381b907061e1491f40c7837205ac4528453018e0e3ca8e854110121164201876716e634fc60f8bd7041222b2063c16308a606e4452816b01820e3c063874526c215743b38d03145e347c5eb828109b6557432d88c10ac2493c27140c7871e16643b38a2f018d114e0dc88a502d60984229947b101211642018767145e307c69f881d07362f5c46982092962230a22cc7671a06347c65684db0ff2) (ReplayFast.packedGroup 6 0x7d6057802b016a0eb44178747038f48940cad5b305c23e0ca72832f24265442067c3990d06478a05ac0970e7a00ac3b380b519922f1c2258689019e2d7c168825503f2342a067c2610aea033c7c88d0a819f22d445787f524ca071a05ac02b015e065405a857522b21e0c45c8f9103e902d62ba91590f0622e43a5864520523e44431927f0c36112c3868cb309964ddc05a8bdf080222cc6a28afd092e08c40678368816b1c342ba91590f0622e43a586451f22218c93f861b205235342258401116635149058497046202d41b441958aea2eec0ca8b5321de22dc3f0946b19c9065622c8575032a3e44672419584c2136c2ba88af117249943dd851509fa132c9bb8ce90bee1bcc2bf8c0528f6058c08a85092a5606541f2844324b913f6457926509b6324ca4d816328f613f228ac6490a95071ea5c92b902c651ec607410191721d2c32387d8812f00ac05780970b4a33e4668810109f60eb41338d330dde1a146528445038e305c1cd87b5118a230c30d89df0f4e07f43488499059a06d41be41c7a0d20e3c94883ad1c6d04062d28d3319f21bbc6688bcd073a557446189df0202305c1d287a71a5607f43b589711a5d04062d28d3319f22f341d482f9249a04043058d33179a0e7466886ff1336047408a81b1036a132c8f8833f1c1e4ddc0e3948682030be41d48d330dde0e7465289ef16d2460c3b58d2f133604046f1859b2a49142e2589376891b132c24645078d02126a13ecb31172609f45fd449b8802186c93f849b1a86351204bc739005602bc3b385a519a633ec3b78d310a0e132c9bb8d2d0bee1bcc26b80972a9e306204bc6530a0e132c9bb8d2d07520be49268163012e3e446944097822a132c45b88b5117249fc42287bb11662fa40ca862707ca025c99d93708a0f329c2c495e5116a211426b8e5117d113f66498c050b0e045433b82ef06863f0227dd225071e1d1205bc34d016d0d861b087f881471bc405144f796de194c242c52713390b2634b82c8871716bc057402b815e16bc0154361aa9209f20b7cf8b1a51037e08a9439072a0d0c33686ff183102de1a18c14805702bc2d880b7005602bc06f8c4f18ba135c2d28c690ade3efc430884502de0e8c642416fa86630fc2aa8c7a81bf02dc01580af01be05bc3b58c5882df02bc01580b701be05bc1b084e910c649fc1c5859109963dcc3128385051e574c356868b0c4e261a1c5c4e910c221142b784d907160e8e08a94ba871730f42aa8c7686c31dac625416f8b4a1dac63240df8dbe50cc06f816f188230d426c856f09f22f9437f800518a905bea1983610dbe1bbc26d816f0d0a13a42b7886310c255ac30d927f250e141c15884011166351457e87b7092e142c313832105561484258872b0d4a1bfc3488b8882df136c619856f0a2a1fe4430884517d1037e06f816f18a1037e1c585a518c250cc61b844526de135c377838507da161406f8b9b17d2210caae438b82de310a1b0c44b089230ca05bc0af0b6200ac05b80ae82d71dac66241278ed62d9a05bc16b0b4a049c1b080b71992345467d95cb0a5e15bca8a811510c221143fa84f70e22535a05bc4d7074602dc39f8d3105e20d3437492b50fe21f242fa8d2886c305ac2d2812706c2121405b850486c305ac2d2812705e20d8422f892086c31bbc0b2856f0c61049e36f9433048a15841b081271992144467d412786c2135c36f873f05e20e2c08a83fd194e1a4437d8d2d0bee1bcc728812686c313ec36f84fd0a2232541cb869126de0e1417082f30d56189c258836119e5144626c83fc89fb0bc465f8c8902ca22841cb86e3297d13ee26b86ef09f60e5c34a89b689f71a449b78397070a219417082f319161aac31384b106c23332271d5b307090ff6178816507fa54521c5ccd31926059445082f107161442242ccc509c632fa1fec8a107171b8c29b42458dbe0ff20b5c5a502d609145dd8bcf016f54540b2856f10c2219c3fa87bd250602da122c48509b215bc0b282f1071613a493282450a6e1b7c371878087170e5c1c54485977a2ed422fc3970dde1b24952424589b215bc0b282f10a6e1b94242416b8b4a096c12295cb02d650cc1d18689072a13ec27e43a399920e8c669416b88be05aca7986892b9613f667d839504b61cfc1788115278e50e4406880b069a486ca5e8d31111a34b222fc45f19250e8e67686e90a5d091612283a289f715bc4d54245a866164426591270ea61afc36383850c4a0a3cae986ad0d16523c21c93d30c86091496588dd0755138e372852e874716941d1856f0b0a146c64a43a38b4a0e8c12d84e31356146c64a93c7101a4b4467944e38746096c27d86ef09ae219427e876b09c513f636f873f0cda13f437f8bfc8a371bbc1d544fb997e53a464444e3999e53a4647448597861bbc178863088bf53cc669438b976621945da42e396a609f464941778bea46b20b5c25b1926329c64e816509b6112c1c540c78dde43ca015c0af0b5e00aa060c39d05c5028e3728c0a805702bc2d880af0b4a39dc063802b0146345c6778c871a66146c4339283018255a461840c1990e146c430816509b603046ac86e90c59047e8cf811f24c5030639b8d570de612e46a840a38182028c62d8c4d09b605ac5f6856f09f105ae62d86850aba0ecc348873705620e2463c88ab166a19d42b7812f8802))))) (q (q (q (ReplayFast.packedGroup 6 0xea47d241979a621ae40c8cfad0c7506365228641097e4ddc3478dad0bf2113c31082ea830f1a3c227874126de02044408dac82d712fc4a0868f0e8e098493082810f4a19441478dac8187020434787411cae526406195a105c218dc23a95aa825f321c5c382f104ae05941b3928b10d104b629b88688253019c454817b025a1c62071c5810ad234ca051c097025e00ac057838b06ae1f2c0718187014615bc26c874f0d8e05ac1b084cb0c4a0634094416b82d6136439d86ef0ed633842fa8f8b26ea323c0c88c008147136419485f50ade047c89386c7099618940c6821b0252028c5938b4f068e0bbc187411f823e065a0c3c5a5024e248417191270d8e132c312818d0436494405b81c70a0a4a9446187f5022a085c18a81f11825038e057802b012e0e2c09787cb0b4a0d5c0e781f908c6132c31293c9030e063410d8355291615bc8b6908322de3ee420d849501c507e622982a7290207e2153cb5f170a2d0c8948328839f0a9c0b781918436132c0c68624825f025c01580af0b4a0e2c1ab85610b2204bc0c881cf05c6047c1b0c2770ed6026e64c809b09b2045427c83610abe302ca878bc2823f136408f876b16b5047e7db8783118e2184943886309f2112c34286ef254a55743b58391163e2cbc1338691023e126c5bf42e3824e0a363b58ca31f1634920e7c19102de073c0fcd5cb11da578443088450fea0e8c77a8cbb2572026c1b08c2f0abe543c5f041cf88962d7c0fc8b84832306444908197039e1dac64741cf889221bc4318829039e1dac670419796722d3c5a2844903f106466768cd31992324c5a983f9022a026c60294bb0abe0be4423816324a21f841718bba825f025c3a680af0b22158401585a507160d5c3868609040a04bc39d83df03221a14225828d09d2218c43088670f0620a43fa87bd118e0da413b8c97032e234a13bc4e90f06231c43387bd10c21fd4431844b0d0a1cec9528197878e0f0408a92b5062a09dc0cb4369839e0da4683811511a60f1c96d436986d2045496d428d8896136427c854b10c6218493f8845022a11644ce8b3b164a2cfc29086ff0519116608a9177065106460c884d908b2322423c8ba9105e555c2218ecf0a961d6443092bf17e111e6377955d118a1f84a358c8c88b311647c58cc288b31124437886310ce20a43de81cf19be045433f836925b5064659c8b45169a0454377886f0cfe0da48798867073a0e6c3de8b1703222c9a1efc45908f232546508115042e10045f983a9102a0be43ac899b1d9e0474aab83df175511e622c8479090a125e7c58cf2890b116423c86ef13de3e2c10b8c13179620543ac8ecf2aad11e65aa8b65022a085c2008b290752205417c875913363b3c08e955716320f7e1ce902d07be105222ccc8b168e3e2c666412f8e1a05bc39e845308961164ae58479193a32dcaf08cb30d02218c33a8ec7025e2ec223cc09b022a3e2c2af81631a163e2caf0886106c21fd495c8c2725222f72097c3ad0d2204ba22cc44b16be24ec5a18b83022a5784200868110c621844ce861b24fe21142928529092e22cc6a29177096a08c497a445399262d4c7c58ce48323543c0c84369878e031a10bd2b9042e1ed20c6d4270a8637f2094c12904360e0405183912ad5062e058945512de55bc036806b0d5a1a2c3214187885a122422a920100da47920c0cf6f030e06340c08f34830f061c8354185830a0da40c581811f9d0da6a62901c830b41ac86081851fc5061e0c38f4486af49d40db92e482df2dac0b78ca6854f34c41fc8c1884db17dc34185a0838f16940804195979e0e6460c41938a722042051c6ef0145025e05785af012d04061ce839b171502d6104839905de0d0c4014097815e16c401580af012e02d408081c71a2e0eb441784fb09b6099c3a38cbd0ae61fe443387bd032a2e1c1c7837d01364d940b18f71078e064a0e3c0b5012e00ac08083ad105e1d1c05782a7038e2d741c790690e8a4d94606826d19350a9e1d682670a92136c1ab8573054e112c1b4838f06fa41a43a2816317f2154c8df87b486d348946f143578dde136c1d6873d054e112c34295e110c6218430d8499071e41a487f82ed08f213e461242a7875a20bc3a381c7071e2d44834874526ca300c648826d8736458a08fc2f9023d04a6265866304da04a210dc4cb163651ec3318129a6624e24ae94101816a025c2a480af0202345c5f1865319de57844318861108a49fc30d86890896136c39e85490252132c27b8be91ab24ddc6ab8d51125a10044598d450c02482c153821a825333bcaf08861108a32f45b791771aa1040605a80970a9202bc0808cc7178a0d5c1ce84d913f255ac27c8e2b0dca30340948d128203025c2b7810083eb1e0c463955c82031bbc04b84db016a00ac080838f06d25784ab588670f7a0e7427c83c7172207d42a043698dde2ee45a8955d0cb61dac462816319d6486c2a093611806033c67341f9822a1212080c6ef09b6098408095e12ad6219c3de885909f20f1c5c8947b03eb058c8af410184c21bbc26d873d1772557432d88c102c651ec601869319c502d601580b5075a099c04b85750ece07d41be838f02c641a487f82ed02022d7c60783432b2e342a080d0ff05da41a42ba873d09b607e48ac87831172040487786f7166107e626d857516a6301433c86f708a5) (ReplayFast.packedGroup 6 0x31494c84e280e7026c2d880bb03960284085812f023e1d0c039808708ce0f044684073813616c405d81cb0142042c097959300e6047a097c4a92189042e04d803728ca0d52050c09b0b6216f401b811f0e8634f40cf81a9034a06ac1989415014220d409780730216021e34688890d7e1b2c3a780872671042e41a868d11121b3c36686cb02164a640b5cf830709042e0859289282a0cc4112816b070a09f4188830507de190a0b5c74302d60a2c1418937110105ae35583050992190a039c68d00e504bea378597024a01fc8ae902706f64b7c8a4926a8143505469e8705066a0ce40f2871480ff0e242cb8125022a409a03cc06b103d01ce1c4838f249a086436c8301120d00de04d86f9286e047c2d880bb03961a3444d8201076206dc01b83891c5a01cc08e815702b2160c76d86a31dcd01ce346874309220a8c23f848727a23aaca7786ab0c824e1414282ea806f026c2d880bb0396226c0df86f90d1a08040de8925036e0ec408f9465080650dc2e284630e864dbc3e586df070a09c40409209006e0c1c395939f265e0d4c2098069055237bc78680730d4624e42e990f720e6255c7a740739bde09bc2018699010209c43e584630d560da40698481050e04547e58fdd1e2e3fac7ef8fe901f601fc0ec80a107aa1e5201bd20904e224942018463238e01cc4a984311c5e209c31f8729026e0aa4137846706920f2c01b86a311020a2c065847b0612436403c8669014104b609788d0823f026c08f85b10175047e04d85bd023d030e1a180c31802085c614411f8136171404d868d023e172409682010d7e16543a7412d825a072c2e4809b02d614f40b78891031a55442bd811d07cd06362e48594816f0d0c05b8beb05e2217c061416f813651941aa8773039642f48738343078202dc86a83b1036e2fac0b289bc82d751941aa87730b9217340b583430b2a43020b5cbf709663002096c12d023d04be1e28036825b1724261411f813616f404b87710ee6072c04d841f0b8a17242cc811f1a2604b444d411f8b92166408f812d87620e240d590ce823f226c9448d2f19d632e42358d5281c74cac0ad897881870d0c1a68c0a8137030c04d80970b4e026c04b80c3023e1dc469980e3197a06442b240e3823e030c04d80970ee234cc2e488a5025a038c097816b031904be67781912bc104b604d8389012e030c08f80e30ee234cc64384db025e0bc40b28411072250b4742411f8186026c04b85a70136025c3b8811e824f4ddc2179434823f030c04d80970396172445285bb11961d54677863b1082211441d886d0596176c2858d568187026c3b68096814707c433a827e8137030c05d80a31ee600ac2d2838b06ae026c0b7936f03f1026e06180bb01463dcc01585a507160d5c09687530ac2047c09381970ed6026c1534197892e3252093c28d04ee1dac153411f823e049a096c0c301464dba061c76d025a16b43b6812d018617240dc87cb26f2065c2ca41b9a6f22d7c18a8d11005206845e38c0f05a2095405ac6f50169062e0cf81ab039104b60e7818b037204b4061876d0b921654a7a853d038e1dcc6988be1170a09545488ced064a353a0e7c12d0eda072c2e4857b29ea14f410d418b825a030c3b681cb0b9205d42dd81cf0b1e53d429e81c705c61d340c5837729160d547b690bf2102060c41a901a86ef02641d483610ab6494c37187090ee633b410b8d5485c7150417141c78706071c171d48b06aa456a0e7c0c302ea04b43b681cb18de073c171433180b20cc2171c5c90af653d429e909321d64b3c41a8f87030640fa0e7c12d05c506e606185c9005206e42ca876d018604b40ae85c929ea14f408d81ce8373030c01485c906ca171a096c0c30eda17243e5812d0372165205ac683016909f6a55920e83731db4061812d26f217240cbc18d0b8d04b69bc87cb0b1e00a40d0863b108e212c3f087fb257209f206fc2ef068606e2061c76d025a16b43b6812d01be065c62e8cfb02ca327422482f10b920c540618d11178e0ddc3398d0a825b1db406f81970b9216543e5812c832f1db40cb85ad032e1db41d183fd0c76210442591c10ff64f1ca9c94d68747065c3b681cb0b9253d429e83a3070a433441a811520490ff63b98c8487471a44aa285570af6072c10dd0eb106a073e3b981ce832f037c3b685c90dbe0c54061819718ba32745e393c7022a2034a1c856706820d0c60786ff0e5a3ad46854197832e30fc158863b108e186c45385bb189d065e2dd81970c76148c42091c110764f1c1658bde832f0bc439f8bbb19d24f1c26b92a881bf0e8c3b680df0b5a33ec62e86df26de0e140c395cb07fa332206fc3a30eda037c096c773032e321206fc6df0f964dbc18a8561070a135c0c383df0a4604b4548821b01be2f3a1efc6912a8a0b841b443a38b1e1f2c171c76d0b9215ec08a94f50a7a0b8c81f439f990a0e545f0402982ea00a2061c69126de0c541c282f305c2030c31b863f20ee1aaa1b4c9ad0f950d8602e805b06b622a2165c6f305950d1e36d84d508021bcc9439233073d0ca694595dc831f172c2e88f4f031e3fba18ac68b0df50c3e81f90eb03123e1a171c797023613948dc42a799c23e2c647421b98d2148c548412d989e334c67486f30259085e200863b23fe470a096c56909b60bc40b2812c839f3bd42bd903e838f)) (q (ReplayFast.packedGroup 6 0x251c1124063804617042d580690b72018c112821f03d60e22031c02300d216e42d58063044a0a3c10f406380d20d5401182b9037e16e403c932f0b8216ac2db84ff1066089440b821f024a0e2402b8e4905f60a441d6836b05521a6403187250e3e1a748f583db079e0af2031c1391c921ab410d822d090609a41e7806280d301bc01185c30b6e16ac2e0809100d2067c0d481ab00da071491d86c70ea20e147c180bd02f205cc3b589cd069a41fa036c06f0046170c2d585b7012201a4a0a81ab034a06a40cf85c101fe04a410c806d03b203ec41a811b2ba205e43b68c2f1dea04ea094d415070a06143b9876d03f620d426040ffa4ea3e0c05e818480db0864198806d282a03ac9c082eb07c61a44928881d059a50d436786db2802147a048c6fd0dbe1cbc02b875080d3008c0378069038a02441c28751039a082a048c09100d2008c0e285c30b5617042db82e1017f102405ec7730eda0e7c0a14069804616ac2e1806902361e5c20487730eda072c07f40698122008c2d585b70b8601bc05f835700d2046c2338357017a0eb4512411b83ca1db4a45406980d257440bc876d0396522c07fcef51fc502f62e087411eb2070415b83810d8e1b3c36c92088123008c2db8edb01fe02f438581c5039a0e1491d832d05fa046c094921301220a5208dc11b025902f603780230b8616ac07f8edb0b8216dc05e81b7036a05941ab822082cb0e140c281830ee60e840a140bd80de008c2e185ab0b8216dc05f835704020eb405e40bf830a1dcc3b681cb29163214698816520d502f6133882f24a204ccaab80bd017e07e207fc0230b56170c03780ff038a0d5c9e4822184020eb4099420188121dcc3b681cb29162f845c282d1215504ce133929281ff008c76d85b700de1d041c280810512090407f8133039a0704992923a839b008c2e085ab0b6e170c1c883b30812050e3b9876d19da2f846428d31065221d207fc06f1db60e1414487410102008c2e185ab04820a442db8143036e03fc0e641439db60e14144829100de020401185c10b56170c3a0824102863d640de81cda52606143b981cb0742214a0c2c1cd02f1050e12081c107761a44179840b2b321aaa037c06f0046170c2d581b10a2606f428e8143071206144524143804601bc0d281b10b563d6411240e9a6fa0de2037c0230b5603a401185b70b82089c37e824b0b2e04940a180eb270201b40cf81ab0e661cbc10086a30c721b1c79f840f1d7649340108389128601ba0a1c0230b82089c12580e902860e3c02b82e905ce1ccc0b087310401050e2db81250b2e457411281b7078245d2074c0230b56008c11386fd0b6e165c09280e9033e06ac0a180570712061639786c72499050e8ae83cb228103a601185b7024a165c07481b7044103a601182270b82092c15c85b7024a165c37e870d0922061410f82fb1c92015c1c4838f051208dc399872f04821904363924d037a0584100814301d21cc2125cf5902364b8408e80250e6608040388639081d09061978dad05fe102a113c0230b862292112c8170921087e40b840483230644232421b8d5a1a9c34784d2842f175c0c488d484031bf4a17851e81f703ec10f41f98d765614ad441b9832e1c5c07dc3f3044d018e8598925209e43ac86f8fab20ea03ec0318423019a42b2039c5190a2e01ca0bec5d90bae05f4847405181ce0144a4c419783c65502034c11d023601a425d4143830a04e4724802309fe09940dc8197028507aeac981c1065e20740f541e5869a05e209dcfc5200a0c8480b4139827604e20eed1f5214608ac84b41d9a4a2099c16182c911c101be7bc806f2115073e3bc8488830709740c182948393000407ecddb09e23c0a001c30f01fa167c29a800307ad021e36d84e1010d071e099812b06a506e60dc803f209d06e67f890eb209e00bca2b8df511f5050e01184ff0792050a0cbc5d5207e05f484941438286036c8608ff121d242cc8758fab046e00bc2138196827304e44e4813f1f85065e01e941883230644793817f1fb106460c4817d1e79063e87390db09e23fb20c6c18d21ce108c86d418d884e108486e4183a4563df41614143863e23fc0a140c3818643320c0d351098105beaa982b50915050e0a190be828f21dc14a41438286051c7f7412f9e2204bc7d440a181424332097c1891f25047e8448f7703064092085d11904f2479a062c93f2195030e8d0908881834ebc71640bba10e408c0c18f74816f0e5c06040a1a04a06247bb409ba25645d41558fba810f02141bc817a80ff109c298407388660c0a036c06d2bbd01460738051267101be0c1902680cb165ca668f790306422a01bc5ed02aa483c3554023806e047c04d85bd0b8a16c405d81cb0142008c0db81b10f2e042c944812f00ca2224371806f022a3f8a037c34d018501969448705053e0cd4125946303ba09040328128804700dc04d85b10a7a028405d85c50b7a047c3a1810b00460e441d883b70ebe06fc3ae806f023a01c40348073070a0e2404082a924121d340c087730af602da039c1cb216a43343b985cb016d01be29e807f00de0e1404093dd00e602a4144840a80e7119c3b9818f016d01be0e58e2d1db63b9c151849127a24e2423b82848047042c050809b0b6202ec0e585c5251204bc0398f59023a046c0e0806f00d2008c00e829f0446) (q (ReplayFast.packedGroup 6 0x118c03694a50d460a741ed8007002600d41e3896a806b008c27f85ab00d2018c7ad819f036a000c03281c500f2509c0d8813906aa019c36f87470dfa1cac9d2805b050216dc3a8837323d61654231806d0d46529414e897f07b6001c00980cb0e1a06dc1a08035078e375c0c48f80806b109c959807e8027032c870818f097a20e441b92a725420b6c097803521c5001e0118065038a01a41aa86fd00ce1b7c3958063274a016c1408f5b033e000c03c94270ea225fc03683db036a1a8c3a3837323d606c427f8013042e004c06590e100de001c86d84f121cd001e87b85d3092a001c826406d8046018c0348065038a0d5400180670dbe1d4437e872b274a016c0b8828112fe1fbc1b98375036a06dc036406f937e04ba036c35502660242033c0630006008c03281c500d201e4a13819f1eb616ac2db838f010d0196031819f00d23d6c00180230b5616dc032838500ce1c9c0368751010d01b6034806500ce1ca40018063289a5214356406780060e140328063036e067c0348f5b004617042d585b700ce4dbc04340679d2e019ca13944d010a521402c80790fde1074160861d0d59019603181b5036e067c0348f5b0006008c2e085ab0b6e170c032835506c2263c50d921f070a509c427808d0b5101960018069004616dc0318e97261a067c7ad85ab0b8601941c280a108121db40c040659436509a031c0230b5601a4036806300ca07142dc807300ae01ba039c02300d2018c03285b9038a1bf403680030b5616dc03980e3071e101436f872b274a016c2ca8093103a52aa049c06d004601a403285b9038a16ac071812d00da008c034806300ca1d1c2dc81c50b5616dc001807301c610142e0838f0dfa1b7c3958251038e4e942ca805b037e0dac1d6836d0126253c3f78091862a1a649bf81e680e7008c03480650b72071403685ab00df038c151406580c601b401185ab0b6e01a41a0806f00ae1c9c3a8806480df01b400180230b56170c034806f070a0a8c08f81ab265620ac4e880ed0176174c937817280c7008c2d580691a7a018a032c12500c9018e011806900c601b403782a300060e12036c0230b5601a42df806f004616ac034806d00e6015c3938751044901ce011806d0dfa1c340378003279201a403981c501221b7c03c872b23ca02c412893a5003e118c3e581c7026e4c342b085eb090e070413483ad0486529401184ff124e036c05280bd031a0774a0c81151fdd02f61e780bd2022452c2789152817b453425e88390f564a9c091807f20a90296009817d031a07743c787ad112e270482640938dfa223c97186dc8123008c0378003071e16ac112407380da000c1f0806f00e501b601185ab00d20244031806c8123057c8e7835a80db000c1c28023000601bc2d584910bd6031420485d30185018e0e283548007008c2d585b700c6024437e80030e820d5c04086df26de024c02b872b0d3e008c2db800306ae0244031806901021bf436f87410126198c74b806d0f260a52001c06d0046024403181b5036206dc0cf80691eb616ac2db808701e60e2402b8373038a05c41308597024a385c7c180030516446402d8281014a1b143f783a7028d02963b285ab033e06d42db81250b2e14d401e81b71c2e06c409c86fd0e1a24a438f8f3f12620f1c86f90a11ea2032422d400381a624cc0dc8002810f165c49e406d8046024437e80630b6e01b43a0835701021b7c08494d480db018c0428091036a06c40db80691eb609c401185ab0b6e170c05281c504c2021c02b86eb264a0a442cb812510663e0c8d381e703be02f403687ee817b1d1c37e892900963cfc140871f017a0f14a3e40bd83be451c8979115232641747de9191019a0b72043c1c500f24c6c130816d010a1bf40d881b70b5616dc0749387010e042c36386d900b6057c447872b120e3cfc2cb869d039d02960488063036a06dc0cf8069004616ac2db85c329aa0e2408382b91f06165c09291751da2433c0b991bb0bae4612001c59f00060c841eb409180c606d40db8069004617042d585b70b860d540e28f83017d018e01185ab0b6e01a403181c5014a06a40d58091069e4cac415833101da03944b380bd0e82018436f8245106a015c2ca813127ba03c430b82c110421de41ec848a81e31b6c3f781970e0d02f607280ed07124eec08740a5804616dc03181c500de01cc04882450b564dbc02b85950e161b7c395806906a20d3c04087410c7e03fc0528045119e01d42668d6706de23dc14a40a5804602442d58063038a01bc039936f00ae03fc0c8870b0dbe1cac31f85b7048a170c2e085950ac201a41a8834f017a029403a898b01e102f62e98939099a1db405e40ff8122008c031870b038a01bc03986df0b564dbc02b872b0c7e16dc12285c30b8216542b08069014e1cd405e876d014902f650b89e30a2226a2052c995110e2802048c02300c607142e085ab0b6e170c20480bd076656cc10e8212811b02f40b94073804616ac1c4822480df16e40344063804616ac03480e300c501b6957895480c7008c2d585b700d2018c1ab8355048a16541aa86fd0dbe16ac9b780570e5609440e393a500f202041ab87410b82170c18a83df00e60eec119888f0382007c0468455014a0f6c3c9866f052a1a840b74063804616ac034806302563d6428981bd0a3a0d549d2872b0d8e) (ReplayFast.packedGroup 6 0x17bc003807100e60194509803b0bde048402180650bfe091c01d85fb1e9605e4585923500ce0ccc54993110eea082455340738026055c0068007010e00da009c037000e004c9878800802700dc003808b017600260778012800f00dc006865d0cce001c075814f241e067c6ce815525f2024c147827c800f00dc961800d0076000c038800100660f9400380c3011617bc090808500860022032c0850076000401983e500133d2c0bc8b0505ca020c2eb8f0508b63982003c00700121b2c04086d70d8625f41c2401388762042004c007010200dc04580650242003400180710cce1b642fd85ff00120e141c08893002600ec36586d118c6473c9768922802700ec00085fb1e961024585888b09e24bda004c00d006e022c032800701021b2c0398889013200ec2754007871e0034a018071006e4b0c006800305c208a4045806505ce09c409080e10086000401980070dc204dc0a9815f001217f418c80770f11001e058859d0b2e118c0098083000e375418c40138076004c721408b80e2397a043c6c30ea200eca469465114901c601b803b1da601c43518273001a483c5324037810e022c006865d006d021e006865d0d56021c045819f0125022e01d8ed8801b177c2ee800c80e7093401d86cb0dae1b6436886c325e24bb43ea400d8bc2003401d8e5f011601c408e400d801a1b0c3a880a5017a06dc8b592c300e6372c1e3825880e7197403940bd817a1b0c3a880810cce1b640de87a2817b1b0c36586d70db21b443ea86c30ea2020433386d9070a06fc1c040a58b220204a48916a801b178405e87a527f202f400680c10b62029404c40bd801a02f4511803b0196199c36c837f00d902f6006865d0bfe45ac123880100e71a9401d8206801b172400681b703621b2c32e8761013200ec36b86a5058a10cc28f809700fd003601d8073017a1724365865d0dae003435282c50866147c2d880970189032e2d880c580fe0262006c6650cce0032061c24d25fd02f63d2859b0b46156404c87e5014b00ec03fc76b0ece2c4201dc07f0076000c00083e5014a17842f389610179029603f8331007501fe01d80a5287e01fa049c6cb0da2024a052ce5f00fe00ec32e84df0d5501fe756803b00fe1b2c36183d10e5d024e0d481a5124501fe36586c30e5e00ec8b580eb0d961b0c0ad898080df0294000403b80de016c00b811901264c3c01d807f100101be04986cb0d8600ec39686a300de10fc03f8003261e20040ac8117018900ee049807f00de000c36586c302be1d44065803b018601bc2f180ca818723e43b8890c8143034c723407f812601fc03780570d961b0c05089630d461cb421d84cb2319028603f809300de015c00186cb0d861f2c061895301b61cb40af803b0141036e03f80c30f96024c00186a3014302842bc8362818701fc03780c30125034e1e68eb6818714e429d87cb000626bc05ec0bd0001024e32e86a70cd601ba03fc06f00ae1b2c361807f02b216e4061809280af14cc02b409392ea14fa03fc6cb0d86034c03f809301b501fe06986cb0d861cb406e80db018601fa06ec06f0186015c06d824f0db210fc33380dd01020e141c092ed01c61b2c368853f12a6054c49140e38102093c0d7882f05d5037600083e50cca0e3c147848b0b39036e10180d380de032c2f4805708764632065c06f0e52397a061c5dd00df01bca4f4043808604f425b406f8b7201ba04ac0951c86172c72340958ba224d2003c08300020f9431a80071baa1402037c09500de00041f286cb0d861cac35187dc814b13b42798dd8811b4e54752407f8ab200041f286652806165404087a5270a509a037c2af0d961b0c395916b00de000c03f80471c720234050d5650001023600083e50cca4e14413407f8d961b0c395806f011a02ba037c6cb0d861cbc03780c3014101be050800107ca177c05286cb0d861cac03787cb0d46094403f84ee814b1b2c361872f01420294061c1570962000c36585fb0d861cac31386a304a22174265881312061e2c47788eb11d21bcc2008445054902f647e83ed11d1029605084cb0bbe1f2c0524007800e0002050c6cb0d861cbc2f880a126de02f406140c5928a00041f28665091635d472a8ac703e229ba061c00107ca199424580bf8b4a166a05ec0bd02ae06bc050936f0d961b0c3959595268502f605080bb80023b342788dc6810b02142378e428087010c01e8da281634ec49db40a583923d5c6f140a18d861b2c397916b0e5609442f885a5014202041c28815105e01e417540a180020f94332805301b9025600083e51d4d024e351872c81230cbc257408d8d961b5c46640878c0e02042f5408582960524714407f8fae0e3a039c65d00a61aaa037c6cb0cba1b0c39585f10d46574c4c4406d8b9216ac01540698c2a27c2006c0690019019e0a6800d008e00041f286650cce262c033848b12b201a60dd809480cf13240dd89592841019614785ea80c7017c02e8a28806b078c07d402388ba0ce200fd58f0e9d007600f8015003a098c22b4013914a16d42968408800f10642118ef2800701a401185ab00ca07141aa80670dbe1d4402b802300ca0714034835500ce1f2c0118065038a01a41aa80670dbe1d1c03186fd0e564e9402d82810b6e16ac7ad819f000601e4a13875106e647ac4bf81b1027206d40db84ff0b2a)))) (q (q (ReplayFast.packedGroup 6 0x39c24486a5022a046c17387b103661cca08dd45107ea00849f941198e56064c3964115899619840848489021f017ca23410b8996198408484890be2042c00d94288217569c26581090be214ec29c898b0cc2123424483f500424e22084c4cb286601ca083c7671229040e57480b7162a2b6c42c8af481ff1a0c10487e881fb51ac48d921681f7170c05740f39f7e488432f406b8b22132cae98625291e1ab434593fd08720084321806b23c903c63a08f730b22574c061862481d717dc379847d1165031e06383451549031e1a2819914d902de9b994651502170c54486f715060bdc0598a8d0e7e171454385bd1516136c54785f525a62184aa340b3950a16c4059406f97de01ba034c06915d61ba458940b3952a2a5a037c0b700dd02162ee800c80df2e4c1c98ba6801b16c4002c00501d616442c6800315ee00340428ab30b5e01bc56840858b5e07141d4927501ea29cc56f8ad115861b7c18a86ff1c362bc439591b503f62bbc200932907da07c488b400d95ee16bc568800d156601be2d5845f15bd003655086f10e7603d418a85ab26f22bc456f8a7315de17dc26b9374800b16c400180eb0b22158400685ab00de0014042806909b216bc4f48984810b2ab45588abb22522ada002c06f0b5e1b7c9b783150b56136404280b30dfe0e14395872f0c7e0d441cb822f150a1a1c0028ac122662b22002c005018e2b8a059c4d911ba0e5cab58ac115ae19fc8794085862a4dbc5588aaf05621bbc342956b08022bf41c8839d016605ac542406f959e01bc58985ab15d644a4584406f8dbe03c2006c00301d616442c68561001a0ea493a806f010a021c43788630ace1dac0794085875249d40e286df062a10a437f832b09aa1cac31385af1d9e02fc542808514de2714563408583ea400a037c1c5075249d42c8858d0ac22b3c57595cb14fe01bc5898527161207c4428406f8b222b3c36f86ff01f5003607580030b22158403780fd010e03ac00185610b2203f4042800d0ed62a9a07ec73d26f20c5426c85ab11ba03f454d8a6f15922b1c2fb937481fb237407e886f10c6159c00681c3154900361cd82ef09b2003487940fd94da29c453c839b0cfe031a037c73d0b222b3c555806f09b21b7c9bc831501f629fc4968b090dc64dd2037c06f162503ee1da8b0881eb1dac57940f394f6070c58240f1862a2c3c26c873d10de21848eb8aab0dfe001458440ed95ce2a7c1a28ab081d7177c03940e38de6195a00ecaeb15562b742348b0e8003000400e405180020142044c0010111038600084dc81bb000438f40db80020a12056c0010159034e00083708197000415d40c580025262061c00119b103060008982817f0004aab40bd800247ba05dc00129c9023e000808e81630004a1d40a580024f42050c001064d02660008720812f00049c140958002494a049c00124310246000833c811b00048fc4073817e162c039808d15ea16c42c5876715ed02362d8807301222c540498abd072e13642b0807f26ee16bc0468b0c812701fc26c8b150ac24ddc2d78b0d15b61bb433f844b1f7e55ac4318391073a4d3c2d582670d22126c57440918ece01cc2d78add105a19c4584408d8dda55ac56d408ba1de29fa043c76b1595021637286f1154d020e33186a481031a44ae1407f870e01fc19b40778d6e234c56b40738b9216ac04b40718b92025a037c3f9155501a637286ef15cd019e1af80fa80cb15ec28640638ac6266201ac2b30069013e0bf931680770ba41b74037805e247a009c03108b50036327864c800f15b4a384001800e00041988012800f001c0068001009e004a006c00d006e0004009865d0d4a1a9c21d94150f51003600080370026003472240018076004c003800107ca018a01dc0130bca001c9ca80070076004c3328de3020601ba01dc03b006d018e2f38960807717940094037802620d400381c88027004caca801300b6017c01b803b0a8e01bc0314013800e00041f2806712c2019421d803700764e8c0008013034601c2009c069006e01c42e88003002501a603485d100e101a6003800107ca019c247803700ca01c44b08069144600ec2a28073000e13fc04182d31c3a38f42898e0280e700ec03282731db101a601d8001239e01a42798ddc80cf00dc0388073007610242bb806680e701c40328037000e00ec29e919b239e01a472580731e0246a42d9808c80e700ec2e7840880e3001c723808300ca00dc01d800107ca14f48cd91cf09fe01cc03a843b12c200dc01d8007239e01a478384091dfe00040388003088e0fb4259846d15aa02446c140738002001c0348f07084a00cc2fd85ff026e05640af81531bb63adc6ff80f50476129418b831d044639ea038c0030076000456583ed160901a601d8ebe80cf15ec223803b1595019600380370076025420440638f1600ec031804b0092011c00385fb1e0e39ec77b819d00d100de0039395006e178c01b8e5f0076197413986aa806f001c2f885a5006e16e42658de3014100de00380010996378c07e4007800e016c02f803b006e151c00380030f1600ec031804b008e17ec477890911fa240c31483fe808715643fe40378076001c02f85df0589004e01d87c0801b00ec9d34007806e4c3c006808b002620ac00385ed1001004e00386c30ea2000c01b808b0242010c01d8013001a) (q (ReplayFast.packedGroup 6 0xc55f405f81fe15ac1f6844900be098406a886310c21e0c42288b900fa15c404e8b1481ab21bc07f409d87063e3a018c101020e1814084884100622b3c03ec4d90ade2fa2018c1091082209408081070c0a07bc301803105e2017c138844909b215ac9408be901e613d423980d50856244c3c48baf2752027403e94ca82134d748e09265159e2dc432c8110820f041c32c810924ca2e84567811189b215bca9a4107820e042643892110fe20bc4af38ace820f47045b88ba1159d027e08a879080bf04042fa873d020e136408489cb138e2d0c61f867503e20bc412b83bf00be0444749827b04fe08e408780db013e044c3cc831319521f4c3fb87f102ce159c8e087c90c1e4d241f4877b0f220c8c150811482230bc40f8867509b2189c3ef87e110b61fd425c88b70c1e0c4c18686e309e60d0438790ef19763fd465e410f877e095c17881f10cea13646b9877d0f321f3c0858111021e09fc3ef87db10b61fd425c91c1061a0d9c9a4816906361e1c08a860f03b60fa43bb41158c260842087c3bf01b6027a085c25705e207c433a8ca910ae05a404f405f89b218cc21584250c5632ec02f8cb70ada0c5465e40db80f6113406d41099892000c53f410780062b3c53f81f1038617cc43c81630fc61feca35930b269e4a44555410188e203fe0018ace81e713642b583ed22ee051427a40db89b2095c1788ca906ce203440785670f0646ac279855081b329ec55380db1615034e1a1834d154d031e042875281771dcc07d402b80562e743b980ba8057031c2e4802a818f031c2e18ba6818f1dac05dc0c7173a2e8c05d876d174d031e2e485ab005700ac05b40bb817617145cb40bb817616c45ce40bb8b7a2e6c5cf820d172a551c430928728ca170c2018b9905aa0ac2049c0d9015d01d69e38aba80bf541c27a4045959a2b0c4168ac0802b01140494009802a002202ec01501a5016e00a898a80b300544134055802a204a028c0150e69012e00a87a0808b00543bc4043802a01d200cc77115d100560018014802f23149524015802a06ac00a839101e624343a0804b0032017400b804311be01143a8936f03ee1d4c47e86bf12120d0c02882ef016e153ca41890280a309741498299057e0142022c045122a005c079890d26de08f2022c05d0086016c0228359121225744818017002a0e4402c8edb05d623f41d78629018e2392022c0170089010e00b8043008b03cc9b7890c8087005411e83b71229005e00a8043076e245411e801500860edc48a804b0956240c37683b3016e005c1d588e48087005c472801501e6243446f804311ae0d0c02283bb113a01263a087cb0d2202ea022c01512ba0ee448182ad016d010e46f801711ca00546e1880d2506486c464804312ba0ee448180cf016d010e00a83910096245444e84ab11a6240a00bc01501e6243402583b1075a0ea41c18915016e237c46b82d104aa1dac05a80ff121100560228017002a010c02480550662564c0bd85bd113901560218049121216c40804043808a016c02c805d00be010c02a9592809303cc3e5890c808b03cc486805b00b2005402f804503ae179c2f0818b0b4a16ac8f288f511de23f422887cb11d244a44844045ab26058c0ba88f5020e15840848909008a226c48a4045821623ac34293970f06231c02286f10dde237c0e288ee808b0124022875b2aba0e6c46d8d9f11bd042608481008217012414d85c1016e196c477410992ba16c42e185c5120623e447788eb0de614ac4e9410781e624343e58909003e04063b5891481e703cc08340ff8956240a079c5b10ee223e2052c2f7132602948ef40eb89b2074a074c4d70bee0bdc39f8db71961039600180b681b70b4405a40d9a6a2267a05dc79d05e602ec170883305be10f445140c38bba0012059c68b01e1029e05785c3160210243e583150ac22bec37685b715da136405385c115a5029e27c956b15460e5c0e28ab4814b189c0d640a18082443a04ac101032901de130952080e715ac079406d879e51f2029c5610f96006c6f140478dea03fa00dc5ab0b62011c00d80530c7e1904265937728660ae403880730a761c74391872900da02543d88769022e029c185401d80ee0072039c4cb00da02543b48072812b005402c88df120623ac48a88ef23ca0e943ce80b680db113c3478dad014a036c9c440478212189200dc01b099650cc036804700e501b62f0801b00a618fc2658450808f1774312401b81b202cc02984cb0572011c2f8806d0b1616ac392805b00b2005c00d86ff0c7e190427380a1012a010cac9404781b2250402480170036011c05986ff00a6189c265937728660ae429993f525c250a419d945b05da0be474e94d501ca1774265948f0922030cae940e591de240c07588ea81b3014ca1984cb0166190407280730e4614cc07395d30dfe4fd4042948f07b6025406c8eda80e701cc2f840e5a86601cc3e340b380a618fc32087690bc2014c02d80b32ba603942658949291d02ce37f80530c7e190405987af0d3e50cca318003020e2432059c0530c7e190439187250ed201b602380491385014e26586610212122408795a709961984084848d01ce045437f81190d8e042ca1980530d4a1a4433e8663059e06ac074806d034a02cc005833f072a07f491887e7236221d208ac10b2b4e132c3308109091a) (ReplayFast.packedGroup 6 0x21bc002404b8ed601260028549009101160028549008a01260018030808b1dac001800500722c1425884cb098a00940398ad8807f1dac5824039810a1f2a019c7411ee61644035805d0c4900162d28005003b000c57b4005800a16940018aef003a2a841778343006629cc9bc80f4806703f425080b707da1a440788ac2803b1694001801d01e9001600180330ed6169457986df0b560c5400e8005003226345788aa101d202da019c0030b4a2aca017cb0b157617dc37680ea805b227c024402595961dac56740218122262200ec7cb0dbe1bfc2ee800d0e5d00163a780050ea21e741c24013897e25da007c733001b16bc042800d03aa00340ad82b9003616ac02c800f018a02ac3458021082a179c356804b07ee1102007c00d034a004c006815b00b216c43e585ab00e2014c00d801d049a015404181ab004a446437f947b0e560e24909800b001e069c1cb9174804b0034025932f0dfe1cac363833e803b16e4006815b00b21f2c00d86ad00aa092441f95510065004e0cf800d81321344009869d00360ae4062800d0b72554426285ab0d461f2c01985a50c8200741c48060803b098404682951d9e078406e4013813213442678051001a1f2c26285b900a6006c2d5802f0d4210d4009816300e216c42d281b7005a00cc1798103012a56f420b80448027014c04c84cf09a200bc126803900a2003401285b9098a16ac05386a1007e006c21a87cb00e216c42d281c10722004c05b81032b7a1d2c45b88af24fe22f400e40138d4209343e582b90e1a0b841d681fb015a0e34009403f8132006c3508435001a1f2c26282b9011e0b84019c38f09dd00be00685b9005e06d40dd80530006006c019803f21d613c402790de807f014c054805300361c342e4803f079e41ea01fc0f709e200fc8339157232a035c9f88e3d0a06466201fc42b079e415c8a786af27e2140c8a840339fe20f3c809402f8c4616e404c84d1099e0144006802f00da00fa017c05300361c340178033040a40e49f884aa80db026426884cf00a200343e585b900a616ac2e481b102a206f403885b10e9204d445881df020a0e0403790331f7a435c8469191028a02e201fc00d00a625940068053007e08e411a82312202118488f403f80a6003400d870d0b9200fc027800d00d902a61e79154807f04e4875892521663eac21580cd28321af49f883e6801f510c00780550d49004e01f910d231246147bc917d1f7604fc0648012814f12ac4b882b90b56134426784c500a2103415983dd012d014e2d28052814747741af89d9095502863b38ace80b7016c3534099801a17c203ec76d011101ee3b8808880d31dcc044405d81e2514403e404fa6a6554435640418daa0172002c5e9000900f62d880fa806f061c3d9402da32240cc278918e804b009479780e71c0201a482d4025a09e41140bf80a100823e6c012802d20c600dc13880a70c5d00de00480ef049a0bac051886a805b41148278f9b004a05fc03d80d1005a41942ea81f303a2118c23687bf20be4a8499993f120c100b6827904502fe01ec7cd8025007a0934016815f009e124c24a809920c23f2428780f727c210b40e0802707a6417c906846d052e00dc82987d10f3207fc3bd404f804a05fc06893e525421efc9f14025849a04dc0a4814120ca3f2400490630132013c231846d20be10dc01283f08133380424a90610a1e208c04c85428143413c1e69058808302a482290630142176402040a1849a380409b81490282233c83280c11f9101060f9846d20be1c6c020842720c901060bf80d1005a18bc0f981d104e2118c3e1919d20a6010405087c520ce08ac11f9050815341140bf80d1005a380400484a720ca052405386a30d42419c065842b03a2414c05087c2814f0024051c5d10bae419204cc0992215009601293c0813f16dc057408981f62c043b38088813b13ac0f64089814e2bfa03ec96f0152115401080e7051e45fc04b83f5091101a6147917f294a1a440444031961200c457b405f84b602da00cc06915d600642d88ae080330064558806915d6017c03e8ae700d2101c575407d80d22bac558807d00bf017c05b407d80d22bac386889f01d901a610787570ed61db45738ae101861f2a02fc68d28c62a7c1a182ad15ca0c542d880bb15cd00c6001803100be006c580856300fa01a4457809d1f222c5204ec01b1602158c55f936f070a061c1ef8add016e26c47df406980fa2afc018805f00362c042b184d90a9249948e08fb7278e2b7405b93e9013a0f842cb405f80fa2afc26c80310bea2c4c02f8a7f00d2574426580b30f3a2c3c05b86e7072a074a034cabf162a0bc433886d3105a01a42e08adc80bf2c4c489890f08c607c433a805f22f1027600d81870b2d01f604e800300fa49e204ec00300fa2c54018801b0ee22c0203ec0030062027418a8b0f0036029c36f936f013e2b7403e954708521bfc1d481c510c20d1c575409f86ca1e3204ec003162600c4ae88b13069a241407880b314fe01ac3488e7d03e23ffca5592730d3e442203ec4d90e7a029c5558b0f26da551a02fc0f90f0e095c17884d90bea1cf416b82d900be128490b83eb07d21fdc3f8810f0fc247043e481130146370c1b3810b01b6059c3cc87d3013e1dea02fc2d905ae03e433a83bd06964d24087880d07d650aa018c03100be))) (q (ReplayFast.packedGroup 6 0xe4c014402182f200843b783930059010e021876d0b25010e02a877117b20e64610402b82ea009600180128033001ca68401780ae00ac1ce8024802b00540444013803200140098017008500ce262879c803316c400bc089002a1be400b80b70026022401980430d1a1dc402485c5008200e42e18019215e00ec31c84ab0806049a024d4650087004c01ec0890ee21db40174017802e004c03d4017802602243b69437005d004e2d785ab0032006c0298013158e00dc56086710e9622bc93295e11586168c05040138b560064019803d0072111400985f50ce6005c05b80430b6200ba021c4450d0a0e5c95288c5294e010c3ce82f30962189c31c80e30075005e39f825b0d120e542d88873002e00ba01ec5b10ece16ac00c90290b4a2bda019c033011224443b3803c80671dc401e40078b62001a010c76f0065001e37c8007000600563b887730091001e38180ae80030b8400380011555001e13581b52521000600083ad2b650006170800110660012000c2e1062e09843a3800723c200540008294800f00bc43e924f0efe008405e8af70336058c00340219106201443e87f3161e1bd418b874701c20e4401081fd0f4d0086ac481e92615005658786f515ba1a0418b82e10d2209843a383ad02ba03844588015033607f48f0825f004218643138080800b001403f4057800a3a1202ac00529110146002924c809f0014092404d800a0df2025c005283501260028b10808f00146414045800a2bd2021c00514f901060028aa8807f0014574403d800a2af201dc005161900e60028ada806f00145664035800a165a019c005183d00be0028b14805b00146384029800a30b2012c005190d007e002838e80270014583401180f24cbc2694005800600142e18042800b0014008801314e1001600280890eda007c01f8044803f00cc0098ae70b8600e2009c0130722001404484ff0ee60f1c1e08025013a4a243468b0b27ce007c553839906aa02dc05f92990b8a3d740cf8ad9080242ea012c00501121db400983910052226c018401f95760e4c5534013800a0224014801f122e00a400f8013000a022444d8024803f00140448773006a00bc26d80050112004c04e801106ba1a3400f93e70ac217140164035805e0d7401a402f800a00bc044804d005e001404480131136012a017c0050112004c017801f0f960272017c02f007601042b084db000a02240b1854d10c61db41ba801309fe00dc34880bf088600f444d9289161617142838ad8807b001401487410b8e02c42ca4037a43600440148005016e011c53f8b130b8e095418a8037161e00f456740478022226c94484ad14f62c2c0678aa6808300ec017801309fe004410c80410702094c13380b7008e226c94484ad01b1011e002808909fe00a42e38595006e0272020c029000a1b3c02088890b8d00ee0028089002651bc9b7809c8027013c014801315ee0014044803b004a0b3c01483b9016e0c5457883b1076e2acc13a8aa0807700a40088a7300662bcc1dc80b704aa0b4418a830515e2189c02383b7154100ce0028068802700cc01c80330026004453f80b705a2095418a8b0f006a02d41d48aaa806b4dbc0088384802700440198a7f000a022401a8b13075a2afc1d98aab0dee370c405880f250e1e0c2b28acf048a1584af091c315ba0fec9828012806b0eb41d982f480670ec426d85c5076e0014008808900520e14017936f00ca00b655d8aa714f62b6412b927b25163eda008c005000602243b68003005200b400280490b8e00b40148af700922bac002808900224de455f8315030e0bc45878acf0de617dc890402d80061714008889b072200b405b83150d1a0014024937900320224014946500662acc5508af106860292019c73d09b600cc17893c71016203ca9987832a8e2b5a019c2b113662a62008c029000600440178af280230014001808900220124017803515ce2b2c55d856510ce4a0c9e380b700660ee40088741113e4a24070403580520014008935e806700140194011800600bc0148af300a22b64225804f16260124573800501120194049853d2a8e018c4ce886107ca043494382cb16161c04444803b00220edc0d581bd006a0d540b04051809e1714589404f800a01f2025c76d157d000600080b1098e02aa024c5c3009100ce00180328093000c021c043008b00a40184043800a000c03e402980861db40144043800a027a014c005013e000c2de8029157e1cfc2dd8045159e15dc56e8445096600bc589936f062a0e145878b090d0219cc0bb857d00bd00a600185bd00522aac0d080428053000c2de802914fe4de41fc8b128053000c01480b704aa0b4400185bd07f202d45898315161d011600185bd0b1e1f2c021c02f162500d634580430c7a016a013c2b912e212ac31c9377006a019c30f8733093a009c02b93e0807f0b1c13883e0807b19ec1364039800a00ce04e8088805f0014ae840258ee62bca005c5c9007900162d88049008a00e40028025224e000c0258033120a002c1cb80b30f3a00bc05b4033807200cc012c0c7004a0e1401c8049008a001401f84490006012c55d8b050f3a02dc03a95b9101900fe02480390006021a012c039007e000c012403f8006012401c803f000a15ac26c838300720fb4027886310c2159c42291ab1f3e13d43898a7a809f) (q (ReplayFast.packedGroup 4 0x1694002c001002a0014163802e800b00142d7807c800b00040228005007201f42d5803f0dde136cab58391002d001600a8053009500063b38005000216ac03d40058026007c002800b0b7a001c1d882c7009e00d49c391750012496417c801b20d2067c0da81b1219e026c19c80230786085450d82eb228100261aa80d322b9001600f8a7f00f6001400c8b09116a1fd445b87e1002651ac0f8801b292900060098015058e000405b8aeb0e7200249ef87711556022400e8b0f10664ddc4b88639098a028c007400980260054163873900122aac03b80308013004c00a82c7000202dc57582610e8e0c5c00e8b0f10664ddc31c8403004e002404b800d093e004200ec0df13662b7426d85bb15ed00160298004802b000c00a800b0009006e83480e48033022c01740178032005c3b3839b073a000c00980b72522010200bc017004216c4001801b005e2b3c2d284a30039005e01080191136005c012826700060224026876d0001005e00c80211136010c00b82f900a100660158163000600640108025007a006c014801d005e105c56740298036014c2d5876707360e74022803f006e010405b87eb08920be439b90ff04ce1a44431803b0a0e007c0198038802f005c3b88172804300640018004803316c400c9465113600843b98771008e) (ReplayFast.packedGroup 0 0x18013000200142de802f00fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37242 : (runProg 6 (evenMask 217) (s37242,get4 s37242 0) p37242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  intro h26 h30 h32 h42 h64 h78 h79 h90 h96 h106 h111 h114 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37242 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7091,(R u1 Z5 1)⟩,⟨Z922,Z4624,Z922,Z922⟩,⟨Z1782,Z5461,Z1782,Z1782⟩,⟨Z2572,Z6220,Z2572,Z2572⟩⟩,⟨⟨(R u1 Z188 1),Z3789,Z7348,(R u1 Z188 1)⟩,⟨(R Z1102 u30 30),(R Z4769 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1961,Z5580,Z1961,Z1961⟩,⟨(R u53 Z2818 53),Z6450,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4030 u78 78),Z7508,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z4888 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2193,Z5799,Z2193,Z2193⟩,⟨(R u121 Z3036 121),Z6666,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z656,Z4373,(R Z7750 u30 30),Z656⟩,⟨Z1499,Z5185,Z1499,Z1499⟩,⟨Z2364,Z6010,Z2364,Z2364⟩,⟨Z3333,Z6851,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7129 u30 30),(R u65 Z30 65)⟩,⟨Z966,Z4654,Z966,Z966⟩,⟨(R u4 Z1831 4),Z5493,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,Z6298,Z2660,Z2660⟩⟩,⟨⟨Z251,Z3841,Z7407,Z251⟩,⟨Z1134,(R Z4805 u78 78),Z1134,Z1134⟩,⟨Z2007,Z5682,Z2007,Z2007⟩,⟨(R u120 Z2895 120),Z6500,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z514 u15 15),Z4154,(R Z7578 u30 30),(R Z514 u15 15)⟩,⟨Z1358,Z5071,Z1358,Z1358⟩,⟨Z2242,Z5822,Z2242,Z2242⟩,⟨Z3088,Z6739,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z736 79),Z4413,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1566,Z5230,Z1566,Z1566⟩,⟨(R u111 Z2429 111),Z6070,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3386,Z6934,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3707,Z7168,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4685 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,Z5533,Z1865,Z1865⟩,⟨(R u120 Z2710 120),Z6328,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u79 Z321 79),Z3882,Z7440,(R u79 Z321 79)⟩,⟨Z1172,(R Z4838 u78 78),Z1172,Z1172⟩,⟨Z2061,Z5718,Z2061,Z2061⟩,⟨(R u121 Z2931 121),(R Z6536 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4200,(R Z7648 u30 30),(R u4 Z557 4)⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨(R Z2291 u106 106),Z5846,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6779,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4502,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5280,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6126,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3470,Z7027,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,Z7274,(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),Z4725,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1919,(R Z5560 u114 114),Z1919,Z1919⟩,⟨(R u117 Z2744 117),Z6382,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3993 u78 78),Z7468,(R u68 Z366 68)⟩,⟨(R u120 Z1212 120),(R Z4869 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2125 121),(R Z5740 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),Z6594,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨Z595,Z4328,Z7698,Z595⟩,⟨(R Z1469 u30 30),Z5165,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,Z5962,Z2348,Z2348⟩,⟨(R Z3259 u128 128),Z6818,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4550,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5311,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2484 111),Z6174,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3531,Z7070,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z7103,(R u1 Z15 1)⟩,⟨Z935,Z4629,Z935,Z935⟩,⟨Z1805,Z5476,Z1805,Z1805⟩,⟨(R Z2581 u58 58),Z6249,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R Z7357 u30 30),(R u65 Z208 65)⟩,⟨Z1110,(R Z4775 u78 78),Z1110,Z1110⟩,⟨(R Z1971 u118 118),Z5654,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u53 Z2822 53),Z6460,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4040 u78 78),Z7520,(R u65 Z431 65)⟩,⟨(R u26 Z1302 26),(R (R Z4893 u78 78) u114 114),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2212 u47 47),(R Z5804 u114 114),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3040 121),Z6716,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z663,Z4389,(R Z7764 u30 30),Z663⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5208,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2368,Z6034,Z2368,Z2368⟩,⟨Z3351,Z6879,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z7135 u30 30),(R u65 Z34 65)⟩,⟨Z970,Z4663,Z970,Z970⟩,⟨(R u4 Z1837 4),Z5500,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z6306,Z2668,Z2668⟩⟩,⟨⟨(R Z275 u78 78),Z3863,Z7419,(R Z275 u78 78)⟩,⟨Z1143,(R Z4811 u78 78),Z1143,Z1143⟩,⟨(R u111 Z2014 111),Z5688,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u120 (R Z2908 u118 118) 120),Z6508,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4165 u114 114),(R Z7589 u30 30),(R u79 Z525 79)⟩,⟨Z1370,Z5094,Z1370,Z1370⟩,⟨(R u42 Z2246 42),(R Z5827 u114 114),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3098,Z6744,Z3098,Z3098⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4420,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u79 Z1591 79),Z5247,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u111 Z2433 111),Z6084,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3424,Z6941,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3713,(R Z7192 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4690 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z5537,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z6336,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,(R Z7446 u30 30),(R u4 Z335 4)⟩,⟨Z1179,(R Z4844 u78 78),Z1179,Z1179⟩,⟨(R u120 Z2068 120),Z5724,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2935 121),(R Z6546 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4228,Z7660,(R u4 Z564 4)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5141,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2295,(R Z5854 u114 114),Z2295,Z2295⟩,⟨Z3158,Z6784,Z3158,Z3158⟩⟩,⟨⟨Z773,Z4510,Z773,Z773⟩,⟨(R u32 Z1623 32),Z5285,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2454,(R Z6132 u30 30),Z2454,Z2454⟩,⟨Z3481,Z7049,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3756,Z7295,(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),Z4730,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1931,Z5565,Z1931,Z1931⟩,⟨(R u117 Z2749 117),(R Z6410 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4004 u78 78),Z7475,(R u68 Z373 68)⟩,⟨(R u120 Z1224 120),(R Z4874 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u42 Z2138 42),Z5746,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z3002 57),Z6610,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z619,Z4342,Z7708,Z619⟩,⟨Z1473,Z5170,Z1473,Z1473⟩,⟨Z2352,Z5974,Z2352,Z2352⟩,⟨(R u64 Z3270 64),Z6830,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z864,Z4594,Z864,Z864⟩,⟨(R u42 Z1720 42),Z5426,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2491,Z6186,Z2491,Z2491⟩,⟨Z3539,Z7074,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7112,(R u65 Z22 65)⟩,⟨Z942,Z4642,Z942,Z942⟩,⟨Z1815,Z5481,Z1815,Z1815⟩,⟨Z2613,Z6258,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z218 65),Z3809,Z7384,(R u65 Z218 65)⟩,⟨Z1119,(R Z4779 u78 78),Z1119,Z1119⟩,⟨(R Z1976 u118 118),Z5661,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6478,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u42 (R u26 Z450 26) 42),(R Z4046 u78 78),Z7533,(R u42 (R u26 Z450 26) 42)⟩,⟨(R (R u26 Z1312 26) u58 58),(R Z4901 u78 78),(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨(R u111 Z2221 111),Z5810,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3062,Z6726,Z3062,Z3062⟩⟩,⟨⟨(R Z675 u30 30),Z4394,Z7787,(R Z675 u30 30)⟩,⟨Z1553,Z5220,Z1553,Z1553⟩,⟨Z2388,Z6046,Z2388,Z2388⟩,⟨Z3357,Z6893,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3683,Z7140,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z4670,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z5508,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2675,Z6314,Z2675,Z2675⟩⟩,⟨⟨(R Z280 u78 78),Z3874,Z7428,(R Z280 u78 78)⟩,⟨Z1154,(R Z4817 u78 78),Z1154,Z1154⟩,⟨Z2030,(R Z5696 u114 114),Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z6514,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z535,Z4177,Z7605,Z535⟩,⟨Z1375,Z5101,Z1375,Z1375⟩,⟨Z2267,Z5836,Z2267,Z2267⟩,⟨Z3102,Z6764,Z3102,Z3102⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4482,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u79 Z1595 79),Z5257,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6102,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3430,Z6974,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3719,Z7211,(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),Z4701,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z5551,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),Z6359,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3966,(R Z7451 u30 30),(R u4 Z345 4)⟩,⟨(R u32 Z1184 32),(R Z4851 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u120 Z2076 120),Z5730,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2939 121),(R Z6554 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4245,Z7669,(R u68 Z580 68)⟩,⟨Z1430,Z5146,Z1430,Z1430⟩,⟨Z2320,(R Z5862 u114 114),Z2320,Z2320⟩,⟨(R (R Z3206 u118 118) u128 128),Z6789,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R Z780 u15 15),Z4526,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5292 u114 114),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u64 Z2470 64),Z6142,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3500,(R Z7058 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3775,Z7301,(R u68 Z172 68)⟩,⟨Z1076,(R Z4759 u78 78),Z1076,Z1076⟩,⟨Z1942,Z5570,Z1942,Z1942⟩,⟨(R u53 Z2758 53),Z6418,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z384,(R Z4017 u78 78),Z7490,Z384⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4878 u78 78),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u42 Z2151 42),Z5789,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3012 57),Z6630,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4350,Z7723,(R u79 Z639 79)⟩,⟨Z1478,Z5175,Z1478,Z1478⟩,⟨Z2356,Z5986,Z2356,Z2356⟩,⟨(R u64 (R u32 Z3280 32) 64),(R Z6839 u30 30),(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨(R u26 Z882 26),Z4604,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1760 u106 106),Z5443,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2506 u128 128),Z6202,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3563,Z7078,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,Z7120,(R u65 Z26 65)⟩,⟨Z956,(R Z4650 u114 114),Z956,Z956⟩,⟨(R u4 Z1822 4),Z5487,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z6278,Z2635,Z2635⟩⟩,⟨⟨Z244,Z3835,Z7400,Z244⟩,⟨(R Z1127 u118 118),(R Z4799 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2001 u47 47),Z5677,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2847 117),(R Z6494 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4130,Z7544,(R (R Z490 u90 90) u106 106)⟩,⟨Z1347,Z5065,Z1347,Z1347⟩,⟨(R u111 Z2232 111),(R Z5817 u114 114),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3072,Z6734,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z732 79),(R Z4398 u114 114),Z7828,(R u79 Z732 79)⟩,⟨(R u32 Z1558 32),Z5226,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2398 u78 78),Z6058,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3375,Z6904,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,Z7148,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R Z4674 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z5525,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2697 120),Z6320,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z303 u15 15),Z3878,Z7436,(R Z303 u15 15)⟩,⟨Z1160,(R Z4821 u78 78),Z1160,Z1160⟩,⟨(R Z2054 u56 56),Z5705,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2927 57),Z6519,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4186,Z7635,(R u4 Z548 4)⟩,⟨Z1390,Z5127,Z1390,Z1390⟩,⟨Z2285,(R Z5841 u114 114),Z2285,Z2285⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6770,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4490 u114 114),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u79 Z1599 79),Z5266,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 Z2441 111),Z6114,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3455,Z6988,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,Z7244,(R u68 Z160 68)⟩,⟨(R u53 Z1036 53),Z4706,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1911 117),Z5556,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),Z6366,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3982 u78 78),Z7461,(R u4 Z352 4)⟩,⟨(R u32 Z1196 32),(R Z4856 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5735,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2943 121),Z6578,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4252,(R Z7689 u30 30),(R u68 Z587 68)⟩,⟨(R Z1445 u96 96),Z5160,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u111 Z2325 111),Z5872,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u64 Z3218 64),Z6800,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4542,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5297,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2474 64),Z6150,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3512,Z7063,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3783,Z7334,(R u1 Z176 1)⟩,⟨(R Z1097 u30 30),(R Z4763 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1954,(R Z5575 u114 114),Z1954,Z1954⟩,⟨(R u53 Z2762 53),Z6430,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4024 u78 78),Z7499,(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),(R (R Z4883 u78 78) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u42 Z2160 42) u58 58),Z5794,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z3026 121),Z6646,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z645,Z4362,(R Z7741 u30 30),Z645⟩,⟨Z1495,(R Z5180 u114 114),Z1495,Z1495⟩,⟨(R u42 Z2360 42),Z5996,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3319,(R Z6844 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4616,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5452,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6212,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3569,(R Z7085 u30 30),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3577,Z7093,(R u1 Z12 1)⟩,⟨Z924,(R Z4625 u114 114),Z924,Z924⟩,⟨Z1787,Z5462,Z1787,Z1787⟩,⟨Z2573,Z6226,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z202 65),Z3792,Z7349,(R u65 Z202 65)⟩,⟨Z1104,(R Z4770 u78 78),Z1104,Z1104⟩,⟨Z1963,Z5584,Z1963,Z1963⟩,⟨(R u53 Z2819 53),(R Z6454 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4032 u78 78),(R Z7512 u30 30),(R u65 Z422 65)⟩,⟨(R Z1282 u90 90),(R (R Z4889 u78 78) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2198,Z5800,Z2198,Z2198⟩,⟨(R u121 Z3037 121),Z6674,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z657,Z4374,(R Z7754 u30 30),Z657⟩,⟨Z1535,Z5186,Z1535,Z1535⟩,⟨(R u42 Z2365 42),Z6014,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3337,Z6852,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7131 u30 30),(R u65 Z31 65)⟩,⟨Z967,Z4656,Z967,Z967⟩,⟨(R u4 Z1833 4),(R Z5494 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,Z6300,Z2661,Z2661⟩⟩,⟨⟨Z254,Z3854,Z7411,Z254⟩,⟨Z1135,(R Z4806 u78 78),Z1135,Z1135⟩,⟨(R u111 Z2008 111),Z5684,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u120 Z2904 120),Z6502,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z515 u15 15),Z4157,Z7579,(R Z515 u15 15)⟩,⟨Z1359,Z5072,Z1359,Z1359⟩,⟨(R u42 Z2243 42),(R Z5823 u114 114),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3092,Z6740,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z737 79),Z4414,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1568,Z5232,Z1568,Z1568⟩,⟨(R u111 Z2430 111),Z6074,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3388,Z6935,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3708,Z7173,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4686 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5534,Z1871,Z1871⟩,⟨(R Z2716 u114 114),Z6330,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u79 Z327 79),Z3883,Z7442,(R u79 Z327 79)⟩,⟨Z1176,(R Z4841 u78 78),Z1176,Z1176⟩,⟨(R u120 Z2062 120),(R Z5719 u114 114),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2932 121),(R Z6538 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4206,Z7652,(R u4 Z560 4)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5137,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R Z2292 u106 106),Z5850,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6781,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,Z4505,Z758,Z758⟩,⟨(R u32 Z1614 32),Z5282,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6128,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3471,Z7038,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,Z7279,(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),Z4726,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,Z5561,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z6394,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3994 u78 78),Z7469,(R u68 Z367 68)⟩,⟨(R u120 Z1215 120),(R (R Z4870 u78 78) u114 114),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2126 121),(R Z5741 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2999,Z6602,Z2999,Z2999⟩⟩,⟨⟨Z599,Z4334,Z7700,Z599⟩,⟨(R Z1470 u30 30),(R Z5166 u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u42 Z2349 42),Z5966,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u64 Z3265 64),Z6820,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4552,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5312,Z1706,Z1706⟩,⟨(R u111 Z2485 111),Z6176,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3534,Z7071,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7107,(R u1 Z18 1)⟩,⟨Z938,Z4637,Z938,Z938⟩,⟨Z1808,Z5478,Z1808,Z1808⟩,⟨(R Z2582 u58 58),Z6250,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R Z7358 u30 30),(R u65 Z212 65)⟩,⟨Z1113,(R Z4776 u78 78),Z1113,Z1113⟩,⟨(R Z1973 u118 118),Z5655,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6462,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z436,(R Z4042 u78 78),(R Z7522 u30 30),Z436⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z4895 u78 78),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R Z2215 u47 47),(R Z5806 u114 114),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3041 121),Z6719,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z665,Z4390,Z7770,Z665⟩,⟨(R (R Z1550 u78 78) u96 96),Z5214,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2376,Z6036,Z2376,Z2376⟩,⟨Z3352,Z6886,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z7137,Z35⟩,⟨(R u4 Z973 4),Z4664,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z5502,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2669,Z6308,Z2669,Z2669⟩⟩,⟨⟨(R Z276 u78 78),Z3866,Z7423,(R Z276 u78 78)⟩,⟨Z1146,(R Z4812 u78 78),Z1146,Z1146⟩,⟨(R u111 Z2021 111),Z5690,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R (R u120 (R Z2909 u118 118) 120) u128 128),Z6510,(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4166 u114 114),(R Z7593 u30 30),(R u79 Z526 79)⟩,⟨Z1372,Z5095,Z1372,Z1372⟩,⟨Z2248,Z5830,Z2248,Z2248⟩,⟨(R Z3099 u128 128),Z6746,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4470,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1592,Z5250,Z1592,Z1592⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6086,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3425,Z6942,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3715,Z7196,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4692 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),Z5539,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),Z6342,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3890,(R Z7447 u30 30),(R u4 Z339 4)⟩,⟨Z1180,(R Z4846 u78 78),Z1180,Z1180⟩,⟨(R u120 Z2070 120),Z5725,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2936 121),(R Z6548 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4230 u114 114),Z7661,(R u4 Z566 4)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5142 u114 114),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R Z2316 u47 47),(R Z5855 u114 114),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R Z3183 u30 30) u58 58),Z6785,(R (R Z3183 u30 30) u58 58),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨(R u32 Z774 32),Z4511,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5286 u114 114),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u64 Z2466 64),Z6134,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3486,Z7053,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3758,Z7296,(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),Z4732,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1933,(R Z5566 u114 114),Z1933,Z1933⟩,⟨(R u117 Z2750 117),(R Z6412 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4008 u78 78),Z7479,(R u68 Z377 68)⟩,⟨(R Z1229 u96 96),(R Z4875 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u42 Z2141 42),Z5750,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z3003 57),Z6612,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4344,Z7713,(R Z620 u15 15)⟩,⟨Z1474,Z5171,Z1474,Z1474⟩,⟨(R u42 Z2353 42),Z5978,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6831,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨(R u26 Z873 26),(R Z4598 u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u42 Z1726 42),Z5428,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2493,Z6190,Z2493,Z2493⟩,⟨Z3540,Z7075,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7114,(R u65 Z23 65)⟩,⟨Z948,Z4644,Z948,Z948⟩,⟨Z1816,(R Z5482 u114 114),Z1816,Z1816⟩,⟨Z2622,Z6262,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z219 65),Z3823,Z7388,(R u65 Z219 65)⟩,⟨(R Z1124 u118 118),(R Z4781 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1977,Z5662,Z1977,Z1977⟩,⟨(R u117 Z2843 117),Z6480,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u42 (R u26 Z456 26) 42),(R Z4047 u78 78),Z7534,(R u42 (R u26 Z456 26) 42)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z4902 u78 78),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u111 Z2222 111),Z5814,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 Z3069 64),Z6727,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z676 u30 30),Z4395,Z7792,(R Z676 u30 30)⟩,⟨(R u32 Z1554 32),Z5221,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2395 u106 106),Z6050,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3359,Z6896,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,Z7141,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z4671,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z5521,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2680,Z6316,Z2680,Z2680⟩⟩,⟨⟨Z281,Z3875,Z7430,Z281⟩,⟨Z1156,(R Z4818 u78 78),Z1156,Z1156⟩,⟨Z2032,(R Z5697 u114 114),Z2032,Z2032⟩,⟨(R u57 Z2921 57),Z6515,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4178,Z7619,(R u79 Z538 79)⟩,⟨Z1384,(R Z5109 u114 114),Z1384,Z1384⟩,⟨Z2274,Z5837,Z2274,Z2274⟩,⟨(R Z3103 u128 128),Z6767,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u79 Z745 79),Z4486,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1596 79),Z5259,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u111 Z2438 111),Z6106,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3443,Z6976,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3721,Z7223,(R u4 Z154 4)⟩,⟨Z1023,Z4702,Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z5552,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2729 53),Z6360,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3967,Z7453,(R u4 Z346 4)⟩,⟨(R u32 Z1187 32),(R Z4852 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2078,Z5731,Z2078,Z2078⟩,⟨(R u121 Z2940 121),(R Z6562 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4246,Z7673,(R u68 Z581 68)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5147,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2321 u47 47),Z5866,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6791,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z791 79),Z4528,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1659,Z5293,Z1659,Z1659⟩,⟨(R u64 Z2471 64),Z6146,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3501,Z7059,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3778,Z7302,(R u68 Z173 68)⟩,⟨Z1082,(R Z4760 u78 78),Z1082,Z1082⟩,⟨Z1945,Z5571,Z1945,Z1945⟩,⟨(R u53 Z2759 53),Z6422,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,(R Z4018 u78 78),Z7492,Z387⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4880 u78 78),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u42 Z2154 42),(R Z5790 u114 114),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z3013 57),Z6634,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4352,(R Z7733 u30 30),(R u79 Z640 79)⟩,⟨Z1479,Z5176,Z1479,Z1479⟩,⟨Z2357,Z5988,Z2357,Z2357⟩,⟨(R u64 (R u32 Z3283 32) 64),(R Z6840 u30 30),(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨Z887,Z4610,Z887,Z887⟩,⟨(R Z1761 u114 114),Z5446,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3564,Z7080,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z7123,(R u65 Z27 65)⟩,⟨Z958,(R Z4651 u114 114),Z958,Z958⟩,⟨(R u4 Z1825 4),(R Z5488 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z6280,Z2639,Z2639⟩⟩,⟨⟨Z248,Z3837,(R Z7401 u30 30),Z248⟩,⟨(R Z1128 u118 118),(R Z4801 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2003 u47 47),Z5678,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2848 117),(R Z6495 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4134,Z7559,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1348,Z5066,Z1348,Z1348⟩,⟨(R u111 Z2233 111),Z5818,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3076 u58 58),Z6736,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u79 Z733 79),Z4402,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1560 32),Z5227,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6060,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3382,Z6913,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3692,Z7158,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z4676 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z5527,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2698 120),Z6322,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z304,Z3879,Z7437,Z304⟩,⟨Z1161,(R Z4823 u78 78),Z1161,Z1161⟩,⟨(R Z2055 u56 56),Z5706,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2928 57),Z6520,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4187,Z7638,(R u4 Z551 4)⟩,⟨Z1391,Z5129,Z1391,Z1391⟩,⟨Z2287,(R Z5842 u114 114),Z2287,Z2287⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6773,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4493,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1601 u96 96),Z5267,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6118,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3456,(R Z6997 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,(R Z7253 u30 30),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),Z4708,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),Z5557,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z6368,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3984 u78 78),Z7462,(R u4 Z353 4)⟩,⟨(R Z1205 u56 56),(R Z4857 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2095 57),Z5736,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),Z6580,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4314,(R Z7692 u30 30),(R u68 Z589 68)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5162,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u111 Z2334 111),Z5927,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R Z3237 u47 47),Z6807,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z833,Z4545,Z833,Z833⟩,⟨(R u65 Z1694 65),(R Z5301 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2476 u47 47),Z6154,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3527,Z7064,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3784,Z7339,(R u1 Z180 1)⟩,⟨(R Z1098 u30 30),(R Z4765 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1955,(R Z5576 u114 114),Z1955,Z1955⟩,⟨(R u53 Z2763 53),Z6434,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4026 u78 78) u114 114),Z7501,(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z4884 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u42 Z2161 42) u58 58),Z5795,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u121 Z3027 121),Z6654,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4364,(R Z7743 u30 30),(R Z650 u78 78)⟩,⟨Z1496,(R Z5181 u114 114),Z1496,Z1496⟩,⟨(R u42 Z2361 42),Z5998,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3321,(R Z6846 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z4618,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6214,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,Z7086,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3579,Z7096,(R u1 Z13 1)⟩,⟨Z926,(R Z4626 u114 114),Z926,Z926⟩,⟨Z1788,Z5463,Z1788,Z1788⟩,⟨Z2576,Z6234,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z206 65),Z3794,(R Z7353 u30 30),(R u65 Z206 65)⟩,⟨Z1105,(R Z4772 u78 78),Z1105,Z1105⟩,⟨Z1965,Z5585,Z1965,Z1965⟩,⟨(R u53 Z2820 53),(R Z6456 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4037 u78 78),Z7514,(R u65 Z427 65)⟩,⟨(R u26 Z1290 26),(R (R Z4891 u78 78) u114 114),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2199,Z5801,Z2199,Z2199⟩,⟨(R u121 Z3038 121),Z6682,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z659,Z4380,(R Z7759 u30 30),Z659⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5191,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u42 Z2366 42),Z6022,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3339,Z6869,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R Z7132 u30 30),(R u65 Z32 65)⟩,⟨Z968,Z4661,Z968,Z968⟩,⟨(R u4 Z1834 4),(R Z5497 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z6302,Z2665,Z2665⟩⟩,⟨⟨Z264,Z3859,Z7412,Z264⟩,⟨Z1137,(R (R Z4807 u78 78) u114 114),Z1137,Z1137⟩,⟨Z2010,Z5685,Z2010,Z2010⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z6504,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨Z517,Z4158,Z7580,Z517⟩,⟨Z1363,Z5090,Z1363,Z1363⟩,⟨(R u42 Z2244 42),(R Z5825 u114 114),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3093,Z6742,Z3093,Z3093⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4416,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1571,Z5233,Z1571,Z1571⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6078,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3390,Z6938,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3710,Z7184,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4688 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z5535,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),Z6332,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z330,Z3884,(R Z7444 u30 30),Z330⟩,⟨Z1177,(R Z4842 u78 78),Z1177,Z1177⟩,⟨(R u120 Z2064 120),Z5722,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2933 121),(R Z6542 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4222,Z7655,(R u4 Z561 4)⟩,⟨(R u26 Z1398 26),Z5139,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2293,Z5851,Z2293,Z2293⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6782,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u32 Z770 32),Z4506,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5283,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6129 u30 30),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3472,Z7042,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,Z7283,(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),Z4728,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,Z5563,Z1925,Z1925⟩,⟨(R u117 Z2747 117),Z6402,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3996 u78 78),Z7470,(R u68 Z371 68)⟩,⟨(R u120 Z1218 120),(R Z4871 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2128 121),(R Z5742 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3000 57),Z6606,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z609,Z4336,Z7701,Z609⟩,⟨(R Z1471 u30 30),Z5167,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2350,Z5970,Z2350,Z2350⟩,⟨(R u64 Z3267 64),Z6825,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4589,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5422,Z1712,Z1712⟩,⟨(R u111 Z2487 111),Z6178,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3536,(R Z7072 u30 30),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,Z7109,(R u65 Z20 65)⟩,⟨Z940,Z4638,Z940,Z940⟩,⟨Z1813,Z5479,Z1813,Z1813⟩,⟨(R Z2584 u58 58),(R Z6254 u30 30),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u65 Z213 65),Z3806,Z7366,(R u65 Z213 65)⟩,⟨Z1114,(R Z4777 u78 78),Z1114,Z1114⟩,⟨(R Z1974 u118 118),(R Z5657 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6470,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z440,(R Z4044 u78 78),(R Z7527 u30 30),Z440⟩,⟨(R (R (R u26 Z1310 26) u30 30) u58 58),(R Z4896 u78 78),(R (R (R u26 Z1310 26) u30 30) u58 58),(R (R (R u26 Z1310 26) u30 30) u58 58)⟩,⟨(R u111 Z2216 111),Z5808,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3052,Z6723,Z3052,Z3052⟩⟩,⟨⟨Z667,Z4392,Z7771,Z667⟩,⟨(R (R Z1551 u78 78) u90 90),Z5215,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2377,Z6042,Z2377,Z2377⟩,⟨Z3353,Z6887,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3680,Z7138,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),Z4666,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z5506,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2670,(R Z6310 u30 30),Z2670,Z2670⟩⟩,⟨⟨Z277,Z3868,(R Z7424 u30 30),Z277⟩,⟨Z1151,(R Z4814 u78 78),Z1151,Z1151⟩,⟨Z2022,Z5691,Z2022,Z2022⟩,⟨(R (R u120 (R Z2911 u118 118) 120) u128 128),Z6512,(R (R u120 (R Z2911 u118 118) 120) u128 128),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u79 Z531 79),Z4169,Z7597,(R u79 Z531 79)⟩,⟨Z1373,(R Z5096 u114 114),Z1373,Z1373⟩,⟨(R u42 Z2254 42),Z5831,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3100 u128 128),Z6749,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4478,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u79 Z1593 79),Z5251,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 Z2435 111),Z6088,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3427,Z6950,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3716,Z7197,(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),Z4697,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),Z5540,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2726 53),Z6350,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3903,(R Z7448 u30 30),(R u4 Z340 4)⟩,⟨Z1181,(R Z4847 u78 78),Z1181,Z1181⟩,⟨(R u120 Z2072 120),(R Z5726 u114 114),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2937 121),(R Z6550 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4233,Z7662,(R u68 Z574 68)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5143,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R Z2318 u47 47),(R Z5856 u114 114),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3203,Z6787,Z3203,Z3203⟩⟩,⟨⟨(R u32 Z777 32),Z4512,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5290,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u64 Z2468 64),Z6136,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3489,Z7056,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3760,(R Z7297 u30 30),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R Z4753 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z5567,Z1937,Z1937⟩,⟨(R u117 Z2751 117),Z6414,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4014 u78 78),Z7484,(R u68 Z378 68)⟩,⟨Z1235,(R Z4876 u78 78),Z1235,Z1235⟩,⟨(R u42 Z2147 42),Z5751,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z3010 57),Z6614,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4346 u114 114),Z7714,(R u79 Z637 79)⟩,⟨Z1475,(R Z5172 u114 114),Z1475,Z1475⟩,⟨(R u42 Z2354 42),Z5982,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6834,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨Z877,(R Z4600 u114 114),Z877,Z877⟩,⟨(R u42 Z1729 42),Z5429,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2495,(R Z6194 u30 30),Z2495,Z2495⟩,⟨Z3546,Z7076,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R Z7118 u30 30),(R u65 Z24 65)⟩,⟨Z952,Z4646,Z952,Z952⟩,⟨Z1817,Z5485,Z1817,Z1817⟩,⟨Z2623,Z6274,Z2623,Z2623⟩⟩,⟨⟨Z225,Z3830,Z7398,Z225⟩,⟨(R Z1125 u118 118),(R Z4782 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1984,Z5672,Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6486,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u42 (R u26 Z459 26) 42),(R Z4048 u78 78),Z7535,(R u42 (R u26 Z459 26) 42)⟩,⟨(R (R (R u26 Z1314 26) u30 30) u58 58),(R Z4903 u78 78),(R (R (R u26 Z1314 26) u30 30) u58 58),(R (R (R u26 Z1314 26) u30 30) u58 58)⟩,⟨Z2224,Z5815,Z2224,Z2224⟩,⟨(R u64 Z3070 64),Z6732,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z677 u30 30),Z4396,Z7813,(R Z677 u30 30)⟩,⟨(R u32 Z1555 32),Z5223,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6052,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3372,Z6897,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,Z7143,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z4672,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z5523,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2691 u56 56),Z6318,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z291,Z3876,(R Z7434 u30 30),Z291⟩,⟨Z1157,(R Z4819 u78 78),Z1157,Z1157⟩,⟨Z2034,Z5700,Z2034,Z2034⟩,⟨(R u57 Z2922 57),Z6517,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z543,Z4181,(R Z7633 u30 30),Z543⟩,⟨Z1388,Z5113,Z1388,Z1388⟩,⟨Z2276,(R Z5838 u114 114),Z2276,Z2276⟩,⟨(R Z3104 u128 128),Z6768,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4488,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1597,Z5260,Z1597,Z1597⟩,⟨(R u111 Z2439 111),Z6110,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3451,Z6978,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,Z7233,(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),Z4704,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R Z5553 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2731 53),(R Z6362 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3978 u78 78),Z7455,(R u4 Z347 4)⟩,⟨(R u32 Z1190 32),(R (R Z4853 u78 78) u114 114),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2083,(R Z5732 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z6570,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4248,Z7678,(R u68 Z583 68)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5157,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u111 Z2322 111),Z5867,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R Z3209 u118 118),Z6797,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u79 Z793 79),Z4533,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u1 Z1663 1),Z5295,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6148,Z2472,Z2472⟩,⟨Z3503,Z7060,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3780,Z7303,(R u68 Z174 68)⟩,⟨Z1088,(R Z4761 u78 78),Z1088,Z1088⟩,⟨Z1949,(R Z5572 u114 114),Z1949,Z1949⟩,⟨(R u53 Z2760 53),Z6424,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4020 u78 78),Z7493,(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z4881 u78 78),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R u42 Z2157 42) u58 58),Z5791,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u57 Z3014 57),Z6636,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4358,(R Z7737 u30 30),(R u79 Z641 79)⟩,⟨Z1481,Z5177,Z1481,Z1481⟩,⟨Z2358,(R Z5990 u30 30),Z2358,Z2358⟩,⟨(R u64 (R Z3285 u56 56) 64),(R Z6842 u30 30),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R Z911 u90 90),Z4613,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5447,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6208,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,Z7082,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z7124,(R u65 Z28 65)⟩,⟨Z961,(R Z4652 u114 114),Z961,Z961⟩,⟨(R u4 Z1827 4),Z5491,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z6286,Z2649,Z2649⟩⟩,⟨⟨Z249,Z3839,Z7402,Z249⟩,⟨Z1129,(R Z4802 u78 78),Z1129,Z1129⟩,⟨Z2004,Z5679,Z2004,Z2004⟩,⟨(R u120 Z2891 120),(R Z6496 u30 30),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4141,Z7570,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1349,(R Z5067 u114 114),Z1349,Z1349⟩,⟨(R u111 Z2234 111),Z5820,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3086,Z6737,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z734 79),Z4409,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1562 32),Z5228,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6062 u30 30),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3384,Z6917,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3694,Z7159,(R u4 (R u1 Z89 1) 4)⟩,⟨Z992,(R Z4681 u114 114),Z992,Z992⟩,⟨(R u68 Z1863 68),Z5529,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2699 120),Z6324,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z306 u15 15),Z3880,Z7438,(R Z306 u15 15)⟩,⟨Z1163,(R Z4824 u78 78),Z1163,Z1163⟩,⟨(R Z2056 u56 56),Z5707,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u57 Z2929 57) u58 58),Z6526,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u4 Z554 4),Z4188,Z7639,(R u4 Z554 4)⟩,⟨Z1392,(R Z5132 u114 114),Z1392,Z1392⟩,⟨(R Z2289 u106 106),Z5844,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6774,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4494,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1611 32),Z5277,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6122,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3458,Z7005,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,Z7261,(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),Z4721,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),Z5558,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z6370,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3990 u78 78),Z7463,(R u68 Z361 68)⟩,⟨Z1209,(R Z4858 u78 78),Z1209,Z1209⟩,⟨(R u121 Z2121 121),Z5737,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2945 121),Z6582,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4316,(R Z7693 u30 30),(R u68 Z590 68)⟩,⟨Z1447,Z5163,Z1447,Z1447⟩,⟨(R u111 Z2336 111),Z5954,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u111 Z3256 111),Z6810,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u65 Z840 65),Z4546,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5302 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2481 111),Z6162,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3528,Z7068,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3786,(R Z7343 u30 30),(R u1 Z181 1)⟩,⟨(R Z1100 u30 30),(R Z4766 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1957,Z5578,Z1957,Z1957⟩,⟨Z2806,Z6436,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4028 u78 78) u114 114),(R Z7502 u30 30),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z4886 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z5796 u114 114),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u121 Z3028 121),Z6656,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z653,Z4366,(R Z7744 u30 30),Z653⟩,⟨Z1497,(R Z5182 u114 114),Z1497,Z1497⟩,⟨Z2362,Z6002,Z2362,Z2362⟩,⟨Z3327,Z6848,Z3327,Z3327⟩⟩,⟨⟨Z917,Z4620,Z917,Z917⟩,⟨Z1771,Z5456,Z1771,Z1771⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6216,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3572,Z7087,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z7099,(R u1 Z14 1)⟩,⟨Z930,(R Z4628 u114 114),Z930,Z930⟩,⟨Z1789,Z5474,Z1789,Z1789⟩,⟨Z2579,Z6236,Z2579,Z2579⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R Z7356 u30 30),(R u65 Z207 65)⟩,⟨Z1107,(R Z4773 u78 78),Z1107,Z1107⟩,⟨Z1968,Z5586,Z1968,Z1968⟩,⟨(R u53 Z2821 53),Z6458,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4038 u78 78),Z7518,(R u65 Z430 65)⟩,⟨(R u26 Z1296 26),(R (R Z4892 u78 78) u114 114),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2210 u47 47),(R Z5802 u114 114),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3039 121),Z6694,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z661,Z4388,(R Z7761 u30 30),Z661⟩,⟨(R (R Z1548 u90 90) u96 96),Z5192,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u42 Z2367 42),Z6030,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3341,Z6874,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3674,(R Z7133 u30 30),(R u65 Z33 65)⟩,⟨Z969,Z4662,Z969,Z969⟩,⟨(R u4 Z1836 4),(R Z5498 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,Z6305,Z2666,Z2666⟩⟩,⟨⟨Z270,Z3861,Z7415,Z270⟩,⟨Z1141,(R Z4810 u78 78),Z1141,Z1141⟩,⟨(R u111 Z2012 111),Z5686,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z6506,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z518 u15 15),Z4162,Z7586,(R Z518 u15 15)⟩,⟨Z1368,Z5091,Z1368,Z1368⟩,⟨(R u42 Z2245 42),(R Z5826 u114 114),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3094,Z6743,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z739 79),Z4418,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1590,Z5234,Z1590,Z1590⟩,⟨(R u111 Z2432 111),Z6082,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3422,Z6940,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3712,Z7191,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4689 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1877 53),(R Z5536 u114 114),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2722 53),Z6334,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3885,(R Z7445 u30 30),Z334⟩,⟨Z1178,(R (R Z4843 u78 78) u114 114),Z1178,Z1178⟩,⟨(R u120 Z2066 120),Z5723,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2934 121),(R Z6544 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4226,Z7656,(R u4 Z563 4)⟩,⟨(R u32 Z1401 32),Z5140,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2294 u106 106),Z5852,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6783 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u32 Z772 32),Z4509,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5284,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u111 Z2448 111),(R Z6130 u30 30),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3477,Z7048,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,Z7288,(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),Z4729,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1929,Z5564,Z1929,Z1929⟩,⟨(R u117 Z2748 117),Z6406,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4002 u78 78),Z7474,(R u68 Z372 68)⟩,⟨(R u120 Z1221 120),(R Z4873 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2131 u106 106),Z5745,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3001 57),Z6608,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z618,Z4340,Z7707,Z618⟩,⟨(R Z1472 u30 30),Z5169,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2351,Z5972,Z2351,Z2351⟩,⟨(R u64 (R u32 Z3268 32) 64),(R Z6829 u30 30),(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨Z859,Z4590,Z859,Z859⟩,⟨Z1718,Z5424,Z1718,Z1718⟩,⟨(R u111 Z2489 111),Z6182,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3538,Z7073,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7110,(R u65 Z21 65)⟩,⟨Z941,Z4641,Z941,Z941⟩,⟨Z1814,Z5480,Z1814,Z1814⟩,⟨(R Z2585 u58 58),(R Z6256 u30 30),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u65 Z214 65),Z3808,Z7383,(R u65 Z214 65)⟩,⟨Z1116,(R (R Z4778 u78 78) u114 114),Z1116,Z1116⟩,⟨(R Z1975 u118 118),Z5660,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6474,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4045 u78 78),Z7531,(R u26 Z446 26)⟩,⟨(R (R (R u26 Z1311 26) u30 30) u58 58),(R Z4897 u78 78),(R (R (R u26 Z1311 26) u30 30) u58 58),(R (R (R u26 Z1311 26) u30 30) u58 58)⟩,⟨(R u111 Z2220 111),Z5809,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3061,Z6725,Z3061,Z3061⟩⟩,⟨⟨Z670,Z4393,Z7772,Z670⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5219,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2382,Z6044,Z2382,Z2382⟩,⟨Z3355,Z6892,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,Z7139,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),Z4668,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z5507,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2674,(R Z6312 u30 30),Z2674,Z2674⟩⟩,⟨⟨(R Z279 u78 78),Z3873,Z7425,(R Z279 u78 78)⟩,⟨Z1153,(R Z4815 u78 78),Z1153,Z1153⟩,⟨Z2026,Z5692,Z2026,Z2026⟩,⟨(R u57 Z2919 57),Z6513,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4170,Z7601,(R u79 Z532 79)⟩,⟨Z1374,Z5099,Z1374,Z1374⟩,⟨(R u42 Z2258 42),Z5835,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3101 u128 128),Z6760,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u79 Z743 79),Z4481,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1594,Z5256,Z1594,Z1594⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6094,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3428,Z6967,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3718,Z7198,(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),Z4698,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),Z5541,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2727 53),Z6358,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3954,(R Z7449 u30 30),(R u4 Z341 4)⟩,⟨Z1182,(R Z4848 u78 78),Z1182,Z1182⟩,⟨(R u120 Z2073 120),Z5729,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2938 121),(R Z6552 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4242,Z7663,(R u68 Z577 68)⟩,⟨Z1429,Z5145,Z1429,Z1429⟩,⟨(R Z2319 u47 47),(R Z5861 u114 114),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R (R Z3205 u118 118) u128 128),Z6788,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u32 Z778 32),Z4518,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5291,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2469,Z6138,Z2469,Z2469⟩,⟨Z3498,Z7057,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3763,Z7298,(R u68 Z171 68)⟩,⟨Z1070,(R Z4756 u78 78),Z1070,Z1070⟩,⟨Z1939,Z5569,Z1939,Z1939⟩,⟨(R (R u117 Z2752 117) u118 118),Z6416,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4016 u78 78),Z7489,(R u68 Z379 68)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z4877 u78 78) u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u42 Z2149 42),Z5752,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z3011 57),Z6622,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4349,Z7719,(R u79 Z638 79)⟩,⟨Z1476,Z5173,Z1476,Z1476⟩,⟨(R u42 Z2355 42),Z5985,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z6835,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨(R u26 Z879 26),Z4601,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1739,Z5430,Z1739,Z1739⟩,⟨Z2498,(R Z6196 u30 30),Z2498,Z2498⟩,⟨Z3550,Z7077,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,Z7119,(R u65 Z25 65)⟩,⟨Z954,Z4648,Z954,Z954⟩,⟨Z1818,Z5486,Z1818,Z1818⟩,⟨Z2634,Z6276,Z2634,Z2634⟩⟩,⟨⟨Z228,Z3833,Z7399,Z228⟩,⟨(R Z1126 u118 118),(R Z4783 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1998 u47 47),Z5675,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2845 117),(R Z6493 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4122,Z7539,(R (R Z487 u78 78) u90 90)⟩,⟨Z1341,Z5062,Z1341,Z1341⟩,⟨(R u111 Z2226 111),Z5816,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u64 Z3071 64),Z6733,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4397 u114 114),Z7823,(R Z678 u30 30)⟩,⟨(R u32 Z1557 32),Z5224,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6054,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3373,Z6902,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,Z7147,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z4673 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z5524,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2692 u56 56),Z6319,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z302 u15 15),Z3877,Z7435,(R Z302 u15 15)⟩,⟨Z1158,(R (R Z4820 u78 78) u114 114),Z1158,Z1158⟩,⟨Z2052,Z5701,Z2052,Z2052⟩,⟨(R u57 Z2926 57),Z6518,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z546,Z4182,Z7634,Z546⟩,⟨Z1389,Z5114,Z1389,Z1389⟩,⟨Z2278,(R Z5840 u114 114),Z2278,Z2278⟩,⟨Z3105,(R Z6769 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4489 u114 114),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u79 Z1598 79),Z5261,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6112,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3454,Z6984,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3727,Z7234,(R u68 Z159 68)⟩,⟨(R u53 Z1032 53),Z4705,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z5554,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),(R Z6364 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3980 u78 78),Z7457,(R u4 Z351 4)⟩,⟨(R u32 Z1193 32),(R Z4854 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5733,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2942 121),Z6574,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4250,Z7683,(R u68 Z586 68)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5159 u114 114),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u111 Z2323 111),Z5868,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3211,Z6798,Z3211,Z3211⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4541,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u1 Z1677 1),Z5296,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u64 Z2473 64),Z6149,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3505,Z7062,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z175,Z3782,Z7332,Z175⟩,⟨Z1095,(R (R Z4762 u78 78) u114 114),Z1095,Z1095⟩,⟨Z1952,(R Z5574 u114 114),Z1952,Z1952⟩,⟨(R u53 Z2761 53),Z6428,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4022 u78 78),Z7494,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z4882 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u42 Z2159 42) u58 58),Z5793,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u57 Z3015 57),Z6638,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z644,Z4361,(R Z7739 u30 30),Z644⟩,⟨Z1485,(R Z5178 u114 114),Z1485,Z1485⟩,⟨(R u42 Z2359 42),Z5994,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3317,(R Z6843 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4614,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5451,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6210,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3568,Z7084,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3647,(R Z7128 u30 30),(R u65 Z29 65)⟩,⟨Z964,Z4653,Z964,Z964⟩,⟨(R u4 Z1828 4),Z5492,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,Z6294,Z2658,Z2658⟩⟩,⟨⟨Z250,Z3840,Z7403,Z250⟩,⟨Z1130,(R Z4804 u78 78),Z1130,Z1130⟩,⟨(R u111 Z2005 111),Z5680,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u120 Z2892 120),Z6498,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z493,Z4142,Z7574,Z493⟩,⟨Z1355,Z5070,Z1355,Z1355⟩,⟨Z2239,Z5821,Z2239,Z2239⟩,⟨Z3087,(R Z6738 u30 30),Z3087,Z3087⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4410,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1564,(R Z5229 u114 114),Z1564,Z1564⟩,⟨(R u111 Z2428 111),(R Z6064 u30 30),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3385,Z6932,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,Z7163,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4682 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z5531,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2709 120),Z6326,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u79 Z315 79),Z3881,Z7439,(R u79 Z315 79)⟩,⟨Z1164,(R Z4825 u78 78),Z1164,Z1164⟩,⟨(R u120 Z2059 120),Z5717,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2930 121),(R Z6534 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4198,Z7641,(R u4 Z555 4)⟩,⟨Z1393,Z5133,Z1393,Z1393⟩,⟨(R Z2290 u106 106),Z5845,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6775,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4501,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 Z1612 32),Z5278,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 Z2444 111),Z6125,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3469,Z7009,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,Z7268,(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),Z4722,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),Z5559,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z6378,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3992 u78 78),Z7464,(R u68 Z365 68)⟩,⟨Z1211,(R Z4868 u78 78),Z1211,Z1211⟩,⟨(R u121 Z2123 121),(R Z5738 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2973 121),Z6584,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4322,Z7697,(R u68 Z592 68)⟩,⟨Z1464,Z5164,Z1464,Z1464⟩,⟨Z2346,Z5958,Z2346,Z2346⟩,⟨(R u111 Z3257 111),Z6814,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u65 Z843 65),Z4548,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5306,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2482 111),Z6170,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3530,Z7069,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3787,Z7344,(R u1 Z186 1)⟩,⟨(R Z1101 u30 30),(R Z4767 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1959,Z5579,Z1959,Z1959⟩,⟨(R u53 Z2817 53),Z6442,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4029 u78 78),Z7505,(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z4887 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨(R u121 Z3029 121),Z6658,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z654,Z4368,(R Z7746 u30 30),Z654⟩,⟨Z1498,Z5184,Z1498,Z1498⟩,⟨Z2363,Z6006,Z2363,Z2363⟩,⟨Z3331,Z6850,Z3331,Z3331⟩⟩,⟨⟨Z918,Z4622,Z918,Z918⟩,⟨Z1773,Z5457,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6218,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3574,Z7088,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37242 ok37242)
