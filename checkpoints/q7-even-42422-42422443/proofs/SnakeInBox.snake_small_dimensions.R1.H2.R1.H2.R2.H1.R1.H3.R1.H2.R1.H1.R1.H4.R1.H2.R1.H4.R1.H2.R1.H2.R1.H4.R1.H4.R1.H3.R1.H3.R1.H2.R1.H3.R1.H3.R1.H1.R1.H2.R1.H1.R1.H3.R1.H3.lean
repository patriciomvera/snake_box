import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s27852 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138547391594550) (lf 155655) (lf 155655)) (node (lf 12148170899) (lf 1135026961187029046) (lf 12148170899) (lf 12148170899)) (node (lf 122610379350227) (lf 16845832248) (lf 122610379350227) (lf 122610379350227)) (node (lf 13872496543863466033208) (lf 118758396592166) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7453250302387237781643) (lf 1117012563415990362) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1126002723126591642) (lf 15301640276) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307497435301) (lf 7969786150348663422988) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195157) (lf 120959030493246) (lf 3195157) (lf 3195157))) (node (node (lf 14832328853) (lf 136350985551916) (lf 14832328853) (lf 14832328853)) (node (lf 7047159881) (lf 1135043453861691476) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 127552879132686) (lf 1958125) (lf 1958125)) (lf 3408215)) (node (node (lf 11342766245) (lf 1035926877187506228) (lf 11342766245) (lf 11342766245)) (node (lf 48933972254741) (lf 124803965485068) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 90170288537626) (lf 974931) (lf 974931)) (lf 3441021))) (node (node (node (lf 1335443) (lf 1144016568389681159) (lf 1335443) (lf 1335443)) (node (lf 93091568025196665124454420) (lf 1144052852273938486) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510321749) (lf 1022435875957178438) (lf 6510321749) (lf 6510321749)) (node (lf 1007707) (lf 7674728336952530599984) (lf 1007707) (lf 1007707))) (node (node (lf 1543675923) (lf 1144039658604183652) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 136354072559706) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 118756651761676) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457327) (lf 120960775323736) (lf 3457327) (lf 3457327))) (node (node (lf 6375858191) (lf 8412697176895033917484) (lf 6375858191) (lf 6375858191)) (node (lf 14698504331) (lf 9298194958719975735382) (lf 14698504331) (lf 14698504331)) (node (lf 925805) (lf 7231952420594004721684) (lf 925805) (lf 925805)) (lf 3408225)) (node (node (lf 3959775243) (lf 1026919677798645812) (lf 3959775243) (lf 3959775243)) (node (lf 103367511432038939215151126) (lf 1022418280415428628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 127553684439066) (lf 2056403) (lf 2056403)) (lf 837764097616855084))) (node (node (node (lf 319495) (lf 17046741118) (lf 319495) (lf 319495)) (node (lf 30239992635415) (lf 1116994970223018042) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523604055) (lf 14764761180) (lf 8523604055) (lf 8523604055)) (node (lf 139105000063196) (lf 114361557975096) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10182836929063844724740) (lf 1144052852273938439) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 14161600707) (lf 138554572243056) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404901) (lf 6493947546356924235790) (lf 132506789404901) (lf 132506789404901)) (lf 3391803)) (node (node (lf 88255274378863047984037892) (lf 9372026947921477763116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712209) (lf 9150621008329054142554) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 122055723565076) (lf 8523751535) (lf 8523751535)) (lf 3309929)) (node (node (lf 97318390243469) (lf 963872580610506806) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571270) (lf 1044959918186889238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 855774093315112996) (lf 7852433461) (lf 7852433461)) (lf 98964972421172))) (node (node (node (lf 1384583) (lf 138547525812308) (lf 1384583) (lf 1384583)) (node (lf 11511308765289616048152) (lf 1026922976333529146) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811075) (lf 6051207673089068548108) (lf 811075) (lf 811075)) (node (lf 3260675) (lf 13288128572) (lf 3260675) (lf 3260675))) (node (node (lf 5972893717) (lf 94564442882092) (lf 5972893717) (lf 5972893717)) (node (lf 12027736550504451858438) (lf 131948912312404) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8855486620552901755048) (lf 96766553096206) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439)) (node (node (lf 6912663591) (lf 8043618184630142189620) (lf 6912663591) (lf 6912663591)) (node (lf 6107619411) (lf 8855473108646722584676) (lf 6107619411) (lf 6107619411)) (node (lf 13577312604388730732592) (lf 96767089967126) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3473779)) (node (node (lf 3288703017) (lf 17046683702) (lf 3288703017) (lf 3288703017)) (node (lf 103972048137830297449857048) (lf 1022435873809694758) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7986798679) (lf 6789194543922755797030) (lf 7986798679) (lf 7986798679)) (lf 1116991671687872519)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483354682) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286643) (lf 131948912312374) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675210) (lf 124809065988156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 127554489745446) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11610988683) (lf 131950455947360) (lf 11610988683) (lf 11610988683)) (node (lf 68723570860077) (lf 17046683732) (lf 68723570860077) (lf 68723570860077)) (node (lf 8707908163813707907236) (lf 7231952416195958210572) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326229) (lf 114362363281476) (lf 3326229) (lf 3326229))) (node (node (lf 1810573) (lf 981879282807242796) (lf 1810573) (lf 1810573)) (node (lf 15638012103) (lf 8412697199984778100822) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 7010501419716539875348) (lf 1958115) (lf 1958115)) (lf 3211609)) (node (node (lf 11879653541) (lf 1144013269855010868) (lf 11879653541) (lf 11879653541)) (node (lf 102762974726246480931749908) (lf 1022438071088152588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 101165404979226) (lf 679987) (lf 679987)) (lf 3359103))) (node (node (node (lf 1089541) (lf 14630838362) (lf 1089541) (lf 1089541)) (node (lf 134702591025301) (lf 12483035194) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353243) (lf 15235334214) (lf 16980353243) (lf 16980353243)) (node (lf 2056411) (lf 118759067680816) (lf 2056411) (lf 2056411))) (node (node (lf 5570256915) (lf 1117019160485757030) (lf 5570256915) (lf 5570256915)) (node (lf 17047216314) (lf 15435874400) (lf 17047216314) (lf 17047216314)) (node (lf 9076870067985174806694) (lf 127552744914956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 127558113624156) (lf 3375413) (lf 3375413))) (node (node (lf 87650737709102135901454371) (lf 9371927868729675431980) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6241738821) (lf 9298276023513268551766) (lf 6241738821) (lf 6241738821)) (node (lf 7315693613) (lf 855765297222090772) (lf 7315693613) (lf 7315693613)) (lf 3514795)) (node (node (lf 12550758539) (lf 1144013269855109172) (lf 12550758539) (lf 12550758539)) (node (lf 119311441748119) (lf 16845537300) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 91270471270436) (lf 1728691) (lf 1728691)) (lf 981879285692973100))) (node (node (node (lf 1368199) (lf 119855693643860) (lf 1368199) (lf 1368199)) (node (lf 93696104730989123407855654) (lf 963872581281824826) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17047478490) (lf 6051171644292049518604) (lf 17047478490) (lf 17047478490)) (node (lf 14093884496544902529086) (lf 120958627840056) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12147925139) (lf 98967589650476) (lf 12147925139) (lf 12147925139)) (node (lf 6778593349) (lf 139654889193596) (lf 6778593349) (lf 6778593349)) (node (lf 132506789404841) (lf 8117261024846317568014) (lf 132506789404841) (lf 132506789404841)) (lf 3522875)) (node (node (lf 125906229436579) (lf 837768490630168628) (lf 125906229436579) (lf 125906229436579)) (node (lf 62128917192777) (lf 9372063002007264231514) (lf 62128917192777) (lf 62128917192777)) (node (lf 1040495) (lf 7674539171474529533974) (lf 1040495) (lf 1040495)) (lf 3506539)) (node (node (lf 8707655931444491223180) (lf 1080966172666970166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061472918) (lf 1022421579353014298) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 999889283538452516) (lf 16980549861) (lf 16980549861)) (lf 12080701492))) (node (node (node (lf 1646761) (lf 117656804655190) (lf 1646761) (lf 1646761)) (node (lf 136351858458792) (lf 1144016568389992506) (lf 136351858458792) (lf 136351858458792)) (node (lf 1859779) (lf 6789140486433576091660) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 14764703804) (lf 3547567) (lf 3547567))) (node (node (lf 50031738707987) (lf 102266124582956) (lf 50031738707987) (lf 50031738707987)) (node (lf 963880284776317062) (lf 1035953265466703956) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909421) (lf 7674701296663068655630) (lf 909421) (lf 909421)) (lf 3440973)) (node (node (lf 126455112851590) (lf 9371783757939645825076) (lf 126455112851590) (lf 126455112851590)) (node (lf 14698602707) (lf 9372026978707803340900) (lf 14698602707) (lf 14698602707)) (node (lf 132506789224625) (lf 7969849206241004863510) (lf 132506789224625) (lf 132506789224625)) (lf 3309943)) (node (node (lf 11879686313) (lf 131948912214070) (lf 11879686313) (lf 11879686313)) (node (lf 136354006221000) (lf 1022424879364341808) (lf 136354006221000) (lf 136354006221000)) (node (lf 17114800375) (lf 8117396146029278461990) (lf 17114800375) (lf 17114800375)) (lf 1144013270459334708)))) (node (node (node (node (lf 1597573) (lf 1026922978682372154) (lf 1597573) (lf 1597573)) (node (lf 29140480991253) (lf 1144039658134208566) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 972881979761164350) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933496) (lf 8560118009296671146032) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1171590) (lf 139646433230855) (lf 1171590) (lf 1171590)) (node (lf 1564735) (lf 131955757547606) (lf 1564735) (lf 1564735)) (node (lf 65427989127239) (lf 999876089398919180) (lf 65427989127239) (lf 65427989127239)) (node (lf 3260709) (lf 120959433146436) (lf 3260709) (lf 3260709))) (node (node (lf 4228079639) (lf 1116987273641623596) (lf 4228079639) (lf 4228079639)) (node (lf 14564335817) (lf 9371927891819419615318) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 6789149498030877360148) (lf 1859787) (lf 1859787)) (lf 3359067)) (node (node (lf 15637815465) (lf 9298122882434240004148) (lf 15637815465) (lf 15637815465)) (node (lf 52232775721031) (lf 1022425976594284558) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 8191210137324945391642) (lf 2007267) (lf 2007267)) (lf 3473791))) (node (node (node (lf 565253) (lf 15301927012) (lf 565253) (lf 565253)) (node (lf 1098979476296319124) (lf 136351925076026) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701915) (lf 15235416144) (lf 69825498701915) (lf 69825498701915)) (node (lf 14020088513050675347516) (lf 127555160834096) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10403111059) (lf 1144040758250029158) (lf 10403111059) (lf 10403111059)) (node (lf 1515697) (lf 17046683744) (lf 1515697) (lf 1515697)) (node (lf 66528037642343) (lf 6493929531958414721038) (lf 66528037642343) (lf 66528037642343)) (lf 3408183)) (node (node (lf 11476983971) (lf 1135001672419639340) (lf 11476983971) (lf 11476983971)) (node (lf 5436383245) (lf 1080983764853325914) (lf 5436383245) (lf 5436383245)) (node (lf 16175177957) (lf 104463537258516) (lf 16175177957) (lf 16175177957)) (lf 3457381)) (node (node (lf 33538393350181) (lf 8855473082258443518004) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804250415303) (lf 1022418280549646358) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 8560081973902582349860) (lf 8121131109) (lf 8121131109)) (lf 1035922481355735084))) (node (node (node (lf 598023) (lf 125351037140999) (lf 598023) (lf 598023)) (node (lf 31339772813353) (lf 9298122885732774887482) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555800657) (lf 7010402336126691033100) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310257855) (lf 936853181466918972) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84023517546404981246148614) (lf 8486313016404165951532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 109964384813188) (lf 1144031961552699476) (lf 109964384813188) (lf 109964384813188)) (node (lf 132506789388489) (lf 6125057700878335901710) (lf 132506789388489) (lf 132506789388489)) (lf 3309885)) (node (node (lf 6641602578041397330052) (lf 98962489393204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1966289) (lf 1135032458745249888) (lf 1966289) (lf 1966289)) (node (lf 139654084813030) (lf 8559982887014198624278) (lf 139654084813030) (lf 139654084813030)) (lf 3408241)) (node (node (lf 4228259879) (lf 688182) (lf 4228259879) (lf 4228259879)) (node (lf 66526426882133) (lf 124805576097828) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 7674728330355460833316) (lf 2023543) (lf 2023543)) (lf 98964972765236))) (node (node (node (lf 2885787659) (lf 1144031962022789206) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550665770) (lf 9298239979323086733370) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731139018789) (lf 8191093036038052151308) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 8117450202418946539582) (lf 3260681) (lf 3260681))) (node (node (lf 12550627467) (lf 8855274919476792344620) (lf 12550627467) (lf 12550627467)) (node (lf 4899528773) (lf 1144039658134208596) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 104463134605326) (lf 909411) (lf 909411)) (lf 3260753)) (node (node (lf 3288670247) (lf 12080382004) (lf 3288670247) (lf 3288670247)) (node (lf 14698569875) (lf 9298240003512342544486) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919390896) (lf 8117450180428713984022) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3449251)) (node (node (lf 131953275011240) (lf 1080981565829988406) (lf 131953275011240) (lf 131953275011240)) (node (lf 52233044189211) (lf 990888681689284656) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783959) (lf 882796790993616934) (lf 17114783959) (lf 17114783959)) (lf 8926167094)))) (node (node (node (node (lf 1597575) (lf 1116994971095728186) (lf 1597575) (lf 1597575)) (node (lf 33538661720085) (lf 1135039055815114806) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057755) (lf 16845881406) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121530463204868280) (lf 999895880608219184) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3288473613) (lf 1117018060839911524) (lf 3288473613) (lf 3288473613)) (node (lf 516155) (lf 14630518874) (lf 516155) (lf 516155)) (node (lf 108203214782563297027211302) (lf 107761535320076) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 8191345275000580702288) (lf 3457325) (lf 3457325))) (node (node (lf 6375858203) (lf 8855401020266358947884) (lf 6375858203) (lf 6375858203)) (node (lf 614467) (lf 1135024762163822678) (lf 614467) (lf 614467)) (node (lf 9224444023323630321834) (lf 8117315071340380995604) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490139)) (node (node (lf 368683) (lf 8486484157588052852788) (lf 368683) (lf 368683)) (node (lf 47834326425623) (lf 16845488142) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023651) (lf 118757591285786) (lf 2023651) (lf 2023651)) (lf 8926167047))) (node (node (node (lf 1613957) (lf 16644087928) (lf 1613957) (lf 1613957)) (node (lf 34638441930803) (lf 981886979388637242) (lf 34638441930803) (lf 34638441930803)) (node (lf 8523620447) (lf 1044959922616074328) (lf 8523620447) (lf 8523620447)) (node (lf 14020088509751603462204) (lf 104465953177656) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 14161240211) (lf 1135043454465704056) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 131956831289446) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 8117243010447808053262) (lf 66528037642281) (lf 66528037642281)) (lf 3211577)) (node (node (lf 55528894275619) (lf 9371972904725949218860) (lf 55528894275619) (lf 55528894275619)) (node (lf 12249052440094292082700) (lf 8855464095949909688410) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 15906676909) (lf 107762072190996) (lf 15906676909) (lf 15906676909)) (lf 3408231)) (node (node (lf 90673421238059478307651620) (lf 9372062981116543303732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804653068487) (lf 972859989528608790) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566549) (lf 7231952429390097743908) (lf 8389566549) (lf 8389566549)) (lf 1116987274514333740))) (node (node (node (lf 598041) (lf 136347495596039) (lf 598041) (lf 598041)) (node (lf 66524279136281) (lf 8855419042361449857082) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401457315920) (lf 666609714691473420) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1148555359906676926) (lf 12751192124) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1677910037) (lf 837764092583657516) (lf 1677910037) (lf 1677910037)) (node (lf 1630279) (lf 1080983764853276756) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 7305658328797149446158) (lf 136905372803273) (lf 136905372803273)) (lf 3359043)) (node (node (lf 8412526040113757855876) (lf 1135006070465806388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5839167571) (lf 1144040757645852768) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992464) (lf 8117315072439892623382) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506545)) (node (node (lf 7449600039) (lf 15301640246) (lf 7449600039) (lf 7449600039)) (node (lf 66526963769369) (lf 15235055652) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 118758262374436) (lf 8121147447) (lf 8121147447)) (lf 1035926879268028468))) (node (node (node (lf 13624254603) (lf 1026940570734198874) (lf 13624254603) (lf 13624254603)) (node (lf 105015911276715) (lf 9372080998813587701818) (lf 105015911276715) (lf 105015911276715)) (node (lf 130307766132933) (lf 7231871351402665394188) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244301) (lf 114361960628286) (lf 3244301) (lf 3244301))) (node (node (lf 1269909) (lf 117659287601196) (lf 1269909) (lf 1269909)) (node (lf 5973286981) (lf 1144040757645852756) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 118756785979406) (lf 811083) (lf 811083)) (lf 3424597)) (node (node (lf 3825541157) (lf 139650057355316) (lf 3825541157) (lf 3825541157)) (node (lf 51132995625029) (lf 9372081023002843512934) (lf 51132995625029) (lf 51132995625029)) (node (lf 958563) (lf 8191345243114743496726) (lf 958563) (lf 958563)) (lf 3219847)) (node (node (lf 3557187619) (lf 119853210615862) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825608357357961242) (lf 124806918275128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 104464745218086) (lf 66528305946681) (lf 66528305946681)) (lf 126452763508790))))) (node (node (node (node (node (lf 548871) (lf 138546787041287) (lf 548871) (lf 548871)) (node (lf 12550824099) (lf 1144034160575987766) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 104460248924220) (lf 122610379350219) (lf 122610379350219)) (node (lf 113643491687329514818043960) (lf 8191345251910836518950) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1155085) (lf 125353386082400) (lf 1155085) (lf 1155085)) (node (lf 9224227823600260169882) (lf 16107044948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705543946405) (lf 8191147079233580695564) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227925) (lf 122058542137406) (lf 3227925) (lf 3227925))) (node (node (lf 14832328845) (lf 138550008840236) (lf 14832328845) (lf 14832328845)) (node (lf 13490512069) (lf 1144050653250650196) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 7010438369321756573716) (lf 1941731) (lf 1941731)) (lf 3424599)) (node (node (lf 11879653543) (lf 1080962874132299828) (lf 11879653543) (lf 11879653543)) (node (lf 51132995510293) (lf 1022421578413490188) (lf 51132995510293) (lf 51132995510293)) (node (lf 974899) (lf 91269800181786) (lf 974899) (lf 974899)) (lf 3473789))) (node (node (node (lf 1597587) (lf 1144016568994218042) (lf 1597587) (lf 1597587)) (node (lf 101716973740197) (lf 12482936890) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725987057749) (lf 1022438074980466758) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007675) (lf 107763951239216) (lf 1007675) (lf 1007675))) (node (node (lf 1812111379) (lf 1144039658738401380) (lf 1812111379) (lf 1812111379)) (node (lf 8523341879) (lf 138553095848026) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394310) (lf 8191345237617185357836) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522863) (lf 122060286967896) (lf 3522863) (lf 3522863))) (node (node (lf 1335331) (lf 8486484153190006341676) (lf 1335331) (lf 1335331)) (node (lf 119860392116362) (lf 9150666042126304673878) (lf 119860392116362) (lf 119860392116362)) (node (lf 7584194605) (lf 7969822183543728963604) (lf 7584194605) (lf 7584194605)) (lf 3440993)) (node (node (lf 11611234467) (lf 1035926877187604532) (lf 11611234467) (lf 11611234467)) (node (lf 103367511405016791359471638) (lf 124804502355988) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 6789149506826970382372) (lf 2056371) (lf 2056371)) (lf 11543814188))) (node (node (node (lf 581639) (lf 17046683655) (lf 581639) (lf 581639)) (node (lf 34638307581975) (lf 1135009369000935482) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612375) (lf 15235514460) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548161054703836) (lf 8117540271112959230008) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10182981044251920580612) (lf 1144052852877934716) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8338874188302428700867) (lf 139654083887216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835916005) (lf 7010456380421731205134) (lf 136904835916005) (lf 136904835916005)) (lf 3440955)) (node (node (lf 88255274414894044026257412) (lf 9298276000423524368428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6510223433) (lf 9371981937213971415130) (lf 6510223433) (lf 6510223433)) (node (lf 925807) (lf 127553281785876) (lf 925807) (lf 925807)) (lf 3359083)) (node (node (lf 130304007577765) (lf 981886979388424246) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191327264458147414166) (lf 10067140630) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582645) (lf 882795691481989156) (lf 16980582645) (lf 16980582645)) (lf 98965106638900))) (node (node (node (lf 1646727) (lf 139646433132549) (lf 1646727) (lf 1646727)) (node (lf 12416622761) (lf 1035930175722487866) (lf 12416622761) (lf 12416622761)) (node (lf 811043) (lf 6124994649384040972300) (lf 811043) (lf 811043)) (node (lf 3293443) (lf 13959299132) (lf 3293443) (lf 3293443))) (node (node (lf 5973155865) (lf 1080958476085542956) (lf 5973155865) (lf 5973155865)) (node (lf 118210990497987) (lf 136347495694420) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150634525732254580904) (lf 8117396132835138928654) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227975)) (node (node (lf 92370185240710) (lf 837768493180338228) (lf 92370185240710) (lf 92370185240710)) (node (lf 6107586627) (lf 9298194966416557129828) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074417) (lf 101165136543766) (lf 132507192074417) (lf 132507192074417)) (lf 3506547)) (node (node (lf 3288702993) (lf 119852807913526) (lf 3288702993) (lf 3288702993)) (node (lf 136903762043081) (lf 15235072038) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798647) (lf 8191147093527231856678) (lf 7986798647) (lf 7986798647)) (lf 1135006071070359604)))) (node (node (node (node (lf 1138821) (lf 102263507550266) (lf 1138821) (lf 1138821)) (node (lf 31339638579237) (lf 138546787385398) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029675162) (lf 811068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641107641) (lf 828759092486406192) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 94567463469188) (lf 136348368306272) (lf 94567463469188) (lf 94567463469188)) (node (lf 68723570810925) (lf 119861129461846) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003056068993060733092) (lf 101164465455116) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162391) (lf 8117540277710028996676) (lf 3162391) (lf 3162391))) (node (node (lf 14832279693) (lf 94564443127852) (lf 14832279693) (lf 14832279693)) (node (lf 14027399365) (lf 8855419057754612645974) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 8117306064141126238228) (lf 2056431) (lf 2056431)) (lf 3277145)) (node (node (lf 12416524453) (lf 963869282746941492) (lf 12416524453) (lf 12416524453)) (node (lf 102762974726248130400518164) (lf 15234859020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 111830139851395718072385586) (lf 10335256602) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3383707))) (node (node (node (lf 106501) (lf 1089632) (lf 106501) (lf 106501)) (node (lf 134702322458773) (lf 125356808634426) (lf 134702322458773) (lf 134702322458773)) (node (lf 16913244378) (lf 16845946950) (lf 16913244378) (lf 16913244378)) (node (lf 2056379) (lf 8191345257408394657840) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 1135033558861054054) (lf 10134659219) (lf 10134659219)) (node (lf 12819308721) (lf 16107044960) (lf 12819308721) (lf 12819308721)) (node (lf 1908841) (lf 81373390077966) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 127558247841886) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 1026915279752134700) (lf 11208532131) (lf 11208532131)) (node (lf 5033730061) (lf 9372081014206750490710) (lf 5033730061) (lf 5033730061)) (node (lf 1024109) (lf 990873288056471572) (lf 1024109) (lf 1024109)) (lf 3375461)) (node (node (lf 1417261) (lf 8486529193584326639668) (lf 1417261) (lf 1417261)) (node (lf 122610110881991) (lf 1022407285433204758) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 6789194542823244169252) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026915281966759980))) (node (node (node (lf 1630343) (lf 8926265428) (lf 1630343) (lf 1630343)) (node (lf 93696104730989123407855638) (lf 8412679170193105797178) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17047478486) (lf 6124958620587021942796) (lf 17047478486) (lf 17047478486)) (node (lf 14093884496544902398014) (lf 122058139484216) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 98966046916740) (lf 810742496564248620) (lf 98966046916740) (lf 98966046916740)) (node (lf 6778691653) (lf 1026938369496236116) (lf 6778691653) (lf 6778691653)) (node (lf 136904835915977) (lf 8191048001141289992206) (lf 136904835915977) (lf 136904835915977)) (lf 3178813)) (node (node (lf 125905692598437) (lf 12080037940) (lf 125905692598437) (lf 125905692598437)) (node (lf 12396716473473078722576) (lf 9372081016405773746266) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194343) (lf 7969687076654419230742) (lf 16175194343) (lf 16175194343)) (lf 3539307)) (node (node (lf 1062946280693907596) (lf 1116994970222805046) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798001593970114710) (lf 1022438072027676698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 1044925280483246116) (lf 16980549813) (lf 16980549813)) (lf 98964972666932))) (node (node (node (lf 109962438164612) (lf 1026938369496236039) (lf 109962438164612) (lf 109962438164612)) (node (lf 1531963) (lf 8855464078357723643962) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 738667308729532428) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 14898937916) (lf 3383707) (lf 3383707))) (node (node (lf 50031738707979) (lf 837764094328520748) (lf 50031738707979) (lf 50031738707979)) (node (lf 1035937878814244998) (lf 1080989262411497556) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893027) (lf 7969849201842958352398) (lf 893027) (lf 893027)) (lf 3457357)) (node (node (lf 126455045701766) (lf 12080283700) (lf 126455045701766) (lf 126455045701766)) (node (lf 14430134467) (lf 9298276031209849946212) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587536) (lf 8191210135125922136086) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3375481)) (node (node (lf 132503030833321) (lf 136347495596086) (lf 132503030833321) (lf 132503030833321)) (node (lf 16644776136) (lf 1022425978875985968) (lf 16644776136) (lf 16644776136)) (node (lf 16712130791) (lf 8560118003799113007142) (lf 16712130791) (lf 16712130791)) (lf 102263507337270)))) (node (node (node (node (lf 1138823) (lf 1035930177802911802) (lf 1138823) (lf 1138823)) (node (lf 33538930286629) (lf 1117019159478976566) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810525) (lf 990896378270679102) (lf 1810525) (lf 1810525)) (node (lf 1121531563521802424) (lf 101166881374256) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140973581) (lf 139647037456480) (lf 1140973581) (lf 1140973581)) (node (lf 4228341815) (lf 136353804124246) (lf 4228341815) (lf 4228341815)) (node (lf 57731273252903) (lf 9395732492) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 118760544075846) (lf 3309861) (lf 3309861))) (node (node (lf 6375563287) (lf 1135001672419541036) (lf 6375563287) (lf 6375563287)) (node (lf 15638077641) (lf 1026938369496318038) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 747678906030800916) (lf 1859755) (lf 1859755)) (lf 3391835)) (node (node (lf 15637881001) (lf 9371909858729212428340) (lf 15637881001) (lf 15637881001)) (node (lf 65427317923927) (lf 936826794463068174) (lf 65427317923927) (lf 65427317923927)) (node (lf 2007251) (lf 8560145018799807512602) (lf 2007251) (lf 2007251)) (lf 3506559))) (node (node (node (lf 1155205) (lf 15436144742) (lf 1155205) (lf 1155205)) (node (lf 9002839869819446395028) (lf 138550948364346) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510338139) (lf 16846028880) (lf 6510338139) (lf 6510338139)) (node (lf 14020088513050675216444) (lf 855785088431390776) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013723795) (lf 1135039056419192944) (lf 12013723795) (lf 12013723795)) (node (lf 12752191664) (lf 136354743648356) (lf 12752191664) (lf 12752191664)) (node (lf 66528037642341) (lf 7010438366023221690382) (lf 66528037642341) (lf 66528037642341)) (lf 3424567)) (node (node (lf 12013854883) (lf 1144008871808598060) (lf 12013854883) (lf 12013854883)) (node (lf 6241787917) (lf 1135026961187078234) (lf 6241787917) (lf 6241787917)) (node (lf 16980517101) (lf 7305793440084505690132) (lf 16980517101) (lf 16980517101)) (lf 3506533)) (node (node (lf 26941055082509) (lf 9298194940028278063156) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 124804636573718) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131093) (lf 96768029491236) (lf 8121131093) (lf 8121131093)) (lf 1080958476085460997))) (node (node (node (lf 335877) (lf 126452763508820) (lf 335877) (lf 335877)) (node (lf 31339772813337) (lf 9371909862027747311674) (lf 31339772813337) (lf 31339772813337)) (node (lf 12986944728738600517712) (lf 78074720927756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678942) (lf 972881979022753852) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10134634630) (lf 8855247897879028072492) (lf 10134634630) (lf 10134634630)) (node (lf 1026930679425286276) (lf 119853210615892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 6493992582353198022670) (lf 132506789388457) (lf 132506789388457)) (lf 3326269)) (node (node (lf 8412490009117514285188) (lf 1026919677798301748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16107839688) (lf 1144039658134208608) (lf 16107839688) (lf 16107839688)) (node (lf 1974385) (lf 84672461881366) (lf 1974385) (lf 1974385)) (lf 3441009)) (node (node (lf 3288653839) (lf 14362001462) (lf 3288653839) (lf 3288653839)) (node (lf 66526963769431) (lf 1022421580024102948) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 8191237164420267802660) (lf 8523817079) (lf 8523817079)) (lf 98965106982964))) (node (node (node (lf 1812062219) (lf 1144031962157006934) (lf 1812062219) (lf 1812062219)) (node (lf 94905178124558541550665754) (lf 9372026955618059157562) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280644) (lf 90169349013516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 107764890763326) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 9150422824656682041388) (lf 14698111115) (lf 14698111115)) (node (lf 5436416071) (lf 1080990361923141716) (lf 5436416071) (lf 5436416071)) (node (lf 1007727) (lf 107761669537806) (lf 1007727) (lf 1007727)) (lf 3342675)) (node (node (lf 3825541159) (lf 131953475846196) (lf 3825541159) (lf 3825541159)) (node (lf 51133264076883) (lf 9372026979807314968678) (lf 51133264076883) (lf 51133264076883)) (node (lf 1085498367650955440) (lf 8191291199919214952470) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3473785)) (node (node (lf 1466419) (lf 1117010363385823286) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 1022438073504071728) (lf 52232909905947) (lf 52232909905947)) (node (lf 16577781975) (lf 990883183661121574) (lf 16577781975) (lf 16577781975)) (lf 8926265398)))) (node (node (node (node (lf 1204363) (lf 1135009369605242938) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593337380) (lf 1144046255204073526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869909) (lf 1022425980218163268) (lf 6241869909) (lf 6241869909)) (node (lf 2056315) (lf 1044931877553012784) (lf 2056315) (lf 2056315))) (node (node (lf 5435957261) (lf 1117018059967332359) (lf 5435957261) (lf 5435957261)) (node (lf 8523341883) (lf 125358956118106) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 8191291194421656813580) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 120960238452816) (lf 3522861) (lf 3522861))) (node (node (lf 4228046863) (lf 9150548925446248644652) (lf 4228046863) (lf 4228046863)) (node (lf 745547) (lf 1144031961552781398) (lf 745547) (lf 745547)) (node (lf 1941613) (lf 8191147083631627206676) (lf 1941613) (lf 1941613)) (lf 3539291)) (node (node (lf 3959791659) (lf 8855419039062914973748) (lf 3959791659) (lf 3959791659)) (node (lf 65427317907527) (lf 1022399588717477908) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023635) (lf 8191345245313766752282) (lf 2023635) (lf 2023635)) (lf 810742499852582956))) (node (node (node (lf 1105927) (lf 16644104312) (lf 1105927) (lf 1105927)) (node (lf 34638441930791) (lf 102261024522298) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364451415) (lf 14496325720) (lf 69825364451415) (lf 69825364451415)) (node (lf 1139548161054703836) (lf 7969876246530466807864) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7748434236364146507923) (lf 1144050653720461432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (node (lf 108807456308923179341512744) (lf 8191029986742780477454) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277113)) (node (node (lf 55528894308389) (lf 8855473077860397006892) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124504285802479628) (lf 9150612001129799385178) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16980484269) (lf 114359142055956) (lf 16980484269) (lf 16980484269)) (lf 3424615)) (node (node (lf 90673421238059478307651596) (lf 9372080995515052818484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609976533143) (lf 1022435872735952918) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 8117396144929766834212) (lf 8389566517) (lf 8389566517)) (lf 1135001673023848492))) (node (node (node (lf 598057) (lf 136348502523988) (lf 598057) (lf 598057)) (node (lf 11511025036863824265240) (lf 9150566947541339553850) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1585320401323098192) (lf 7231790286609372577804) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9408965512754617893054) (lf 936856480001851452) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825410071) (lf 11543167020) (lf 3825410071) (lf 3825410071)) (node (lf 12027664485213765386246) (lf 1117012562409111636) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803241) (lf 91268994875406) (lf 136905372803241) (lf 136905372803241)) (lf 3490115)) (node (node (lf 1368103) (lf 1144013269854765108) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 1135039055815114848) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992432) (lf 91269531746326) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3359091)) (node (node (lf 11142328850567661961254) (lf 16107044918) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 103971162662587912732344344) (lf 16845668388) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800679) (lf 120957285662756) (lf 8523800679) (lf 8523800679)) (lf 1035926879402246196))) (node (node (node (lf 10403045515) (lf 1026940570868416602) (lf 10403045515) (lf 10403045515)) (node (lf 1126004372998078634) (lf 14362001492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 134705812644037) (lf 91268860657676) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260685) (lf 8117540274411494113342) (lf 3260685) (lf 3260685))) (node (node (lf 1269901) (lf 119858310889516) (lf 1269901) (lf 1269901)) (node (lf 7047028805) (lf 1117024657037197396) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 8191345238716696985614) (lf 811051) (lf 811051)) (lf 3473749)) (node (node (lf 3825606697) (lf 981883680853753908) (lf 3825606697) (lf 3825606697)) (node (lf 46734814781461) (lf 9298276037806919712880) (lf 46734814781461) (lf 46734814781461)) (node (lf 958547) (lf 120956346138646) (lf 958547) (lf 958547)) (lf 3375485)) (node (node (lf 3959873587) (lf 1026940568519524406) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357895706) (lf 1022421581366280248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 8117450189224807006246) (lf 66527500640313) (lf 66527500640313)) (lf 126452897726518))))) (node (node (node (node (node (lf 155659) (lf 139646903238710) (lf 155659) (lf 155659)) (node (lf 12550824083) (lf 125351037239350) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 124807723647036) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496542763149099064) (lf 120957419880486) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3020038157) (lf 126452763508832) (lf 3020038157) (lf 3020038157)) (node (lf 33539064504365) (lf 16643981396) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229124) (lf 8560081960708442816524) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277077) (lf 127556100358206) (lf 3277077) (lf 3277077))) (node (node (lf 1220749) (lf 139649520484396) (lf 1220749) (lf 1220749)) (node (lf 14027399367) (lf 1144052852273938516) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 82473304375316) (lf 1941707) (lf 1941707)) (lf 3490135)) (node (node (lf 12416524455) (lf 1116991671688134708) (lf 12416524455) (lf 12416524455)) (node (lf 102762974726248130400632900) (lf 1130511268005314572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811091) (lf 7010555466210603302938) (lf 811091) (lf 811091)) (lf 3506557))) (node (node (node (lf 1597603) (lf 1106004) (lf 1597603) (lf 1597603)) (node (lf 99517816152213) (lf 117660227125306) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389402717) (lf 1022439174492110918) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 108863462883376) (lf 2072827) (lf 2072827))) (node (node (lf 5570207763) (lf 1080990363332509798) (lf 5570207763) (lf 5570207763)) (node (lf 1040447) (lf 139652607492186) (lf 1040447) (lf 1040447)) (node (lf 9076870068535266394278) (lf 120955675049996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211569) (lf 127557845188696) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 9150566939844758159404) (lf 2617548835) (lf 2617548835)) (node (lf 5436432453) (lf 9298239994716249522262) (lf 5436432453) (lf 5436432453)) (node (lf 8389501029) (lf 8117396136133673811988) (lf 8389501029) (lf 8389501029)) (lf 3473761)) (node (node (lf 12550774955) (lf 1080962874132398132) (lf 12550774955) (lf 12550774955)) (node (lf 122610110882003) (lf 1130511268542185492) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 747687702123823140) (lf 1859795) (lf 1859795)) (lf 11543830572))) (node (node (node (lf 1171591) (lf 17046757502) (lf 1171591) (lf 1171591)) (node (lf 65424633159703) (lf 1144016568389894202) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967062742) (lf 15571116136) (lf 14967062742) (lf 14967062742)) (node (lf 2089087) (lf 118759604551736) (lf 2089087) (lf 2089087))) (node (node (lf 83418980840614172431630340) (lf 810742494550982700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1613893) (lf 138555109113976) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 7674539167076483022862) (lf 136905372803303) (lf 136905372803303)) (lf 3473723)) (node (node (lf 88255274414894044227608580) (lf 9372062976718496792620) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7584096337) (lf 9372026973210245202010) (lf 7584096337) (lf 7584096337)) (node (lf 8523735143) (lf 6493947550754970746902) (lf 8523735143) (lf 8523735143)) (lf 3391851)) (node (node (lf 792728653582860428) (lf 102261024309302) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571222) (lf 15234940950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 972867685371576356) (lf 16712114405) (lf 16712114405)) (lf 837768495663366196))) (node (node (node (lf 1384581) (lf 139646903238740) (lf 1384581) (lf 1384581)) (node (lf 16711622837) (lf 1080966172667281466) (lf 16711622837) (lf 16711622837)) (node (lf 1876195) (lf 82472767504396) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 990910671452045372) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 1135001672419295276) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 138546787385428) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 101164599672846) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342663)) (node (node (lf 1035920284480454790) (lf 8412553066105004310580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107586579) (lf 9371981942711529554020) (lf 6107586579) (lf 6107586579)) (node (lf 132507191877809) (lf 10066821142) (lf 132507191877809) (lf 132507191877809)) (lf 3539315)) (node (node (lf 7583703085) (lf 6443139126) (lf 7583703085) (lf 7583703085)) (node (lf 14564376776) (lf 16845684774) (lf 14564376776) (lf 14564376776)) (node (lf 7986667575) (lf 8560081975002093977638) (lf 7986667575) (lf 7986667575)) (lf 1135006071204577332)))) (node (node (node (node (lf 1204357) (lf 102263507648570) (lf 1204357) (lf 1204357)) (node (lf 31339638579221) (lf 139646433230902) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029609626) (lf 1859644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136904835801273) (lf 7231952435987167510576) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9597698182) (lf 138547525812320) (lf 9597698182) (lf 9597698182)) (node (lf 1423171021246464044) (lf 14362083414) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003074083391570215076) (lf 855760899175579660) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359011) (lf 118760409858116) (lf 3359011) (lf 3359011))) (node (node (lf 120956615032972) (lf 1026915279752036396) (lf 120956615032972) (lf 120956615032972)) (node (lf 14564270277) (lf 9150566962934502342742) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 8560027921910960783380) (lf 1958091) (lf 1958091)) (lf 3293529)) (node (node (lf 15637749925) (lf 8412679166894570913844) (lf 15637749925) (lf 15637749925)) (node (lf 1761367) (lf 16845471756) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 7674701303260138422298) (lf 2023669) (lf 2023669)) (lf 3408255))) (node (node (node (lf 172037) (lf 1106016) (lf 172037) (lf 172037)) (node (lf 828761849185206420) (lf 126456320278586) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 1022438075651555408) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 120958090969136) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 1135033558995271782) (lf 12013707411) (lf 12013707411)) (node (lf 1564857) (lf 16643981408) (lf 1564857) (lf 1564857)) (node (lf 62129454243941) (lf 5682272792713718054926) (lf 62129454243941) (lf 62129454243941)) (lf 3473717)) (node (node (lf 11476967587) (lf 1035922479141093420) (lf 11476967587) (lf 11476967587)) (node (lf 6241738765) (lf 1026940568519573594) (lf 6241738765) (lf 6241738765)) (node (lf 8389500973) (lf 1044916484390223892) (lf 8389500973) (lf 8389500973)) (lf 3391845)) (node (node (lf 26941055131661) (lf 8855464075059188760628) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804653084887) (lf 1022408384944848918) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007157) (lf 7969786163542802956324) (lf 2007157) (lf 2007157)) (lf 1026915282100977708))) (node (node (node (lf 139271) (lf 9060483156) (lf 139271) (lf 139271)) (node (lf 93696104730988573316399126) (lf 8855401027962940342330) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690051161) (lf 6493893502061884063756) (lf 53332690051161) (lf 53332690051161)) (node (lf 14093884496544365527102) (lf 127555697705016) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3691192343) (lf 8043591158634331406380) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115941660810297348) (lf 1080981565829988436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915945) (lf 8559982882616152113166) (lf 136904835915945) (lf 136904835915945)) (lf 3244349)) (node (node (lf 125906229469349) (lf 98961684086836) (lf 125906229469349) (lf 125906229469349)) (node (lf 1712328) (lf 1035953265466703968) (lf 1712328) (lf 1712328)) (node (lf 17114734831) (lf 8117261029244364079126) (lf 17114734831) (lf 17114734831)) (lf 3285391)) (node (node (lf 1062944631225090188) (lf 1135009369000722486) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 1022408385884373028) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 11006345252) (lf 16443547829) (lf 16443547829)) (lf 98961684070407))) (node (node (node (lf 1006739467) (lf 1026938371845161046) (lf 1006739467) (lf 1006739467)) (node (lf 33539064487963) (lf 9150611983537613340730) (lf 33539064487963) (lf 33539064487963)) (node (lf 1876069) (lf 7674584201973245181964) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 15570108476) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 8043618180232095678508) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 1117018059967332436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 8191210130727875624974) (lf 893003) (lf 893003)) (lf 3490125)) (node (node (lf 1384489) (lf 117659824472116) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 9372063007504822370404) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 8560145016600784257046) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3408249)) (node (node (lf 16174686381) (lf 139646433132598) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 936845486160740400) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 101166210285606) (lf 16712130775) (lf 16712130775)) (lf 1089590)))) (node (node (node (node (lf 1204359) (lf 1035930177937129530) (lf 1204359) (lf 1204359)) (node (lf 33538930286613) (lf 1135033558256894006) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555817045) (lf 12751495230) (lf 53332555817045) (lf 53332555817045)) (node (lf 9187586568371679461560) (lf 855780690384879664) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3288473615) (lf 1035953267547095140) (lf 3288473615) (lf 3288473615)) (node (lf 4228341815) (lf 138552827412566) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798918) (lf 104463000387596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375405) (lf 8191327260602071187536) (lf 3375405) (lf 3375405))) (node (node (lf 4228079631) (lf 1144008871808499756) (lf 4228079631) (lf 4228079631)) (node (lf 15638143177) (lf 1035945568885276758) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 7010510426915794632724) (lf 2056363) (lf 2056363)) (lf 3440987)) (node (node (lf 8560118009301034123428) (lf 981883681256456244) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232775720983) (lf 1022438071222370318) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 104463939911706) (lf 2007219) (lf 2007219)) (lf 3539327))) (node (node (node (lf 1220741) (lf 16107217008) (lf 1220741) (lf 1220741)) (node (lf 1098977826827436180) (lf 139650460008506) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701911) (lf 1022438076188426328) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020088513050138345532) (lf 990893079265771576) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14161207443) (lf 1144046255673950320) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 138553766936676) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738601) (lf 7674521152677973508110) (lf 66527500738601) (lf 66527500738601)) (lf 3473719)) (node (node (lf 8338730055520019054755) (lf 8855464070661142249516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6241689613) (lf 1144034160576036954) (lf 6241689613) (lf 6241689613)) (node (lf 16175177901) (lf 7674728321559367811092) (lf 16175177901) (lf 16175177901)) (lf 3539301)) (node (node (lf 33538393350157) (lf 9371981916323250487348) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804250415255) (lf 1022425977131155478) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131061) (lf 828752495416639524) (lf 8121131061) (lf 8121131061)) (lf 1080958477495304236))) (node (node (node (lf 335889) (lf 131950321729620) (lf 335889) (lf 335889)) (node (lf 66524279136309) (lf 981886979791339578) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401457348696) (lf 6051198665889813790732) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555360443678910) (lf 990896377800671292) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14362534022) (lf 9150395803058917769260) (lf 14362534022) (lf 14362534022)) (node (lf 125357547602052) (lf 1026940568519524436) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835899593) (lf 738668408241160206) (lf 136904835899593) (lf 136904835899593)) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 1035926877187260468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16107839688) (lf 1080990361923141728) (lf 16107839688) (lf 16107839688)) (node (lf 62129856913489) (lf 6125057705276382412822) (lf 62129856913489) (lf 62129856913489)) (lf 3457393)) (node (node (lf 4228259855) (lf 14630469686) (lf 4228259855) (lf 4228259855)) (node (lf 66526963769429) (lf 1130511269615927332) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 107763145932836) (lf 8121147495) (lf 8121147495)) (lf 1026919680013271092))) (node (node (node (lf 9597722763) (lf 119855693693018) (lf 9597722763) (lf 9597722763)) (node (lf 94905178115550791936065562) (lf 9298276008120105762874) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280612) (lf 747674507984289804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 108864402407486) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 9371783753541599313964) (lf 14698373275) (lf 14698373275)) (node (lf 5973286983) (lf 1117019159478976596) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 108861181181966) (lf 909387) (lf 909387)) (lf 3375445)) (node (node (lf 7046766631) (lf 136351522422836) (lf 7046766631) (lf 7046766631)) (node (lf 48933972369477) (lf 9298276032309361573990) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085497268139327664) (lf 114359276273686) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3506553)) (node (node (lf 3691421747) (lf 1135024762163740726) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 15235153968) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 11140562982) (lf 2039929) (lf 2039929)) (lf 6442893319)))) (node (node (node (node (lf 1335435) (lf 1144016568389681157) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337364) (lf 1135043453861691446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718605909) (lf 15235317828) (lf 68725718605909) (lf 68725718605909)) (node (lf 1024123) (lf 11811651632) (lf 1024123) (lf 1024123))) (node (node (lf 5436219409) (lf 1135032459349426276) (lf 5436219409) (lf 5436219409)) (node (lf 8523341883) (lf 126458467762266) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 114358605185036) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408175) (lf 122059750096976) (lf 3408175) (lf 3408175))) (node (node (lf 6375530511) (lf 9371909854331165917228) (lf 6375530511) (lf 6375530511)) (node (lf 614411) (lf 9298185951520720978006) (lf 614411) (lf 614411)) (node (lf 7584194661) (lf 96766955749396) (lf 7584194661) (lf 7584194661)) (lf 3318163)) (node (node (lf 483371) (lf 9298140896832749518900) (lf 483371) (lf 483371)) (node (lf 52232641372183) (lf 1022407285298987028) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 120956614574106) (lf 2023603) (lf 2023603)) (lf 810742499986800684))) (node (node (node (lf 122887) (lf 16912523388) (lf 122887) (lf 122887)) (node (lf 34638441930775) (lf 1026922976333430842) (lf 34638441930775) (lf 34638441930775)) (node (lf 6376087639) (lf 15235481688) (lf 6376087639) (lf 6376087639)) (node (lf 139105000128748) (lf 8117450199120411656248) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1220629) (lf 1144050653854679160) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 138553901154406) (lf 14161584323) (lf 14161584323)) (node (lf 108807751456828358694338600) (lf 8559964868217642598414) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309881)) (node (node (lf 55528894341157) (lf 9298194935630231552044) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124504285399777292) (lf 9371972930014716657754) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1957999) (lf 118757188632596) (lf 1957999) (lf 1957999)) (lf 3457383)) (node (node (lf 90673421238057828838834188) (lf 12482723894) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 135804653068439) (lf 1022438071759241238) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564565) (lf 8560118002699601379364) (lf 7852564565) (lf 7852564565)) (lf 1144008872278605868))) (node (node (node (lf 79791760605869320014184452) (lf 138546787287045) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11511308765289750364184) (lf 9298140900131284402234) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 827491) (lf 7674512144379207122956) (lf 827491) (lf 827491)) (node (lf 3162371) (lf 1044942872669356092) (lf 3162371) (lf 3162371))) (node (node (lf 5972893719) (lf 94563637575724) (lf 5972893719) (lf 5972893719)) (node (lf 12027736542807803314182) (lf 1135026961187029076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9150666052579048063176) (lf 792711603769704462) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260741)) (node (node (lf 30239321546787) (lf 102266661453876) (lf 30239321546787) (lf 30239321546787)) (node (lf 5704933443) (lf 1144046255204073568) (lf 5704933443) (lf 5704933443)) (node (lf 111225344864161882050265136) (lf 7010555464011580047382) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3391859)) (node (node (lf 11142328850567259275278) (lf 16643981366) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 103972048106303450790821912) (lf 1022418281623388198) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800663) (lf 122056797306916) (lf 8523800663) (lf 8523800663)) (lf 1080962875541815348))) (node (node (node (lf 11476787339) (lf 1035947770123173978) (lf 11476787339) (lf 11476787339)) (node (lf 1126004372998078618) (lf 14630469716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134705812644005) (lf 6789194529629104635916) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293453) (lf 8560262132181328658494) (lf 3293453) (lf 3293453))) (node (node (lf 1810587) (lf 11543511084) (lf 1810587) (lf 1810587)) (node (lf 5973352521) (lf 1135039055815114836) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 120955809267726) (lf 614443) (lf 614443)) (lf 3490133)) (node (node (lf 7046832169) (lf 98962489638964) (lf 7046832169) (lf 7046832169)) (node (lf 51133264076869) (lf 9372081028500401651824) (lf 51133264076869) (lf 51133264076869)) (node (lf 958515) (lf 122055857782806) (lf 958515) (lf 958515)) (lf 3391869)) (node (node (lf 12550840499) (lf 1080983764853276726) (lf 12550840499) (lf 12550840499)) (node (lf 104576584816600607743361050) (lf 990893079735795768) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466164312) (lf 108862791794726) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 131950321729590))))) (node (node (node (node (node (lf 286731) (lf 139647037456438) (lf 286731) (lf 286731)) (node (lf 1482805) (lf 126450683084854) (lf 1482805) (lf 1482805)) (node (lf 122610245066907) (lf 124808529051708) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775325369) (lf 122056931524646) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9887652990688889487364) (lf 131950321729632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 68723570860085) (lf 16912449620) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229092) (lf 96766418878476) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293461) (lf 8191291225207982391364) (lf 3293461) (lf 3293461))) (node (node (lf 1810581) (lf 963864884029325356) (lf 1810581) (lf 1810581)) (node (lf 14564270279) (lf 981902372954128470) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 84672327663636) (lf 1941675) (lf 1941675)) (lf 3178841)) (node (node (lf 15637749927) (lf 1135006070466052148) (lf 15637749927) (lf 15637749927)) (node (lf 102762974726248130400632852) (lf 1022431474018287628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811059) (lf 96767358402586) (lf 811059) (lf 811059)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 14362402902) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702591025317) (lf 119859250413626) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369941) (lf 1044959921408114758) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 114361021104176) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 1117019160351539302) (lf 1812127763) (lf 1812127763)) (node (lf 17114325179) (lf 15301640288) (lf 17114325179) (lf 17114325179)) (node (lf 9076843046387410583718) (lf 122055186694156) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 122060555403356) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 9298140892434703007788) (lf 2885984291) (lf 2885984291)) (node (lf 5436432397) (lf 9372026971011221946454) (lf 5436432397) (lf 5436432397)) (node (lf 893029) (lf 101165002326036) (lf 893029) (lf 893029)) (lf 3490145)) (node (node (lf 12550758563) (lf 1135006070466150452) (lf 12550758563) (lf 12550758563)) (node (lf 119311441748167) (lf 15234924564) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 7010510435711887654948) (lf 1859763) (lf 1859763)) (lf 94566926155820))) (node (node (node (lf 1237127) (lf 117656804573268) (lf 1237127) (lf 1237127)) (node (lf 93694038668630720082395158) (lf 8043744288718243676218) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139652943790294) (lf 16846225512) (lf 139652943790294) (lf 139652943790294)) (node (lf 14093884496544902529118) (lf 8191345261806441168952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182981059645284720644) (lf 6862999537914772619308) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 6778560579) (lf 139654620758136) (lf 6778560579) (lf 6778560579)) (node (lf 132506789404873) (lf 7969687072256372719630) (lf 132506789404873) (lf 132506789404873)) (lf 3506491)) (node (node (lf 99517413499043) (lf 9372080991117006307372) (lf 99517413499043) (lf 99517413499043)) (node (lf 6510223377) (lf 9298276025712291807322) (lf 6510223377) (lf 6510223377)) (node (lf 909415) (lf 7010456384819777716246) (lf 909415) (lf 909415)) (lf 3457387)) (node (node (lf 1062946280693907620) (lf 1026922976333217846) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076770979996205891734) (lf 16845553686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114357) (lf 990882084149493796) (lf 16712114357) (lf 16712114357)) (lf 12080685108))) (node (node (node (lf 1646725) (lf 139646433132551) (lf 1646725) (lf 1646725)) (node (lf 16711622825) (lf 1135009369001033786) (lf 16711622825) (lf 16711622825)) (node (lf 1892579) (lf 6125057699778824273932) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 14496235580) (lf 3514795) (lf 3514795))) (node (node (lf 6107389979) (lf 1144008871808253996) (lf 6107389979) (lf 6107389979)) (node (lf 127008023044291) (lf 139646433230932) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052578913616040) (lf 9529950222) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375437)) (node (node (lf 1035920284480454790) (lf 8855274923874838855732) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 102157552558725185994768402) (lf 9298240002412830916708) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507057660081) (lf 7674701301061115166742) (lf 132507057660081) (lf 132507057660081)) (lf 3252619)) (node (node (lf 11216124826914660876304) (lf 125351037141046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16644776150) (lf 124806381404208) (lf 16644776150) (lf 16644776150)) (node (lf 113039213253971785714155574) (lf 96768163708966) (lf 113039213253971785714155574) (lf 113039213253971785714155574)) (lf 1144013270325116980)))) (node (node (node (node (lf 1335429) (lf 1026922978548154426) (lf 1335429) (lf 1335429)) (node (lf 33538661834773) (lf 1117018059967332406) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224362949183415074970) (lf 2056252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1121531563521933528) (lf 8191183127821809025072) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 9597698182) (lf 139646903238752) (lf 9597698182) (lf 9597698182)) (node (lf 1423205656064065580) (lf 125358687682646) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 65428391796839) (lf 972854491232043020) (lf 65428391796839) (lf 65428391796839)) (node (lf 3457315) (lf 8191345268403510935620) (lf 3457315) (lf 3457315))) (node (node (lf 1812127759) (lf 1080958476085788716) (lf 1812127759) (lf 1812127759)) (node (lf 15638012101) (lf 9298140915524447191126) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 90169885884436) (lf 1958059) (lf 1958059)) (lf 3342681)) (node (node (lf 12416589993) (lf 8855401024664405458996) (lf 12416589993) (lf 12416589993)) (node (lf 48934106587207) (lf 1022399588314824718) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056437) (lf 7969849208440028119066) (lf 2056437) (lf 2056437)) (lf 3441023))) (node (node (node (lf 303109) (lf 15301910628) (lf 303109) (lf 303109)) (node (lf 1098979476296319140) (lf 131953878499386) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690034775) (lf 13959454800) (lf 53332690034775) (lf 53332690034775)) (node (lf 14020088513050675347548) (lf 122057602613296) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14161191059) (lf 1144040758115811430) (lf 14161191059) (lf 14161191059)) (node (lf 1564849) (lf 16912449632) (lf 1564849) (lf 1564849)) (node (lf 66527500755045) (lf 6124994650483552600078) (lf 66527500755045) (lf 66527500755045)) (lf 3359031)) (node (node (lf 12013838499) (lf 1080958476085887020) (lf 12013838499) (lf 12013838499)) (node (lf 6241787973) (lf 1035947767908532314) (lf 6241787973) (lf 6241787973)) (node (lf 892973) (lf 9932603412) (lf 892973) (lf 892973)) (lf 3424613)) (node (node (lf 33538124898317) (lf 9371972909123995729972) (lf 33538124898317) (lf 33538124898317)) (node (lf 122610110881943) (lf 1022413882503069718) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389599349) (lf 8191147092427720228900) (lf 8389599349) (lf 8389599349)) (lf 1035922481221517356))) (node (node (node (lf 204807) (lf 125353251864660) (lf 204807) (lf 204807)) (node (lf 1515577) (lf 9150548933142830039098) (lf 1515577) (lf 1515577)) (node (lf 53332690018385) (lf 639588116927201292) (lf 53332690018385) (lf 53332690018385)) (node (lf 115457101795695841518534718) (lf 882809985133166652) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5838921751) (lf 810742497369554988) (lf 5838921751) (lf 5838921751)) (node (lf 125907571876035) (lf 1135024762163740756) (lf 125907571876035) (lf 125907571876035)) (node (lf 136905372803301) (lf 84671925010446) (lf 136905372803301) (lf 136905372803301)) (lf 3277117)) (node (node (lf 125906229502117) (lf 981883680853508148) (lf 125906229502117) (lf 125906229502117)) (node (lf 16107839688) (lf 1080989262411497568) (lf 16107839688) (lf 16107839688)) (node (lf 17114718439) (lf 8191048005539336503318) (lf 17114718439) (lf 17114718439)) (lf 3375473)) (node (node (lf 1062946280693858444) (lf 1144016568389681206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348821) (lf 1022418281489170468) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982748852) (lf 104464611000356) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 981883683873701940))) (node (node (node (lf 1812045835) (lf 1035945571099918422) (lf 1812045835) (lf 1812045835)) (node (lf 33539064422427) (lf 9371972912422530613306) (lf 33539064422427) (lf 33539064422427)) (node (lf 59930430971941) (lf 7969732107153134878732) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227913) (lf 7969876249829001691198) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 837764095133827116) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 1135032458745249876) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 8560145012202737745934) (lf 892971) (lf 892971)) (lf 3244369)) (node (node (lf 2751782949) (lf 119858847760436) (lf 2751782949) (lf 2751782949)) (node (lf 14698569923) (lf 9372081021903331885156) (lf 14698569923) (lf 14698569923)) (node (lf 8892402629997261095088) (lf 104463671476246) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3424633)) (node (node (lf 16174686377) (lf 117654187327542) (lf 16174686377) (lf 16174686377)) (node (lf 52233044189267) (lf 1022435874480783408) (lf 52233044189267) (lf 52233044189267)) (node (lf 17114783975) (lf 855775192826740774) (lf 17114783975) (lf 17114783975)) (lf 1105974)))) (node (node (node (node (lf 1335431) (lf 1080966174076698682) (lf 1335431) (lf 1335431)) (node (lf 31339638464533) (lf 1144040757645852726) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321755) (lf 15235268670) (lf 6510321755) (lf 6510321755)) (node (lf 1121531562716496056) (lf 972874282441343024) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5435957263) (lf 1080989263820882020) (lf 5435957263) (lf 5435957263)) (node (lf 69823216705591) (lf 139652339056726) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 8191237151226128269324) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440941) (lf 118761215164496) (lf 3440941) (lf 3440941))) (node (node (lf 6375563279) (lf 963864884700430380) (lf 6375563279) (lf 6375563279)) (node (lf 1663051) (lf 1080981565830070358) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 7231871355800711905300) (lf 1663147) (lf 1663147)) (lf 3473755)) (node (node (lf 1400875) (lf 8412697181293080428596) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 15234875406) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 114359544709146) (lf 2056439) (lf 2056439)) (lf 8925921287))) (node (node (node (lf 1351813) (lf 16107233392) (lf 1351813) (lf 1351813)) (node (lf 1098979476296204436) (lf 963872580610719802) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510338135) (lf 1022439175700070488) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 12348522552) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013756563) (lf 1144046255808168048) (lf 12013756563) (lf 12013756563)) (node (lf 97322144410151951708749891) (lf 139653278580836) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66528037642313) (lf 7969669057857863204878) (lf 66528037642313) (lf 66528037642313)) (lf 3522871)) (node (node (lf 1351717) (lf 9298185928430976794668) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802479684) (lf 8486529214475047567450) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16980484325) (lf 8560172037099036901396) (lf 16980484325) (lf 16980484325)) (lf 3359079)) (node (node (lf 33538124849165) (lf 9372026952319524274228) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609976631495) (lf 1022431474689376278) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 7010591500505180471332) (lf 8389566565) (lf 8389566565)) (lf 1080958476085460999))) (node (node (node (lf 598033) (lf 136348368306260) (lf 598033) (lf 598033)) (node (lf 66524279136297) (lf 8412697184591615311930) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401457348688) (lf 6493920523659648335884) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443547838) (lf 1044939574134423612) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 117657878806662) (lf 9371756731943835041836) (lf 117657878806662) (lf 117657878806662)) (node (lf 125357748953220) (lf 1035947767908483156) (lf 125357748953220) (lf 125357748953220)) (node (lf 136904835899561) (lf 90169483231246) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 1080962874132054068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728595) (lf 1135033558256894048) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 738672806287671318) (lf 62129454063665) (lf 62129454063665)) (lf 3482023)) (node (node (lf 4228177935) (lf 786486) (lf 4228177935) (lf 4228177935)) (node (lf 66526963769417) (lf 1022425978070679588) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147479) (lf 8117540260117842952228) (lf 8121147479) (lf 8121147479)) (lf 1026919680147488820))) (node (node (node (lf 11476770955) (lf 119855827910746) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124557991190806554) (lf 9372062984415078187066) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076771388835266596) (lf 7010510422517748121612) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 8117504245614475083838) (lf 3195149) (lf 3195149))) (node (node (lf 981886983751221386) (lf 11543412780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7047028807) (lf 1135033558256894036) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 114358739402766) (lf 909355) (lf 909355)) (lf 3391829)) (node (node (lf 3288670245) (lf 138550545711156) (lf 3288670245) (lf 3288670245)) (node (lf 48933972369429) (lf 9372063008604333998182) (lf 48933972369429) (lf 48933972369429)) (node (lf 974965) (lf 118757322850326) (lf 974965) (lf 974965)) (lf 3187075)) (node (node (lf 3959857203) (lf 1144031961552699446) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 16845766704) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440295513) (lf 7231979452087373643814) (lf 66528440295513) (lf 66528440295513)) (lf 125353251864630)))) (node (node (node (node (lf 1597579) (lf 1144016568860000314) (lf 1597579) (lf 1597579)) (node (lf 93091568007182266614972436) (lf 1144050653250650166) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8389369947) (lf 16845930564) (lf 8389369947) (lf 8389369947)) (node (lf 1040507) (lf 104465416306736) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 1135032459483644004) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 131956025983066) (lf 516151) (lf 516151)) (node (lf 128108608413863) (lf 8117540246923703418892) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440943) (lf 8560280160873489334360) (lf 3440943) (lf 3440943))) (node (node (lf 6375858199) (lf 981879283209945132) (lf 6375858199) (lf 6375858199)) (node (lf 14698504387) (lf 9371972927815693402198) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 7010591491709087449108) (lf 8389533805) (lf 8389533805)) (lf 3375457)) (node (node (lf 3959775267) (lf 9371927873127721943092) (lf 3959775267) (lf 3959775267)) (node (lf 103367511432038939215151174) (lf 1022413882368851988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 122056126218266) (lf 2056419) (lf 2056419)) (lf 94566925910060))) (node (node (node (lf 188423) (lf 16912539772) (lf 188423) (lf 188423)) (node (lf 31339772698647) (lf 1080966172667183162) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523604059) (lf 16846094424) (lf 8523604059) (lf 8523604059)) (node (lf 139105000128732) (lf 107764488110136) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 46732801122323) (lf 1144052852743716988) (lf 46732801122323) (lf 46732801122323)) (node (lf 13624729795) (lf 136355548954736) (lf 13624729795) (lf 13624729795)) (node (lf 108807751488355205487591464) (lf 82472901722126) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359035)) (node (node (lf 88253503491431971867082756) (lf 9371981911925203976236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124504285802430476) (lf 8855473103149164445786) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584211047) (lf 120956211920916) (lf 7584211047) (lf 7584211047)) (lf 3539303)) (node (node (lf 97318390292645) (lf 102260219002934) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804116066455) (lf 1022439171270885398) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 101166076067876) (lf 7852564533) (lf 7852564533)) (lf 1144008872412823596))) (node (node (node (lf 1106053) (lf 138547391594580) (lf 1106053) (lf 1106053)) (node (lf 11511308765289750265880) (lf 9371927876426256826426) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 843875) (lf 81373255860236) (lf 843875) (lf 843875)) (node (lf 3227907) (lf 13153894460) (lf 3227907) (lf 3227907))) (node (node (lf 3825410069) (lf 981879282806997036) (lf 3825410069) (lf 3825410069)) (node (lf 98531217821732469624815622) (lf 125351037239380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063144) (lf 7010555459613533536270) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661)) (node (node (lf 3691307043) (lf 837768492375031860) (lf 3691307043) (lf 3691307043)) (node (lf 5704933395) (lf 1144052852273938528) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510795824) (lf 8191147084731138834454) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3424627)) (node (node (lf 1450033) (lf 16912449590) (lf 1450033) (lf 1450033)) (node (lf 103972048137830297584074776) (lf 1022424878693253158) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800631) (lf 127554355527716) (lf 8523800631) (lf 8523800631)) (lf 1116991672560844852))) (node (node (node (lf 13624270987) (lf 1080983766262743130) (lf 13624270987) (lf 13624270987)) (node (lf 1126004372998013082) (lf 786516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 128108474179749) (lf 7674638245168773726220) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 118760007204926) (lf 3178773) (lf 3178773))) (node (node (lf 10403094669) (lf 125355869110316) (lf 10403094669) (lf 10403094669)) (node (lf 7047094345) (lf 1144046255204073556) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 122055320911886) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359063)) (node (node (lf 7046897705) (lf 1026919677798547508) (lf 7046897705) (lf 7046897705)) (node (lf 51133264076821) (lf 9372081032898448162936) (lf 51133264076821) (lf 51133264076821)) (node (lf 974947) (lf 127553416003606) (lf 974947) (lf 974947)) (lf 3416479)) (node (node (lf 12148170915) (lf 1117012562409111606) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825607806998102042) (lf 15235219512) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466164280) (lf 114360350015526) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 136348368306230))))))
set_option maxRecDepth 524288 in
private def p27852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b25d4c56909b62ea25fbc42715a52ea6035804500922ea221dc43b085e10c454b443b956210ec5464bdb886a2a2a56ecadd082e106c5724add9666108456e4ba997ca2e640e98bf6926f273414d8a20915b1dc4359489f8b7e20563b8875f8ebe162a3fdcfa30d891ec63bc86768b3f1eb4408859f0b2e142c2c7856d0c22063c3d887fb00d63c3402584a5126e22b23d8c7b10ff700dc01c8c4717b611c460f47db85120a1c3cd47b18b1e165c308818f0c4e167c285862b00d63c3400b804b094a09940f682ab113e24dc40a88b10fb61fec3d8813d050e0a5c6e04937988e2f942498c2a8f5b20442cf85970a16163c3d684cf0ada12143088487031e00e40358017113f063c13281ed02a11eb63d688118b2e142c2c784d90ad60c4430747ad8f5a18ac55a8c0f04ca204477c880f050e1f52408c811050e1f5a3d6c5970b1e184426d84d91802303c44f87ad050a0a1c10a89371f6a2ea244fc62b1022203c03547ad8b46163c7d98231006a1eb444f806a8f5b0a2401a8fb50f5a01aa7dac51503da04140e54fb38fae1f54035487b858a0e1243cc87b10f201aa7d8c6c10d6119c633880c30e9a1a1278dc05d1e361c2a7d7c66f0ece1bba7d6c8a1114601aa7d5c1ef00d53ad675a85b909da18ba7d4c62103f6039c76983f90d931b2436b871a9f17189c2f7854f0ca93ba631182970e4d1c4677487109e8b17947c5427b84f61952381c7710e051d0e27f85591e8a1d0a7d3c6d70d913e9635a8fa38eae1cf2798c4ff1e621b12797c623052e3cba7d0c62303f63e7e14a82708c931e2435f861f0c92160c1384f9d8e4211527cdceef0ef53e661b0842f07ed3e5e31180e708660fea7cac1b50abd3e4e3bf87209f2303d475e4f8f8bb615143234f8d8a2216942074f8b819e093231ec5330c793b8e187806a9d5f0d04255856a850318ac75682811d5e080c1028f568c7f18ac31f86410b2a3b8a7c4cf1b00b93ab63158517034e06a47564f878e1a1af638e86bc9f0b127c271427b8b3a09ea7c1c5410c8d1d1e3a384fe9f0315343294f7f8be2194a7aac62b0b52080c1028f5508213df6315840b0b520a0a332c6650ef93d06310831b0a563d02335c66b0ef618c27a6c6210e263d3438886470cd615dc3bd862e9ef71e2c3884f4d8c420fec1fc84f51e993de62a48ef68c9b187c32646438c56190a7bbc54d0cb126162dc89848e4f177c32547138c3a1e243c6866b0cca1dec3898f768ccf199c3934f7787f60fe4276857b0c5d3dd605880d684ff18ac13f4f73879e0e821e4c52b1edd0f0e1e4859b07853dc62a4861f0bbe0a843244f6f8c3e18bc3518f6d8c3e176c2a286489ed7117c24c46398a5616e431c4f69830e0604243416588ce11ac0b24f679d6e191a7b2c66b0e8613fa7b1c6371ec313fc3bd878b0e853d7e75b8ef69ebb061c2b647198cce1c627adc62b05013d663bf87129eaf0c847aac31f004d3d4e3238ee79dce1c4a7a8c5410c3e0a943264f4f8a76071a7a6c5810c8d3d2e234846b004d1bae3ab86ea9e93156c3be877f0ea13d1e758874e9e8b1e2c3a74f4386b6106c1fb4f418f1a199438987890cd61dec20f862f0af60fda79fc5411e7b187c3244f3b88ca14e478746a39e4e1e22334c6690d451a7e34f873b8ee21cea79cc19903ca076a79bc50f0a02071a79ac50f0a1609ea3a2c74509fd3c8e3278f2303b53cce27f87171e631d5c3a34f2f83f609c2796c19d03f609da323c61f0c8d3cae388878b0dcd3ca63888f278f161dea792c7570d413c8e35087570f213c8605580ca9e3f01240b14f1d84be017435d8f1b8e9a19c224ec049093a059211bc037030204ac0aa422d845a165411b4f198092060c0b140af86d2102a056c0af015a16aa029c05500a601bc0434f1783fa09ea78ac3a5075a16aa789c03500d50ee624f830907713c4609581529e1f18ac0d28518877301241dc4f0d8092061403546a58ef21a921dcc167004a0bb21dbc3b9076e16aa785c04b061201aa784c4670c4e17bc2d54f07820a08d2782c2ad0562387a780c1811e013c0e1568df89e03012409581669dff01240c181688dc31ddc3704efd8c3a1afc363866b0cce1dec38c83f907f615ec27686369df7189429b85c90c793be6133806a9def187c2ef82a30c9d3bd6189806a9de73bcc31b877b0cd61afc3ad827109f6162a779c4eb09de162c1388ef18ebe1dc43614eef8f161afa776c61f03f6177c13b8ec90c913bae76884529dd31e2c38f4ee78cca1e3226fc4df082139467278c8d0662394275ec62b1d793b9629d81ca9d8711742df85291d853b8e283827a9dc307f411a4edf88ba108429382cb0716085c23b4edd810604dc0e64edb88ca1212321c27d04fe165428386429db309941184ed78b861894214863e9dab0c343074ed381ce09da768ceb10e3d3b3e2e18ecd8c4a18fa765c5bb0a5a0a2c3184ec98f1a1b063bf86c09d8f07dc1384ec58c4a18f2761c13d08ed3b06315827a9d7f187c38887130cd619943bd878d0c5e13a43234ebd834a09fa75dc0e7033a0fe42c482769d73187c325878d0cca1c4c18d852f1d7216141fb4eb98c3e15240cc86491d6f13fc3c687458efe1d1275ac62106b610741fb4eb385720c0c2e282d29d631e2c3c44eaf881e16a41404ead881e137e1b78371004d137626e806909bd) (ReplayFast.packedGroup 6 0x121a245c4650915129e23384a6894b119c25244a388ce128a0a8c03702a1056601b815882ab00dc0aa4157806e055a168c03905a10b5601c82d485a700e416942d780720b5a13ec62b04f9318e30e8eca89131194244448d88ca1232320c6250c8118ee312863a90a7187442947ed8c3a1fb2354c0370d5114562988514989718a47c64165809205925f2c0391d651d760da81b118e5197632e8008811b0bcc3ae407f811a01f403f8518975338242ab8dfe94bb38c471485fb1c25228628981a9034e16ac442c36b06da009a15fc2bf05d5214e310862314b920be2e284cf0c1d204e294813d03711fb6310861f16951f662a385db0c9d1e5e67881d31bf11df65578435152912162e28ed509091afe557861988622a8a30bc6170b1a1862359c307061a0b0a354c061002e0552014c035006e2f1c014450b8f3e0a4c3d0449988be151c2f187d882c71ebc3cf87a108be151c2f18161033a2ea2014c50b107a126401c85150d6600a479381630faa1f143f385250d4316dc0ce86a882c7142c0148f27107a126435980390a2a16ec0b1852d0d42203c45081990d530a6c35446a18a1620f424c86b30052058c2858f270d420a64152881e8d4300dc09e8dce8cd73e4c3be4163893219ac14c879680531f1c01c8515105e142c41e84990d6600a4350813d08ba003c29685bb00be01940b182910c3a06643f68e570d7e1e2c39586950ef611dc0de83350c6d1fb609e8e4f006e2f9440947d982c2125a3cbc033006e30cc3d046b3806600dc61987db0f8a0a2c3d0402989321acc01487c08d531524324c61d0c9100a629682910c3a00e428a80290bea16ec3f587f70f2e06740fb8e5708ba04f435f878b0e561a54354847508ee06e410d822102fa0bec0f1878981be3c7239ec42710151ace01980370d4230cc3cd46a1852219ae24c8033006e30cc2dd861d007214543d087ab1cae149433546318b260ea430944999d8e017c032800f02c6393c01b80331e5600e428a84991e4e1a8431886b305161f9c3ec82a102c2369c0db8c768d6700d401b87bd0f361ebc15081611b4e086468a463180be01940078163006600dc01c873d0f12177c31887d50fb215240cc82a108ba05846fb8da718ee11c40d984970d3e076a318c05f00ca003c0b186310d662252318c13d054218c23c4c0370fce22847cf88ae8e7b1ef43d786b3854205846f746a1806e00cc79587f70f821e7c292813d03320a2c35081b900be01940078163006e18c40e88da88d43187434d86d70f0e3b2a318c0371b9d126602f8065001e058c727803700663cac30e80390a2a00340058291054e02340698faf0fda177c24c863105161f642a4819902c21a846aa8cd118ce04740da8f228d4306642a481b1036e3c8c631811d189518c601a80370f361ebc0b08da9042608641568d10893300e428a8065001e017c01b80331e56058c72782a71f5e0a4430e84990faa1eac44a819903ea058476585490bbe1e0c3c0877b0eae1dc43c586a10d661e240ee8fb90499126601c851500ca003c02f803700663cac0b18e4f054e3ebc2ef82910c3a14942db849910a61f642a481611b4a1cf43ab87830c611cf60cc845d006600e4350873d03b6125c0d9847118f1214e2ef8291006e07d409e8da502c2152430e88530b461e2c3c4864f087222127dfc45d0e561aa423a821b0956093c30845a38b6e149422e861d0e561aa43bd847704420e0c31b44998b6e14942ef82911c9e187401b879b0f5e15240b08da50c6207d422e87830f021d5c3b8873d0d66126424b824905b212ac23882170b453ef62db85251f7718743184fb9823a193a7d7c05f00ca003c0b180370fce228440287bd115e0a2c7cfc13d02c23692727c4671c9d3cae0f681a503913c9e2f4861a9aaf36d46ab823f1b491ab635686998eae1a62778cdcd1a5e085c71b4ec7806a00dc2e38ee08c6718743194e57833a3b1a727c4c50bd6167a69bc13d1b9934ce262854b0ad919263188f270c91345e72b84711c9d19ae33586be988f0e9c2d54233806a00dc1194c3f8c4606747cf4c3383da073a3bcc033006e1de2615c035006e2f1a60fc035006e3b82600c21b0e631cc43ab86ac97cb05846d44bd58e5e1dc434b4bc784ca08b25d4c4970ff609c25d2c50f0ae12e3679286c48ebf1dc41ab875e970b3bc42c54849827a2f423d6cc4700b91de60d281cc8c37153432a45a3806a00e468b8d33092634da2cfc54b0949163e79583368a2b11942e284cf0909142e2858033006e167c3d685150ef215a40e4858e84670994119458f898a20f429384ab08ba18a4313861b0c5616dc2c785a290231d5c39847798a1600cc01c87788b47202c3d3886510a62124144819b0a8a0c6c20f8f628b1f16dc2928035006600dc01c845d0c36168c2c782cb084e11cc5c28ba517aa1cbc3b887810c6e06dc10c82350f351de66198c1f06622e32337c7670cde01723aec34b1f5e01722cbc72f0ee21e02285c59f0ef2165c285857110223eaa345c7770d15165e5d4860d0b2e2f1a2d0c77f0eba162a2cbc5a1008e012c2cb83c7104e30fc1cb8c2a978f011c5e34ba9808e1fbc5e38ba9047e30025d4c04917c91de62cf8811175119c6338805c8d4b1c24340c7790d0119de33b86a503cd3ede14388ee9f6b235c14388f49f6701740438c478f62)) (q (ReplayFast.packedGroup 6 0x418a833c0cf07a20e82832c5bb12e5418e2e382650c2541860fe8f5aa0bf053c2434fa59f4a092282ec1dd021e093282dc28b0c6d416622f85e31029415e0fe827ca0ab033c1e983a0a0a706a413f505189561292827c29503f6039c13b84fd1f2d41360cc8f64a097033c6b4504983360a247d0504784aa411638e8600a08713ac31746cd8d9a1a0c06050418b5e16e457d503f8d1e1dea81ec06907d540ee0b08df8a0731c141d04f73819e17941ac8f72a06f1b241fd4ed98b8e3b6281ac517039540ce1b0835b159940c60c28168a05f1404283827aa05b16342ca8f350ca940ae0d38ec0a053199c3ba502783fa08c2812c6810cc1408e0a7853909194086153900ca03f16e47958f290e594076276862ea03714ec31d501986b20e1280bc1a51d8140560fe85aa841b1be438e8815070e083430050138e321e4c32550118f1a1994317500f8a4a16dc317500d834a31da805c2a50c953afe1ad8ebe9ff317ac7fc5009857a0b42803c5ef0a9e194a800c5c110293afe2dc841d0ec23afc1fb878d200140161328610a0073ac41fb900189ea191a7ffc2d9073d3ff6255860e8de30b2c29385bd06b20e1437d86f510221bc4239839f1ff712ac16c84a29ff3130c68a4ff78e320fe27f6c1a501ea3d6a68ac4a3094e140468a8fec9feb1a8c7dd4ff381ea0a027f8c6fd0f093fbe07a840e9fdb3c7c09584869fd70ae41744f219e421e12139cfbb1f3609ca7f4c7810df20b2c1c24fe78a4e0f3c2de835908420b2c1c283371fcb1bac37d47058e0a1b6a7f1c0d3078d3f8619185189fbf061c78f4fdd8a6e172431d4fdb8f1a19947ecc5b91faf109c7934fd58dfe1daa7e9c78d0cca3caa7e8c2650c2d3f3e3328700890b13542424fcd849e08ba7e5c7190db53e6629b8f989dbf0b2c76f4fc98cca1db27e3c5b1095e17fa7e2c1a51eb53f0e0c984e49f3b1d847ce4fc182ea19ba7dfcfa907f53ee62578ea38a4e3a8a76fc41b1dbe1cb27d7c78d1eb21cb23bfc77f1d553ea679486368ec33d6433287609f33172476d4f9388263c9a7c6c07b011d3e062f486528e93105c18d87489eff105c78e4f4f8b9214dc7a74f7788e63dd61c28f698dfa1cca7a7c4290c753d0e3c68f398cca3cb62d78f2b884a3c9e295862e9e470f5420a84529e43199c2294f1d86360fda78bc17b1e393c460c481589de7170c3084eed832213820f4c1e900d53b7e1c286f90e293b4e01180d2816302c40694ecb8b660f542fe46a786360fea0f3c66d0d4e079a75dc52b084a3dba75ac36908113a8e16584729d27149431b4e57833a09da619c19109c91f6620e87608f1738042498e928eff392c2fd8ea28eef0ae4176477187a217f2396c31b0e59142e2df8fbe82c7142c0b1408d808602323b7c61f1e451da614c8eba8ecf187477947658b7e3b7a03fc04500fd1d8e14a8fa88ec3187475a44df8c52137a242c465090909ee313827a8eb7188c7694757852e3bb23aac61f0fb118c62cd86308e9b188c72b474b8a6a30ca3a4c6211f311d1e2a18f388e6f0a4c79647278c3e1c9a396c6211e8511ce22e8472818300b4060449588be12520a1c02f028505060178140827f00bc09f42cd80620b32043c02b010d034601f80d0818b00b406240c7805a031a0a2c02f0289030e01680c285bb010c16e42df80860b7a16dc04305b50b8602182e08c97187c325449788be125a37bc77f0ded1ca63bf872c8d1f1e2c34746758f1619d2339c78b0ce51bfe3c587368de31e2c37f46af8f161aba004c74d00111b763a686dc8d231d34348467b8e9a19ea371c74d0de1197e3b3865e8d071d9c34146d78ece1b8a35bc6d70d6d1a6e36b869a856f1ca415b47058e521c1237ec7290df91bb639486ec8e831d5c3a341298eae04a2397c7570ea91c763b8876e8d571dc435546f98ee21be236ac7710e5d0d9e36a83668dbf1b5436f470f8daa1c3a372c6d50dc9179e38e85e68de71c743a046d18e3a1b42353c71d0d4d1a4e38e86928cbb1ddc32e45e78ed2179a2c5c7650b151b6e3b1858a8db31d842c5468f8eb6162a27fc74b09fd1a363a484fe86cf1bcc1b342b78db60ada33ac6d9056d04a634781288ce71a34094405d8cea0172336c67300b91986336805c8013198400446638cc6002232fc65f00113b1e16585270b7a0cf404181cd026e11da138c62304e109de311827684e7188c13942758c4609d2317c61d0c5d18de30e86368c6b187431a464f8c3e193a1fdc62107f50ffe31083fe87ef18841fb43f98c420fe21fec62107f911d622e847488ef117423b42bf80960afa359c4690d653ace3138f268c37189c30d42338b8e08ca2cfc4670b3d38c63138f768c7b189431e4df78c4e3e026f7c6271efd12760c1849c9aab060478f4d1588ca3da2688c0351e4133460d28f4e98f3011c7ba40af8c5202ba63bc62b1e2d319e0c08f108773061c1dc41678092059a0b5c04902d50bb602582ec85d7012c17542e980960ba232bc6270cad195631386548cb3189c32c46538c4e194a32dc6270cb505a6024816882a700dc0a9440d8c521032205c62908150a0e3158282882318a420844098c521022207c629081d04d62358134858711a416144a988ce12a206bc04701ad035602380d481230114048408f808a023a045c0330115032e01a80ca81a7011c069448788ca) (ReplayFast.packedGroup 6 0x33d406a83b319f2000c1148cab009e33cc5f282b90942173423d84831a01013e1148cab0006010c67a80d5076633e41dd804119b60e043cc804f0f9a011c0358f0d0302339410b8cd6809f0e0467f838d0002013c0288207018a1a2438783db089e0d3467b42298006010c67a80d5076633e41df804119b6344411582290b8e173466b8ce5094233cc3bb8d01030e3e123bbc5fb08e2226a250c2b905a5000e0218cf501aa0ecc67c83bb19fe0e340208cdb05ca0c2418283031e02340467b8cf319ae113c238800307020df4655810719f9000e001804f00a20f6c16686dd0e15120e1df804119b6443467285fb10b21f841c0821719e6335c24182d2877f010466d804319ea2e645cb83bf07660c1c06b8023016a128417643bf808633d45cc8b970eee0efc05a80d28eef010466d804319ea1ddc2508b97173244523bbccf90082336c0218cf50eee33cc8cb8f010772335c2458d0108e2214443583d11135465e06b83b90042185c8cac18502cd464e0958150a323060c0c884a6a31f055411b818d094940ae101902aa31b12a47ef84a2a2e312340c68edaa24f16c48934dc98bd245c2648cc911b9206cc70c518b8de61a1a7aac5a91ea9462628b81a70352137a822d0450f1d461e1538e30a28f0b2c8a3518583da15b28c1c5df1e7946060c58158a2ff17cc841517d8a9613142b5517b88320f547ce51798a66424a2bac76b0c0115ce2ba85010ae545de2e1863ca2eb095472251738b5210042038ead050545c615386549f9318bc7e485fca2df110c32d5155a2aa15628b6c6ff0ef545ae3c1872f0ab145a61539072a2cf0f341e24f5588220c847aa5165880e0a028b1c5390395458625985fca2bf3e9c3ca8f3ca2bb449423a515ba24a17f28accf3d09ee09c210ec6ab0e3a205410e83770c01455e2ff91558e3a1d4a8a9c337068215aa8a8c4c10a9615aa8a7c54d1bdd45363a086d8a297402416882b9078145264088716a28f11cc19b91458dda1cca76ac2d7061e3b528a1c18d02b1450618782d6a27f07d4347513d8986185289dc2c5066d44e607383f8a26f15f42bb857b0b5a22b4381824b0742093c1e68612a26b1504899c521068a1562898c19b04e144be2a085d30966447c79e4fcd8f221e3c408871d08ea17fc09b8fcca25b16741175123a2461e42895c7290ea1437686e878ea25312cc23a91250bfd449e2598472a24b1ca43b650a9902242a2064c201019208c2891c72f0ab544862dd82871f753d1e7a38646a0bf14e482f50838c56420a88fcf470ab1447621191198b7218ba35bc49902c21cfc35b824c9213446488e89090832244a88ec4150846249a88dc4db005201aa88cc90b123e10744985117842e04fa88ac0d7016b02d405985aaa0db138483684e6a227080c0d38f5aa223030412d910f8d7a1a1a886c18504d1126e24d82eaa21714c427151098b9a1232883c54f0cb5246e48d83d507a6241a48dc911079e246a36fc6df0d1144162ab8eaa9e93147c7a45103819e03546bb51018a0a145c0e350ff8a7643f62e5863aa1f70384050839701a143e67d186d888f311e416940b7816e16aa87bc0a1018511f623e815480b3016402b805b027e1a4c343867d000b03040028086a1eb028c06150f387760ba2878c681018543be3498686a1db01d404750eb8afe161c874cf3d21cf3b2413850e5831205527a4cf490c5d3b8e01c8ee2a1c711fc16b50e18846107459750df86d20f1286ec71d0bfd436e2748f3ca1b3180486bc68f0ed543562c1827097c330845f08493187143361bf80c2a18f14b42dc8fbaa0cb3f24319477786061dda820c71d0f1d3e4e092813e9e2b07040a943b7a19a10a41db8b5b0a562b842dc90c716ba104c4ed82a31da3177c351478b8c9a3b4422b43b7876e43344ed90d508523de43c686651582419479543b7a18e112c866840503fa3d6c0d3851321aa276c21484010c563de43c6866521a60edc2d68f9315810ede4ed8f790f1a19943c7871d0bbe16ac78a83b70be62ae40b58abf0f162bf48208f2a8f1716cc1ea878b0bf9434e2f690d2a1ab431c56150d38c5607f42e38f5b0a2616aa868c1a5215a433e2ca8f5aa19b431c22450cb8b9607f476290c98a0e3d6a863d0970856101486150c58b5e18ca861c2a7217d43061ac9066a17f09f413f859d0a1e195285ec527210d42ee33d8684a1730c6c19e4b239f122c8a85bc5d30c952c8e38583dc959b42dc56683d5164542de1e983cf15f542d63c987852167193432584e90aee18ba858c3cd1ff942be2e986a2a13f1c6c38c8fa70f26427a856c53b1d8942962e090a48edf15243b750a5a14a260a855c1971eb542a609b8474a14f04f42df8474a14b16f44d650a383ea2052850c4fd04ed427e14e864d0c9613dc2c18276a13b0a9484c509b850e1d3284cc5490c99425e153902fa05a40bc76250958baa2052849c5cb1d89424614c819d0eb5423e0738274a11b04f410d508b8a4a14b449a508986b60fe2843c2cb08ed42160a78234a10707f44508c76a10305846f64ee79dce0fea83fc1611e8941f629586a38c5e1a8c325507b806e00d4116507991423d6a83bc5cd1db53fe62e28ff8a0eb13e41fb505b8b7614b482d4f358cae19642ce8f34a0e717a432b507180ea009a837c52d0c5d41b62f584a8a0d717b483150698bd2))) (q (q (ReplayFast.packedGroup 6 0x14742598fcb224d492620d92489f9744ac2ad4dfb8d1e1caa6b8d14908ed09061ad85bd08ba0b2c20d8240848b0aec28c4241863635c46fd83fd048a09047e5524b861a0b4a924c5bd0a3a12cc1ad82cb063611cc8a483fca48f150c2ad52458292009a89dd13b1db5490e2eb83d10c010b9e02582e7004d49062568b789c8712c45b24e3d9c8634941c08e3ca47f0d6c1fe523da3723b6c18491709efb3df428b840ca477034c1e544e589ca121a8b8d17109ca3b6a91cd23300d20c3c0a884869fab175429f84b1092e3f542ff52378c420d6c2d05235a3123d541415233891a45c40a850a9896616c428e91230452077c3c890a9038d48c60f685350ae148be0ce81fb0d6b058412481db1e4a1ad2916cdcf036e3252896c58d225948ae408872f08ea06c42ad52298956156a03ec08f00fa3d6a913c5d30bbe27aa7abc5250b6e11d2100c5a904023d5c2084371a44603bc205840d06e248961908026a4470dbc18f8408a44307f47e25101845a44040e280ff081d3e867dd8f9b1f41487e29a81a5038d437686e8228a43b444c7e28152a43714cc30d858d1d8948660c984e6a247150428e82290966448a90bc5e90ca948562578498a3eb3fd43bd84f723e9484e2df84b323f53efe18d841f1f7d48462a1854915fd483e3208ecd0a02163432a5157a2ae156a902c2852409483629485bf096647ec89290a6a41712cc8204bcf8a3a12b45e79206a0830a848fd904104513fd67fa8f3ca413147c2dd85d3045212cc3c8878f0f1a204438e866508ea17fc1098fba9f4b178c0b08fa5240d426e8908f9b2135481e2568498a26307dc1429130a40b07dc0cd82710d8a1b0c34c86ab0b7e04f4409821b03be093c1594ae989662ba28fdc2550bb217fa8d4c45f2351013e071804ea237136488d50798c5641e275bc61f1d6d404628f9010a2cb147c8fd50f181c243c27cec4151f39444606f9110a0cf179483348a18c5622823b4c6230ed1457e2ef915ea03316e480c46b78bc61ada200c40122c943ae27890eaa18317948604edf8b7a3b7a8fec1fb23f93db62a78f6ca30715048c151e38602478a8f0c30b23c1480e023806aa3b3063c8ec51a381be468a872c16f21c91e6629a8798a22f05e488b43b7885a0eda900c4391ef11d8620e87609f8f17547e3467588c219d2094c463025119ce2318672856f118415b4479862611e223ec18d08f901e60c58078a377061c8dd4f9382de3e4a893c51d224d2e862818ba089370c2424d51ff8166034a8a8c53122a143ce18290f29e2b062478a508b8a3e422a39bc6230e6d000e01e800289430c0c25051078bde441a811c5cd20450afe18282be9aab04ac6aa4c67806e319a8afc29722be3cba8fec19b052e09c27b6c5ef23193ade22f8eb71ed940468089182a3bf08048ef51fb9fea460a352c0e10d4947e67d387870c6547de2f48df6a3eb3bbc13851f18b9218f213dc1a5054e09ea572d1f10a562b928f8c52723e22b7a8f9c6c904e947c62e4863d0a422b828f7c4e909de43a28f6c31507d547ae0c48150a3d316843588248a0ef054483b8152828304940a051e78b8a121a871c30f21c5433605180e121994796071866ea3c7038c2fd83e0a3c300e4035801905a5477e0ff8026a3bb14ac18d841f066d3ec60fd824d1f6209c28edc5f10c35405631590149e9703c40768f4aa033109c80c463187aa108c300858107090f0e2c9859b0c250f061e185ed0c620f028ecc18b0389475e22f853f1ec9475676685c30b9625d28e9d0170a76165431d51d1881a103c1b4844aa39f07f476c51cd86d2110c20451cb833a1d5a87bc0d921ed47261dd80d681733e2438583de816f02e405b51c7860e01aa8e2cbbf1571470e2a98350a3830c3c16851bf8d0e1af413041cf862a469a0e2c1c50a0e073a8dec0211e3d43c61ee90f10e1146ee24f8166a3730ae418182d0a36f0c341f251b585e60b6a8d9c19300d546c626785310ad946be05580d6a21f0634785422786220fa2111c227044616aa063d10f018d46b6188834ca3570aec16951a98b421ce47b540798446055203bc07700f214628c9c181232519c60168670a34f00cc03551a58b5e3eea15ec2bd05a92b768d28add17ef10945fb51a5883e2b728d1c0a3042e03028d0c66d0d7a096a8cfc06905a6008c065519d804a0552352c0c30d4a0f6a8cdc01f011d3fae1818feaa3330074047519780620be47c4512f8b9617240aa4bf9872e2f025e7c4750e531ca439c4ba18a2644ba5cecb9d179e2fe410c8ba0a25f07347bb81ca95d312c4574510d842a037c06050e584323e4a82fc68501853e1e01b803303993e1603780869eef119423590e49e3708644bf4b9d9e362e8c1098b9c9e37085410b8bd0800b19bc33086790d02001261bc51d225d2bd657684ad15e930964d684af13612ffe0498f8888f71194235847a977f12bc2588b4e973316642d2846708d20bac1e34b97988a30f42fd8bfe913713f41fe486b88ca11ac0c6815490b3149c1658f7690a330741c08c3c8fc31bcc336479983d6064c2b6477788ca119c031806109c1120e183860e88f7062c0aa43bf8c8a10ec54c425f984a30dc1cb8bbe84570c4c2b4835481df03cc0778026845315042e98f3c818b173482f4003807e000c65f40519e360f6a027c25f1f0e0f72001c3bf0086) (ReplayFast.packedGroup 6 0x4cfe4b1909713514cf6294868ca5a71884323878f25a61e32952c5b306b24a923a6c2990e994cee23384dd18892f565ea8812a5330d6494c528d8e3a1be42d9838b251a17f294bc68f0dea1dac94b533981ca10b42064731827a429c3988220a66f0a9479e5335853a44c2874c29b0a920674874420b896614742e985b304154cce0f2912284171e443c7932b10221c7423a820b0bfd4cc62a4843f1ea54cbe7ee9325169d4c9e1429326a5032c4c9408b4ca65b205438a83f6a65712cc22e85d30c3e16cc3c8878f10221c749428814a6530a7411452058a4e421c751813709563cdc2b6512f9df62cb42999093132a4c9431e829d240a247c0f682b3021247643a58ee5034644ba993c1f70336174c30f845d0b163e9c14d8270a547175c2d992a2a49b0b2c0f2924ca64b14cc32053239dde1caa6b8c53321263bec32089a916a6104c2148b3501ce149c6b88137027a24cc0f681090389496654c92590b660c8e0738299064549665aa8b4f033a117c2939258a547117425992a2a4cf039c31190911c7a1b0c93383fea64345bc28691cca63f1e343609130a63b13042b6531b888a195a98cc78d0cca3f5a98bc50f03954c562988edaa1b7436c3175313949247d44c5531187a239fa912d223244a1022987c0f306421042986c5350395413618d904ca03b3d64332901d247d47d614e828703ee47bc8fa91209ff712cc5a6439f8bae0f441ac87030e3a0e7c7fd8770a6174bc44c55309934a0a648fc50c78512431a8fcc28723f14c1e794928ea60b14743a053038146444291cceef211d13960a8923909c94bc614c909aa117422c31747d38fa6269c4d48f550a56109c97853018b661b0c7d3871d0f0e490c7eb8b18a5ff473428692b6a5fb399c73685fb1c6d4bee29392e8a1ff10a487f44878b92121a97cc50d25dd4bde221914ea5eb24c4499852b215d0df601c803506f9470624691c0a5e7109c50552ed9d9a164c2ca92eca5e310b435152ef86d2110c20852ed81ea10a47ad92eb8a2e103a11ac037006a08d2729c5f507ce394c1e88a8ca2df17c48b752e9849e0b2c2d986d50df2421c75181370bf608b405e838aa5cf3ebc32552e58b3a196a971c5b31666265431989f8a5c349fc3c052df8be641e296ecf2716a13d4e7a9872ca5b7039c21f909f07f1454e29382cb063615342998df7085a1cb438b88110dd6454c75152d9a2820b5c185856aa2a712ac8a952d78e321cb296ac1611ed54b4e40a92d19eb241d2967c5491e794b362208a8ca2b31b0c3c79158a1d713ec87552cb956210fc54c51f9a3f21d32964ce671cbe0e0469752c7926610fc48f52c58d7e2d7a75fc43f1d7d4b0e18683eaa58307dc4a852bf81ea415a95ec5f10886195a95dc42d200d087610e8780a5730f4448b459f8956167a95bc4431bdd4ad61e8904aa5671b24844436b8b9a17c41b552b181060712957c0e71a413fa65308fe914ce403c53052ad9eb23482955c2e723194aa649a84af127544fe2ec913ea54f153c25152a58bae4a8e86b8770a5430c3416b47258e5e1c9294fc1df0ac1498e21083d50b6649bc259929d102216043b985fca48b0d6c931448d807200dc246436b88ca0daa8e0d24523810dae80a81fd06d641e48e080f10292221294ec5b305963dd4937513b83be04dc66847118e221cb243dc4ab227518162d986f90e3a181430084ab0b0221ec76d529b838a042c1164edf86b63b7a84ac45f21294a661e892978ee24a5694683848403080428885aa8ecf07ec2dc8766a52717b42e381fd11424182100c1ff04014a468ef85aa8ecf0d643b3528f883a422291fc41d247d4a3625582c51db54a2e49c84ad127d4a262f584a2a50f043c67d47678bca1d9a73dc3d11cf54a162fe8375224d4a0e024804b09512dee29f8b7aa50312c43b84633a4fe1e04319527f8bb207d410e527d81ea488293dc1610e8d125e29f84b10baa125a93cc54f0bde498293bc0a3018149d601680310711178622f85e09ed33da423b4fcb8b7a14847e58ea28aab0b2c2de845d0636106c29088110dd61d047518555066d051e190831f23be009c0a3822ea28b451485c5273870a1bf436d527186d216aa85cc41b21711dc62d98770a48716cc92146938b661a4a937c2cb224d1dc62eb8770a257449c8958558a4db14741ad85b306360b2c924912701ca1ccc37686fd067a0e2404180bd021949ae8f98d20a4d31b0c1fe926789f22052932c35b01ce498e71e8d208bc3178440a469f83b61a7c24b5261a04609140d191b92319497e0ad90508d27117c2ea92368cc71a4c331525d89560312191c35b0a86067431185211a420c8c2bf85871c79496e2a785ef0949493e0cb87409c7b188c38a871b102a3e9c27d8276843b16cc10e4d218836493a1becd2106fa38f292cc62301ce0c8e20d831b0645091623285392046091492a5257806e00cc0e24327864e157a8e0d1092382121a92ad023238203128c4c02301ed42162e69084a1470b2c9264f33883635c271dc5d92145348e2f9859e86473ccc92740ff81fe073215dc2bb0645348671e837f070638ea1becd2106fa348a7eac1611fa92dee258855a96e346247aa8f5a96cf2dec5b384af16e12dd62598b74a4a71cbc2af4d718b7a0b2c6b8924f86b6493a928c8110dd63b1a894c51d2251493e18d83fca49b)) (q (ReplayFast.packedGroup 6 0x16cc5998b2d132a117412a8a090a4a2cbc2578fc70ee61db440886650b4211cc1bc862e94132cb422e820b03fa2654599859d2056152c8c78add25c60a2c48f887583da487a24bc0f525d609fa136d02b0bb23b0413e850f035203d40768b3510ea2cb415185491e7a1e447d19215165e17cc955420b892e16cc1368a29041628347c58a070baa2efc4fc835b1a2a27bc1e88d711412483c77d8413253a281268ac5f10cae195421685010532499c84992c0977f125c136820b25e628325a6c3d10b664a5a24bc26d1df6125a37fc2551fa91a4e76d91b91a29125e51481fb0bb2082c6b885b30bea1bfc92c83e7258a2d4c5a78b131f160f4426e8b4d177e1a4c73e87390eda4c4424b52c58dfe0d6c51481fb0bb2082c6b886230b661174347872b263a3e2c93792c4a63b0d6c0fd85b30c46176422e868f0e564c7292cc6ff0bb2082c51485b324b22d4c2f893470cad496637f835b145207ec2d986230bb21174347872b07da082c6b8931d1f1617c432a853d24b14c769378b5ca62308ec30146ff841635c41369311263a2cd45968f8b165e49bc39586ff24294c76514829526394a8e1ac92a2a63b082c1368429241e2d4c51481fb0bb2188c2d9931d18222c6c1ac8dfb24dd4c76136842904164c84558531196ba2cc4979c429241d082e4eb8a2904162a6495cc5d30b664d2a8acc297259d3f3698f8228841709b48ac820b1e9e2812105cd7122b22824514826d265212cc28e85d30b664cac10581f312a2172c7e6515984da3d3c95c50eb84aa0a5c0fd85d30c464564875927ea57335c4514829725722aac114820b154d4ae695c8f4f04d94ae6514829703f635c495c912ea58b2d3c7dc8b54a48b172c14b81fb0ba610a487f863b248a14140cd92a4a25f269489789a0a57328a414b81fb1ae209b495c90ff24894ae613685cb14520a5c0fd85d30c4616cc0cd84290c761414952835706d230442c585a11f4e1e3413b93391dd14a9614b81fb0812103c21680e5269e192a922c92f125644be99582289ae309b490d912f145235c4136512f8bea09b43cc8533212628a42d99245225e254447089f906b64c9c77d8a04a25f28a492285d304da16cc9a5912ea48b09b489cc429264930562fa83e71316268c4d08c1507a212bc8a08e7c8f3314cc84981ed056609a40c58f370f3141d60cd828522bd3bd60f692049cdf0d6c1ac8b06982317d41f3845d18220f445894e318f1e193a60ac5f507ce262c4d083d1059639ba609c441218121a62c6863c84db09b414c8a288ff71e043bd88151ef641d23ecc2a313890f2639b87fb093109b61368a2884df18749a1426d84da09ba1cfc531263909b61368aae86e70c4c1a6426d873e09b431185b30bea0f241f38e310bb21f6460a8e7f07a22c5c58d918310a61e3c1b988148fb3188c609854b0fb214d40f692310566495c2b683130f3212ac260806b110621a422e92a4982738c43ec81ed056617d41f38e7f07a240c481d8b148fb317d41f39355257239fa1e4c39f04da16cc3ec83c91562109c4298aaa925b109c429c54120210f262d983c90a9617cc94188530a6a07b491882b324ae3bd42b64853a6aa23f21e4d355125a109c1e447d9873e16cc50687d914124c6411447d9873e2834136935511c239641438951182e0da431492f310a607b47408a07056604242f982230e950e7e1368aaf0fb217d495e83e71f1639fc9aa839f07a2245c496c1ed0566387c04890310f2d1f662fa92bd18251c162d99350879324cc1e4892c873f18a42d99355084e1f6489c91070a9e17bc21684430e0a147c31787830f0220441cf8e5324de0a1c589926113151c162fa83e70c461c1458b5139884e176431185b322721b6c9228b151e4e0d6481f52458b66178428f84b10c5e1e0c7d184988bc32c5c79383590bc21e0289cc36922de110c286841101ca3c9c3bd8eef0e6d1f662d9892f0a3e18bc3c18fa3269224b4883842d088617d41f386230e0a245a136ce5904da36543ec8e5581fa3a02718c5f518270f9c98889ee90a716cc1e447d983f64bca137c26f14511b6e2fa83e708be30441e88b1484df4d4c2ec92450b66305436d8b33246e1e341378b5f258a3ba2137c6db0fb22ccc9a9924510a6476c13747d98bea2c641f393108db730549a985d9248a214c2d986db06b644e236dc6db1caa4d4a36dd245182a4d4c2ec88530b662a641ad841d0db6205438c87810fb210b47188c129deb1e6477a5353a6ae27e2922d353248a4d5e505841d08563a0244dc89b04ed491652a81fb13f144e640a87811fad39562ec85b3166a2ccc56e852b0c5e1dec75892ce84df17642d98add18262d6c9ab835b0bb216cc40a871508560c6c92285210e5a3954137842d229a441c29f8b5698270d6c2d991390a3e18bc3c08c13102944e61ad85b31fae1e043bd90951ef644e45aa535788be2d5c8839347885a4d1a970cc0325c14a162d984b32509304e2158c12a6ab066c14490c71f3609c28adc4b322b6449a9a9c1fb145144e61ad9107085a44e29a8c35907a2304440a4fb98b663ee29a7cec904ed4d3605883caa69710fc9a3534982c2125a9a3c29503f6188c1ad80e71c7a0ffc9a2c4fd09f22e143ad534398c644fc3bd470583f60f441ac85d90b660a548338c110e0938f614a81fb01ce38f29a0c5d31f05) (ReplayFast.packedGroup 6 0x176422e888d08264734205831701ca13fc7d38736911b147c30e85b30c5e28243c1878110221c7494242458c52109c7eb93090f061dec40886eb1dde1cdc07292ef0a0a0c5c28b850d1d8e09145a74767896644aa378c20b10ee09bc13686290bb20a442d98a651fae1e0c3c088111f4622b438e926f26922984531854f0bde49844b1825503ea47ec92f82488c0b15048b2444183f6039463c873717722e121b5c4b3245509b6136861d0c5a16cc2fa826f0a6a07b444683e706d615342b684ab0c0a0d641e8877118761db43b5913f0de10dae105829106d62c6c4d48a69084e0a1c3b3436b8bb2082c14885b3088218b42ec85b323ea0dac7e78bbe88832924213852b08821a8a446d2f710ef0aa410547398d56086a137c26f04150dae2ec85b318264c4a137c29104dd09b610585b30bea09b40f6836b07ce0aa42a686050dff0f4488146058a6a15b42558fd70f0620447d1920509322c4c1cf8b1486d74bdc154426d884e0dac30e862d0bb2082c14885b30bea09b42a692b707ce3f5c3c0877b0e3a3bbc30281fb2092245c1ac83d118761a3a302c5f507ce16cc524835907a2033c9218fe91aee093c2e6837d8192035a136ca6904da24ca1b5c20b0c8a0aa2137ca2911fa09b60fd9354848310a47f9420b8416275a10ec9a326922692105c20b0482403410e909704da269c12a90170b3a186c5ad85b304de441c1be426f8416090475e80f1201a087484b826d134e095480b859d0c362d6c1378205205616cc1b5837d9faa2d5a136c21d041609b479a42bb8a3e18ba136c20b0482403410e90170b3a186c13790972056081475e80e501e20dac1be842d0b5216542fa84450856181429c923d0dfe0aec79d80d304d91bfe8b88edb062a3f8a302c5b31e4e1e043bd871d1ef6422430246db86160d4a1bec5b3083a43844ca86ff16610dae2a78f6d088a17d495583ab00ca1f44134825508560df2137c20b1f220902136c54f02d63042120c20b043a425c1b58add085609b412085d90b6609bc13f827d0a0e16542ce86db12622ccc5ad89a703ca148c2a1926d04aa455c5a88fd509561a4c5ab46db841609bc13f850f043a09f42ce865b085a07cc84b836b15ba17642d9861d0a5618bc36d835b0ff509be105821d212e2abc072826d048208742d9861d0db60d6c20e901d0e7209bc28f862f0f021dec7bd928f247e10b427c91071c764d244d1426f934a24bc137828b053e300a36dc61d06d609044ca891f04aa318c145829f25c118164ca8b3124262cb21b5c2410416087484b80f504fe143c8b78aaf053e23f4729828b12e10af69098b1284db082c10e918723b6430c07a84448483082c10e90970b6607f463b92bf20ae141c0728b2f046a090456e82bd04da14ac302862e857b082c10e9097257e2b7421585f510ee0dac1f38b0684db082c0fe8235043a425c446826d0be2420a120c20b257e415c0728b2f188203b48158d710202034c0728b2f0b66305412086db04d9090610581fd046a31dc0d485130a1e40ac10e85f125564054841816b057a09044414c15982a2cc26b8d0271dc2098c0a9426d8416087484b829f04d9310610592bf043a461c8ed8444848318841204b07960e0a7c73d4c119d0235ec1218e04965f082c63b850f043a425c2d9858d0b9a186c32d842d1822150c2908add182a0d6c9568b2f07f21d440f287190ab61e1425992dc982b150c48f924d16592cbe4988909165d30465ad8b31083a2cbe983908a8fa73bec5a9421d843a2ac2321d1b92699087610e82a10bb2125a10ec7d3041608742ec85b31822190c21489951662095468a920b20823f543c78b2d09562cbc38e85c90a6e1a4c92185f3160d190e8e986431fba03d459689951662483448f4c11843a44e454c47d38416176495f82a31532125e21f92e6843b087424b8b5f083a0d6c31083ed041616cc3e989a908563f5c3c08c411c75282622e903f201d1f4e20e835b07da403482b893301ca41bc3bd8f7b25960fe236dcfd70c0b3ca46904497843a176475f8aae84db17d41f38c79256a2c6210ec5d90b6609b410e8b33166a0de698c8d14843b082c81592bf01ea3af413f827d0a0e143c28b85950b3a48cc8dc918d03e6082c75e85d906f22d7c4d4893316b2187412a8c630516117c10e43798b521044216840f0826082c102859d0b2a3af42ec86db0c0a402a136c20b0fa62ccc59a8b2d092e09b41bc81fd1662265415192088fa7082c07a827d0b5217642d98a0915611c161f583c68de319945df46db8b2a12340f9820b1d7a17d41f385d90b66187c37882550542345436d87048de30a843e944978bea0f9c10585b3092e1fb459a8b2d160e39bc22e83d10de2265412a913f0ed6490a378cb0720ae31e4150904a892f082c2d992bf01ea3af413f827d0a1e145c0f9859d0b52104424b842d08261bc45af8b53135224cc6b88b1a8de317d41f385d90b66187c3788c11182935c622e835904dd30561508c148de3187c2fa83e70bb216cc3788c1184aa0a8468a8c110e0b4bd43c7927f0e0a0a2c58c46f1931626841e886f09a2b0a849674605a46646e41b485b30f1e1e343328bbf04aa18141e68fe2977f3f5c4d34379841616a42ec85b30c3e0de4504c0f5092e09fc20985170a92104421686470f1a19947938aae86f3082c0fe81f30bb2)))) (q (q (q (ReplayFast.packedGroup 6 0xaf6062902309560c3c2ff824f03d20af210fc127043e10c4774878d0d823d6420b904e86ef188c2a4819d0e81087e14b85f5043e21dc2068377160e242c5898798881b2c1c8bc897c8717172c76643778b6207ec12a813d22620a1439c86c2843f2b7c95c8127824e10341c586f71fba104c29b85c9052e08a43c686c10f1e1c7445686ab0f221cbc37585410c5a17640fd86230a420d142ac855f0956121c76d8137058a0cdc19f84fd09f2026413b8f2f036a3e1433c867d0d061b4414782550b6a087c71d860104960ddc06c90f48def0a5c1a28c3715350e2e093838b0b9218f454f438b8dfe1d5c1c5812714f90e2e2d8840d024e17641ea842107162a7c29990930ebd0e2e16585270b62176412a90eb0c021dcc3b688110dee421c10c838a8ebf298c3958eb11a291d5e20681270eae104c210932515b11d5e37f85490a52103409382970bb23cf483a878f0eae14cc849896e8eaf1c742d88ad913361ca61ea92e90c011bfe20681270bb22ce456a85330b660f54849899704aa18043b58eb10dfd1036093887715a50dae290831b068a21ec2ac43578b6a47ea093d1391e9e10a414b81270a8208a419287910f1e1c0c1b580e50e521d5c282851b0a76103c206890d06ae0da42168bb916ae176482a8aca8eaf08a43c7871d085243f45df921315011ca614b82290f26199c19283d508722d6a1b5c29704521e343608736824f44e45419139160e3d3c214812701ca0dac282840f0b263b321b5c3d50b6610a42ec90fd0c76164c205842d1dd21e3c38e860104aa25ca093c3d50b6610a414b85d903f6188c1b585050a761ca427b819b1e7a1edc49a87b30f1e411c0934729852e07ec31182770eae4a9436184f10ebd0dae1ea85b308520a5c2ec90fd06d6065c27b84fd03363cf43c8878f10221bac38e860104aa26b446984211d8d0dae14b81fb0e5209da192c29704521e3436087910a82188c1058adf15ca0c942d8836b23f90c9611487911022150456f8ae51216117461b91270a760c9492790a8980716c48b04bbf86be25fa5adc42116b52ee60cd91fd22be3e9c2a087950dfe2b825adc34508a524361af890c96af16c41b54b559f5e193a5a8c903226225da597c0cf161d2c5e2d8852708e92c5629d90929627191413582a8960f082c5704a639df623344cb899b0a763bd2394cfa70f2a1bfe21c8ee88cc710c47bf435f868a30da0e1c1fb052e47bc7dd86ff0e5106fe282850d0ad904fe0df81c30a31049e22e85b30f221e3c3c68811102a1b0475190bd06be0d7413b84b5024e04fc0d0866294930aa4159492f88be43e424c492b88ba0b2c939489b8a92472a449c1a522c5223e2d9929890ef082c4eb47d3a5f24ada3b8c5310b9a4702394d1ef1fe91bfe3bd84f71dde3cba321c5f108860da495b914f200e143491e934d25dd167e0ce83a2892f17cc34943798a9617cc26084a2843b07ec13b420b841608741538379092e1f4c105821d054e125c4498379111e090459a859f16ba0d6c310826b0b66117493792490e56039489f90cb267d167e105821d054e125c4498379111e090459a835b0c4209ac2ec82910b6614cc31e8efb212616345a9933f08ba09540fa913f0a4e0b2c32191e90e5611cc5ac815b0b3d125e2ec86ff092e082a37fc379043a2a64378c42925d9190e90a87291f710de610e820b054e0de455844978522125a1bcc5d90b660de455744df802a032a253c1fb0c42039c71e926911350e8e1d1827088830a2482483a39f3618da1cfc54b073d087610e8a2903f6082c2ec82910b66499210ec21d15310df612a90d8857b053c94d42458b660b2c8ad421d843a0914557826f885209b629d8640848b0874122826d04de0e8c220837d08523d3c76686410b1a164c2e585010a0a194c207842d01ca23f40fd820b0522066c13b86c30e061c744b890c105790df61d184410bea0f9c1058931163207942a183d1019e428c5a884a706fa269a253c20b05220954980913086fb17347148d7705560df2220c5f507ce188c2ec85b316b62c5c214835907a2033c76686410882164c282840e87472abc16cc42925fd09be122826d043a23bc5328a6703ca150c7a790a314c109b610e85f52272153495b83e70dfe2c62122c21d048a28a431181fb04de09b416c8b5f16363d3c9518b5285b3082c148822926561e3c38182d91e9e304c58942d998262c62136c26f03f6188c2ec85b316b62d741368b1708520d5c609932f0e0211742d0426f95620da4136826f1e9e2aba137c1fb04160a44114932b16a224ac9228fcd225d09b65ad8b5d125e3d3c92289a5050a43aa122c21d22722aba10ec26d0c5217642d985f504de21dc37881fb048a137c28f84a70bc24c2c1e8835903f618b42ec820b052216cc32180cf177e1e0c3c08fa3115a1c0c38e821d1e8a0e8c16c87708bc303140a7925520460c3c012836f05723db47e18c3325364402253c5d90bc2082c14885b316263f5c1ac83d1019e1e0445687030e3a3d141d1877125020b660ad82d9095617bc25345e1884e223226fc61d162e0d6421385e1261228245aa9279169d09162d983690be2110c98782450a3e292426f89710c8718742d98255050e44847d0878109f649fa26fc36924aa408c0088019004a0c7c32184de94932a9c2a1819d0a3e110c1b481fb0c3a) (ReplayFast.packedGroup 6 0x3b2c30084b9096e09642218369261e0a5428f911d0ef63bbc3c088ad0df207ec31186ff033a150c39b80e525de023c1a883171eca16142308463070e49d405180c10cfe1a1432e8f8900e60d1c5c9444184160a5416c85b307aa1ecc4b981fb05b24d5400e82cf0b6617642fa84410c8605842a3819d03f63f5c3c187810ef63c944568eef1269190e49d85e116c111062d985d90a4a403c3948780881b14dc24642d9803a0b3c221914f003a0b3c16c8443088216cc2ec900704160f5456083450a4210342ec89b304aa18043ba866708b5110600e82cf0886453c167801d256e140484985f5041611042e686428883176455a83d5048a2b02167c88f059e110410542cf911a16cc1678922888316cc49083d501521b4c3d98978859f2a741678acb0a5a1102565c0a912090b3e92a8019059d2a7649086d2859f14c42e6848d24aa408c06282cf09a601aa491c20b124216cc05485d912463f5c29587810e522ada491cb6f0a4e248a260c4c10911248e2d987290f023cac5644921911a44e400e488d852a082c446892104d60d441a282a91cf124861ea85b3015217640fd8b7d08461ecc14a89b726aa2504793852b0f021c743948ecb24ba2da2446c4a7003a10a4105835108421ede1a28e9a894f02a4561440d8a7e12c43db43799f361d7a139c51f04e5057e29b9092804b066c8f9401d83f610342f884a7111a153410583d5004a18b4211861b0522453c9aa842b1d42310c1d5815f003a2a740b089231c0a14c40b48eff1eb900762a685f1003a0de429a892082bf108c2ec900f11361e0454e871d02be4a9a531c3d50f021e1438e86671d963abc2294025894e2a8c206888d229e17c410583d50a9a129c2998efb0c7a4b642c88923153a00741d58e8d05962a6a00ec6271eda12a4012801d02623f82491ca9b121b16cc2ec84af1d961dcc4088ea2911b2234447c4210415223620684a70be216cc2ec81fb04160f5444787b3121a147c446862f0f061e043bd8f25115a1c747778ecb095612c4491854f094a056c149819d0a8624d682e8736924707ec59b8999052603149aa8922921b129c54f489ba01e45b490a488f894e2a7c551820b094e176477d8a9b07aa09120eec66903b91bde29b85c907aa16cc37c871d0ded21ee16284ab1f31129e253841510ed21761ea835b0b6648dc39c47b7a2aa3b2a3d9c5d904aa0a1c83286008ed717642d9835b0ed5129e1ad85b30bb2129a27cc60104aa26ea206c40d01522a92206c40d09f11dae20a84a7852a129a3afc1fb187d13e605484f9083a2b2227cc35b0b6617640fd86230da63c9c3c0877b102a3dec27c80e7247d1b4e0548ac8881b02a410583d5081a1d7c3698efb1cce2cf416592a11cbd1d7e206853304160f542d980a90bb21b4c77d9093167a267c12a82850c0224a43b981ed10224812369d1f10da51ce6347876d0dea1bde94a8eca8da710541ad853307aa16cc05485d903f6188c849849704aa18043b6923708ba2ada24bc92b135d103610583d5015217642068b450a4209141a28b3d0b9214dc24b8ecb0ee61cbc2a18558892f12ac25884971685103610583d50b6602a42ec81fb0c46105436985c90a6e1bdc2558ecb081a1db237bc41506b63b6c16283850df61bd4375872f0d1e117c278849706d62ae2369c41506b60f5455b86198b6624aa1b3c45d21ae300a138c19d04e10d768928b16863b1b047ac86f6824f0f4c56740a9824e0c9439c80a90c3202a4093873906ce07ec14b878d0d82066c3ad8aa2815317648ac80a906ce14a418e415f89563b2a054c2970f1a1b041b3913103361ce40938791064a1b4c39c81270a920a5c054878d0d821cdc072878f0e3a1be43c88fa3064a17643118ab516a22a1c29885cd0b660f547658421251a223c30084ab01462a5412c8edb06d2030416291b90cfe0e141bc86e102be0d7455e91b525a91b4e2a4872f15821b2e0f28487868a14842af436781521ce40938902863b0a5c3c686c10f1e17640548739064a049c2d88b510e522a1a18cc5410ab10a3e18582d082bf16143c986670f22057c3a0852f1205057e18b8411085a1d7c22940a98e72049c05485b10b662bbc05485b50b661ce419281270bb245643c88fa30e5e261c06285490956126457b84c122662bf2054c5d9024e0c9439c848722b21e443c7871d03f60a5c45686ff0ed61edc3d983ed0356188c874889b051e1b2c3698ab508ba205405483d50c02108497d40a981520a5c0fd885d06ee0c6418e836702be19723dbc5d9024e0c9439c91590f1e1c74456829703f609548fd82490c0212ac0ad83d507a6058457b8aef159e348c9098afc8ed7121c39c8325024e17643c7871d0ed61ecc06290230b9a12ac18780390bfa17fc1ea824f10c203240ce82bd2012051c95247b38e72049c4bb476b8f1e1c7439c8325024e176412a86010ebf0f54543472988421ca20afc15f1e89121e3af8739024e2a8c24383248ebf049c56e46198c323ba23abc76d0ed6199475890da8e531c7439447398b5e0c9414b85d90a56109421c86a28dff010401f824c8def42841ff437788ba149c1bb432590ee29fa10fc19d06ee0c5c9524127824e0c9414b821f04521e347ac86d18636105c7cb43259df60c9410f467d9f9a25fa10fcefb043d121e2188ee90f1a10367ac86c1209d)) (q (ReplayFast.packedGroup 6 0x216a547c35b0596106c1c449eb9a2e370242dc3cf07091736165914509f1096630f81fb170a3cba10fc5cd04b2171c5478afb15b6150457a821f244e171c52088730b962c0442b885b1e7a1e34332900f08263fca10fcaf504b2171c5478afb10e6172c58085250b9a2b6c22e85ad0b2627ac91388532306104c10f879095eb0a9412c4af3895a3d22547ca6304b2171c2d68a8f054a109c2a0901113b92ba61e78b288ec3191c2ef8a1c8b9b171c55f82590b8e17342188aac8b9b173412c85c714c615043b0878d0c9a0a444398525083a3d34072835b0b2a2ba413e8a308b1f147420a82cb06361cb41a2858e95d34b6c12c4ae58a821932565c359079e2b2a56ac19b05123e82569c6c521212b2e31181fb019e179481c425984b2298e2e585c71589096612c85cd8b8e2a1212cca8f14c621cc2e685c7153a108c807878310220d44165834509723a2425584ad0942096455d4a9d8b8e2ab2547c5c7157d298e2e38ac690e7171c43985cd156524767ed8f708387177c0e148738b9a21cc54047699ef63bbc3b44873923a174c43989b18ef63ac44c8c549266d2636184818d09cd24d6073893492771e047ec491d8b9a24ec48e496d8a3e447249dc88d0b9a2ada49acd2112473ca47ec4921885a23e248ec9d9003a28aa48cc01d14ad196e1538c770a1e196a47cc5950b2603d47ad8517082121ce7ec8872911f175428f84b11f912236153902c90e7172c2e68ab490e3284400e8a6e90bb2bac57d84af15e51f865748af48f6712c42568b6a8eeb1f8425f476ba6820d1477547398e5a452427c4737882e3d0485a864b0e321604331466b8cd6115a394d0ed19cd1c8e18991b28dff10a432046f788621b4e32687610f19196615282288caf035406985ed0169190e2e1863a8c6738a468e83811c45186625c82cb228917867ab8597201d158605086708a6f0c6c3a044fb88ca4cea27cc5bd217912e62de8ea2896f14a48534079825e01e2106c5b50419082e131820a88c714841a286eb0e5e11840da856088c30c6c20b833a86bb12bc1ae8fc686fb14a4853813d18010dae2578b6885cb17cc2a5856b09460b941a643478cae19642c685011d8909662f792a684170634116401d911e00720a6c285128d00760a6835906fa00744b68347029a0d6412c801d0b6617642fa836b0a9a082c1f383d51cce0a2479387810e3a1804230842d14c614d447c4461849e401c6fb80d51aee08fc8968f011c010dae2308347029a0d6412c801d0bb217d410583e707aa399c144836b06a23a5c2f08345123111860a6835906b60074545437d868e05342c285b30c460954143863286d716cc7eb852b0f021ca45474347829a0d6400e8a950bea00741f3820b07aa3a840a682590bb20d641ad84291df62c241a382cb0a9a14cc96c8e8c86cf04c40b5434786b20d6c584824516150b3e2a69230829b125c0a6801d0bea0f9c61d414d8b6605342ec8462829b00742d985d90bea07ec3118497068e053410583e718760dac1be414d868e053424b801d0b6617642fa81fb0c46082c1f38c3b0b421c041b382cf0b6624ac58e43678a6212da1a3c14d04b2125c2a6801d0b6617642fa81fb0c4614cc89c90931df6082c1f392d918763a342d0876d0ed618041658255132d053600e85b30bea125c10583e7068e05341be8c3b06cd0df62ec81fb0c46264412a86010eda30ec2d0414d892e17d400e83e7068e082c12c85d903f6188c61d837d029a2c921bec20b06cf16cc2ec81fb0c460daa0a6c5b306ce2c742e685a10d1e11843b686f50a0218042fe8387049e12ac25880bd045a2c840a681490bde3c7c252434784b200742d985d903f6188c61d8efb0b421a3c380876d0dea18042fe838704aa12ac05e834706fa12ec25c85ef200e4a9c2168ffe897712c425789ac897326ac1b389b086fb263c1b3898c868f093c77d85cb162a08b40648c671c0208fc06b8d7684b302a400e834704b10af67f2833c84b30af42a985b30bb207ec311837d1412125c3d984b909f6117c275862f0f021dec37c871d1dde0e1c1c286010bfa0bec12b84bb0de6096434380c101460b6225cc5d906fa16cc231c62303f62054231449787aa21da1bec01d0bea12e41e883e706fa30ec15e80a90b66176431183d103f624ac5b785310b422d343b685cd09f10df62fa801d07ce0af425c83d10b6602a42ec81fb0c4614cc8498efb18760df424b44b98b6602a42ec81fb0c462cac77d820b163e0f54495436b8b421c04167c43720cd0af6054801d06d60d644398871164e0b3c10583d50bea0f9c2d985d9048a2c7c7a78b2b0f663c9c75089930f021c7473382bd0512247225bc5cd08c30f542d985a10e710dae2fa801d07ce082c2d985d903f6188c230881506d6118e3c08f2688c30f5461d44418e3e3c8a1b5c62303f61764054801d04160dac1ea85f507ce16cc40a87230c323a842208b7d068a116a220c5b3102a1c5421484410b9214dc5a644418e922cf21b5c3d50bea0f9c2d98b2706d62cac28f8c3b207e44721b5c5b307aa0d9c58f8f4f0dee172429b8b110dd21d4c42e84f106d50d1e1ac8a9685b30a5413b42cf86b60d64588401d803a0b3c22182d9082647342868dee85b3007416792f7059e007422190070b660b6410583d50f660b3c00e85d90882147c88e87810e3a) (ReplayFast.packedGroup 6 0x140c13282ab10d6071c75f846708d6064c0b38fa102c22f8a7d0c46514223e64289850304ca0aac435895b038e2f6409e88e69d7f11942338b65136a3afc49f4f9b9f32099443585130b4e1194281859105623b1476081c7181a3cd45ec4f9988ce119426e81931d1a14242818f7f856215c27b0c69b0379208e25b932322611ab63f486ad10453d76232846b1d913cd66038f351375301e7da8c0585160a244b44b81970230141988c06974f119423482d490a321445d34f579e522d7a0b2c18302c92f7e5e6847117bd212614588489e9b318c89088f49e9722c425788bc9e8b2be42578b029e7b3d2c7ad4b4b882e2d2a5b7d24116dd3cd65b7813d128d3c0623284671e013cbe10b91109e53107c2128b3481df11ac23480ee9e0326bc25689b497d307dc143821a973f2e7c1c08be89deb140c2c881090c753ba65ec8bf503662e2a721c4671c8503be0778c4a9d971194233928a9c87390c25984ad16ed390e23284671c862db2764c18902a53b1e09e89409d7f04f45ec46ad83ee16fc0cd813d10261ab410d4eb7895e13ea757c613062a3bb2751c215042e371a1a9c31106a53a865738aac9d1b0c4c2714e7d8a0e143c2b64e7b95fe2c0c2598af095cf21dc5734e6f86220faa729c877155938ee43b884a8aeb174c21884150b66125c59085749c0b125c3004e0188660fea26dc4d909b601aa6b8c5af111d348e2f683ea952317c41b48a909a2f018c1f54c37895a28b2619c54f0bde4a0a262c4c52511305601b910e916b061478f4887945e221c45a4a91808e012c1e54837906e20d401348b5916a10e455548b5885a22dc45a8c369113167491d4887945e0a9c517888701ea3052443c887086e2a42443c42d110e22246194d15853a402c7648e56988302ac0694c3f8096471a382c0d30e0930ee2198439169130de07a8b70986703d491a492b8b7a10844954c15a5de14348b74c138a8e2a8a608c5490c9130062a2819b0a5e3ada5dfc53b034a433c31d4bb9883e3c9a5c9c08f1f1a414a176c30505d92e360fb85bb07452e1610f86290a220c849484201843e18a41b484430be208049774b6b850a475256ac52d15a92d861ad900096b71174982433f88ba14947b08fbc86730cfc276833889c7119c23284e2969b3f642cb84f89687204425b46498c922d0c2be90e696873cf42bb864896570a248fe4b29852e460a589c57d04e92bf622e862303364cf2551c2930ebe05845c681da94e306340a94a198406069c141498d8b02193a446d01307f521ce31492708b97087c0fe823522fd171e21d8aa487a312a44c684a4862f3e6c138421f843e171c18b83d110e62d0c2e5465b885e2a8a18bc21f10e6171c43b85cb15fa1e0438e849714321764601801d111a0c5c2c68a710886196c97b8a2e94e329c410f88730b8e21dc2e58afd0f021c7424b8a190bb2300c00e83170b1a2a7c30d8a2694e321cc10f85c7149a21da50cc873043e171c43b8a19149b10cc5894a1990e6087c2e385cb111a0c5c4ea92f71652276a2e5c21f0b8e172c5a685cb13be087c2e383170b9616345268a7116b62862538c3170b96163430d8ac0949b087c2ec85c7092e0c5c43985cb0a3a12cc2a18c030ee61cbc2ad81e516560a9c8068902911b0c5c2c6888d0c36171c4e9821e93e30b2c746488d8b8e087c4468a71149a27c2538c21f0b8e21cc59485cb043e171c4468a7093a7289400e89d296b7186c5198b4d803a277a526c01d149929c65a689f49433286400e8a70969b00745284b1387aa3b7a2e3c5c710e62c4c44689d114fe1064807877b1ef63bbc8278a228b8f274418b8b4d14fe087c53e85c71506153495b83e714f60f4c8814b5781ce423c2c483f8969b2c4c10f88730966149453f8ae3068a150c8b543ff86c2039c1ff4b1d81ea430a446c88d062d18c600e8a02862f18c418b8a8891f314d48c2463191f2109c10f88730a4a21dc88e87810b5a1c7416586f925f618c24d8ca1b003a29ca47cc3170b962b2218bc21f062e23e4490c5d313623f6218bc317043e172c58e4317969a248418b4b5193aa02a45134b4d862e10fc2e58aa313aa247447c4b4385963f647f890189657172c5194b29a4de165c7ec4b278542214a47cc317164e0c5c216821f13a202a447c8a2293cb279451d4b27887e29f2592c1bd013206e258ecb1d14652c867bd900295c73cb453f4317843e2b8c43b8316963f174c8054b1d8152277a583c0a913b50c5e18b8ae3043e279605489e4862f288c5898b07062e16547f685cb15b90c5e47b821f10e6149422e8593163a104c2e9861f0a92066432387910e820c5c7f74b1d883e29f258bc54115052b8e58b842515c62c4a58bcae3160e2c4e2e58a8695c7108410f85d307aa0a94571864a960f087c2e988730b5a149415286a295c71e4c3338454953b0a745714a638872427210fca63153a087c4398b07213a2c463c68665161310948074b07843e10e454e421f8b8e087c5634afd8a4a447257ac0e5062e103a571c64d0c9613dc86a421f95c6171c5508af5043e1534439845d0b8e16b42c68df7256e27742168a93150a2b2c5564afba01e1e0437c87830dd60d6c165901f23ba113c1c24ae38b8e298c57a8ae3150a2ab41ad8433033a1d8c4ee4ae3883210745714af58b8e28c42c6821f0c370a9c30d485b86b2))) (q (q (ReplayFast.packedGroup 6 0x443b84be18b761f2a5efc033006e1d2a262c54b09892ec60ce8c108c930a2432449218b5e16ec3ef491d923a2f7c4908c2b0c5a00a429a80390a2a1fdc5d8879e898314c4260492192421ffa5efc91d0ff92f7601a8037178e1f6a5edc21f1dc1130601b803909812f5e01c85151c9e22525eac21f183d2f360198037157e1d2c3dc4bc183ea227a491c9230e592a763bd8eef1d6210e454e4bbb8f221cbc18c4bb7843e40125dac7bb081a1eaa459c039113a14544594561807e15823d7c7b51c9e1eba5d8c7c1175f04f45a642598bbe09625d6c033006e00e46dc8c89036638325d5c13d0bc12e9e2c08f82973f12c444a489f88ba227a5cdc1b51b5d00960fb80e7004a3e5a5abcf9709fa2d5a589c0e7033614b414484331dfa2c4c7df4b998a563efa5cbc5f121bd2e4620a8762971f200400e881a941f06dc3cd49f3901e103440d49b58fee1034400488f8956122c42748658a4a14b43d5485990021f8c12a88b88eaf201443288bb003a207a356c52d0d591a5622e8f650d2a204a30ac5bd10b1169625b828517a9144624b888e88f70b2c761440d8b921032234c43f10510dae015803d17fd0bb688b90ef2345059610b8d2c810b149c8a3407b919216942d3846508d6164403d81650212041407d8bbd173602ec5d98383010a2e3c04a82ed175e2f0478a8bab1e0e11c478d42ed82ca025c04a8bb70ad22eba027c5fb009d097e2e985b90eae17fa0b2c07b020a01ec07d85a50b4e02ec03d851102123bd4207816515ba043c5e541658b4a1444084840f1dea021456e8b94810b00cc2358469136901ee46482c50a26140c5c58099179a2ed45cc82ed00f62fac5d78bef072e05940838b9f03960214483416591920cd45f9407b85622ed42b48bcd17320bb45c580930b32119c2c8861502ca01ec12f8bbb17822ec423d8b9084bf05942cc85690b2218545cc82ed04be2e5c2328467141e284c4f98bad06d52e462fd8a1284bf071c0b285990ad2164430a8b9905da119c5cb8a1313e62f841cb825f174e2e4203dc16500f62f1411f8be280f70594157807a973316642d28b99078d2ed65da8b8a979b2e2c04d91ad18612ed604d8c3097330c145cc42eb860e0baa5d3c045006a16642d28107069a03bc1888ba6975b23241628bd709262f7a2b4c3130ad10b6e15a82da85ef0bdc7c44ba7878e11125bbc0a30ce113862708c2286d730e45fc8c2680f72f741b58bfa80eb01d403d810c96e7064c78947678a3a1d9a5b7c5990a120abc32a46a18a520a243504aa3814208fc8884a738cf6021a2b0c0d90ac115a623284670ad1292617a91e48ad315a477648c9974e3072270cc35072e2ef21dfc95d12ee0a2446443958aa613821c8cbdb077d097e12f8a4907220e545da4a4998420e745dd4a1f8b321694023804b078d285e28185910c7526d6022907085db119c23482ec927f1ec47c243db87b6125c1ef48c380de026404348af80da021a435c1930c1a3a32424c007010d071e2d3859104623dda0b3c167053e071a1b5c2431761071e45781670522119c235816b10d5059e1b588c3109216642c881670c22184c18a880708ca284428985a70a06119c7628a211162071c27048b18a06446a424c8c308ca0dac50881670a12144c2d385030b223b1451088b10ada15c474681c7831a071c11788e71092256a461c36b115f201440381670b3216444618611115e064426c806a918716442818ec5144211940b385a708d6303445881ed03de239c0a9828b045e256a458c467142e11945088eb7143d22be2cc846508ce164475786108d5b066c1d1414d980e29e40a689ba88f72eb45e0849317690dae233846b02d62f8c1b5816108ce22bc4588f3c86d711ec233846b02d60dac5f1447b82ce09ac52485910a063b142cc81670d5a1844309831508f60674135846708d605ac2d3846503be3bb40f68f5d045e230c2a3816115463cd45e648c388ca119c5b2893f104626d2356c4670d5a2ddc00e8ebe8d5b119c235816b17c511ee233846b02d62f8c2cc859102ce12ac308846716ee00747da436b82c228b20b3c167188a3f0c0b385090a261194281846716de1ab42b6836b16e6286c132816108f62f340e38ec68d5b2dbc12785130b4e119c0ef82ab1d8230dc3568b73143629cc2f18547052648ba356c18f1f7209a42d3851305563b040ef85910a063b140b3824f0a1211942b581ed00520c447d58fad11861efc60286ac986f063c7dc81670a12169c232850308ce1644132823506d615ac1888fab1e963eb25b7ce4304ca3c04235846504ce05542c885031d8a2dbc28985a708ce3b2c1558ec1181a0a1c61b8a6e9d97144c28181c71d963f241458be690d72f8c4358c169f9307947654fb982ce16642c8860f1f723f225bbcb7702c2287a7dcc46b08ca059c28185090ada07bc0f681530b4e144c1558ec10b2215ac2cc860f188a3ed47dc91e11f413f26622836b9c8611942338abf06d62dca7d7cfaf18893f0e233846b23293ee64388b6c98370e5c05c4bd7983611c45eb4fb588ca119c7a28af09f5f2f8c2498c289163201c0b088b096df11942338b6e9f43311460e847117b12e7e5cf8bee9d8f2da476389b69e7b144c2d38f3c9f370a4c4b44f999442256c14389ce9d7f2be40b089ec82cf059c7cd486b83a22fd20b3cf990a26) (ReplayFast.packedGroup 6 0xcc01b874b001e019478f8e4f098220043cf87f70ff218740cc854700211306032800f1e3e393c01c8515006600dc3a5840d09821eec44e8f9f115513060fa8065001e3c7c727840d0052140401c8515006600dc3a585530016187426087bd0f5e1eac6e4816102c636942388df0898301940078f1f081a00a428080390a2a002c019803700ce13047d68bd71b9205844078c751b4a06cc35044c1806e34da006c033006e1d2c206800d001e019432987df0f7222e414589211e3e09a43ff81f50982226409e80d31aad130620688b90c3a00d401b80390a6213042448857114e12ac2f18161125e37c41bd8d128ca700cc01b874b00ca194c13487c10f3610343f1800b0fce00cc01b86b50fb61f14153829f24591ad6032800f1e3e003471b8df5047e034c6b2465380ca09a43da806504d2019c1f58e3704aa1fc424b8e66895f0a641d1440d806a00dc2068bc7081a45dc03285c31d8a14ec0f886530f361ad43d4440d895e00d401b840d043e08b411a90930b3a14041568654881b194c206803900ce1f543e887df07d61f2c1ea89f08ca700dc03282070ca61f743f98dcd042e09a471b47f38ca6081c42747dd8ca6081c01a8065109634ba329c4af0bd2170c76285010ca619548bb840d001e01940338f1f055a3bcc309906d0f6f0eac1f247b58fe61eda3d4c033006e1a523bcce3b11151a860ce8c1286530ca45cf46978b7e4232257c00b10810ca625984af11490836299854d0ad9059620d915280171a5c0b2833f001620e20b2c7a90d2e08340b28779065200e43ee8e5e8653215434b8779041a1ea40b287b50a3a1a8435a8549006a00cc01c821918be34e423883290662447a42ac6970ef208343d48165006e00e46ea87dd85961e9a3bcc20d0f521a8435a869702ca04f442c46b58fba07943cd46a1841a1ea403281f1006600dc350879b0d2b36cc34a8c868d43083403281f1006a00dc6d98d1d043238720b2c06503e2103401b88970f561f540f28db311663872005c7a90d2e10341068033006e01942fa816504d2002c0f886a1112e1eac3ea81e504aa382c6d581b718f91a8610685b10d421ad40f2920b0f351ad603285f504d200cc01b87dd0f6a04f412a8db5036a31a2350c20d00ca07c47b8878f0e3a17d413482a10ba6448c3ee87b504aa1a82005c16501520a843d48697001614ec92b8f8703be069442a912313e5059634b81650d6a14ec3bc46b58d6a1a5c032820d00ce10342fa84e70ba61ea42a4800b03e221fc44789b4916700d401981b70432315a447c033006e16c428e84b31b62455c6428e1b0426283a43fc20d0ff91ad610687fd03be495c0f2879e82cb019410680670d2e10342fa84e70ba61ea40058035006e21540b281df03ca495c5da87a10f3616c4259829b0d6a437410982151a1921562e98697081a083401a8033112e205c3ee845d0b620a6c0fb92cf0f1a1b0472b885501ca48dc086842910fd05963d4800b136a019410680670d2e10342fa84e70ba6152401a85b10a3a12cc891855b22ae0a6c3a987c50daa059423a47a98d2e08342a4800b006a00dc58a8bd5045a093c3d485d3111e1ff44da879f0b62147425981e522ad223e106800b054202a440b87a1266627ca3d4c037006a1a5c116820d162a30ac55f87b90ffe07941508f048d2b06dc70e448d806e00e4246848b0a3648a2106c695041a00cc3d4888f0366324a447c20d0d2a21663d480371b991ea601980370eb91a5634a87a90d2e45dc8bc884f80ca212e3f982690f6d1fce01a80370426085468747b7806a00dc6df82191a4d1ea634b91790f8d1dc620b86630b023ae234bc00b10791a5610681990aa6002c3b887a90d2a22cc44e84c10d2e22aa35ac1f721d11a5e00588b90ba61f8c2a4880110b20a840fa86b48d2b002c3d487710fc608340cc85490c3e14a409e88130d2a1a5c36a8ec3006600dc1958c6a8f531dc41068035006e00e420691770c7a302c6e68d2f1cbe16b43d4813d05961f2a3d4c61f0faa226442782170422174c1c0837b21b11dc68bc820d033215240058bd51002457c40d46a18b6200dc5d68dab08e217fa106c033006e1d2c3b887b90ba6002c5da845d0d4245e43cd85330c3e4c9420986ff13221e3c3d387a906b6125c10646a1806600dc3504771801600cc01b91770d431d2c3dd41658426059219fc5c321590cb6143832c86533dc43cf400b854a1a845ea83290016109c425400b867e16ec194800b10a61fca350c00b0d42202c39e87eb0b722c9a350c00b0a3e0a6c84d833f0d421fc461580a910ad1a8600585410b723f64213877b20223ac41148c2b0ffd0cfe00587c10f9616e4496432d85362ec2194c00b0a82298c28f803700721e443c6872f0cca25b41a28f2b161215642d6888e80bf10943db400b8016247442a4011851614ac22e813d00be3b0c194905b0f061a64008874086530ca419a8f6109fd017e145852b0e561cd436a8f650d361e040de832d20b5002e295891d00722f7c0058be100be14543e588570f4e0a2c2e985491fea0a843f8405f97be24743d3800b123a213c02f828b0f8d017e0cc85490c3e3ef419f87831022017c1958ec30f8d017e7de877b1d623dc43c18699033214ac0de813d0f81004619581bc801724745ef800b17aa1e9c42786a11015002e02f800d0016)) (q (ReplayFast.packedGroup 6 0x1f7e0058b848fbb002c61f47db80162dc2120c00b04811f5600592248fa3002c96f47cb80164a4a0a3c00b028d0b9e00582e686e3002c1b847c98016480a3e3c00b23bd1f160058ff28f83002c8b947bd80163d52200c00b08011eee00590788f73002c44247b5801622820f4c00b03d11ebe0058eac8f57002c7d5428180160a023d4c00b1e191e9e0058f0a804f002c013406b801601aa3d1c02b036a079a3d0c1b5036231223cfcc93036637323ccc5b71d251e1e0b49031030e185a3bcc45d0b7e07d42d0475f8b7a2bea3abc437159505962de81648ea318845b0473d853e41fa1a7c1f7069d1cde0218a488e6b0a1c5c647318b522222391c87713c91ad62188736895f16dc25746a38b762fa234dc5bd151d186629386188b9b149c2e64653867e1e6231ac5271e65030606c80c08b9f028c88642db85e20b6a2d2c1fd006d167e2218b968b17087c813457d843e40522adc21f233d032610f80c88463087c1184555843e173a285c443152111f610f847c895f1874504448d8c421fea239c5b5208111a61c6910286fb16fc1be440d8b7647e21fac6210aa90e662d8912886f3002c18a819100d5030605080c086eb35ec0878cfc85db039c84f8f9685932114176882d059220c421c83790f26199c1ba883f073210844124399802a004c00b801908ae0d1489c883686eb2c441bc42ed905a0bb41ba87c90b763f4c1bcc4391ef21fba1bac2ed0a5620b4212837510120de43d28289153a18d21bcc01924a90dd60fe882d05da11941648047084a14ac21c83750896209c6bc80cf0fdd0dd610f88730fde17442f682a30d4616bc41d432988422182176cfdd107d0b362f683c6859321142248469105a3a9c20b882884ef1cb48a484b8824b04941764271875e035211ac0d301aa0ef405a4233836a230a117c00b1df107be0058722839b0d6c2ef8541052e48dc2c5914d0f1a3e9c32783f504ed06e615a82f10599058e2d785bb130900e6578813d0b7e14a410381ab10ce07dc0cd8285007212dc2d2873106fa1cac39a80df02f63bbc34d8275164a028c33882ef05920b5c033cdc32286397201cc03915e214a40d58b0504d6219c7a68065850a066c0fb813d0b7e14a43c187810ef6204434c86ab1dde3b0c0dc8b2517d2088413a82fb02f6037c5bb403989560a14578813d040e06ac01c8e7b1e8a14cc2a5856d03de05646e64039850a066c0fb862315e204f429485c313da00e42e885ed0bd62b4457c875f05263afc2a386c50d863ec47d1889f07323daa01cc1f700ca142a01bc21f045d00d624b8e53079e293a019c345145100a62e184ab095a183c2f58a2c801f16e420e8fa9247d003657f91791311002e006821f001607cc11a400b881a00a42db8525001e00e40ce84af001600dc402800f006a103414480330f3d00de2cf86b500161d5c007840d006e0a24033403782c6003c00e80350f4e00ce006821f046a1674019803724ae0aac32a85010a1e07320b1c039001e00d4127859f081a00a42db8525001622ec3ff819d05260e8c14487b9179a495c7d282ab1f16229a01cc00f006a103401c8289084e1e9c15892568073003c014840d1f7a1dec777803880cf003c014840d06f23ef2032ceef0ebd00e62cf840d0ef2108c3af87f0801f003c20680290a4a1ad4405911d1019003e35a87eb0b3e20642ec800b103e00d41278065001e3c7c20680290b6e149422e861d0f061e044088fa30e3a205490a8a2d24b612ac239860306ea202a01ad07b001900a635a800d005200d46158818806b1ad40148039001a203c81187a1006e4424298881703ca150c10f848b095610342d7873d1e9100a6006800b006a00cc007803700720194033802920463eb492b8f1f0fee08b43a581df0526093c1329219112e496c2a18653112900a6206800d006e00e42be816322121eac14487f70ebe1b147d3872f0f0e09c444c8029112e150c0f2823284e34694206416384e21eac3cf81630f7200743d34163801a1e7c0fd80370072087c24584ab0d6a103430e8bdd0986058a138c57d001a30ac1384233801a08cc2ce8265043e156c255861084e31034144800f00ca3c7c3d1875106521234149875f1f4e1e1c7dd85af04e22262246c7f70a621ff2194c00d043e002c03280670aa6150c0f2855b091a12ac7d6889924b60ca23d1c40d0d8219943af8fbb0b5e1ffa2bec40d001a00dc01c851b22122192138c0370072003410f848b09564424298840d0afa16bc1388abf0d8a130c7d187fd0932229235acbd500191036006821f006a00dc770840d006a003401b822d04ca22e45c7885e80531034014459f985600321a7c5bb050e167a006c00d106a0d3c1a2882a869f1ed43d186b500ce00341a787c7006a00dc01c87af081a20f43e3800d00ce0d3c3dd87510cca1ea23ddc00d106a150c206883d0a56157a3dac00d106a150c206883d0a561f1c2dd861d00ce0d3c019803900ca06ac0cc828b03ca07c463f8e2117da0cd41958f628f5f374469a82191cb51ea629585bb1f7618bc19a8035006600dc62e821918d91e6e2dd82ba8d6b077c92b46a18a3e4bc2329c5e3245d130624b8670802344c409e8eef0a15003600687c7081a00a42808033006e1d2c0058011098222fc3dd8dc9050a206a260c00b17ba0a2c3d08dc90f79004620680390a2a) (ReplayFast.packedGroup 6 0x150c57e84ff1eca1bb4334874f066e076c2ae82cb02b612ac256898924b6260244ac45d033210fc7af488f885a1d8a445c1592286099c30b48899dd62b92097c12f02ad22160fb8011850a0042430ca0515be21845a7421d83360872432c86516ba2da4763884a90ff0d841ad890690cb16f42e089ae90bf217c64848618a82177c5aa485f90be06c40db8c8290bf2e6c63848598d92395a42bc5c301fa3b3242ac2650b863b3442a81070459215613285c31d9a3bec19f8855020e08c242ac59d03fe29c4779483d836e11c447f480780d207c23fcc033145d1fa66c38d970aae36823efc1b3191d1e863d08cd50366313a3ecca6b14b2429453288f112ce04f442547a99312245401c8a448b8f10e42e347738b863b34762850705221dcc07e827e8ee7170c76285010522485c241429b853629a41498a0c85370a6c3ec4483853e0a6415289ce82d305a43d485eb0996120c25147458bbe092239dc3cd102200a425b4711886e2a5a21dc43925990e4621d83908c7f10c447e45ff80d20f921c8c3910b8d17f621c8ae489cf370471982171a5112560ff815287330c7c3ef438f8bae1cec38e9095092a0e3c2fe400d801a425c4f04241a052114a080c1010b15003631f90cb01ca0e2c77d85ff0482425c0808bdb026e00345a48b030c6a2db2006c63f0716432c080858b049e2f6c09b85ff212e3a8407284131df609042ec800d0c821c743b987151022201c27c8b3c801b139c84b800d07322bc2320c5b31c0918fe77d85ff09ce090484b899f135226e44d784330c8226222ffc5f509ce475477d91770482425c2ff81fd2196040476c45ff933e26a44c489af0c7e26da2d8c5b10daa1c7423a85ff026e093c01b44e79df6139a34ec7111e4518060d28ee48a7709542ec860089cf090484b8aa50a76117427385c31d8a146c19f9177212e188434e88e7143604f418d81990a863d9439584f913d91a7629d84e70b863b1428d8501067e45dc84b883d122a0c6c09e8aff0c4216fc22e87e9033248445e7872b0e8a2be425b869d0bd61fe241ec53b09ce170c762851b1d9a104c19f9177212e20f431085bf08ba04f418d884b09f22d7439581990a863d92427c5eb10223c9425b87f98ff2414241ec941126618fe219858e8a77139c2e18ec50a36140419f91770482425c49c883d16d207d457885c1167a2bc41ad862116a60d1431f87170e2a3c9482c8b650bd6150c3fc81e50a751fe63fc8185030e18423fcc15b1e3e1d1c148902a8c7f10cc396453b8e2e1c5439790590aba41445b244e7a12e2adc273863f212e09045a4831b0a760694581841b24a21c5c3968c3b1ca518fe2738241212e3a8431f87f90bb207d42df845d0a7606944278b4515fe188418d841706b6494436c484f8a4e176412a84b324260e641a28773026e1cbc94f8cd08ff3280c4f68a1b06b6125c20a929c8c7f069499281ed21a2040c77244e789ce425c1208aa489cf425c55b84e7082616fc31f813d0a521fe484b8ea110970d6c18d82cb09f21ce43df8733089e210637683368ff3425c54447bf85963dd427c463fa12e251449990970c7e239a320c4971dbd18fe84b89390bb207d412090971252188448a835b092e24aa273d09709ce24e43209097128a039484b93251282090449492491229139e9928241212e139c59e8b6916da1904072863f15e2348420d8a110e2a07940fa82550bb21d445fe82ab17e1190676686410b2a4322273c4e70ff2425c09e80e50f7e18d458147f98f7e139c072813d264a425c3fc863515fd201e21990888ff312cc25b872b0a5204f422e9325212e18d43f4c621242241323dfd3250482425c5a28b49096612dc40887732426280a273c2072226055c84b8ac7027a4c94120909709ce2d146ed841b15fd139e29484b3096e1b543a987f88483425c3f4820701ea09042148ecf1e9e44e45df806300c21efc35488a3116e22f440384e704d204f425982551b7920f684b8a108fd3425c07a824121961fa241cc1e524a61e423b5c4210ed50d3e149834e906b3ff418c482ba50622a240fc1f7113d206e1508f9a9033028c7974817806e07fc78f480f81424432406c02b01323e22193c5210e5e0c9c3a0480b8ba610c432348058852406a278c4f509e24cb2400c4650b8a16aa3ffc4e908623fda3fec4e908624b5a3fdc27721623b7a393c53923cd1bde1598189006d13a621887930c96177c218879315ca1bdc27489da8def1e4c3c28431083242ca327c305069913a6274879308621c9c4ef44e9a64a0e1e27486f7070e10c43c98ae522ee27a42ef8b170c9d1bde1c384310f2642dc54244e9882610c43c987850dee192c326857709d218bc4ef46f788621e4c393438788621e4c85b87850dee1c9c57283868def1bdc274911c870f277c4ed917713b9053e22e8219041e37ec23b40bd870e180405e824f046101de03b808a81ff48840d281fd210a14e40a780fe8c0716c48ae86028ff3079492345378c4214da3fbc4cf0ad51fc62f486128f331e0431b45978a4a165c3cc42bd805600c420d831b0a420af43f840ad815a032a3f9c6f912751fc61ad92748b2f165c01780310b6e11da3d6c09902e21eb446147eba1ca0864348868501811f9e0b8823f042a4442005c00b1e791f8e00591b281df002c07744db8016136a100c00b0401))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229628093168977154c25d84b313551c96392855e91470a1c14588e88f671ecc5ba8b62807b010c020803d19b1228601680310056316a44fc34512e1227622180f6913300b4017802b18a9007e00f9188912f0eac2544889807e222244accb50aae32f2447c03d00da00ac337867903ca021a063c179042e031a445c49312a92226020803d195d2216024818300d521fe76c859d20c521be4378d850236351243dcce11b0e043c6b0486f822a043c6ae486581be038472248618136024c67b484990922ab242dcc9d115e33da42bc331010e01b46794855808a01aa427c189031e08b2424c4b11ff520e606d8d04906b358c6c4810f19c9031e06f80c704c11ffe0d988fe8ff7006c04540d18142034217bc04305ed1f6606480d28f7f14e42e28eda8def0e5c437426384c61bda3d0c43315491e7e3138629088d089610f82250b551dce3b9879f02fa05c46f5479f8ee637840ba8e108ee705cc0bf817b1bc91dc66f681711c251d7610a82191b6d1b7e36f81b88aeb0d6c2ba474f86b61ffa3a3c4311dce202a3a2c25502c21d1239dc7a119ba31340db8cd28d2b037c3384669820e3b32324c6490cd232941978c988cd30cc41998e908c933a2464e83351d3518fe34a855d8eba1e7a27fccab1a0e043c6824039882a00e2274c4f125a512768038a2c85db10cc20b831b05d911fe290872f0dd60cdc43d855888f716ec75d43fb833619220a2c0111559050e0cd828922bd015606086850cf61a440a2814300aa2122002c02d00090ba68cd82e887eb0c2c1a6413f82561274187847f18ce46ac09f41879aaa061c40b438793b6095455f432b83ca232a0edc72f226907361a288fc837b11fc8a140678e3e115201cc43301ce4acc84740298092061c03540119dae45dc0088efb00722ce45968345005207343b985c31d8a146c280806714ae44c43628f250e5e06f459e85e913f6150c0f2874724f615740ad9051166d06f60148773039a3bec008803900ce295c8988fa70f2a45dc59c85fd1659019e8bb80111df600e459c8b2d068a00a42e18ec50a3600342a081db13f500e60148011039a215c42a87730b863b1428d85071df63b348bb833f0b7e04f401c8387001a444c7ad81570b3a3b540338b31076e2b6416584391ba5019e09e85bf0a02375416589e3179e3dc40338ad6807304f4142819b2262221436285e90bd6204434c8ec309f206f4195803918022b5a1c3c5c31d8a146c76684131df619a451c8a55059613e41a287330daa1bb437e8753066e0ce442d84f5148e17b476a8f951cbd019e42787908053004419f88fa80230044006843f067e45dc008800d10ae00a40e685c31d8a141c7ad81f30ee60e1a014c02908ba170c7628011001a1dcc28d8ecd0826019c18d8549033214dc38b8791131a0fda033c011212e003421892ca8053004400687731df645dc19f88ff1df610fc43084e90e321dc2008cefb002228ac1fa8773039a44c43638719002200a42e18ec50a023b342098efb156e0c6c7c0842d01ce0fea008c02907ea073442a87730b863b1428d8efb067e117403381f72262004436185d10bd21d443d4406794460fd40e6813d0b7e00a42e18ec50a36140476684130e72212c2168f8114d100a61fa831b0c42073442a87730b863b1428d8ecd08263bec8bb833f08f618fc22e85bf027a19a42a084ff14760d6c16584f90f7e173439583cd1eca222c01481af1b964504033466988261f6451f463f87ea11ec3b98efb147a1ff453044ff88620d1457288890e761e4223dc773039a44c4362819b0b863b1428d8efb22ee13fc408831b0c4218fc23d8aa68c7f2b7c570854116b513fe8988fa70f2a1b1c38c81f70ffa10c43318ae520662bac2f6801087eb1dcc0e683f509fe18fc0fb833f22ee0e1e77d88ff08ba0c6c2e18ec50a363b3420986690bbe0e1c39683f7121e242c43f8f83068a17b43c888890e5e0f3441a43878e2a1c643a88387121519a647188dd0a821fec2e88b548c7f0cfc31f44ff87ea0cfc8bb88f10a821dcc21f88d90bbe2d5447543f5867e3bec47f85c31d8a14041fa88f50bd23e0421687fb11d50fd618d81cd0b863b142808ecd082645dc19f81f707ea25047c0842d2122039c81b43f5863607342a181f7067e3bec47f845d0b863b1428d8621033a13fa0e6c8550b863b1428d8efb22ee0cfc0e688ff119a234c22e831b07ea231c31088c5033a150c0fd84ff9e6242421fad17710aa0cfc0e688d3119a215c3b985c31d8a141c77d800d1eb615042ce83f51195073642a81cd12dd076e41c9200839b215c42a87730b863b1428d85071df645dc310831b039a00347ad859d03b615041fa897f112a25321fac5c3087e1fec5aa85df12a5076e4c189570bbe4cc20e6c8550ee6170c762851b0a023b342098efb22ee0cfc0e68983135a26943fe88650bd23e0421687fa839b215477d81db09fe268442a897d08ba066c31088550b863b1428d85010b7a0fd438b872d085a3e044a889a903f6073227fc85512c5076e42a87730b863b142808efb03b625944af87fd0b1e25a42168f8083b70c6c31088550ee63bec0cd81db0a821ff4218897f15ca2d6c3c841db833621542e18ec50a023b342098efb03b626bc4bf8f8106b6223c4a941db8b863b341a2831b0c4221543b98ec50a36104c22e819b03ca) (ReplayFast.packedGroup 6 0x1f0656789208ee31f043b84b8d914a07144538f3b02a9079e17e81e691e337e44788d6e970f39a473384511cc52e162b9910b0ae12dde17882f918411fde15287f696eb11148ed8448878b1f741e246318c62297a492c9251d2d05d60ba82f6907323f441c4b7182f205fc6ef4031805a00c469c4243848637b2492c5571d49075e0f2892483a3074470f8de703ae33825b6c43116a12da62838ba4942728141b981be8f770f1450985a90f75176e2e985df0bb50db60bb817b02e2368a05dc36d040a02ea509c58d0b260f122edc5db14250ec61d88c4691ab0b9c0b548c7918e232c46a801d11892d9e1f1806a91af235c467843111991d763ae8d090426347a5b2c18d02a12c8617e83de9303227c4b9497b984a2afa392c72508ad019e590806692ab2604516801d12a925864bd8961003a253a567c3cf159d2d6e2f48ffc8a7716d429d4aff8c3e15240cc8f668fef2bfc0f289148a8b14c43fb439d8f560aca126c1610542151422f81f50bba2d6c2d091a90d620e741264b618a6215c25aec5af05752d6e2a482a103ea416471846318c622d220ddc52303ca06640dd4b579542275600e89d496ab240405488da8f671ecc5b349d18152274240fc359103d2d3e2ce8612968716ec5cc4b398f1e1e349688750966f12cc25b4b319f7a3eec29688fe92fb16e44be48158bd6171489e41a78bca07ec40a4135834e080c09a4b11843e08c457dc59d0c212ba62c9859b0c211ffe3ff8e1490932ab442491c491eb23d470f492194f60f5454948ab805a40942e747c182e605ec6f3447d95f63902096c12d08f91a560bd80950d2902060d4808084471f042074127824e0f5457441599242088c0ac4225915608940e24127824e2c0257ec02d00563162567ca8507a629ea51dc421084a2b3c1e98a3a946f29041e98a36803f162c00f88ae8acf159c57e8d69021e33aa57ec111022a32da572cae515b6044465d4afb993a389c69d8e6315be365a575caeb1b3127ae0c689208fff27ac6e087ff1919134626984d100d501ce037807318a52b865708d9e8acf331c6c7811b1a9515962b3856500fd2b865708e2e95d738a47338e4519422b7c69e4ae5822a2b6a570cca71a8239ac56f8e4a846706d433b823295bf173c85d823295b733b46c8810f1ad50ca6212832895b339e42288e8095af0c3c0144ad18132025462840dd81ba0384681456f8a0e143c2b7474b8aca1d2a565c7f912e20a1c557443b88762ac2477c93311c20a5c4774a9d95962a741458fb69597269c4b18289119d2a76498828514cd2a5e16b82d500d24672532c1c1125d1f7e5328dc50fbe385a3a5c56703da01da0d1c1ed0a6a1d2c0e591d9034605524d8c9b1157d2a465dd8ae4951f1e5c5614a718b7616e44c44a6594ca32040db8dac94cb06d40d88c6e90370a9440d895a949f10942108b04949316e42db85bb12fd291e4038354947710845804a398b5e42ba40fc623103d28462c9859b0c1d283e225840a9413070c58d49b193622bfa502c5050a1a15c23b7c5d30edd280e4648335065e2e1a4f9c421082e2b6a274c431082a0d6c27449f19af24a1c6cd49e5997e074c6ad49e3862a0c442b949dd85321032441c5d30b6a480412a9044909b2134165888283d707ac03549cf88662a7a4bec5bb12f901963c1806516851e5e1a28ab083a31e5c0e881d519b526e608f8121197d26364c689b90222045465f49b9999e046c6a9498d99e235bc0878d9490df21bc4c649b581de310a4d5cd311a0e044468249a58aa60d4a49cce811af604446ce475f9d0235ec08d8cfc81df03bc56e474f883e1d7a388d0311271142e20a874e89af10e438840d181b203420a0c16f0281080628582008297135c0a545118b6614424d0c43316ad051e10f8146931b337c6588111198123d647a8e78930b4b2c3d0c4390f4125a62e284d70c21255e6a089571c95259626b914092af085c6ee49539d3a4414717494183ca24ca49dc93b1d32328c1988e8e927724ec64b832f193524ee19983351d0d24e66aa816b03fe00da497c18912411c9e6958d250426342a0a5c14b0e4d1e2601687888abf3d1c2af492b8a3a148c47f4921892a0562113c2270c9122ce45983e6917f39342ab8e40917b05e40b98da8916722f483982af123a22f48d68011117e3e0428690730bd20ab4308859301fa102445948bf917a3e0428689210b26104483982af235a22fa490c8bd20e617a41f28315120d22f68e188bc923b0c541f248bd917a03ec07e890ba36e1922483c2ad0c2123f606c80df1ac523ee6bf8d610aae35d247ac5571d0923c6121823f1c71238e6b78d5b0476358a45ec8bd07cd234e1328036917b154c1a990c30bd20f9418a80d511a60abc1588445242e0244308850d0b26087c207810711791f9e3f38d49198a046c6c647e791c61f9c65a48e3822a043c6b348bd917600cc27f889f117a0a6410a8e3891a70f9406a83150aa60d4c04887e9117621ec2ab8d7f021e340245fc3e500220c54459c42b116522f66738d65021e362a45dccf71b2e043c6ba437586ea367245ccc871952155c64e48b79a3a350c2ab8d3a91672b7474d8e2d0aae3aa23f3c11119d112a605087e6826712a47b681331e1112561188495045922be3e3823090ab488c00f419183222152455c5030a26072a453c5052069)) (q (ReplayFast.packedGroup 6 0x29e0208fc0805300a4053809110f5029e07d8c8701fa38b405383331c4d029e05391ad1c51029e07d8c870052358407c8d1d01b203f471680a7037a389417a839706fe43c4061867f0d0a1a2c7c690fb19c2046c1b58f0504ae384a0dec0fd0f5a38b4199864f1c4d049610a91bf101d029e0148d61014e02843e18d86805302c40148e131b0e0ab43f04029988234746c380a3037a389c127802905de0c44189830b1c5218cc52e90f1071a0352014cd8708a219fc37087d71c4600a406a838d07660b6c71240298fae388c023806b1b0e093c6208d1d014638a431982f901a6035400d838d21e229740c680291b66379c09281ab011618fa3ebced305a10f062f6861317ca0f02228cc411a3a173c70e41bd8fc6310468e82ad1c2638740588d870b9e03543eb83af1c521a2438783bb1c4a0bd41c680df07b611447168043008e034c011801b115e1a1433d8109190e026c037808711560cc40d581bd1c451f5e0588d8701a6006c71781170fad1f8e0588d870fc3034c00d8e1f022a1f5e0478ce085ef05fc17b47c381f234723d6c0fb190d06f63d681bd15ae22f23d6c17302fe2dc48c98e088f3b218442d886110ad1d9e10280ed1f890b1616287668c73109c31c47998a56292431b420b862a082c035469f8a8e058434f477799b608fc65f4769884a1b1e2138a7e8bf30a1c4b843a18d8e1c64368424b849617e41d0476390d237da307c60f14f915ee219841903f606743b1857b0866106407387691cae1dec363862f0e3213b47cb40b5816a034a2a7d0070a9e225a321c1611b05060e0c186428ed7136c4834751884e14ac2dc81f7050e1d443cc476194fe1d2e43b81448e8b082c0c6810503891466459906889c717b428c418b8316138a3a1cefb215a23fa37bc0e50a151b4e20c89a080cf0d6c21880668073066c0fb828500711ab622e84b30e85195e0fb90908cab12cc89a439d87c60e72321cd55102d15ae0d28fc502064c32281c5350a05134629884d10ad5130e2e284c30a721a4a307cb57144d003e07385b903ee0a1c31b800f0ef613f491c45ef887e1b4a2d5c29f12b5169e27e92508b332d5447445918e2a17a489b4587833a42442c38536876339f47ad400b80160ec20acc00b02b1159600585648afb002c3a54077801601da2b4c00b222904fe005813e815b002c0564235801608d228cc00b10e5144e00586568a13002c2be40b7801602da05ac00b016901fe005807e8a07002c78744fb80161462279c00b0b5513c62a093410ec10b7e15a82de89c72ce477b41338bde153c099417782e205dc6d344e1968a27f40548a5889b32d44552447d929e05844cc446b93d2129c51f446793be25dc12a8ac488cb16545a743fb81ca2b92111c2231ef90ca61ea876a839307d40e44167882a059a16cc24f10710a860fd82d8830b10dc7b94169830a05a20a7c5bf029d08ce01587ac8397062c96941c985421d120c5c4f309e1059e2de884a81df14b41fd407b82f22062005c07b01de018c1f5800b0a06164431d80ef0016059a077c00b142e062c00580ee838f0264119418b9886002e03d800b1a2e002c50f807b09c6012c024804708ce30f45e28faf0dee30a20a9c3251559002e0a9810700160ac45b782af038e2e742d382311036305a0a9c10702a61424281818b235a15c20c5c5130a0604240e5807b08ca119c26e81c90b4e1194235818b02ad054e284850302a6140c03d850908ca119c26e83730ae1054e2b6807b11920b1442884fb00f6119423387e102a5062e0c5823082a701ec232846710b901ee0a991ad00f5054e0a985030c860ca4501815317110ca60a984d9008a011c07d8c4b15ba0ca20a9c4d9020e104c28985a708ca140c2c88ec501fa04247ad880902a608c43548ba1173a1f5c3e187e50f3a07ec14985b705121ab20a9c10908fa01ec43582b10a061364030851308ca11ac0e5815316c111f628185911d8a01ec28985a701fa3d6c23e84d91012042408388c9058a0ac411881c717422e743f2879d05122e0203dc4d90a0601ec321816686532f2c5de810f1729059e50f804b008e23242328847109a0ca4270407b89b216642c8860f0eee154c309804b16ee011c03d80611192142428984650a0611ac07e810702121f8c2b481cb02a60ab432a81670fee30245f38bd117462ecc0bb83810ac11fde030846b08ca054c023807b008a0a944378bd317922e0c0bb82328fc7140c2c884d90b32183c3bb86130a123dfa26cc4d90fee1f8c2cc85030b223b1430888b106a513663f184d9062208ba3f1c7e30fee16642c8847d06f20ac4308447d821226d428485030ae2041c23581090a26072c23285a70462055c5ce80fd130211f24dac5130a06072c306818b16c11fde2cc85910c26136626c87e38a06190c4da44d9856216642c8860f0fc6136428185090a26041c08481cb055a19543fb4b61919211946068c45171620f45ec41c98a26140c0e488c9058a11945b0486d80c60d320c5c8c9058a140c235818b20ed211e4648465108e0b2c4364b7796ee23225c4c8c9185a0cc45c447f791920b144288bf50fee305a5c2c18d006d2d867d08ee911fd138e031806109c5238e2a68b84848735dc67c811b1cfd06ce64a8dcf0366387a11ec8e3047a090a567c54d16c1248628785070f5613442b5830b2629) (ReplayFast.packedGroup 6 0x17d426d433f84da06f419f837708a2288a26fc543033a1ab2228c153068a10a453e855306a2039c07e8d9686ef0cfc0de845106ed136e0a9849d868a1342228c153068a498c2148451003a1274268c4330d39127677d89fa88a33bec5154377867e25d42e0842908260cfc0a981bd068a114452d831b1df629b42c78377085a1272228c429067e2a8426d8450894f117416588410d1911460ce81bd0a860c6c311833f02a60d1429084130aa60d44617868d0dda0cdc1658ab288830d14396858f1ef611045364377895a0212151c93f0e11076e00882a303b60ddc52d8761148206f420a84310a820c6c2c7836b08f629b21bbc1db05462a841768152854706f40ed8429100a164c2e185c90ec22acc518843912ea15040fb829d0c9a1e443c686c11cae2bd41bb41db88a220142e481db0546129a0edc1bd09661d840ed8439268111461518a7d08a21d840de84b30a82202c0edc1db0f2111461518a7d037a15043b0880b054629f43c88451094f129c51e4451837a15047ee841308a21d82253c0a913cd0a8e0de8761065210e43b041bd837a1d820e5c8f9062648c20dec1cb037a19140f690ad264a194c2ca856b055106f60e582a30a9a06f2151c653001a0aa2137c2cb10221bac27c8edd0671072e0e584d100222afc0e582a3212e09bc2798a588547004455f84970396276c2538a9f0de243fc4d8888312cd072e0088abf0546072c26f84f3803a276a26fc49708663b7c53584db8b9242b20e5c2a3082a0d6c008800d157e174c2ba843113b616cc0e581f304721bdc7e242a38866004455f826d08260c6c26d8a3f001a174c4f482a3111a039486844db8da21c6c7d38b150cae260a261c5eb098503be14e80ee89a309bc53e447b882e114618d834508fd100646e80a91221068e0f682b30212068a1fbcb6903de39f2009c01307ed082e009820a87d3004c3b5439d80260e721ccc01309a10de6009892086e3004c5b3434980261eea111c0130445007e009801e83d7004c0f54317802622ba16ec01306f107be00981ee85a7004c5b942d18026136a164c01307310ad600985ca8503004c3ed425f80261f52117c0130fa107a600987ca828f004c0a341cf80260dc20bac013234d05c600981ce82df004c3e2410b80261ef2053c013080102360098ee280d7004c3dc406380261ed2030c01303d1015600987ae8097004c3d5404980260a02013c013004d011e009806a808b004c117403b8b621d4a00cc11b1a9d005e2a0855e802b3bac323401390da00ec02280150026005c00c8836808b012c16480450092011c07e81070212263445d82ad055e1dc427f802911fa011402a8097009220b41a481d3111e31ea025c049008a30cc025883300c21fbc02a8161023a381a025c04b1866012400a8013008a20cc02a8061021e1fbc0678827113a190a030c7ef186620cc024804702c2356a025cc3310660a9c3f7804b009240ea01dc03b00970a7c3f7403b862e00ec8ed8eb300c6209c41d882d07d20f4c73f403b908a0c5c00c80631cf200ec698810b05a239ca01dc08d040e0c5c73c804b1cea0bcc0228055012e01246fc80471ade11442a9803b00c2018c016811d01b2030474186850dc605d47c4810f06963a140b8816f1b2a109435a852b00523a042f08a390ac61014279854510f1023618b8e7908a2154c046915109be34c40258e75008e35bc179804500aa025c08e8e830aa6023405386ef021e0d2c6ca84250d6a3a04202887d08f61f3a053c52b008e35bc06c802d009237e401d86830cde029c06090f702e63a142dd842704be133c7b788a8811b006403186a91b9e02341698e72811b01246fc816f005e012c73a804500aa011c6b7803b056a0234698810b865e0cc4740810b19290236179809701b21584046805d0b721b9475d82dc88a30c5c41f8045008e4c9407e898c862f0c5c0228055008e018c412845110760fac24b811d1aed114621691f7108a10e4416431788a20c5c422854d107e14cc1578570862f1144422860d052215342a285e9106214942db861b24621fbc40487a503f60c5a306c451108a01840318c33055e238a279c8811e823e3c32585d110551146279829108a220ec41290b70f1a3d6499284290e5a20a2228c4f30c8a0a4441d90b70f1a199441f883b0b5e114479344f389e645dc41f44f380961314279878d0cca006403182d10a2a183480788308c1b109c41244f39f1e20ca228c413059100d601a8a36862f0a2418b43f7843e1f1c27943dd918a0a244ac436b88621c5c3c88ba707ed087607386d10d9208721aecd6d021e33ba0c5c5c106b6177c0fa818a816b02d41da80d4862f0c5c7dd42df888622ca127c1fd11a501960329120837b48c41b988f880ab339c02a80fb037a339402381b9855a263202acc5300aa041c67e824f066a33ca02accab049e011c65f804919b6314c1b581bd19ca015410381b9036a0ac40144055808e32fc0248cdb06d6335c02a86a88373012c67a8cf305e2011c65f80d918a606f4060867f0d0a1a24370867b0dba1c3c3ce91ad19f20e5c1c083dd05be0d740dc436b836e1faa02accf3008e32fc06c80a1037a33940258cf5002e0184031846d00aa335c0a88257070233e41f5860d0f7d095e36f80c2849f006403182d0837b012402387770fdd01560db821900a9))) (q (q (ReplayFast.packedGroup 6 0x29e4038872d059616fc2368389070a02fc37486eb0daa1e0c01784f8817f106c165852706360cdc2278a6880e30b2c2df846d0e2e1c5438c88110df21e1427c8389005f08643cc4009817e1dec37a86e700de00242388979027611bc01781f7017206ac2df846d063605740d6835b083642e434d81d7070a0cdc04d8219060203a433087b11f0a021c038926a81d309b446040bf80de00242388979027211bc01780b9035611b47bd831b017e219c09481ad083e0a1c0ae8b431e3a1e0c07480eb06c6067a094c0bf10ce25e403780b900123bbc238813908de00bc0fb81ab0b7e11b422e8621035e04a4347836306ca0fcc1f781ad063607dc143815d04ea1e0c0d0819f8dd6197c19b833d0cf2026c043412990ce0c6c7bd83ed0b0204a420f815d07fa1e0c07480eb0dd60cdc19e82ff0136067c7c241af817e219c4bc806f0172002418d8f7b08e204e4237802f03ee06ac2df846d08ba18841f6836102521a3c20f815d07360ff43c1867501d203ac375865f066e0cf433c809b1f09067e33c86d70cbe19d424882e0817f3dec9574009835e3dec05f819f034213f4277897903ee02e40d5806f0b7e11b40ec886710c606b420f828702ba1e0c3c088110d5611dc110821b058e037c00480a501460ff2004c00920bd076622e862106b60b2c20d81670c6a13e42e687390d1e0ddc39983930bee1bb437e833703ae026c1518b20835b0fb409440bf92f211b41f680bf06b607643bd81ac83b302fc1ad85270636218c433836506c625e40fb85bf08da117431083ed1dde3d94094841f050e1cd431b82750f0203ac35586a30442037c061867f0cba076433940bf92f207dc2df845d0c4206bc05f868e835f25e423683ed0e561dec27c81ad8252057620f82870f3105160fb82870b4502fe7bd85d100de11b422e862107da0c6c2938f65091e02fc957812985562c1205fc5270c42117418d8f650a7a25e47bd81f700de12ac2df846d083e0a1c3cc83fd0b2e1e0c3c080e901d6204435584f908ee088410d886715f20b1c06f80c3094a19fc0ad81290cb902e623680b90f5225e44828527027a02fc0b38ae7028902e64bc846d07da0034228842b017204f405f8b050516371c0ab911301ca076c5a140bf827a149c5d7816716bd02e648a89470e9e24ca007c41d001d021621e83fe80df2a2413b843d1512106c4bc822f06b6185424b862106b6186413b841b0c2a16fc18d808501360d1417e84b90e563dec69087330dfa1a6c0eb82cb017e01bc15e845d07be1c3438387090e1e1b843d880870232044c0ae80b90d1e07e40d682e1056e210c32e41ad89721cac28e81ac817312e41ef870d0e5614742c1837d0172179c0d6c53f23ae06b47e540b984a2224405c415d8dc21abc28e81af029e083c10a91d70bce0b8412382b7008219740ae805c845f08bc54442ab80ce09b43d4422f86b625e42df831b0836186413b84b90c2a021439982fd089e1bf40eb822f0e1610f41ed422f81361b8c1a541d786b6106c165869b01c20e12081c345135104062a0831b08a211ec1b5406784da0044006810302a6040428e845d00ce29f42a0861f08a20d1418d836b0e821bac397833b090e44d40d684b3122104060338a7d020609b4008800d02a61504228834506360dac23f872f0d9623fa033c0111ca60034080856b092e019c77d8103001a0a9427484751106265a033c4970ba610540334101801a0a941c581010a1603948654101801a040c00890970a5e30ec7a8878f0e061e447d18efb043e2cec4ff9207030a2d0458682b502020aac85681d700510406008852f1df62cec081800d212e30ec7a887911f4627fc9038b410f1e1c0c0c28b0d043e07f4080822e8a5f3bec00681030ba6125c32c878f0e3a300c2af83288207425c4c281030a5e15d429b85631df600342d882910b0916c629b863d0b2a4c9407e827c8b0b0f542e99179216e1e443c788110df21c74320896f0eca2a6a2bac1030a5e15ae2b180111541158e00682a50ff915862e983d500cd14de081800d00222afc2e99331153d14be3a5810394fe003453e826d002210c4228852f1df6040c576891108ba149c2a481990a6e1c5c3c88f1d0b02402a081c63d0b2a3bec0068a7d0636114413685d3020623fc2a4899108ba149c3a3879101ca42ac29b4103801a18f42ca8efb22f24c9453e843104da425c2b08291205609f40ab81030892329c73581b71bb9158600685d308a210c475c452f957e243c2e9852f063610c458b864715fe1e342c28f590cc5062e21f818a807712cc01d91348abf10fc2af44e9801a0a94274455f88722cb227fc1a901e209fa274c2290f2220449378a7c88eb08a43c888111df6253c4fd85b50a3a2cdc259912311be44ec23a44db8866289a25dc369261e004a228c417083629fa11cc5b30bbe187c27482390ae901161ce83e300890dde2de8f69070909b658a81bd04da0694856859501fa3d6a19fc4bb12e9076e2198a7f0c6a2d4a0dec1db067e0ddc54481bd0b9220140088630837b0cfc15481bd03b60cfc1bb8a8908a21d8426d855306a22a3c27f4545a4c626ba27fc483084239da26dc42924c62cf21bbc33f03b60ddc4c48a4500222c0c0de876103ee188418d834509b62bc42a1847b15a5136e29084de86ef0ddc228c33f03b600445634377837a) (ReplayFast.packedGroup 6 0x193c730402d809a399c0098d65005a34bc05080d9007e0bd402d867100a2397c0268e67002635941cb82f5005a34bc05080d921e2095c25a83731cd9016e026802d07ea4b22028c30b02da011a011c04d1cce00b4697802300a20dfc734813100b639840268e67005a34bc01180512592004c6b2849700e2044409f82ad1cb1016e026802d004601448dc92c880a3013473380131aca00b469780a101b2303c35280c305fa0be418082f50cfe398c72f8e6d1cc21a2c06880b91bea08fc0f78e368047013473380131aca00b469780a101b200fc1c683971cc20144061868500b6465c011405b802635940168d2f0142036402880c30d121c3c0268e67072e39841c6805b07c2017471b92fd02e60ee46fa405d82da0174736817d035901760098d6503de0c2473182e902ea339c649810f066604e2028c04d1cce004c6b283971cc20e340168050809b46b4731804d00ba362a037c0b701ed00b6016805d80263594087809119cd013e082890a805b03e46c5402b81f6362a011cfeb1cbd004e62080130046398c015806f005a362c026c0fb01fa324c1998e68805b399c69780e1071a398c17e8e6b089e0f6c38486810f6203940519277005a1a9410381092592394c64983c10bda026c1588f850c7e452c54b84810909008e04b805d1b1601bc1c680131cce00ac7358107021234bc64980e10146034c01180b3051e397c96490f500ea0be487886851c6e0134118804f25fa095411587cd101a00a2027c0131cce025c0838d2f01c2042457e8c9300ba362c037838d1c6e06bc03d8dcd015e1f241778313061639b4964804e815f38dc7338181031206346fa80291cda4bf4020809906023c5a04bc05d00de004c0158c41005b34bc6c58e671cd600b4734405d8026399c0158e6b01f234bc07e8e69089a0dfc53f402d81ca02bc1f8837f14f9004e607806f07660ed41d48e61008602c46c5802d06221f240b680d30046008400d809f016602ac00980c71a5e397c01882f1033e38dc06f805d055e00a404b91a3018637341c1818107d639a46fa88010212055c64981ab0465025e01482f100861a147c48141012a1ca202ece5900ba0aca03ac2ad012d0176730818f05ba213c44280e9232238dc7368df51de208ec445402d805601bc1d98e611cc60bcc058804307520ed41c68c0f01a6310401180b31a5e00b403a82af005202740638e5f05b61b941568e37009a037c02e40c7861a492c40083ea80eb01d473540978232396203ace590232362a037c0d718f2362c0158e6b0036023c08b8ce6805709c4015404d9c6e05cc0bd81791bea38740758dcc8057303c015804d1926024c04d809919ce015e731806f1c3901360158057009a398202bd0ed2392339c011809702b9013602b8e5f033e38dc058802b021204146c58d2f0146399c734837f009a38740718257065e11b47318a650456373497e80c680af067c71b80b1005604240828d8b1a5e028c7338e6906fe013470e90cd0d121c3c60780571cc62e1c04b91e319ce39b4187819080af15f436d404d9a5e013402b869519ce01d4047402b9cce00ac6498105021239a4697837f0162362c69780a3033e38dc07181291cc2010c17a867102f605e409f8e1d1b9a397c532846d04ad04a60588d8b0146067c71b80e321da04a4001867102da05fc3d38e6c8057067c71b8e6701c600ac73083bb025247248d78023013e34bc8798e6300a20cc472f814f027e19c2028cfeb259100ae0588d8b0056067c71b8e6701c6010c17a81a10e6e3e2433686790d0a1bcc7c281ab00a2310469792c9234649dc6e6820721c62a5c8c984971cda11b46fa8493097901460cf8e371cce038c17a802b008606847c486850162362c87a8d2f235e041c1c680508343067c71b817b02fe04fc70e8e6d034208ac73140519cd2399c17a8043010600ac71b80e30e6e014419a8b230cf22e1c72f92fd1f0a08ac046818d0c7d06be0b6817f008e0c4c736419f855a39640cf8ce7016204546c541ad856238720d0c3311cbd067e047801b01a504fe71b8179027e3732094c2fd025205768798e62828338dc3488c930056303c014809902f60bdc7c48e6d05e20bd472f8e67011a2b5c0c68df51b9a18fc0a08f9308da081c778855b258646dc2f680ac827f38dc607817302f605fc6fa8e1d027e39b20a7c0431fd6398209dc3070f6d04e6734813181fa362a094c2f505f2398415c8e5e81d706248de40e98312011a060c31107c902fe69183e481730ae424d84792376127c09882bf09f501c606c802d007e0bd460d406f8aca0d4202ccadb005f00bc08b8113196500be661811d1a8d001e2f6821f04ca0e743094005807e05e410b800501820164342800714e5002654489790b7e106c1ad82cb00de02e4004802f070a0e240d2826d0a4e0c6c3108071096617dc0a780bf1022494427c8535042212bc5be4071817209b45648ac7017200244bc835b083601c469080e51f8a16742ca85bf059601bc01790b1070902fe2df846d08ba1e0c36c879903ea2882017c1a504da106c165852706360d6c25585bf08ba188437d86f50df2204437592511ef61e0427c90b90a0214d46908137010603940e28fc5222607cc2ce868f1e32129401784ad0bc6286a017cfd916f1002605c826d001229e43f9897906b6106c05c826d0012)) (q (ReplayFast.packedGroup 6 0x554034810710920d5402f815c82c306949868893038a22940a7858b046e0f4426e876702c2034c0098d7f0052393470484a91a8505863b381c5112622940d2930d029e162c11b83d1027e18043d981410b76034c0098849005205742ab84251e5601c43c280fd0cce3f141408ae108b616a48b3839082bb276c1c390811571053e0d28893038a01e603c82ad1d8104fe45282a7027d050619f897a827f4b9480b41399eae3ca45a541318c6229f2094c41f17ed048e366828c81ef027404c8c9c81db3e5c364908e81d7039c21990c51dfa1dec7bd86d281d30a7451e40e3880223aa070c45d0b7607dc31183590d1e051206bc4391ded032e16880ca81a307ec0ce854702c212641e486b70e7e043c0ee40cb9d660ab400d8573018f46b430b404386de0b0a020c043008237f205cc59515f502ce1488060815f188c0d340ab8c5212ea050c2950439027e2f8854e8137149c0b340978a9a23e2030c01b056501760e287fe80b7187c12640538eee3392028c0f1004d012e07a844880370ac402e821f003619a4025401b80a2014c00d8a0b1402105c04b405180a60144157801b25e6277a029c05d00a6016c009801b00c2109404bc097056201743ec82af01221d7a04bc2b100ba1f6415780fd013501864e2828911c1017602d80510026006c15882af00ba01ec04b902b217e2c748f580f901f603f403084190171025e316809705160a1c46c407b91c20a2c4a84061929e0a2c46f405d80b60144009801b05620abc02e902b217e40bc58e91eb01f203ec07e8a0b1402105c05c405d80b60144009801b055e077c02e8efb068e483c3b080612436276a030c413085a24ac2a183450e49017647289cd050a256202dc0510026006c15882af03da09b44ed80af00b601744ac807b1c7208546988c410141016e0308051055e40ac85f8b1d00b603b4078901704f6009c2ce85a90a1a1acc98d82e3078d01767c58eff00ba0a1c14c8e39015637e40698c4102e6027c8888d3080bb3e2c0ef89c5129228b42dd85430166272c02e85c5137e271c2118af2816716ec7c58a2d0a3e18742ea84b116f63d248ab8753083208241c789c3257a2702057c01b03da276c15780511f163bfc13680130562081c10f80530fb202ac02e815300f60a6451689cb137e108c288407b85322732028c2b100f601d4028804b020e0e2a03ac6f100cd014603d8efb01663c44028801300360ac41578761015e01d408380f9127101d6063894912b60a7472a8074818f01c407e89ab042a08646df40af884225344df87a9053a02ba05cc071194a376c0db88c4816709b403dc07b055e01440598ebd17263e4407e8add0ebd02ce03d8053055e40ac009801b056202cc8f580b9015e2314916810501f601d205cc0530026006c05c801b054a256a05cc28b054a239a059c2af00f640ac009801b0562288402991eb12b20a94057ce390426373a03dc05100360ac4157807b040e004c0c18483015738e46b78df901b605cc12d86b90d02203c0508d3080f70144157807b014303e404dc091131901ee00d801300a20ac415781df00f5025e1ee894880f73e641528e391ade34c416c82150142203c4a8894922221a1c21c819d02e61af43b7825c80a7087c15882af2056403463b81fd04c600dc0f883791d91014602882b10fb1014602980b10026014402d801b05620abc0a682a51a2201d66ca8e391a6201d405182152222464c0b98df880a701ec058801300a2016c00d82b1055e31040298413021a070403a8425126d014e0d58053012e0a6451a407b8026014402d801b056201ea04bc2a500a738e47408d95020e04246988c950b9e085498186850cf6014a03dca0b138a1f64143895080e334fc10a8e4880b70abc01540518562006c028804b1df609b4788805b01fa10a44c2844900e101d66988e391b9e01ec6ca40719b3e3504725807b1bb9016e13680b101a61fec08640578a8a26da028c0ab020e0e2c065404b909e012a00dc01b188203e415882af00a226348cc8f1880a308f4478404b9df62c5424a401b85620abc14f801b205600ac78c88f0805702c402b4021930600744b3401b8042004477d829f05620abc0ef826d0ec224bc116805112ea231c2ec81990036012c01584ab098e1a7c4aa402b80420abc158829f1df600441368761125e08b402888c700364c94084804b227225d40158071061a39bc02d407196ea26143bf401b925e07c44038a47207a0b5c02d90ed01f6022c084801b15b2034c2b3405ba45a3942015c0111df60ac4157921b241e09b408481f1100e24bc52382d7109e0144728922d118d008614f82b1055e38e4009829f00b60ac4157802100e208544ae402180b6085406f829f055e01d404b802b1aaa3c646e78021024605e40698d6f101e1a1434386910d7a445c13081ab01520532015c21501be37e40158173016236542e786870d7a09840548978812f3e2c77f8df90056058406a89b313464af42bd847c80eb0a7c15882af00e3060c3ec802a80bb17a43f882dd0c21016e157829f1a6100ae0158d6e80af09f410280d280a31d74273402d8b5216741e28730805708fc6fc402389aa185a009c023002635940168ce70126043c0158c92805b43b40118c0f1926026c04c805680470134011802d170e024467380131aca043c098402d805a) (ReplayFast.packedGroup 6 0x344df82ed227229f201cc4391ef242dc14e89be804b0084033800d00ea1c8c24b84210872009422980390ac22d4201cc075227200e43fc4025801a10e4033871f1d622c7a010c067001a01d439180150a420d14033800d0ba6004421c8f8306521e443978319096606f40718025147a03a433e401580ea00340338723001a45e40338015015200844ed403980ce2c1c006402180ce003400a80a90ba600841948f830f221cbc89a84b313b200967a7810114f90086006806716da019c00680a90ba63d3c01089d9092e091200ac00d043e019c2e9802508523d3c31d85050a36005401c842d086a073c20481ff06d200ec52540398ba60ca47c18a3d00721e4200ac025001a45e432280670ba6221c235849708420052012c00d22f2191403380251392138451f84310ba608e49734025804a00342a080670ba610c418d8f5308a204041b58a3d00731cbc32a4025801a191426c8066802b1fe400a8541145d00864e88a22801b09b401c802500420034033801101361ea402b80a114dd015e076826d00420034012809b0f5200e42a980670ec2059c02b40ed84da0084006802501361ea40338039002223fc050d26302a5026e13680390042019c7a78761068a026c48a84d11251026e00680210ec23d3c7ee8413004a026c522898914fa066c0fb828501d9026e033800d00421d8401c8f4f00221274098403980422b0c0108025001a0044136913902a63bec3d48077013629bc59e8039135d026e004899f02ce297a03bc8ff001224a2012c021001a00448bc89b1004200340338011004a008400680670022054c544926310e100960a98f4f00ee12740128a4480ef0044010800d0261009613680210022019c0a9849d122a02844f640218042003403380110c4a09b40a98efb004a45e4299854d0ec6486c14882af0ca208342b884ab228601dc04d849702ca23fc8d687de8137026c47f818f1479026e511809b104602844a6409b91961b4407381f710b100960c080211df600440a9826d063618840068067004a14841a2815f0026127426f88ff050a25fa012c4510636009424b818901364aec76f4025947e260c48781830049026e24b835b0312026c30a8973027a4aa20c4c9ad11fe00e45354183947e260c142890e8303008477d801102a609b400680670302276c0c18a6b149a28fa0c1c01d0142243a0c0d0930a36087c008802102a609b403383450026057c0c084b324c61b4407387170e361cbc2318fa70ab2237427b82a083033bec0c7874282bf004401081531df600345118433088100860af800d00ce00440a981810306062421486ff22724bcc76692ff0a0a0d442c983e7081e03ec1568021068a150c16286488043008456691748313057c00881530302060c03385d904da149c0068a7d12c2498c24b801d04aa23b452c813d2436180c1578188830700340339179071610a453e9263003a29620c0c15f00ce06048bc838b085229f493189fc830309b40af800d00ce060489c92f313b60a4493184b3137e2374411894c8303270c46f816712c1057e006818102be0e2c4ec8067085206420c0c00d00ce00440c08fdd0306054c0c892ff07ce067c01a84691495067e00e8a808323246453e4181801a09b42148efb14ae06044cb4189895608320c1cfdd13b105e66c98d8d0aae3612033c011155a019c0c18abe81db0c6c07640678aa60044556834500222afc5568067031209b40bc418f81422762033c067031301d40088a31002209b4480842916d6004a0bcc6231df624ac00889f315422a144808ab30636066c2c78fe7094e10b40bc8a930a7a37ba0c1d139002245e44ba826d1df62a845428901156604f404d418182ce23fa033c067002228c20bfcdbf1bb217ec6ef417998762ab20baca13082105ce144801282cf0a140094161808e0b4c5c24037806e31dc03081ef003639f201bc1fd02ba3d6c00d82ad1cfa00dc189818d008d057615680f90b1504860c98b84823f0b442b9411998be085c639402f805e047c090811919590556664811d1a9904fe8158b8c80a33a8c6dd82191c6900b602881a5005a04fc07d827f1eb60ab4232413f805a01440d280750ece03ec08480d304fe3d6c14082a70b3a054c56e83490b8e3a9a029ccf319ca33e40298cab070208544a6402d80a204fc0d2876701f6034c7ad903d005a0f9a09fc051034a04fc07d8f5a829f35e4701823f1c8d04fe2d48205040604fc12f805122d2004407d90ed23fe261456e89f0827f0424028c60100f210ac449805100f206949868353027e2614950893a80f303d41404051834a224c0e28079029e01440d28893038a11947ad80f901fa162c54b8648829f01440aa814f0c2d055618981a5261a0d5205bc17b02e6378a028c0b7029e162c0d280510b3a03e47ad40b7834a01442ce8f5b01f20694028859d038a224c11b8f5b029e04fc0588f8d002600a40aa80f5130a350405b8d7c82ab37b40e98ce4828335046be8e4b016f12a47034051834a4c3444981c5114a02dc11b83d109ba01440b08c4102823aac6bf81131b41050607c8160816f05740b04051834a4c344528893038a18ac255814107a2128c11b812b043e488428480b7058201420a0c161034a4c3444981550282057607c922082ab18040d2930d038a224c0a781610f66081c11b80f92226)))) (q (q (q (ReplayFast.packedGroup 6 0x2cfa093c4f3018328bc135812701822a7c49181c8801f039c007828703ee13bc27682750d9248fa0d7c265078602bc43f419f827a03820c9c5dd103d05f604b878e824f221c155403582a6246c0938289006905c62c582a8818305bc07a83b7050102767c5809d00c102de54c8a29001e25c2027c0131c7e3934645883d1b7d01360f681f9052e0832018c031007e0182018c04f016e0f9c05a80011166032c0e48a2f0a564bc44b9400187ce03b401f8001021217fc0b88ae9141e0a82000c04d003600a41f385f501da013c01f80c107ca0bbc18a830d006200047208e4d1b12322c0be8557038d000601480f702f605a410a80df04c21ae435d86811f12000488641698052341c45b81c718bd057663d8c5f18ca12a464540ed81fa03ec060890a81b328b40d78285033d02de15380cd016e03b488980fd01ea036414740ed8bfe3c7a05bc2a7019a0354027801b007e036407680b680f701ec10640ed8282013206cc2a7089502de7078d1b1abe38646f180b7042a2a8a066c42d00f20e4205ac03f04162c42020ce8319fe046c6be403fa35a00fc1f3804d016a006c014803f009e057415685f50c16099413380470fba0bbc1868031019a074402090ed172603dc24182bd1d0a23d46988f031cea036424980ec819b355478f81691e6e40ac225814d0906097421c8e82816b0ab47c5809d803602d201fc193043e006c0ae82ad009a027401f8f8b016b40c4134403f890600fa04ec2b520ae40c415b403f803600a42b98c191cf23a1447a80b5013a0bfc0be89db1ade00fc00d8029019a0a0c3d18c94850703ec876898c8327064c133903c84d302440e8419386e209a20aec1930505049e0938152806f00dc00d8b6920c2057463b40bf843e006c4f180bf07d10ba630b84cd0996011a172c0b10fa50b86132806085b7107c212899485af3f645dc8a7c82ab108c20c8a7c802b27c400a8154812f117404b42d38af2410a0c7c35b08662e42094c3a10eb503fe07f841302de063c0948216831f03fc20f841b031d03fe16980ff03b6150c14f8aad068a0b6c10b8f91054e0b5a16dc34508660b6c1538ebd01ca0b747bd871f08ad0b6e1a282d7858e076207fc2d301fe25d43cd877b1d620b5c7bd82db054e2ab475e80e515420b7618d8e0085b70b4c07f89750f361dec75882d70f0a199c5568c3b05b30d1422b42d79f222ab414882a70bfa2b1a07fc2d3201a0a4407f81df204200b421682d90a820b5c32681db13b21e3493e85b70cca04a415d42d783be0b4c0169021201a0a4491080e501fe10b416b82d923061e347ac866524fa1a9c10b900f16750b660ec927d1606248c5a442d7a4fa088c20f8aa085a724040f282c480b3187c2a181e50a46318c2dd87831fea15fc02c42c788721e2a09bc2cb169a0ce409b92b0858b006c01442c181f6229209fd00d23b204fa15fcfc51eb604340d4808a857b03546b742b79f1a0742159c01b23610abe24b853a8557273c55542a39b3e35f40878cfe809f013c1f382a30c4e17a403082650c1602b2151c3e7020e013c03082650c0e182c05686290f3e0e44147425f84be1b1c0fc404f820e03e4027804921860a861c88447051d0a6600d82d101720ec2113c4191625013e1548107020a46dc113810701960d4c027428f84aa3a9a145cd53023a333a141c315008d05e60e98cfc82231f9c437855702f20a0c666811111290a0e08d81151aa105e643787e70aae0d740bc427b9cca3a2c64f8e9f107a375a006c00d08cd09de00684f084db003432d4127801a049a131c00d1475097e0068a4e84bb003454e4139801a04e212dc00d077d0536006814c84af00345974255801a2b72126c00d1211091e00686be848b00343f6423f801a200a11ec00d142908ee00689cc847300345004237801a27d2119c00d146508c60068a94845f00344bb422b801a250a111c00d158908760068a74843700345994219801a294210bc00d168d08460068b0e841f0034582420d801a282a104c00d134d07e60068b5e83e300344ef41ef801a28820f6c00d14cd07760068b1883b7003450e41d9801a2dfa0ebc00d155d073e0068abc8393003456041c1801a2b220dec00d128d06ee00689ba836f00344ce41af801a26ca0d6c00d124d069e006890283430034498419f801a24f20ccc00d156906460068b62831f00345804189801a2bba0c1c00d15ed0606006898682cf00344894165801a290a0afc00d150d04c60068554813302647d9405580aa28641118283063e0c84085c205004d04060068aca81db05f43ba409388722782043cd9d1d4e045c67e406d80da024c33b808681d325744ba896b003a252a028c0510e4d038e006877c815f041c07c840e8153003421540a186b229fa04dc4d70875025e1ac85bd015d0096221802480eb05bc7f680f50806042a033c54d2462025c3a2803880af015c411405983321a6419381ba80af04f429485bf03360a140fb86c50d86204434c86ab1d86204c592869704420bec0bd878880431884010403b9526274c53d40398626011a012c5f1244602aa010c1fb052a0d849a2808506c238f200cc3fb00b2006466540158226045c65c401181fa2152006c075002a0034322801100ce1c8c010802508d614cc01c878f115a1c7401d80a912be0d5c44184ab146e0b940e48a2c8077) (ReplayFast.packedGroup 6 0x34640928df280570b44063811e803f32e40e98d588033006c0158019023603d407e80f901f640ac8e7806104ce04fc0a881b3003d00ae01582b100c100ae08d8019001a03ec64a8029002606d407a80fd003f0934740401983a213fc047802b0032007c02a8448803f13fc047801b005621bc13f850704fa08142ca810b20ae286475e811b03a2041c0848ad1003e0ae44509233025e06cc00c844b11aa0eac171888902ee159c1a680dd0fce07340f3401f805613fc0478019003609fc28b827d040a16a42ce810b03a20b0c08e801f08960c3c0468704823b09fc28b84ff04fa16a408582c3060e0604030411b8166006c148802b05060b1400984ff027e023c10181b50235046608c8c8a811b25940464041808226e4678811d1add046e629811b18c906261658427066d060e0af83cf04610566054825523863a6a073c43d01ce0d842eb81fb0042033c14a831d0d621c04125411182be00740f84103820601b40a981110866039c0af835b082a0fe47bd871f068a3c8a088c43301ce10640e48b5c820701b44ea8a7c80db07441118a3115422a142dc832280730af415b8046806b004c03681110306194406581d1003600e420284070886040c15a862701f20ab407d8189006a085413a89eb045a0144074403586e60d341478069061600d4150815904f5062615a81cb069a0b3a036c183007204447c680cb02a6110c081801b0196098c15680fb005233e46508e45036a05ec03641838196054c0888039088631e420281031f1a1d7c13182428073006c088844302060ad40c481830542085414782dd007106260c480608307032c09881530c4e19442b487c103050626088844301aa02440dc41839aee3664048810f19f1060615883328223044418a801b0b3605d2088c0fd062a006c2cd840906320dcc0df4103856a4adc06583e681e30d3413a402f82c618ba00fc111063d00660178018802f254c3f4811311f500360d2800d244231dc93e80f1055a03e400f400d83a2005c08181811f2201d414883310a7a0aac2ed8153087219343c68665001a2a147ec8222801b1e34332878f0e3a054c10586411e8600320c0c10302a610e400b82ff1aaa024400d80a904aa11247018e2b03a633ea081c103038104e64c28aa512462a22081c16302063c9c3c0871d158e25e44f082af1511040e209816f027103062ec81f50a7603043b640178206005c0c08183031203d40b78281082610b43cd87850cce054c0e8834508a6125c544418980360744224802c8307074456341818302006c07f802883030a9400b816304521e3433282bb082605bc16b4017802e07440e0401782a6040c00b818103063af412380e504ee0ca43c68f5904d229f20c1c103002e095414883450a820b1a0c0c1d103b2085c55685410636105c1b5872f01fe121a00bc1d11fda03d47c8816f050216542ce8291082610b40a9818103b2076c29083450bbe03fc00b41818302083c0f78345092e090429d418184521e44397832906be44d40c484ab096214e43498182820707444ba8103037608240db80f5050210b41948180836f040c0db8974820725d40e8826b0356004c14686cf0cf60cd416d851f12ea074407a816f0502104c2168b5d02a628e43c281031312199c24b845285b7147c16d8b5d0f061dec3758f7b1d6208a44cf810313520c6c00d833b04d2230c014433583a20a942d541b783a206ec2e98541036e10fc7a98180837b29a45068ad5126506b60d881b510be1cec08e8c60831b06341ca40bf837a06840b387fd0359027e0be8b28800f001c04f906a817b16240f985830179027e05f809e806f00dc04f42998532027a130c261013d019e033809e8203154c080433387ee027a0bac175013d047e08f809e859f0b3c04f4007800e027a065c0cb013d072e0e5809e808b011404f41a38346027a198c503013d0cbe1cc809e842b085404f42b38566027a190c8f9013d0c7e2b7809e8633281404f41eb83d6027a18acdf7013d0c4e4f1809e8613154c1aa43078aa61b6a168c2d1013d0c062a984e4837f06fc04f42ff90ea027a17ece7d013d0be6262809e85ef0e7c04f42f5a462027a179d17d013d0bc6417809e85db145404f42eb9a66027a172ce4f013d0b76269809e85a7133c04f42bd8992027a15bc4c7013d0ad62a6809e8557152c04f42a78a6a027a150c531013d0a7e2a98550851f15b404f42758ae6027a101c29f11b5042e101810a83a30a9c861806120563e3445a82b103a103ae20c80ea84d3105c16e4261803634ca10ac01b159d010e18f8042800b036c002420b95c6057a0e4c77b1ef61a9a068c43f0e26298a04fc09f1505030630e866505a6168204fc0c1013e2b0a060c0c103922aac21185b908720a7406889da824f17b42e2861312d20dc2068c5df20f9027e0938abf013a0a9c4ed809f030e03445174187813a0a9c2f482e506d2110c3e9859f200e0f2c00882ea81a30724555809d052203442f48423081a263c5db891d20d1034621185b9030a1d5c38084eb0cca446204fc09d13b60a9c0e48aab0b72027c517819d031e2c2c3ab80cf01aa2f0a04fc127157e276c55589cf013e02741538a2e813f027414881c91556108c04f80d113ba266a068caab0af6072204fc09d052217a455581c904ca2edc83484ab030e0f3404f8f9d01a2)) (q (ReplayFast.packedGroup 6 0x744036810302a628b401381551ae100be0e8906900da040c0a98a2307aa00cc74b4005800e001422182df0a32054c8e187c11d2d001e0038109003600bc02591c3000a0142003c02f03a2001c8e180051d361094021402f8c8a074401081d1005e010e2fc8a28805f0d14017804f00a61114459804b03a2018403691c300863a543bd83d31ef6015451240619f02006c4524053886e10cc545402f884a147c02788b303a2020c2a180610dd61bb43c187591e5600bc2ac85ad16b5013e02581d10c4e17c402780530106022487680070a420d1421291c300c21bac3c18f2b005e16b40378513117501861a2852108c2289c350896e804f07440134053809e0d1402940558da20a1c4b740538096470c00d8051838a00a46aa8dff03a6024467b404f83a2001c29080b714fd012e0e8864500420744451825a80930f54790404383a23cb4003402d82fa460a010c1c1000f075c0108005000e22cc8e181831d2d0086003802104360844136823904ae086c1a291c3088a03546b94021800e0084118842f03ad0086003802103ba08dc10c81fb052600b2010c521004208ec10687490e2e1c6c7d385430b0d008618d802103da1d2438a8703030a0592010c2950bca033c073802104461644042403d84aa02a474d402d833a04a2003c007030e008e11981110445001e01181588003001c16880011fa100ae0118458804f040c11940258c8e3e3c2ef823c80470d140eb40179f1e28b414e90b71575001601a8345006a075c28f81d1006629fc00285b90826005c44f81010c6e1dec777874c802f054c01a81870a31001601a81d10066008c00b8369004a110c20580e5068a001200bc03503a200cc459801702a6075c28f906925e2227a011c2910139005e1a28034800b227c0fb8a7f03ae04042e082728007006400d82ad0006005c0148013004602c47c680fb01f206b40138cff1c96329c6be8d411bba02540024027804603d40e8898480470064009801b0052005c001801f001a0ab40e882810046009c876802b036237746c0811719ad00ae01180030032004c00b82ad04d600ac6cf8e4b1a82255c06f80a3024500ae00181d105022612013c01b0052157457087a1258d008e001828103a2310404889850545005e001807900463104001801f001a006c07c8107002e07f401b807d002a00ac0144017804603e48898c410006007c006801b16ca054403480270612005a013c02301f2444c00f800d02a201a45b2801b01e1008e001807900320ab40e880030036008c07e8109130a2b82011c019003600a415681d102e23554001801f001a004c011810d057e43b410280d302822794089828a804702c407d814102ba06d446b824d00e1000e0e8804b0032000c6aa9113003e0034156801b03a2004c3b880550092041c084817116ca0544034834d04ea00a418487e9117205a456f88be8007007c00c82ad0b4a444c0018fdf001a006c0e891ed02a6008c0138107021200a41b6801315d61574016897507aa232a016c119038e36241098d808047007c00c82ad0b4a054c00191ed0956003400d81d1005203fc011802780921122011c029020e0424575855d07aa236c46584731229000e0308019055a007c00d81d1004e054c011806902da024422480490806029c0578109069a09d445b80290fd22194051800315d603fc07b83d70981008e0168019055a16940139113003618ac78f804700463d6c2ca85a9040a02b406983c7060a0c0c13a88fb0122004c3f4810f00a5008e00f8019055a011c177801b22263c7c3b9802d02a6009c006862b0a0e143c0d482fd004601fc0358303061600f401483c70fd2249407f808b188201cc1ec88991172157404c402d803e006415685a502a6009c889800d003616342ce83bd0be63d6c03e816b0a0e0bf40ca8301002600a441a80ff02fe06c410988db11fe2344486832a804f007c13883ad207a006415685a52226007c006801b0c56011c78f8313061a0c4400988fb00522ea40118f5b0b2a122c05688b7095220d4876804e8047141c13c8063091204c200fc019055a006c0e8862b003e444c011861701722ba400083e31eb617b4869850f034a20040ab80270276128c1b38195008d009e00c801f055a008c05c8f5b03a2006c17e8281130a0142011c01f00320ab401381fd239e048412781e902c248740188022804f010c00f802700320ab414c801b005a0a040e8808118820234018807708ca01f2046c62b0bda0d2430480ac8103043401490ed0056021a03bc09b01aa0a8a021c01f004e0a040544027803e01540248061020e023c05d80770122100c889801b021202048e1808d004e010c60a8029038a22ec2ae81cc811f006400f805500920ab40838077003618ac13880d30212119411a87670052004c7ad812d238615740e68d97193a34ec56f8e4080ef0064156801f053101860e8844a80ab0744224402b83ca093200fc0b100320ab400d81d1003e03d407e80f901f605c40158449130a00b40288b651fbe217c46d824d029d014630b89a512a5007e07c801f026a006415681d102e2039400d811b01ea03f407d81c500aa03b4093825500a218fc4668077017e0344467405585d21e1a00fc019055a3e3405885f5003604ac07e801f01ea095200fc029003e015467181d31bd101560bd80db02f2) (ReplayFast.packedGroup 6 0x18bc3c28667068a10dc22b40058b6e017c2dc800500be008400e802680bf001c1a28007054a017c2a08425058d017e00382a50bfa0d143c986670872115c210815e807b08cc1179335034d00ae4808223051228c2010c00723860d1401e807100be05bc01080731c8202cc0038439068a14842fe8a910f26199c01585fb044501ce8e18007068a01c401e816f00be008474d8421055a39e414e816480e3001c1a291c30036024408480fd020e00a467b8c9d1b2e34ec009811515be39e41568e40800b00145384001800a0002037c005019901b600284d680d700142414069800a1e5a033c00513090196002809280c700140a64061800a474202dc005055101660028a5280ab00144c94053800a28d2028c00514ed013e0028448809b00144fb404b800a2082024c0051039010600281c0807f00144bc403b800a251201ac005120900c60028a6e805b001455b4027800a2bc200fc0051511002e574803f142100260048003001500560028138801700140038483084a103451a40098b76001c1528fd32131001e0028015003e001c122800b02a629fc000835b0012009c10682090bbe1de421f878d1ef1009e4eb8005002a054c53f801f083a002c0008009031625c200ac005002a000c013401f800e00540018a54802b001c54c8a7f126a075a003c0050016007c01d8007005a14a400a820d141a27bc3fa85dd033e019200ac0050016001c016813d0076007c53f80311636077400a8b2a8063001453f800b000e00b409e801f033600c4135820704ba16fc22e85e506b2038412c81f8805b0014018801f04d6001c103825d001616fc0d089330386236a003c00502a600c401d801f04d6002c53f80070002010401a893311b623bc0168916808300140a98007000229fc01d801f001607e40ee809f041900d60028153000e00040058a7f0b7a00c401d801f04d611b41448041141a27bc59885dd0ef63ac401a4041800a007c144800b14fe16f401d8041012e2822020c781218d001e0028a7f006200ec00f800b12a226a44c58209119e001c5954031807600c4020815304ca03240a381ae8083001401d801f04d6002c02081f903ba08242ee8a7f032601343c780e30c950106020801f12e207dc1438005001614942db82a7003e09ac53f87690c720a6c1d18783032e169a020c01f000a002c28e81d715620cb44b8403b800a2ac4005846d02a60da402089d70092007c13581d7000a29fc00582cb053616f40a9846d0ed2214c000803a8093001400f826b05360c9453f800b03ae0124027804b0fea254446d80572669012e00f8a7f04d6075c024825d001616f4025404f800a002c4d48933027a0054898404b800a09ac0e181bc8093001400581d7003e09ac14d8a7f0b7a054c2f68369043e000416484e303e606f49aa88db0bbe2c9c209840f081203942168d14803f054c00f8a2880834a8416a84a11da60b3201dc2a9034639c2013c9c514d2002c0f685b70ed22c9a005c15303ae002c0138aa6806b001414d8f3e804f001400f829b008200ec01a84c312fa1da40134041800a010401d8035009201d479d84c3053d012600289a9141a29a412f80438a3e0d3a020c005135200ec0028b35141a29fc2618b5908be178c3a8801f14d100ee01d8005156100ee0028041006a150401d825d008616ec14d86048087233c0a189628077010401a811b23061e34332897118c600ec3cd4041800a00d450688db00f62544020811b00b101060028035141a150407789c48077104c0b7824c806b0014150802f13ae2ac44b885bb151a006c1758aa90142016a019c0310c2d00be16985c50bda0bc430882ad0089002e00281d7000229fc2dc800b16a62764496800516a6046c14b8a6080170014005829b000a002c00080330a8200ec00e8a7f04ca03240178ff9102a00c42f782e707560e9c9878034807705240ff88d2805f00140058001006629fc2dc829b005d00d648f89f902862952005c005006629fc2dc82650002087c315811b03fa00bc7fc800b102900ce00e80328017002c0184033803600140008029000a2502017c427004f147c5938f6f140d0076062814b09aa011a00aceef0289004615382f905e60bac18281ea801f10943358f2c800b003c00281d10196008a007c005001e032c0a9400f800a032c0e88005006a003c00a8aa1150a28c41138010802b001401a860f001e0054113802711b6007447b4027800a006c03340159446001401a8a27000a00d426d917a801f001401a815502c6009c074800f002a288c4de849706b6030200ac02701d20054007ca85001e28c2013c005006a183a00ac28701d50046002801b00ce06740c788da800f025c36140058026001c00a80d50a3200140e881530036024401382a3200e01040148711055a0042013c4370075004600880f9062e05040798052802b001400381d10be200541008011015500560038005043e189c01390690a26024405a810701f2095400a402782a60744003810300da009c0aa84db144e2d743c0871d0df216bc51189bd07aa02f41ad85d90919001604e8005085a001c0e8802f06822694834806d0206054c0138a2302aa01245ae402f800a1114328801b000e087c313802f079a0ebc1d583a5026600cc1328bb707c6024405a8127031a041c07c8105044a0dd431f824c8067))) (q (q (ReplayFast.packedGroup 4 0x17d400380410872006c00682a5002208fc11d93351f4e015c3ca89d90eaa0bdc11e4011808206ac10380110d8600f2008c0410356081c008878d0d8200f2008c005115a1aac0fa80410bbe0a9400384390356081c06b87550a7a0acc008824902b60b9406c86970321004600280070082035c29e82b308720a943aa85df0d561b540fa85f50c3e094c1288011033216fc09e8bc1096e3b0c11082fb06f6029425f918b018500461428232801300340018007008210e415280090f1a1b04898821d0476220c24b8164801b069c002800d0082001c0088549087200943c8878f115a0052006c00d0456010400388db1106125c0b3400d801a008a00ac005000e0a9c13081cf1f46006c0f881f50e7a126411884ab005e09d417e815f03320d04210826e8013010485b822280030004002c00500be0102002c00500be0084001805b05c2018c009400580be007c0108005003a017c016800712da1e0c375805f00d21da428f861d08ba0b2c09b81890672077c27e84f5064d00163b4851f00be001400a8007001201941a78052802b017c01f400580be00fc002802700be0052013c36901ea01d4208842d001100160038769000a017c02a879b0f0a199c013805900de0b62013c00500be01343b48042800b017c0028427003d0016002851f000e) (ReplayFast.packedGroup 3 0x13c043400d800a0034190837305e90036001800100360024003800f06820032007c00504ea0cbc01c88ff16121dec758801700690036212800f08ae23cc01d87210e3e0a743328eb11e5615dc325400b800a00a40f081e3084a014402580491e5a003c3c0878506820d0c38e866704ea0cbc22a84ab007200c41ec8a2d17563f1c44d91a08003001400682670002006c004800705a2002c1568047023e06fc00c830b00d60bb452484250a563a0407e81090152068c2089181085a06cc02e88db1da2018a006c00505a2001430b8033008a000c02d4009800a0024006822f006e008a006c001045d002600180050012)) (q (ReplayFast.packedGroup 2 0xa2429681ab00061094005802b054a28e2007c53d0a1a006c00380010012000c014800d001e0754008864d01de1e3479c8a308023000c0b98052801f02440068cff009e003c62980fb02120182007c01b005206d4009400d80060004006800f0b3200d2007c091000e0024286801b084a2294160810900c2) (ReplayFast.packedGroup 1 0x1400d8009000e000c000842d00da019c21c836900a605d407e80fb00263ad414488a70069000600680010012001c00780130036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27852 : (runProg 6 (evenMask 217) (s27852,get4 s27852 0) p27852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h39 h64 h78 h80 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u80 Z758 80)
  have u76 := (R u96 (R u80 (R u78 Z796 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z798 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z800 78) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27852 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4362 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 Z1271 121),(R Z5486 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2322,(R (R Z6532 u64 64) u128 128),Z2322,Z2322⟩,⟨(R Z3075 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z225,Z4640,Z225,Z225⟩,⟨(R Z1498 u94 94),(R (R (R Z5711 u39 39) u103 103) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2605,Z6824,Z2605,Z2605⟩,⟨Z3413,(R (R Z7793 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5145 u39 39) u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1838 4),(R Z5786 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3718⟩,⟨⟨(R u68 Z999 68),(R Z5377 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2151,(R Z5990 u94 94),Z2151,Z2151⟩,⟨(R u57 Z2921 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4419,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1313,(R Z5508 u91 91),Z1313,Z1313⟩,⟨(R u38 Z2359 38),Z6634,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7661,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4690,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u23 Z1571 23),(R (R Z5729 u39 39) u103 103),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2659,(R (R Z6877 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3540,(R (R Z7845 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z725 15),Z5166,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u117 Z1917 117),Z5809,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z7120,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3759⟩,⟨⟨(R u53 Z1043 53),(R Z5397 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2212,Z6126,Z2212,Z2212⟩,⟨(R u121 Z2940 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4134⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4550 u39 39) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1355,(R Z5548 u106 106),Z1355,Z1355⟩,⟨(R u15 Z2420 15),(R (R Z6697 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7722 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R Z461 u14 14),Z4731,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u65 Z1700 65),(R (R Z5748 u39 39) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2693,Z6920,Z2693,Z2693⟩,Z3591⟩,⟨⟨Z887,Z5189,Z887,Z887⟩,⟨Z2030,Z5829,Z2030,Z2030⟩,⟨(R u53 Z2808 53),(R (R Z7171 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3799⟩,⟨⟨Z1114,(R Z5422 u91 91),Z1114,Z1114⟩,⟨Z2236,Z6226,Z2236,Z2236⟩,⟨(R u57 Z2956 57),(R Z7522 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4584 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1420 u32 32),(R Z5566 u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6750,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3323,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5095 u91 91) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1790 u39 39),(R (R Z5770 u106 106) u112 112),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2715,(R (R Z6981 u64 64) u128 128),Z2715,Z2715⟩,Z3642⟩,⟨⟨(R u23 Z935 23),Z5332,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u57 Z2095 57),Z5853,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2885 u64 64),(R (R Z7237 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3839⟩,⟨⟨(R u23 Z1183 23),(R (R (R Z5463 u39 39) u91 91) u103 103),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨Z2268,Z6430,Z2268,Z2268⟩,⟨(R u57 Z3013 57),Z7567,(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4380 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1289,(R (R Z5490 u91 91) u112 112),Z1289,Z1289⟩,⟨Z2342,(R Z6550 u94 94),Z2342,Z2342⟩,⟨Z3092,(R (R Z7632 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u78 Z262 78),(R Z4660 u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1509,(R (R (R Z5716 u39 39) u103 103) u106 106),Z1509,Z1509⟩,⟨Z2609,Z6831,Z2609,Z2609⟩,⟨Z3420,(R (R Z7807 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z5149 u106 106),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u68 Z1854 68),Z5790,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z7086,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3726⟩,⟨⟨(R u68 Z1008 68),(R Z5381 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2161,Z6014,Z2161,Z2161⟩,⟨(R u57 Z2928 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3880⟩⟩,⟨⟨⟨Z35,(R (R Z4524 u39 39) u103 103),Z35,Z35⟩,⟨Z1330,(R (R (R Z5535 u39 39) u103 103) u112 112),Z1330,Z1330⟩,⟨(R u78 Z2384 78),(R (R Z6650 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7681 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4700,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z5733 u39 39) u103 103) u112 112),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2665,(R (R Z6883 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3563,(R (R Z7851 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z833,Z5171,Z833,Z833⟩,⟨(R u38 Z1929 38),Z5814,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u53 Z2760 53),(R Z7128 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3763⟩,⟨⟨(R u117 Z1069 117),(R Z5402 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2219,(R (R Z6168 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u121 Z2944 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4158⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4558 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1363,(R Z5552 u112 112),Z1363,Z1363⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6717,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨(R Z3233 u64 64),(R (R Z7729 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z5077 u39 39) u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u38 Z1724 38),(R (R Z5752 u39 39) u103 103),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2699,Z6928,Z2699,Z2699⟩,Z3596⟩,⟨⟨Z899,(R Z5313 u91 91),Z899,Z899⟩,⟨Z2047,Z5836,Z2047,Z2047⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7182,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3808⟩,⟨⟨Z1125,(R Z5427 u91 91),Z1125,Z1125⟩,⟨Z2240,Z6258,Z2240,Z2240⟩,⟨(R u121 Z2977 121),(R Z7528 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4272 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4596 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1444 u76 76) u91 91),(R Z5571 u112 112),(R (R Z1444 u76 76) u91 91),(R (R Z1444 u76 76) u91 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6795,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3339,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z618,(R (R Z5104 u39 39) u103 103),Z618,Z618⟩,⟨(R Z1813 u103 103),(R Z5774 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2721 53),Z7003,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3674⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z5339,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u121 Z2121 121),Z5859,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2904,Z7260,Z2904,Z2904⟩,Z3856⟩,⟨⟨(R u96 Z1219 96),(R (R Z5469 u91 91) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6462,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u121 Z3026 121),Z7584,(R u121 Z3026 121),(R u121 Z3026 121)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1296,(R Z5498 u91 91),Z1296,Z1296⟩,⟨Z2347,Z6581,Z2347,Z2347⟩,⟨(R Z3100 u128 128),Z7641,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R (R (R Z332 u72 72) u79 79) u87 87) u103 103),(R Z4671 u112 112),(R (R (R (R Z332 u72 72) u79 79) u87 87) u103 103),(R (R (R (R Z332 u72 72) u79 79) u87 87) u103 103)⟩,⟨Z1553,(R (R Z5721 u39 39) u103 103),Z1553,Z1553⟩,⟨Z2621,(R Z6845 u94 94),Z2621,Z2621⟩,⟨Z3493,(R (R Z7814 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z717 15),(R Z5154 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1862 68),Z5795,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),Z7096,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3733⟩,⟨⟨(R u68 Z1015 68),Z5388,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2194,Z6074,Z2194,Z2194⟩,⟨(R u121 Z2932 121),Z7367,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4532 u39 39) u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1337 u94 94),(R (R Z5539 u39 39) u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2404,(R (R Z6670 u64 64) u128 128),Z2404,Z2404⟩,⟨(R Z3180 u64 64),(R (R Z7687 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4708,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R (R Z5737 u39 39) u103 103) u112 112),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2671,Z6905,Z2671,Z2671⟩,Z3574⟩,⟨⟨(R u65 Z849 65),(R Z5176 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1937 38),(R Z5819 u112 112),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2780 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3780⟩,⟨⟨Z1087,Z5408,Z1087,Z1087⟩,⟨Z2223,Z6190,Z2223,Z2223⟩,⟨(R u57 Z2948 57),Z7510,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4172⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4567 u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1396,Z5557,Z1396,Z1396⟩,⟨Z2465,Z6722,Z2465,Z2465⟩,⟨Z3256,(R Z7735 u94 94),Z3256,Z3256⟩⟩,⟨⟨Z517,Z5083,Z517,Z517⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5760 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2704,Z6946,Z2704,Z2704⟩,Z3603⟩,⟨⟨Z911,(R (R Z5320 u91 91) u112 112),Z911,Z911⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u112 112),(R Z5841 u112 112),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u112 112)⟩,⟨(R (R Z2857 u87 87) u103 103),Z7186,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,Z3827⟩,⟨⟨(R u23 Z1134 23),(R (R (R (R Z5454 u39 39) u91 91) u103 103) u106 106),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2245,(R Z6362 u94 94),Z2245,Z2245⟩,⟨Z2999,Z7540,Z2999,Z2999⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4618,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1469,Z5582,Z1469,Z1469⟩,⟨Z2576,Z6803,Z2576,Z2576⟩,⟨Z3355,Z7772,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z633 78),Z5111,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u4 Z1822 4),(R Z5778 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3692⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5366 u39 39) u103 103) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2128 121),Z5864,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2909 u128 128),Z7268,(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z3861⟩,⟨⟨(R (R Z1231 u72 72) u87 87),(R Z5477 u91 91),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2299,Z6477,Z2299,Z2299⟩,⟨(R u121 Z3037 121),(R Z7589 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4330 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4410,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1305,(R Z5504 u91 91),Z1305,Z1305⟩,⟨Z2351,(R (R Z6600 u64 64) u128 128),Z2351,Z2351⟩,⟨(R Z3104 u128 128),(R Z7649 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4682,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u23 (R u15 Z1567 15) 23),(R (R (R Z5725 u39 39) u103 103) u112 112),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2639,(R (R Z6862 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3531,Z7837,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z721 15),Z5161,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u53 (R u38 Z1877 38) 53),(R Z5800 u112 112),(R u53 (R u38 Z1877 38) 53),(R u53 (R u38 Z1877 38) 53)⟩,⟨(R u117 Z2752 117),Z7103,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3739⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),Z5392,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2204,(R (R Z6100 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u121 Z2936 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4542 u39 39) u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1342,(R Z5543 u106 106),Z1342,Z1342⟩,⟨(R u15 Z2411 15),Z6682,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3184 u64 64),(R (R Z7704 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4722,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R (R Z5743 u39 39) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,Z6913,Z2684,Z2684⟩,Z3582⟩,⟨⟨Z873,Z5182,Z873,Z873⟩,⟨(R u38 Z1946 38),Z5824,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u117 Z2786 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3786⟩,⟨⟨Z1098,Z5416,Z1098,Z1098⟩,⟨Z2232,Z6213,Z2232,Z2232⟩,⟨(R u57 Z2952 57),Z7514,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4178⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4579 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1404,Z5562,Z1404,Z1404⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6738 u94 94),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5088 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1765,(R Z5764 u106 106),Z1765,Z1765⟩,⟨Z2709,Z6964,Z2709,Z2709⟩,Z3621⟩,⟨⟨Z916,(R Z5325 u91 91),Z916,Z916⟩,⟨(R u57 Z2086 57),(R Z5846 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2880 u64 64),Z7223,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3831⟩,⟨⟨(R u23 Z1147 23),(R (R (R Z5458 u39 39) u91 91) u103 103),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z2261,(R (R Z6398 u64 64) u128 128),Z2261,Z2261⟩,⟨(R u57 Z3003 57),(R (R Z7560 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4626,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1484,Z5586,Z1484,Z1484⟩,⟨Z2598,Z6810,Z2598,Z2598⟩,⟨Z3375,(R (R Z7786 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z5139 u39 39) u103 103),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u4 Z1833 4),(R Z5782 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3710⟩,⟨⟨(R u4 Z984 4),(R (R Z5372 u39 39) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2141,Z5868,Z2141,Z2141⟩,⟨(R u57 Z2916 57),Z7287,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3868⟩,⟨⟨(R u57 Z1244 57),(R (R Z5481 u91 91) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2318,(R Z6494 u94 94),Z2318,Z2318⟩,⟨Z3068,(R (R Z7604 u64 64) u128 128),Z3068,Z3068⟩,(R Z4350 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4363 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 Z1279 121),(R Z5487 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,(R Z6533 u94 94),Z2323,Z2323⟩,⟨Z3076,Z7627,Z3076,Z3076⟩⟩,⟨⟨Z228,(R Z4652 u112 112),Z228,Z228⟩,⟨Z1499,(R (R (R Z5713 u39 39) u103 103) u106 106),Z1499,Z1499⟩,⟨Z2606,Z6826,Z2606,Z2606⟩,⟨Z3415,(R (R Z7795 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5146 u39 39) u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u68 Z1848 68),(R Z5787 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z7044,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3719⟩,⟨⟨(R u68 Z1002 68),(R Z5378 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2154,Z5994,Z2154,Z2154⟩,⟨(R u57 Z2922 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4420,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1316,(R (R (R Z5532 u39 39) u103 103) u106 106),Z1316,Z1316⟩,⟨Z2360,Z6638,Z2360,Z2360⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7666 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4692,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u15 Z1572 15),(R (R Z5730 u39 39) u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2660,Z6878,Z2660,Z2660⟩,⟨Z3543,(R (R Z7847 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨Z811,Z5167,Z811,Z811⟩,⟨(R (R Z1919 u102 102) u103 103),Z5811,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2757 53),Z7123,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3760⟩,⟨⟨(R u117 Z1056 117),(R Z5398 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2213,(R Z6130 u94 94),Z2213,Z2213⟩,⟨(R u121 Z2941 121),Z7490,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4146 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4551 u39 39) u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1358,(R Z5549 u106 106),Z1358,Z1358⟩,⟨Z2439,(R (R Z6698 u64 64) u128 128),Z2439,Z2439⟩,⟨(R Z3209 u94 94),Z7723,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z462 u14 14),Z4732,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1706,(R (R Z5749 u39 39) u103 103),Z1706,Z1706⟩,⟨Z2694,Z6923,Z2694,Z2694⟩,Z3593⟩,⟨⟨Z889,Z5190,Z889,Z889⟩,⟨(R u38 Z2041 38),Z5831,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R (R Z7172 u64 64) u128 128),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3801⟩,⟨⟨Z1115,(R Z5423 u91 91),Z1115,Z1115⟩,⟨Z2237,(R (R Z6229 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u121 Z2973 121),(R Z7523 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4585 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1431 96),(R Z5567 u112 112),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6751,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3325,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z566 4),(R Z5098 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1793,(R (R Z5771 u106 106) u112 112),Z1793,Z1793⟩,⟨Z2716,Z6988,Z2716,Z2716⟩,Z3645⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5333 u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u57 Z2100 57),Z5855,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2892,(R (R Z7247 u64 64) u128 128),Z2892,Z2892⟩,Z3840⟩,⟨⟨(R u23 Z1185 23),(R (R Z5465 u91 91) u106 106),(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨Z2276,(R (R Z6446 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u57 Z3014 57),Z7575,(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4382 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1290,(R (R Z5492 u91 91) u112 112),Z1290,Z1290⟩,⟨Z2344,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2344,Z2344⟩,⟨Z3094,(R Z7633 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R (R Z277 u72 72) u102 102),(R Z4662 u112 112),(R (R Z277 u72 72) u102 102),(R (R Z277 u72 72) u102 102)⟩,⟨Z1518,(R (R Z5717 u39 39) u103 103),Z1518,Z1518⟩,⟨Z2610,(R (R Z6838 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3422,Z7808,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5150 u106 106) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u68 Z1857 68),Z5792,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),Z7091,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3729⟩,⟨⟨(R u68 Z1010 68),(R Z5383 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2162,(R (R Z6026 u64 64) u128 128),Z2162,Z2162⟩,⟨(R u57 Z2929 57),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4526 u39 39) u103 103) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1334,(R (R Z5536 u39 39) u103 103),Z1334,Z1334⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z6652 u64 64) u128 128),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7682,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4702,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1637 96),(R (R (R Z5734 u39 39) u103 103) u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2666,(R (R Z6900 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3566,(R (R Z7852 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R Z5172 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1931 38),Z5816,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R Z7133 u94 94),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,Z3775⟩,⟨⟨Z1076,Z5403,Z1076,Z1076⟩,⟨Z2220,Z6178,Z2220,Z2220⟩,⟨(R u121 Z2945 121),Z7501,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4562 u106 106) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1364,Z5553,Z1364,Z1364⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6718,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨(R Z3234 u64 64),(R (R Z7731 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5078 u106 106),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u38 Z1729 38),(R Z5755 u106 106),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2700,Z6929,Z2700,Z2700⟩,Z3598⟩,⟨⟨Z903,(R (R (R Z5316 u39 39) u91 91) u103 103),Z903,Z903⟩,⟨(R Z2055 u39 39),Z5837,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2833 117),Z7183,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3809⟩,⟨⟨(R Z1126 u94 94),(R Z5428 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2241,Z6278,Z2241,Z2241⟩,⟨(R u121 Z2979 121),(R Z7529 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),Z4599,(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,⟨Z1447,Z5573,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6796 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z619,(R Z5105 u106 106),Z619,Z619⟩,⟨(R Z1814 u103 103),(R Z5775 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2722 53),Z7004,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3675⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R (R Z5363 u39 39) u103 103) u106 106),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u121 Z2123 121),Z5860,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2906 u128 128),Z7262,(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3858⟩,⟨⟨Z1221,(R (R Z5470 u91 91) u106 106),Z1221,Z1221⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6466,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u121 Z3027 121),Z7586,(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4402,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1299,(R Z5500 u91 91),Z1299,Z1299⟩,⟨Z2348,Z6585,Z2348,Z2348⟩,⟨(R Z3101 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4672 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u23 Z1564 23),(R (R Z5722 u39 39) u103 103),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2623,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2623,Z2623⟩,⟨Z3495,(R (R Z7826 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z718 15),(R Z5155 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1863 68),(R Z5796 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),(R Z7097 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3735⟩,⟨⟨(R u68 Z1016 68),Z5389,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2195,Z6077,Z2195,Z2195⟩,⟨(R u121 Z2933 121),Z7368,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4536 u39 39) u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1338,(R (R Z5540 u39 39) u103 103),Z1338,Z1338⟩,⟨(R u15 Z2405 15),(R (R Z6672 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3181 u64 64),(R Z7688 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4714,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5740 u39 39) u103 103),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2677,Z6908,Z2677,Z2677⟩,Z3575⟩,⟨⟨(R u65 Z851 65),(R Z5177 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1939 38),(R Z5821 u112 112),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 Z2781 117),Z7145,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3782⟩,⟨⟨Z1088,Z5410,Z1088,Z1088⟩,⟨Z2224,(R Z6194 u94 94),Z2224,Z2224⟩,⟨(R u57 Z2949 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4173⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4570 u106 106),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1397,Z5558,Z1397,Z1397⟩,⟨(R Z2475 u64 64),(R (R Z6730 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R Z3258 u128 128),(R Z7736 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z5084,(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R Z1762 u106 106),(R (R Z5761 u106 106) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2705,Z6947,Z2705,Z2705⟩,Z3604⟩,⟨⟨Z913,(R Z5321 u91 91),Z913,Z913⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5842 u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2859,(R (R Z7187 u64 64) u128 128),Z2859,Z2859⟩,Z3828⟩,⟨⟨(R u23 Z1135 23),(R (R (R Z5455 u39 39) u91 91) u103 103),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2248,Z6366,Z2248,Z2248⟩,⟨(R u57 Z3000 57),Z7543,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4620,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1470,Z5583,Z1470,Z1470⟩,⟨Z2581,(R (R Z6805 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3357,(R (R Z7775 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z634 78),Z5112,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u4 Z1825 4),(R Z5779 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2727 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3706⟩,⟨⟨(R u4 Z978 4),(R (R Z5369 u39 39) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2137,Z5865,Z2137,Z2137⟩,⟨(R Z2910 u128 128),Z7280,(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z3862⟩,⟨⟨Z1235,(R Z5478 u91 91),Z1235,Z1235⟩,⟨Z2308,Z6478,Z2308,Z2308⟩,⟨(R u121 Z3039 121),(R Z7593 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4414,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1310,(R Z5505 u91 91),Z1310,Z1310⟩,⟨(R u38 Z2353 38),Z6602,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3105,(R Z7650 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z347 4),Z4683,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u23 Z1568 23),(R (R Z5726 u39 39) u103 103),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2645,Z6871,Z2645,Z2645⟩,⟨Z3534,(R (R Z7839 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z722 15),Z5162,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z5801 u112 112),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2753,Z7115,Z2753,Z2753⟩,Z3741⟩,⟨⟨(R u53 Z1032 53),Z5393,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2206,Z6102,Z2206,Z2206⟩,⟨(R u121 Z2937 121),Z7392,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4126⟩⟩,⟨⟨⟨Z88,(R (R Z4544 u39 39) u103 103),Z88,Z88⟩,⟨Z1346,(R (R Z5544 u106 106) u112 112),Z1346,Z1346⟩,⟨Z2413,(R (R Z6685 u64 64) u128 128),Z2413,Z2413⟩,⟨(R Z3205 u128 128),Z7707,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z436,Z4726,Z436,Z436⟩,⟨(R u65 Z1692 65),(R (R Z5744 u39 39) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2689,Z6914,Z2689,Z2689⟩,Z3585⟩,⟨⟨Z879,Z5183,Z879,Z879⟩,⟨(R u38 Z1948 38),Z5825,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u117 Z2788 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3787⟩,⟨⟨Z1100,Z5417,Z1100,Z1100⟩,⟨Z2233,Z6214,Z2233,Z2233⟩,⟨(R u57 Z2953 57),Z7518,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4182⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4580 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1415 u32 32),Z5563,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6740,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3263,(R Z7742 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5091 u39 39) u91 91) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1787 u39 39),(R Z5765 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2710,(R (R Z6970 u64 64) u128 128),Z2710,Z2710⟩,Z3629⟩,⟨⟨Z917,(R Z5326 u91 91),Z917,Z917⟩,⟨(R u57 Z2089 57),(R Z5848 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2881 u64 64),(R (R Z7226 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3833⟩,⟨⟨(R u23 Z1151 23),(R (R (R Z5460 u39 39) u91 91) u103 103),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2264,(R (R Z6400 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u57 Z3010 57),(R (R Z7563 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4628,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1495 u94 94),(R (R (R Z5708 u39 39) u103 103) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2600,(R (R Z6817 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3376,Z7787,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z5140 u39 39) u103 103),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u4 Z1834 4),(R Z5783 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z7031,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3712⟩,⟨⟨(R u4 Z987 4),(R Z5374 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2145,Z5869,Z2145,Z2145⟩,⟨(R u57 Z2917 57),(R (R Z7289 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3873⟩,⟨⟨(R u57 Z1248 57),(R Z5482 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2319,Z6498,Z2319,Z2319⟩,⟨Z3072,Z7608,Z3072,Z3072⟩,(R Z4352 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4366 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1280 121),(R (R Z5488 u91 91) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,(R Z6538 u94 94),Z2325,Z2325⟩,⟨(R Z3078 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u38 Z244 38),(R Z4654 u112 112),(R u38 Z244 38),(R u38 Z244 38)⟩,⟨Z1505,(R (R (R Z5714 u39 39) u103 103) u106 106),Z1505,Z1505⟩,⟨Z2607,Z6827,Z2607,Z2607⟩,⟨Z3417,(R (R Z7796 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z5147 u39 39) u103 103),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u68 Z1851 68),(R Z5788 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3722⟩,⟨⟨(R u68 Z1004 68),(R Z5379 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2157,Z6000,Z2157,Z2157⟩,⟨(R u57 Z2926 57),Z7334,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4516 u39 39) u103 103) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1322,(R (R Z5533 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u38 Z2362 38),Z6642,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7672 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4694,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R (R Z5731 u39 39) u103 103),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2661,(R (R Z6880 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3546,(R (R Z7848 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),Z5169,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1925 38),Z5812,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u53 Z2758 53),Z7124,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3761⟩,⟨⟨(R u117 Z1058 117),(R Z5399 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2216,Z6140,Z2216,Z2216⟩,⟨(R u121 Z2942 121),(R Z7491 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4148 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4552 u39 39) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1361,(R Z5550 u106 106),Z1361,Z1361⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R Z6710 u64 64) u128 128),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3211,(R (R Z7726 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z464,(R Z5073 u91 91),Z464,Z464⟩,⟨Z1712,(R (R Z5750 u39 39) u103 103),Z1712,Z1712⟩,⟨Z2697,Z6926,Z2697,Z2697⟩,Z3594⟩,⟨⟨Z890,Z5191,Z890,Z890⟩,⟨(R u38 Z2044 38),Z5834,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u53 Z2817 53),Z7176,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3803⟩,⟨⟨(R Z1123 u94 94),(R (R Z5424 u91 91) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2238,(R (R Z6230 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u121 Z2974 121),(R Z7526 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4258⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4586 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1433 96),(R Z5568 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6763 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,(R Z7759 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z599,(R Z5100 u91 91),Z599,Z599⟩,⟨Z1799,(R (R Z5772 u106 106) u112 112),Z1799,Z1799⟩,⟨Z2717,(R (R Z6991 u64 64) u128 128),Z2717,Z2717⟩,Z3651⟩,⟨⟨(R Z966 u87 87),Z5334,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u57 Z2102 57),Z5856,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2895,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2895,Z2895⟩,Z3841⟩,⟨⟨(R u23 Z1186 23),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6448 u64 64) u128 128),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u57 Z3015 57),Z7576,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4394 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1291,(R (R Z5493 u91 91) u112 112),Z1291,Z1291⟩,⟨Z2345,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2345,Z2345⟩,⟨Z3098,Z7635,Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z328 u72 72) u79 79) u87 87),(R Z4668 u112 112),(R (R (R Z328 u72 72) u79 79) u87 87),(R (R (R Z328 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5718 u39 39) u103 103) u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2611,(R Z6839 u94 94),Z2611,Z2611⟩,⟨Z3477,(R (R Z7811 u64 64) u128 128),Z3477,Z3477⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5151 u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u68 Z1859 68),Z5793,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z7093,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3730⟩,⟨⟨(R u68 Z1012 68),Z5384,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2189,(R (R Z6028 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z7364,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4528 u39 39) u103 103) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1335 u94 94),(R (R Z5537 u39 39) u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2401,Z6658,Z2401,Z2401⟩,⟨Z3158,(R (R Z7684 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R (R Z5735 u39 39) u103 103) u112 112),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2667,Z6901,Z2667,Z2667⟩,Z3568⟩,⟨⟨(R u65 Z843 65),(R Z5173 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1933 38),(R Z5817 u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u53 Z2762 53),(R Z7135 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3776⟩,⟨⟨Z1079,Z5404,Z1079,Z1079⟩,⟨Z2221,Z6182,Z2221,Z2221⟩,⟨Z2946,Z7507,Z2946,Z2946⟩,Z4168⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4564 u106 106) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1367,Z5555,Z1367,Z1367⟩,⟨Z2455,Z6719,Z2455,Z2455⟩,⟨(R Z3235 u64 64),(R (R Z7732 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z499 15),Z5080,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1736,(R Z5757 u106 106),Z1736,Z1736⟩,⟨Z2701,Z6930,Z2701,Z2701⟩,Z3601⟩,⟨⟨Z905,(R (R Z5317 u91 91) u106 106),Z905,Z905⟩,⟨(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R Z5838 u112 112),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2834 117),Z7184,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3823⟩,⟨⟨(R Z1127 u94 94),(R Z5429 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,Z6350,Z2242,Z2242⟩,⟨(R u121 Z2981 121),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4600,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1453,Z5574,Z1453,Z1453⟩,⟨Z2560,Z6800,Z2560,Z2560⟩,⟨Z3352,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z631 78),Z5107,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1815,(R Z5776 u106 106),Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7006,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3677⟩,⟨⟨Z970,(R (R Z5364 u39 39) u103 103),Z970,Z970⟩,⟨(R u121 Z2125 121),Z5861,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2907 u128 128),Z7263,(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z3859⟩,⟨⟨(R u96 Z1223 96),(R (R Z5472 u91 91) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2295,Z6469,Z2295,Z2295⟩,⟨(R u121 Z3028 121),(R (R Z7587 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R (R (R Z4326 u39 39) u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4404,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1300,(R Z5501 u91 91),Z1300,Z1300⟩,⟨Z2349,(R (R Z6597 u64 64) u128 128),Z2349,Z2349⟩,⟨Z3102,(R Z7643 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u4 Z340 4),Z4674,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u15 Z1565 15),(R (R Z5723 u39 39) u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2634,(R (R Z6855 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3527,Z7834,Z3527,Z3527⟩⟩,⟨⟨(R u15 Z719 15),(R Z5156 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1864 68),(R Z5797 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),Z7098,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3737⟩,⟨⟨Z1018,(R Z5390 u112 112),Z1018,Z1018⟩,⟨Z2196,Z6086,Z2196,Z2196⟩,⟨(R u121 Z2934 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4538 u39 39) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1339 u94 94),(R (R Z5541 u39 39) u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2407,Z6674,Z2407,Z2407⟩,⟨(R Z3182 u64 64),(R Z7693 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4718,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),(R (R Z5741 u39 39) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2681,Z6911,Z2681,Z2681⟩,Z3577⟩,⟨⟨Z859,Z5179,Z859,Z859⟩,⟨(R u38 Z1942 38),(R Z5822 u112 112),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2783 117),Z7146,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3783⟩,⟨⟨Z1090,Z5411,Z1090,Z1090⟩,⟨Z2225,Z6206,Z2225,Z2225⟩,⟨(R u57 Z2950 57),(R Z7512 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4174⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4574 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1398,(R Z5559 u112 112),Z1398,Z1398⟩,⟨(R (R Z2477 u16 16) u64 64),Z6734,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨(R Z3259 u128 128),(R Z7737 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z5085,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5762 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2706,(R Z6949 u94 94),Z2706,Z2706⟩,Z3613⟩,⟨⟨Z914,(R Z5322 u91 91),Z914,Z914⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z5843 u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z2865,Z7202,Z2865,Z2865⟩,Z3829⟩,⟨⟨(R u23 Z1137 23),(R (R (R Z5456 u39 39) u91 91) u103 103),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2254,Z6372,Z2254,Z2254⟩,⟨(R u57 Z3001 57),(R (R Z7545 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4622 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1472,Z5584,Z1472,Z1472⟩,⟨Z2582,(R Z6808 u94 94),Z2582,Z2582⟩,⟨Z3359,(R (R Z7781 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z635 78),Z5114,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u4 Z1827 4),(R Z5780 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3707⟩,⟨⟨(R u4 Z980 4),(R (R Z5370 u39 39) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2138,Z5866,Z2138,Z2138⟩,⟨(R Z2911 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z3863⟩,⟨⟨(R u57 Z1239 57),(R Z5479 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R (R Z6490 u64 64) u128 128),Z2310,Z2310⟩,⟨Z3052,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3052,Z3052⟩,(R (R Z4343 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4417,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1311,(R Z5506 u91 91),Z1311,Z1311⟩,⟨Z2354,(R (R Z6626 u64 64) u128 128),Z2354,Z2354⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4686,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u15 Z1569 15),(R (R Z5727 u39 39) u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2646,(R (R Z6873 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3538,(R (R Z7841 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z723 15),Z5164,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u53 (R u38 Z1881 38) 53),Z5805,(R u53 (R u38 Z1881 38) 53),(R u53 (R u38 Z1881 38) 53)⟩,⟨(R u53 Z2754 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3756⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),Z5395,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2207,Z6114,Z2207,Z2207⟩,⟨(R u121 Z2938 121),(R (R Z7394 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4128⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4546 u39 39) u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1347,(R Z5545 u106 106),Z1347,Z1347⟩,⟨(R u15 Z2414 15),(R (R Z6686 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7708,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z440,Z4728,Z440,Z440⟩,⟨(R u65 Z1694 65),(R (R Z5745 u39 39) u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2690,Z6915,Z2690,Z2690⟩,Z3586⟩,⟨⟨Z882,Z5185,Z882,Z882⟩,⟨(R u38 Z1949 38),Z5827,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2806,(R (R Z7166 u64 64) u128 128),Z2806,Z2806⟩,Z3789⟩,⟨⟨Z1101,(R (R (R Z5420 u39 39) u91 91) u103 103),Z1101,Z1101⟩,⟨Z2234,Z6218,Z2234,Z2234⟩,⟨(R u57 Z2954 57),Z7520,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4186⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4581 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1417 u32 32),Z5564,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6742,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3317,(R Z7746 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5092 u91 91) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1788 u39 39),(R Z5766 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2713,(R Z6972 u94 94),Z2713,Z2713⟩,Z3637⟩,⟨⟨Z919,(R (R Z5329 u39 39) u103 103),Z919,Z919⟩,⟨(R u57 Z2091 57),(R Z5849 u112 112),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2882,Z7229,Z2882,Z2882⟩,Z3835⟩,⟨⟨(R u23 Z1155 23),(R (R (R Z5461 u39 39) u91 91) u103 103),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2266,Z6406,Z2266,Z2266⟩,⟨(R u57 Z3011 57),(R (R Z7565 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4298⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4632,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1496 u94 94),(R (R (R Z5709 u39 39) u103 103) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2601,Z6818,Z2601,Z2601⟩,⟨Z3378,Z7789,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R (R (R Z5141 u39 39) u103 103) u112 112),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u4 Z1836 4),(R Z5784 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R (R Z7033 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3713⟩,⟨⟨(R u4 Z989 4),(R (R Z5375 u106 106) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2147,Z5871,Z2147,Z2147⟩,⟨(R u57 Z2918 57),(R (R Z7291 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3874⟩,⟨⟨(R u121 Z1268 121),(R Z5484 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2320,Z6517,Z2320,Z2320⟩,⟨(R Z3073 u64 64),(R (R Z7617 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4354 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4368 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1288,(R (R Z5489 u91 91) u112 112),Z1288,Z1288⟩,⟨Z2334,(R Z6546 u94 94),Z2334,Z2334⟩,⟨Z3088,(R (R Z7631 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R Z249 u14 14),(R Z4658 u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1507,(R (R (R Z5715 u39 39) u103 103) u106 106),Z1507,Z1507⟩,⟨Z2608,(R (R Z6828 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3418,Z7805,Z3418,Z3418⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z5148 u106 106),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u68 Z1853 68),(R Z5789 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3725⟩,⟨⟨(R u68 Z1006 68),(R Z5380 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2159,Z6006,Z2159,Z2159⟩,⟨(R u57 Z2927 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4520 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1329,(R (R Z5534 u39 39) u103 103),Z1329,Z1329⟩,⟨(R u38 Z2365 38),Z6646,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7677 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4698,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1583 96),(R (R (R Z5732 u39 39) u103 103) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2663,(R (R Z6882 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3550,(R (R Z7850 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),Z5170,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1928 38),Z5813,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R (R Z7127 u64 64) u128 128),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,Z3762⟩,⟨⟨(R u117 Z1067 117),(R Z5401 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2217,(R (R Z6166 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u121 Z2943 121),Z7492,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4556 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1362,Z5551,Z1362,Z1362⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z6712 u64 64) u128 128),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R Z3232 u64 64),Z7727,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z466 u14 14),Z5074,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u38 Z1718 38),(R (R Z5751 u39 39) u103 103),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2698,Z6927,Z2698,Z2698⟩,Z3595⟩,⟨⟨Z895,Z5192,Z895,Z895⟩,⟨(R u38 Z2045 38),Z5835,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u53 (R u23 Z2819 23) 53),Z7179,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3806⟩,⟨⟨(R Z1124 u94 94),(R Z5425 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2239,(R (R Z6232 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z2976 121),(R Z7527 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4270 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4587 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1438 96),(R Z5570 u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6793,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z615 15),(R Z5101 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1805,(R (R Z5773 u106 106) u112 112),Z1805,Z1805⟩,⟨Z2718,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2718,Z2718⟩,Z3671⟩,⟨⟨(R Z967 u91 91),Z5336,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2105,Z5858,Z2105,Z2105⟩,⟨Z2901,Z7259,Z2901,Z2901⟩,Z3854⟩,⟨⟨(R Z1208 u32 32),(R (R Z5467 u91 91) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6454 u94 94),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3024,(R (R Z7577 u64 64) u128 128),Z3024,Z3024⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4398,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1294,(R Z5496 u91 91),Z1294,Z1294⟩,⟨Z2346,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2346,Z2346⟩,⟨(R Z3099 u128 128),Z7640,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R Z329 u72 72) u79 79) u103 103),(R Z4670 u112 112),(R (R (R Z329 u72 72) u79 79) u103 103),(R (R (R Z329 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5719 u39 39) u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2618,(R Z6843 u94 94),Z2618,Z2618⟩,⟨Z3483,Z7812,Z3483,Z3483⟩⟩,⟨⟨(R u15 Z716 15),(R Z5153 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1860 68),Z5794,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3732⟩,⟨⟨(R u68 Z1013 68),Z5386,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2191,Z6034,Z2191,Z2191⟩,⟨(R u121 Z2931 121),Z7365,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4530 u39 39) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1336 u94 94),(R (R Z5538 u39 39) u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2402,(R (R Z6669 u64 64) u128 128),Z2402,Z2402⟩,⟨(R Z3179 u64 64),(R (R Z7686 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4706,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R (R Z5736 u39 39) u103 103) u112 112),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2668,Z6904,Z2668,Z2668⟩,Z3572⟩,⟨⟨(R u65 Z845 65),(R Z5174 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1935 38),(R Z5818 u112 112),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3778⟩,⟨⟨Z1084,Z5407,Z1084,Z1084⟩,⟨Z2222,Z6186,Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z7509,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4170⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4566 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1394,Z5556,Z1394,Z1394⟩,⟨Z2459,(R Z6721 u94 94),Z2459,Z2459⟩,⟨Z3237,(R Z7733 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z512 15),(R Z5081 u112 112),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1741,(R Z5759 u106 106),Z1741,Z1741⟩,⟨Z2703,(R (R Z6931 u64 64) u128 128),Z2703,Z2703⟩,Z3602⟩,⟨⟨Z908,(R Z5319 u91 91),Z908,Z908⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5839 u112 112),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u117 Z2843 117),Z7185,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3826⟩,⟨⟨(R Z1128 u94 94),(R Z5430 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2243,Z6358,Z2243,Z2243⟩,⟨(R Z2998 u106 106),(R (R Z7538 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩,Z4284⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4604,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1455,Z5576,Z1455,Z1455⟩,⟨Z2573,Z6801,Z2573,Z2573⟩,⟨Z3353,Z7771,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z632 78),(R Z5108 u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1818,(R Z5777 u106 106),Z1818,Z1818⟩,⟨(R u53 Z2725 53),Z7007,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3691⟩,⟨⟨(R u4 Z973 4),(R (R Z5365 u39 39) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2126 121),Z5862,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2908,(R (R Z7264 u64 64) u128 128),Z2908,Z2908⟩,Z3860⟩,⟨⟨(R u96 Z1226 96),(R (R Z5474 u91 91) u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2296,Z6474,Z2296,Z2296⟩,⟨(R u121 Z3036 121),(R Z7588 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R (R (R Z4328 u39 39) u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4406,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1302,(R Z5502 u91 91),Z1302,Z1302⟩,⟨(R u38 Z2350 38),(R (R Z6598 u64 64) u128 128),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3103 u128 128),(R Z7647 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4678,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1566,(R (R Z5724 u39 39) u103 103),Z1566,Z1566⟩,⟨Z2635,Z6860,Z2635,Z2635⟩,⟨Z3530,(R (R Z7836 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z720 15),(R Z5158 u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1871,(R Z5798 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2751 117),Z7099,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3738⟩,⟨⟨Z1023,Z5391,Z1023,Z1023⟩,⟨Z2198,(R (R Z6098 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z2935 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4540 u39 39) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1340 u94 94),(R Z5542 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u15 Z2408 15),Z6678,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3183,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z430 65),Z4720,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1680,(R (R Z5742 u39 39) u103 103),Z1680,Z1680⟩,⟨Z2683,Z6912,Z2683,Z2683⟩,Z3579⟩,⟨⟨Z864,Z5181,Z864,Z864⟩,⟨(R u38 Z1945 38),Z5823,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u117 Z2784 117),Z7150,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3784⟩,⟨⟨Z1093,Z5414,Z1093,Z1093⟩,⟨Z2226,Z6210,Z2226,Z2226⟩,⟨(R u57 Z2951 57),Z7513,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4175⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4578 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1403,Z5560,Z1403,Z1403⟩,⟨(R (R Z2478 u16 16) u64 64),Z6736,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨(R Z3260 u128 128),(R Z7739 u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5087,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5763 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2707,(R (R Z6958 u64 64) u128 128),Z2707,Z2707⟩,Z3620⟩,⟨⟨Z915,(R Z5323 u91 91),Z915,Z915⟩,⟨Z2083,(R Z5845 u112 112),Z2083,Z2083⟩,⟨Z2878,(R Z7205 u94 94),Z2878,Z2878⟩,Z3830⟩,⟨⟨(R u23 Z1146 23),(R (R (R (R Z5457 u39 39) u91 91) u103 103) u112 112),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2259,Z6374,Z2259,Z2259⟩,⟨(R u57 Z3002 57),Z7557,(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4624 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1473,Z5585,Z1473,Z1473⟩,⟨Z2585,Z6809,Z2585,Z2585⟩,⟨Z3373,Z7783,Z3373,Z3373⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5138 u39 39) u103 103) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1828 4),(R Z5781 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3708⟩,⟨⟨(R u4 Z982 4),(R (R Z5371 u39 39) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2140,Z5867,Z2140,Z2140⟩,⟨(R u57 Z2914 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3866⟩,⟨⟨(R u57 Z1242 57),(R Z5480 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,(R (R Z6492 u64 64) u128 128),Z2316,Z2316⟩,⟨Z3060,Z7597,Z3060,Z3060⟩,(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4418,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1312,(R Z5507 u91 91),Z1312,Z1312⟩,⟨(R u38 Z2356 38),(R (R Z6628 u64 64) u128 128),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7659 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z387,Z4688,Z387,Z387⟩,⟨(R u23 (R u15 Z1570 15) 23),(R (R Z5728 u39 39) u103 103),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2649,Z6874,Z2649,Z2649⟩,⟨Z3539,Z7844,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z724 15),(R Z5165 u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u117 Z1914 117),Z5806,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),Z7119,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3758⟩,⟨⟨(R u53 Z1041 53),Z5396,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2210,Z6122,Z2210,Z2210⟩,⟨(R u121 Z2939 121),(R (R Z7396 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4548 u39 39) u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1349,(R Z5547 u106 106),Z1349,Z1349⟩,⟨(R u15 Z2417 15),(R (R Z6688 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7711 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z450,Z4730,Z450,Z450⟩,⟨(R u65 Z1698 65),(R (R Z5747 u39 39) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2691,(R (R Z6916 u64 64) u128 128),Z2691,Z2691⟩,Z3589⟩,⟨⟨Z885,Z5186,Z885,Z885⟩,⟨(R u38 Z1950 38),Z5828,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u53 Z2807 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3792⟩,⟨⟨Z1103,(R (R Z5421 u91 91) u106 106),Z1103,Z1103⟩,⟨Z2235,Z6222,Z2235,Z2235⟩,⟨(R u57 Z2955 57),(R (R Z7521 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4188⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4582 u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1419 u32 32),Z5565,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6747 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3321,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z560 4),(R Z5094 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1789,(R (R Z5768 u106 106) u112 112),Z1789,Z1789⟩,⟨Z2714,Z6973,Z2714,Z2714⟩,Z3641⟩,⟨⟨(R u23 Z928 23),(R Z5330 u106 106),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u57 Z2093 57),(R Z5852 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2883 u64 64),Z7235,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3837⟩,⟨⟨Z1182,(R (R (R Z5462 u39 39) u91 91) u103 103),Z1182,Z1182⟩,⟨Z2267,Z6418,Z2267,Z2267⟩,⟨(R u57 Z3012 57),(R (R Z7566 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4634,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1497 u94 94),(R (R (R (R Z5710 u39 39) u103 103) u106 106) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2602,Z6823,Z2602,Z2602⟩,⟨Z3412,(R (R Z7790 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5142 u39 39) u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1837 4),(R Z5785 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R (R Z7035 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3716⟩,⟨⟨(R u4 Z990 4),(R Z5376 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2149,Z5872,Z2149,Z2149⟩,⟨(R u57 Z2920 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3875⟩,⟨⟨(R u121 Z1270 121),(R Z5485 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2321,(R (R Z6530 u64 64) u128 128),Z2321,Z2321⟩,⟨(R Z3074 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4358 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27852 ok27852)
