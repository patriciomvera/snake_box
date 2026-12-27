import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s39267 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260709) (lf 792721498568917018) (lf 90117)) (node (lf 99517413499043) (lf 1135006071070359604) (lf 1153040265016705092) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 8855464070661142249516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175145191) (lf 7674584201973245181964) (lf 16175145191) (lf 16175145191))) (node (node (lf 1646761) (lf 3375445) (lf 792721501656055840) (lf 1646761)) (node (lf 59926403915789) (lf 1035953265466703877) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104534087) (lf 9371981916323250487348) (lf 52232104534087) (lf 52232104534087)) (node (lf 16175194319) (lf 738668406630465550) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027071633) (lf 3359103) (lf 7969930278730879074340) (lf 14027071633)) (node (lf 132503030849709) (lf 1080962874132037660) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 9371972927815693402198) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 936830091722440724) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404224882845061103626) (lf 1035914784640122910) (lf 990895284463304760) (lf 10404224882845061103626)) (node (lf 466985) (lf 7896044219945569435678) (lf 466985) (lf 466985)) (node (lf 17248755873) (lf 15235252318) (lf 17248755873) (lf 17248755873)) (node (lf 1153061708850118846) (lf 1153035863748902932) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1335435) (lf 3440943) (lf 972874282441244698) (lf 1335435)) (node (lf 127005338427555) (lf 1080966174210916410) (lf 990906273539784784) (lf 127005338427555)) (node (lf 5436416069) (lf 8486340039101441851438) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 8560081960708442816524) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 3318163) (lf 972881983854805024) (lf 1155085)) (node (lf 130304007577741) (lf 1135039056553410672) (lf 130304007577741) (lf 130304007577741)) (node (lf 936862535504150670) (lf 9371873833230728282170) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192074449) (lf 8560009904213916385294) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3556974613) (lf 95666571690012) (lf 990896382766972966) (lf 3556974613)) (node (lf 417811) (lf 138546787221532) (lf 417811) (lf 417811)) (node (lf 119311441649815) (lf 1022405085738827788) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001689) (lf 720657310548230164) (lf 17249001689) (lf 17249001689))) (node (node (lf 18144022454295) (lf 94566926090284) (lf 1153049060304551992) (lf 18144022454295)) (node (lf 103366643826858) (lf 8855364983772758523934) (lf 103366643826858) (lf 103366643826858)) (node (lf 1876069) (lf 5534689831825006821388) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 1044917583901573142) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 3440955) (lf 114361960628250) (lf 188423)) (node (lf 7046897705) (lf 126452763508812) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 8486466139891008454702) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1071986468854513834) (lf 140750240186380) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 81605370723245044590043142) (lf 3211625) (lf 990879885260718112) (lf 81605370723245044590043142)) (node (lf 11142328842871013457958) (lf 1026907583170199580) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 132505178595529) (lf 1080977167783411788) (lf 132505178595529) (lf 132505178595529)) (node (lf 958563) (lf 103363623239694) (lf 958563) (lf 958563))) (node (node (lf 963857191877664902) (lf 126450682527749) (lf 936852088397889584) (lf 963857191877664902)) (node (lf 11363716796102272647188) (lf 1144039658134208540) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564384921) (lf 81370505003028) (lf 14564384921) (lf 14564384921)) (node (lf 1153056760913526968) (lf 7969786154746709934100) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 104464343359638) (lf 1135001673023848492) (lf 140751985410136) (lf 104464343359638)) (node (lf 139650796044446) (lf 9372026940224896368670) (lf 139650796044446) (lf 139650796044446)) (node (lf 8707908163813707907236) (lf 855766401967898636) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162383) (lf 7231916392896497319958) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598057) (lf 3293511) (lf 127550328913946) (lf 598057)) (node (lf 3959808043) (lf 1135020364117164039) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 9371783757939645825076) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 5903624714399380570126) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473615) (lf 3391859) (lf 8117360116132747804708) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 810743593928343580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973368901) (lf 8412679181188222074958) (lf 5973368901) (lf 5973368901)) (node (lf 2023603) (lf 990869989656068110) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 774706006252159006) (lf 7674737344151785357360) (lf 14563877015)) (node (lf 9002857885867424759956) (lf 6641611579735509680158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2072797) (lf 103365904982064) (lf 2072797) (lf 2072797)) (node (lf 141304224653501) (lf 990895282047385620) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11208532131) (lf 1080959575597105159) (lf 140752253861980) (lf 11208532131)) (node (lf 14161633475) (lf 963864884029259820) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 140746883809292) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162395) (lf 140750240268310) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 936836688792256538) (lf 155655)) (node (lf 125905692598437) (lf 1144013270459334708) (lf 140750642462788) (lf 125905692598437)) (node (lf 127008023044291) (lf 9371981911925203976236) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388489) (lf 6494001588452941152268) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812045835) (lf 3424599) (lf 7674674284960909033504) (lf 1812045835)) (node (lf 11068532857727317475340) (lf 1080989262411497479) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364644900102929465414) (lf 927843783054819386) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 882783596853805070) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 3473791) (lf 846773498109362214) (lf 1543675923)) (node (lf 132503030833297) (lf 927843783054671900) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470535) (lf 9298239994716249522262) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800663) (lf 1044916484389945364) (lf 8523800663) (lf 8523800663))) (node (node (lf 15944730714125) (lf 1080950779503951879) (lf 104465953439800) (lf 15944730714125)) (node (lf 12416622745) (lf 9297996769550045495326) (lf 12416622745) (lf 12416622745)) (node (lf 140752254075040) (lf 17181425763) (lf 140752254075040) (lf 140752254075040)) (node (lf 17249067261) (lf 990873288190951444) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597603) (lf 3391797) (lf 103366441500698) (lf 1597603)) (node (lf 1035923583082487942) (lf 1135009369739460666) (lf 140751447769168) (lf 1035923583082487942)) (node (lf 7047094345) (lf 927837185985052718) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 7231952416195958210572) (lf 614443) (lf 614443))) (node (node (lf 80999653353768227677749252) (lf 3391845) (lf 140750240350240) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 1144046255808168048) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071970524325265550) (lf 9371909862027747311674) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507057856721) (lf 7674593210272011567118) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 810731505810817156) (lf 102263641554972) (lf 891803991993270310) (lf 810731505810817156)) (node (lf 12148170915) (lf 1035941170838618140) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068102) (lf 1022438071088152588) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577667257) (lf 6789140490831622602772) (lf 16577667257) (lf 16577667257))) (node (node (lf 52229017165847) (lf 963864887183458348) (lf 120959031279708) (lf 52229017165847)) (node (lf 139100906021037) (lf 8486466131094915432478) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280612) (lf 6493920523659648335884) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 855771900197208086) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3375425) (lf 17181425690) (lf 1237127)) (node (lf 15637749927) (lf 138546787221509) (lf 15637749927) (lf 15637749927)) (node (lf 5167996939) (lf 9298185929530488422446) (lf 5167996939) (lf 5167996939)) (node (lf 7584194637) (lf 7674737324360576057356) (lf 7584194637) (lf 7584194637))) (node (node (lf 113811198713999) (lf 3359083) (lf 1153049058693939232) (lf 113811198713999)) (node (lf 97318524510375) (lf 1144001175226662940) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948553) (lf 1035945568885194828) (lf 16174948553) (lf 16174948553)) (node (lf 974931) (lf 140750240202766) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 131948911755269) (lf 1044938479454978096) (lf 2214797335)) (node (lf 101716973740181) (lf 1135039055815114780) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777817) (lf 124804636852246) (lf 1777817) (lf 1777817)) (node (lf 1153055660596461752) (lf 846777894947979284) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1318945) (lf 1144008872412823596) (lf 140753059151976) (lf 1318945)) (node (lf 175925618933792) (lf 8855220876281263800364) (lf 175925618933792) (lf 175925618933792)) (node (lf 57731273252903) (lf 1153003977374351372) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326223) (lf 1153018271696814102) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253511) (lf 3440973) (lf 8560027928508030550048) (lf 1253511)) (node (lf 11745468587) (lf 1035945568885194759) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 1144013269854945332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211047) (lf 1153002877996924942) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 3539315) (lf 8117396144929766834212) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 963865983540641820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5570600981) (lf 9371909873022863589454) (lf 5570600981) (lf 5570600981)) (node (lf 1108019663920054450) (lf 5903633724897170210836) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416458905) (lf 810734803271188510) (lf 7969930285327948841008) (lf 12416458905)) (node (lf 3825623063) (lf 8412499010814847860766) (lf 3825623063) (lf 3825623063)) (node (lf 69825364353055) (lf 936845487771353136) (lf 69825364353055) (lf 69825364353055)) (node (lf 1153060609204256956) (lf 936853186030469140) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12013854883) (lf 1144009971790233646) (lf 7674737355146901635140) (lf 12013854883)) (node (lf 6778593349) (lf 1144008871808434220) (lf 6778593349) (lf 6778593349)) (node (lf 1908841) (lf 6789122472035066576908) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 891795195900248086) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 1044923081459761178) (lf 1138821)) (node (lf 8412526037914533249156) (lf 927843786745823290) (lf 1153035867104346182) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 7600869301964008489006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145129) (lf 1153012773467504652) (lf 16175145129) (lf 16175145129))) (node (node (lf 5033287691) (lf 3178841) (lf 104466222415904) (lf 5033287691)) (node (lf 103915460059301) (lf 1144039658738401380) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300615) (lf 1080966172667117626) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762097385646) (lf 1044913185855062030) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013707411) (lf 138547525812229) (lf 7231952430489609371686) (lf 12013707411)) (node (lf 1080961229026328720) (lf 1080966172666970140) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151174) (lf 9371981942711529554020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974935) (lf 6493974571253223391252) (lf 974935) (lf 974935))) (node (node (lf 51129505521685) (lf 1134993975837704199) (lf 8560172056890246201400) (lf 51129505521685)) (node (lf 1414197357163462682) (lf 1026907583170576414) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 827491) (lf 140753059471464) (lf 827491) (lf 827491)) (node (lf 17249050865) (lf 140747421237268) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 172037) (lf 3522869) (lf 140749836845082) (lf 172037)) (node (lf 3288670247) (lf 1144016568994218042) (lf 140751984640088) (lf 3288670247)) (node (lf 14564270279) (lf 1144009971320061998) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 104466222252044) (lf 1941707) (lf 1941707))) (node (node (lf 774698310208405636) (lf 3539301) (lf 1153030366995988512) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 1144052852877934716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523155985) (lf 9371972912422530613306) (lf 44535523155985) (lf 44535523155985)) (node (lf 132506789224625) (lf 7231916388498450808846) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5838725143) (lf 113258623778844) (lf 846777896827027504) (lf 5838725143)) (node (lf 837768498751226002) (lf 1026938369496236060) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270018969750) (lf 1022405086275698708) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16443580633) (lf 1153011674492731412) (lf 16443580633) (lf 16443580633))) (node (node (lf 52228882915343) (lf 1026915279751708679) (lf 990899682778251332) (lf 52228882915343)) (node (lf 138551150198956) (lf 8486529181489698734110) (lf 138551150198956) (lf 138551150198956)) (node (lf 130307766132901) (lf 7231790286609372577804) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260681) (lf 720658410059857942) (lf 3260681) (lf 3260681)))) (node (node (node (lf 139269) (lf 3522881) (lf 114355518177306) (lf 139269)) (node (lf 12416589993) (lf 963883575726948359) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 9371981913024715604014) (lf 1663171) (lf 1663171)) (node (lf 7315693613) (lf 8117540246923703418892) (lf 7315693613) (lf 7315693613))) (node (node (lf 6420178585566483398790) (lf 3375473) (lf 8560036937906308562980) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 94563100622876) (lf 97318524477583) (lf 97318524477583)) (node (lf 712787) (lf 1080989262411497548) (lf 712787) (lf 712787)) (node (lf 679987) (lf 1153029266276384782) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 138546786828293) (lf 104465416568880) (lf 3825410069)) (node (lf 103916265447573) (lf 6641602572536254922782) (lf 103916265447573) (lf 103916265447573)) (node (lf 1802442) (lf 103364831240224) (lf 1802442) (lf 1802442)) (node (lf 2072701) (lf 8117396136133673811988) (lf 2072701) (lf 2072701))) (node (node (lf 2214830097) (lf 927837189676056622) (lf 108864402604102) (lf 2214830097)) (node (lf 175925618933792) (lf 9297969755648862617644) (lf 175925618933792) (lf 175925618933792)) (node (lf 131407277777095) (lf 828739301008424972) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277077) (lf 936852086653059094) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3440975) (lf 855775199403229216) (lf 1253509)) (node (lf 11745452195) (lf 1080981567373705302) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 9371873829932193398836) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 846759202847375374) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 3219847) (lf 140750106165284) (lf 9731956877)) (node (lf 3288719405) (lf 1135002771930857500) (lf 3288719405) (lf 3288719405)) (node (lf 7852466197) (lf 8855473096552094679118) (lf 7852466197) (lf 7852466197)) (node (lf 8389566517) (lf 675621314274443284) (lf 8389566517) (lf 8389566517))) (node (node (lf 17044376608787) (lf 86870478913566) (lf 1153035865627951152) (lf 17044376608787)) (node (lf 1396180759429398566) (lf 6862999530218191224862) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 14832836817) (lf 103366441852984) (lf 14832836817) (lf 14832836817)) (node (lf 14093884496544902529118) (lf 7674728321559367811092) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528894275619) (lf 927840488210939956) (lf 7969930296323065118788) (lf 55528894275619)) (node (lf 1026930679425286276) (lf 9298086849239174463532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 7674566187574735667212) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178785) (lf 1153040261929697302) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 140748628738074) (lf 1138823)) (node (lf 6912598055) (lf 1035930177802911802) (lf 8117540284307098763344) (lf 6912598055)) (node (lf 4899528773) (lf 837765193303277614) (lf 4899528773) (lf 4899528773)) (node (lf 1007725) (lf 7305703363693911605260) (lf 1007725) (lf 1007725))) (node (node (lf 13624254603) (lf 3342681) (lf 103364831199264) (lf 13624254603)) (node (lf 97318390243469) (lf 1135033558861054054) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 8412643141396086767674) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510992464) (lf 855771899660337166) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 945853788350218387) (lf 86870478536732) (lf 104466222465062) (lf 945853788350218387)) (node (lf 434227) (lf 117653516156956) (lf 434227) (lf 434227)) (node (lf 103367511432038389123694614) (lf 9298240003512342544486) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 7231844334202947633172) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164982626875817996) (lf 783720902088310828) (lf 990893079400251448) (lf 10478164982626875817996)) (node (lf 105016045559979) (lf 1144001175227039774) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876195) (lf 855762003921321996) (lf 1876195) (lf 1876195)) (node (lf 3162371) (lf 104463671181334) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3473719) (lf 120958896275482) (lf 1220741)) (node (lf 3825541157) (lf 125351037075461) (lf 140753058463838) (lf 3825541157)) (node (lf 15638012101) (lf 8855364992568851546158) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 936853185493598220) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 3457383) (lf 1153035864554209312) (lf 1171471)) (node (lf 26941189349415) (lf 837756396002066460) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901283135817486237712) (lf 9298239979323086733370) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464107209818288) (lf 1153018271159943182) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118208171532435) (lf 117653515763719) (lf 1153022671488221232) (lf 118208171532435)) (node (lf 64324987297813) (lf 1144031961552699420) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401625) (lf 1022435872601735188) (lf 5973401625) (lf 5973401625)) (node (lf 17248886969) (lf 846773496901402644) (lf 17248886969) (lf 17248886969))) (node (node (lf 105014166282391) (lf 1080958476085460997) (lf 140750777450566) (lf 105014166282391)) (node (lf 140200551866527) (lf 8855473070163815612446) (lf 140200551866527) (lf 140200551866527)) (node (lf 130307497435301) (lf 666609716973174796) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195149) (lf 738672808569372694) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335889) (lf 3162439) (lf 1044953867785797658) (lf 335889)) (node (lf 3154485291) (lf 1080977169192976462) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 837768491838160948) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 1153042460281896972) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842271574514024582) (lf 3482023) (lf 855780697229885476) (lf 7600842271574514024582)) (node (lf 131403519221903) (lf 1035922479140667420) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 1144040757645852748) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 936826794127523854) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 139646432673797) (lf 7969876242132420296752) (lf 5973155865)) (node (lf 103915996881045) (lf 8412490003615593103390) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369933) (lf 103365233893414) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065690716) (lf 104466222317588) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88521290481808) (lf 1026916379263352839) (lf 990910678028746840) (lf 88521290481808)) (node (lf 13624713411) (lf 8412553061706957799468) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 972854491231764492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 936853186164686870) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3211601) (lf 846773497706709024) (lf 1384593)) (node (lf 12550758539) (lf 1144031961552699397) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139599) (lf 9298185932829023305780) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735087) (lf 8117243010447808053262) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 3441021) (lf 7674728330355460833316) (lf 10805715085)) (node (lf 7583703085) (lf 927840484519739420) (lf 7583703085) (lf 7583703085)) (node (lf 12544308438262711205908) (lf 9372026966613175435342) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2072821) (lf 792714901499101204) (lf 2072821) (lf 2072821))) (node (node (lf 32437673615379) (lf 1026907583170199557) (lf 140749300285488) (lf 32437673615379)) (node (lf 1515577) (lf 9297969747952281223198) (lf 1515577) (lf 1515577)) (node (lf 14832771233) (lf 114361826566224) (lf 14832771233) (lf 14832771233)) (node (lf 14093884496544902529118) (lf 891794096388620308) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88253503491431971867082756) (lf 1035926877187244037) (lf 1153035866970128452) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 8855401020266358947884) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960348811304) (lf 8560009903114404757516) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3326241) (lf 140747555454998) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 828750296124751898) (lf 155653)) (node (lf 125905692565667) (lf 1135006071204577332) (lf 990899676470018116) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 9298185928430976794668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257865) (lf 8117306059743079727116) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793767374980) (lf 3391829) (lf 1153018272367902752) (lf 7379454317793767374980)) (node (lf 11068262641749675245580) (lf 1035953267547095140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 43435743043599) (lf 9298239976024551850036) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 792711602964217870) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027202705) (lf 3383707) (lf 1153042461892509732) (lf 14027202705)) (node (lf 132503030849705) (lf 1135006070465789980) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775721031) (lf 8855473100950141190230) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 972858889278275604) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236565) (lf 1035914784774340638) (lf 103366441812024) (lf 18143888236565)) (node (lf 466969) (lf 8412553054010376405022) (lf 466969) (lf 466969)) (node (lf 17248690337) (lf 127555966140515) (lf 17248690337) (lf 17248690337)) (node (lf 140754603131070) (lf 8117540251321749930004) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 1597579) (lf 3457327) (lf 990888681219162138) (lf 1597579)) (node (lf 783718705347707014) (lf 1135009369000722437) (lf 8560280156475442823248) (lf 783718705347707014)) (node (lf 5973286981) (lf 8855274920576303972398) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 1153018271025725452) (lf 909355) (lf 909355))) (node (node (lf 42333143932939) (lf 3342687) (lf 990896382364319776) (lf 42333143932939)) (node (lf 103915460010125) (lf 1144046255204073477) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781587041621250719886) (lf 8486466146488078221370) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074417) (lf 1153009475066789902) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3557007381) (lf 98964972404764) (lf 104464745480230) (lf 3557007381)) (node (lf 3959840803) (lf 139646433067036) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415255) (lf 792710506875322380) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001657) (lf 8560009907512451268628) (lf 17249001657) (lf 17249001657))) (node (node (lf 18144022454287) (lf 94563100622855) (lf 107764891746372) (lf 18144022454287)) (node (lf 104466155454634) (lf 9298086841542593069086) (lf 104466155454634) (lf 104466155454634)) (node (lf 57731139018789) (lf 666609712409772044) (lf 57731139018789) (lf 57731139018789)) (node (lf 3449251) (lf 140747554897942) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 3473723) (lf 118760007204890) (lf 319495)) (node (lf 11342766245) (lf 131948912148485) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 8855401021365870575662) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8117450174931155845132) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431691) (lf 3260777) (lf 1153042461624074272) (lf 113809185431691)) (node (lf 11142328842871013457934) (lf 1035914782559158300) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16174948559) (lf 1135020364117164108) (lf 16174948559) (lf 16174948559)) (node (lf 958547) (lf 140750105985038) (lf 958547) (lf 958547))) (node (node (lf 963857191810515078) (lf 126452763508764) (lf 972880885416919088) (lf 963857191810515078)) (node (lf 11363716797751741415444) (lf 1080990361923141660) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564384969) (lf 1022405086409916438) (lf 14564384969) (lf 14564384969)) (node (lf 1153056760913395896) (lf 8117360107336654782484) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 104464343359630) (lf 1144008871808172037) (lf 120958896291932) (lf 104464343359630)) (node (lf 1144019321196232862) (lf 9372080983420424912926) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003056068993060733092) (lf 7969669056758351577100) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211535) (lf 7674638250666331865110) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 17180639258) (lf 79791760605869320014184452)) (node (lf 3154468875) (lf 1135020364855738446) (lf 3154468875) (lf 3154468875)) (node (lf 51132727140365) (lf 963869282075770932) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484269) (lf 846758103335731214) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957263) (lf 3424627) (lf 8560081973902582349860) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 837765192095219740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973368853) (lf 8486466157483194499150) (lf 5973368853) (lf 5973368853)) (node (lf 1859795) (lf 1153042460416114702) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 774706006386376734) (lf 8117459201921619902512) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 6862972508620426952734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418639) (lf 124807187660848) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304224522429) (lf 103364025892884) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11476967587) (lf 1080959577141149742) (lf 127556100358238) (lf 11476967587)) (node (lf 1613893) (lf 1026915279751970860) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 6051252709085342334988) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195163) (lf 882787996645490710) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 972865486348091418) (lf 286731)) (node (lf 125906229502117) (lf 102259682131973) (lf 1153049061109858372) (lf 125906229502117)) (node (lf 127008023109831) (lf 9298239971626505338924) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241481) (lf 855775198061051916) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885787659) (lf 3473751) (lf 7969822190140798730272) (lf 2885787659)) (node (lf 11068532859376786243596) (lf 1135032458745249797) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100949364581849158054887438) (lf 963872580610654266) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718415) (lf 972855590743392270) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 3506559) (lf 7674638259462424887334) (lf 1812111379)) (node (lf 797232803100295312) (lf 963872580610506780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641470487) (lf 9372026971011221946454) (lf 52232641470487) (lf 52232641470487)) (node (lf 1040503) (lf 140747420680212) (lf 1040503) (lf 1040503))) (node (node (lf 51129237069845) (lf 1080950781048127518) (lf 140750240546872) (lf 51129237069845)) (node (lf 101716906541208) (lf 9371783745845017919518) (lf 101716906541208) (lf 101716906541208)) (node (lf 140752254009504) (lf 17181728958) (lf 140752254009504) (lf 140752254009504)) (node (lf 17249067249) (lf 8560280123490093989908) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 104465953128474) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1144016568389681157) (lf 1153049061915164752) (lf 1035923583015338118)) (node (lf 7047159881) (lf 963865983540887598) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 7674674273965792755724) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 8117450185926272122912) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 1144052852273938437) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 8486529196882861523002) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 747675609777618958) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 98966046916740) (lf 5100503045) (lf 936839988267057190) (lf 98966046916740)) (node (lf 12148170899) (lf 1080977167783411740) (lf 12148170899) (lf 12148170899)) (node (lf 972895731106496662) (lf 103363623280654) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17248985321) (lf 7231862348601457147924) (lf 17248985321) (lf 17248985321))) (node (node (lf 52229017165839) (lf 963864884028997639) (lf 12752224350) (lf 52229017165839)) (node (lf 139100905971885) (lf 8855401012569777553438) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598382910851810972958756) (lf 6789068428839538032652) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178761) (lf 7674566193072293806102) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3408193) (lf 107758448312346) (lf 1368199)) (node (lf 11879653541) (lf 138547391594572) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 9371972905825460846638) (lf 13893198019) (lf 13893198019)) (node (lf 7584194605) (lf 8117504218126684389388) (lf 7584194605) (lf 7584194605))) (node (node (lf 113810124955787) (lf 3391851) (lf 6789149506826970382372) (lf 113810124955787)) (node (lf 105015240155307) (lf 783720896249823260) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174948497) (lf 1080981565829988428) (lf 16174948497) (lf 16174948497)) (node (lf 974899) (lf 7305793436785970806798) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 131950321729564) (lf 140750106263600) (lf 3825410071)) (node (lf 103915996995733) (lf 1144046255204073500) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832787659) (lf 124805307432986) (lf 14832787659) (lf 14832787659)) (node (lf 1024123) (lf 7231952420594004721684) (lf 1024123) (lf 1024123))) (node (node (lf 2214846493) (lf 810743599364210734) (lf 990899682912469060) (lf 2214846493)) (node (lf 21475295280) (lf 9297942734051098345516) (lf 21475295280) (lf 21475295280)) (node (lf 108203214782563847118798918) (lf 720652908340920332) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178773) (lf 8117396137233185439766) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384583) (lf 3457357) (lf 1153011675298037792) (lf 1384583)) (node (lf 11611234467) (lf 1080981565829988357) (lf 11611234467) (lf 11611234467)) (node (lf 100344237589254090412032012) (lf 7896134304032744914996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523751535) (lf 675618011176157198) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 3252619) (lf 8560118002699601379364) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 1026916379263352860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241853509) (lf 8486529207877977800782) (lf 6241853509) (lf 6241853509)) (node (lf 2007157) (lf 6789077440436839301140) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 810734803405406238) (lf 8117504237917893689392) (lf 14563942553)) (node (lf 3825524759) (lf 8855220868584682405918) (lf 3825524759) (lf 3825524759)) (node (lf 1576312102153994270) (lf 96763667791920) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 1153060609204125884) (lf 990896381559013396) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12013887651) (lf 1144009971924451374) (lf 8117459212916736180292) (lf 12013887651)) (node (lf 6778626117) (lf 7896134299634698403884) (lf 6778626117) (lf 6778626117)) (node (lf 62129454243941) (lf 846764700271378444) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359007) (lf 936831192174034966) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 140748226035738) (lf 1204357)) (node (lf 8412526040113757855876) (lf 963872583764852794) (lf 972886377472131142) (lf 8412526040113757855876)) (node (lf 8486466157489772093574) (lf 8855247898978539700270) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8855486620552901755048) (lf 6789194529629104635916) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885902347) (lf 3227993) (lf 936852087324147744) (lf 2885902347)) (node (lf 95119232770189) (lf 1080990361923141637) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 1135009369000869946) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 140747018027022) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 138547391594503) (lf 828753597209968678) (lf 14161191059)) (node (lf 1080961229026295952) (lf 1135009369000722460) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151126) (lf 9298240002412830916708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089207) (lf 6789122476433113088020) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521677) (lf 1134993976576671774) (lf 1153029269094957112) (lf 51129505521677)) (node (lf 1414197357163397146) (lf 1035914782559535134) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 843875) (lf 5460875833932270125068) (lf 843875) (lf 843875)) (node (lf 2105597) (lf 1153049057888632852) (lf 2105597) (lf 2105597)))) (node (node (node (lf 303109) (lf 3359031) (lf 12752224282) (lf 303109)) (node (lf 3825541159) (lf 117653516156933) (lf 1153049062452035672) (lf 3825541159)) (node (lf 15638012103) (lf 7896134300734210031662) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 882808890453426188) (lf 1941675) (lf 1941675))) (node (node (lf 79174300680324) (lf 3359079) (lf 7969930276531855818784) (lf 79174300680324)) (node (lf 8707709974640019669132) (lf 774706000279355420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 8855473085556978401338) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445818464107210014928) (lf 7305703364793423233038) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84023517438318590189256710) (lf 113258757996572) (lf 7674674293757002055728) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 1035945568885194780) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 792714904921833492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443580601) (lf 6494001592850987663380) (lf 16443580601) (lf 16443580601))) (node (node (lf 52228882882575) (lf 1026915282100977708) (lf 107764756758596) (lf 52228882882575)) (node (lf 138551150149804) (lf 8855464062964560855070) (lf 138551150149804) (lf 138551150149804)) (node (lf 134705812644037) (lf 7674512144379207122956) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293449) (lf 8560009908611962896406) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204805) (lf 3547567) (lf 140751447654426) (lf 204805)) (node (lf 15637815465) (lf 963883579015348302) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 9298239972726016966702) (lf 1663115) (lf 1663115)) (node (lf 8389501005) (lf 972854491634925580) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600770206283894702214) (lf 3408241) (lf 1153012775078117412) (lf 7600770206283894702214)) (node (lf 131403519221927) (lf 927836086473162780) (lf 131403519221927) (lf 131403519221927)) (node (lf 680003) (lf 1135032458745249868) (lf 680003) (lf 680003)) (node (lf 111830139851395718072385586) (lf 7969885230639977381902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 138547391594524) (lf 140750240481328) (lf 5972893717)) (node (lf 101716973625493) (lf 774706002426953758) (lf 101716973625493) (lf 101716973625493)) (node (lf 14765670602) (lf 103365099675684) (lf 14765670602) (lf 14765670602)) (node (lf 14020088513050675347548) (lf 828743701605318676) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10625473221738958618640) (lf 963865986695086126) (lf 990906279982235728) (lf 10625473221738958618640)) (node (lf 1597507) (lf 9371756731943835041836) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 103363488464908) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293461) (lf 990895282181603350) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384581) (lf 3457359) (lf 8117315077937450762272) (lf 1384581)) (node (lf 12550791339) (lf 1135024762163740677) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114897932) (lf 8855401024664405458996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927759) (lf 855766402102116366) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 3375485) (lf 936853187104210980) (lf 10805715087)) (node (lf 62125695688749) (lf 1144009971319816220) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241689621) (lf 9298194954321929224270) (lf 6241689621) (lf 6241689621)) (node (lf 958565) (lf 1153003977911222292) (lf 958565) (lf 958565))) (node (node (lf 17044376608779) (lf 927828393717252126) (lf 1153040263674527792) (lf 17044376608779)) (node (lf 1396180759429398550) (lf 810734799445983262) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 17248788697) (lf 12752224355) (lf 17248788697) (lf 17248788697)) (node (lf 1720444884832141422) (lf 7969876226739257507860) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 55528357437477) (lf 963869285229969460) (lf 8117504248913009967172) (lf 55528357437477)) (node (lf 125357547602052) (lf 9371873825534146887724) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454227497) (lf 7969714092754625363980) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211553) (lf 990874387702579222) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 828759092217905178) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1080966172666970117) (lf 972891875030270032) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 7600896323561772761134) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 7674638245168773726220) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3162463) (lf 1044938478381236256) (lf 11476787339)) (node (lf 130304007577765) (lf 1144040758115811430) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 8486430117691059191866) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992432) (lf 7674566188674247294990) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 94566925828124) (lf 1044938478783889446) (lf 1220629)) (node (lf 3959857203) (lf 125351037075484) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 9372026979807314968678) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 7674566191972782178324) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478164980977407000588) (lf 810742499852582956) (lf 8560280143281303289912) (lf 10478164980977407000588)) (node (lf 855787295844221098) (lf 7896134291938117009438) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1892579) (lf 7674485122781442850828) (lf 1892579) (lf 1892579)) (node (lf 3195139) (lf 936831191234068502) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3522871) (lf 127555966140442) (lf 1351813)) (node (lf 7046766629) (lf 125353251864652) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 9298086850338686091310) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 972881982512627724) (lf 1859787) (lf 1859787))) (node (node (lf 43433863667727) (lf 3506535) (lf 972865486751203360) (lf 43433863667727)) (node (lf 26941189349391) (lf 86866519113756) (lf 26941189349391) (lf 26941189349391)) (node (lf 12396716465226540187664) (lf 9372026955618059157562) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445818464106941382832) (lf 7674674275065304383502) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 711652314142883974) (lf 125351036682245) (lf 104466222546992) (lf 711652314142883974)) (node (lf 11363716797751741530148) (lf 1035953265466703900) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549287205854838808) (lf 990873288526495764) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17248755897) (lf 7231916391796985692180) (lf 17248755897) (lf 17248755897))) (node (node (lf 105014166282383) (lf 1080958477495304236) (lf 140751448539216) (lf 105014166282383)) (node (lf 140200551768223) (lf 9298194927933650157598) (lf 140200551768223) (lf 140200551768223)) (node (lf 134705543946405) (lf 8559955859918876213260) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598033) (lf 3211591) (lf 140751984590874) (lf 598033)) (node (lf 3020251171) (lf 1080977169327194190) (lf 3020251171) (lf 3020251171)) (node (lf 42336231399437) (lf 7600896326860307644468) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517101) (lf 140746884366348) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3506545) (lf 7231916400593078714404) (lf 1187857)) (node (lf 105015105904783) (lf 1080958476085461020) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 1135039055815114828) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 1153035863346249742) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 139646903238684) (lf 8117450194722365145136) (lf 10268893333)) (node (lf 134702322458773) (lf 8855211861385427648542) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241755165) (lf 124807187578918) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347548) (lf 882808890990297108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1335331) (lf 1035923578652311557) (lf 118760007254104) (lf 1335331)) (node (lf 14161584323) (lf 8855274919476792344620) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 990868890009681932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227927) (lf 972881983183716374) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646737) (lf 3244369) (lf 7674638256163890004000) (lf 1646737)) (node (lf 6862972516324592599178) (lf 1144031962022789206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232238784583) (lf 9371972909123995729972) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 675618015739559950) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 3473789) (lf 7969876235535350530084) (lf 11879456909)) (node (lf 7583703081) (lf 963869282075574300) (lf 7583703081) (lf 7583703081)) (node (lf 12544308436063285182484) (lf 9372081009808703979598) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2007269) (lf 828743699054936084) (lf 2007269) (lf 2007269))) (node (node (lf 32437673615371) (lf 1026907585385365534) (lf 1153049059767681072) (lf 32437673615371)) (node (lf 466997) (lf 9371756724247253647390) (lf 466997) (lf 466997)) (node (lf 17248788641) (lf 118759873077336) (lf 17248788641) (lf 17248788641)) (node (lf 141304358953151) (lf 7969930269934786052116) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274378863047984037892) (lf 1035926879268028468) (lf 8117540277710028996676) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 9298122878036193493036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960214593576) (lf 1153009474932572172) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178789) (lf 1153049058022850582) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3326245) (lf 103364830691354) (lf 548869)) (node (lf 125906229436579) (lf 1144013270325116980) (lf 8560280149878373056580) (lf 125906229436579)) (node (lf 127007083520195) (lf 9371972904725949218860) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257833) (lf 8560027917512914272268) (lf 15638257833) (lf 15638257833))) (node (node (lf 1138699) (lf 3424597) (lf 846777895753285664) (lf 1138699)) (node (lf 11068532859376786292772) (lf 1080989262411497477) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232104534031) (lf 9372026952319524274228) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114718439) (lf 103363622682638) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 140748494979108) (lf 7674638256168252850316)) (node (lf 132503030849681) (lf 1144013269854748700) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775720983) (lf 9298194958719975735382) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 990873288056193044) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 1080950779503951877) (lf 140750106329144) (lf 18143888236557)) (node (lf 3825639449) (lf 8486340030305348829214) (lf 3825639449) (lf 3825639449)) (node (lf 140752254075088) (lf 17181409379) (lf 140752254075088) (lf 140752254075088)) (node (lf 140754603065534) (lf 972858889681436692) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 1335443) (lf 3309873) (lf 96763331870746) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1135009369605242938) (lf 1153042464845299792) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 9297996778346138517550) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 846777894411108364) (lf 811083) (lf 811083))) (node (node (lf 42333143965709) (lf 3514795) (lf 104464342827040) (lf 42333143965709)) (node (lf 130304812884133) (lf 1144046255673950320) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071971074416656526) (lf 8855401027962940342330) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303419363537) (lf 7674584203072756809742) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 83417800140907063963435012) (lf 98965106622492) (lf 140750240399398) (lf 83417800140907063963435012)) (node (lf 3959840787) (lf 963883575726948380) (lf 3959840787) (lf 3959840787)) (node (lf 118211661586583) (lf 792710508485935116) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798361) (lf 1153009475469443092) (lf 16577798361) (lf 16577798361))) (node (node (lf 52229017165851) (lf 927836090164428844) (lf 114361961513040) (lf 52229017165851)) (node (lf 103916399665325) (lf 9371873817837565493278) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162274341) (lf 5903624713299868942348) (lf 59930162274341) (lf 59930162274341)) (node (lf 3514795) (lf 6493974572352735019030) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3522875) (lf 120959030493210) (lf 581639)) (node (lf 11879653543) (lf 131950321729612) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 9298122879135705120814) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 882782499087351820) (lf 7584194661) (lf 7584194661))) (node (node (lf 96217938927759) (lf 3309929) (lf 1044923081460269088) (lf 96217938927759)) (node (lf 11142328842871013425166) (lf 1080950779503951900) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14027448465) (lf 1144027563506122828) (lf 14027448465) (lf 14027448465)) (node (lf 958515) (lf 882809990099271694) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 126450682527751) (lf 990895283926433840) (lf 1253401)) (node (lf 103916265447603) (lf 1135033558256893980) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564384921) (lf 103364160151574) (lf 14564384921) (lf 14564384921)) (node (lf 1108019664322756792) (lf 792714904586289172) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 855771900802154638) (lf 1144008872278605868) (lf 140752253845596) (lf 855771900802154638)) (node (lf 139650795946142) (lf 7600842279266732589100) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074083391570215076) (lf 8117243009348296425484) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244303) (lf 8117360108436166410262) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1106053) (lf 3375437) (lf 140753058463770) (lf 1106053)) (node (lf 3959775267) (lf 1144027563976278094) (lf 3959775267) (lf 3959775267)) (node (lf 59928820162573) (lf 1080962874132234292) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135039063399366828) (lf 7674512145478718750734) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 2214731789) (lf 3473779) (lf 1153018272636338212) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 95662612267036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6241804357) (lf 8855401038958056620110) (lf 6241804357) (lf 6241804357)) (node (lf 1859763) (lf 140747018584078) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 783713205506916382) (lf 891809489551409200) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 783713201681711134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641437727) (lf 104465416609840) (lf 52232641437727) (lf 52232641437727)) (node (lf 139104127525053) (lf 1044938477575929876) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013838499) (lf 1135002771930857477) (lf 17181425758) (lf 12013838499)) (node (lf 5167947843) (lf 1080958476085723180) (lf 5167947843) (lf 5167947843)) (node (lf 9076843046387410583718) (lf 6125039685380314759180) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244315) (lf 1153029266813255702) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 990879885126008858) (lf 548875)) (node (lf 6641602578041397330052) (lf 102263507484730) (lf 7969930297422576746566) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 9372026947921477763116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241449) (lf 7674593209172499939340) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033271307) (lf 3490135) (lf 8117396142730743578656) (lf 5033271307)) (node (lf 97318390292645) (lf 1135032459349426276) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 1026922976333365306) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718383) (lf 990869989521309710) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812127763) (lf 3539327) (lf 792724800190939174) (lf 1812127763)) (node (lf 1080961229026328744) (lf 1026922976333217820) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232641372183) (lf 9372081014206750490710) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 6051252713483388846100) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237069837) (lf 1134993975837704197) (lf 7969876246530466807864) (lf 51129237069837)) (node (lf 1531963) (lf 927828389892030494) (lf 1531963) (lf 1531963)) (node (lf 140751985574048) (lf 1022438074846249028) (lf 140751985574048) (lf 140751985574048)) (node (lf 2105599) (lf 1153042460818767892) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1089541) (lf 3473717) (lf 936849882931986458) (lf 1089541)) (node (lf 1384489) (lf 1144016568860000314) (lf 990910671586295896) (lf 1384489)) (node (lf 13490512069) (lf 1080959575597350958) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 8117396131735627300876) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 1153029267484344352) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 1144052852743716988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523156041) (lf 8855464078357723643962) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419347153) (lf 1153012773601722382) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 98966248267908) (lf 8926101532) (lf 1153042462026727462) (lf 98966248267908)) (node (lf 12550824099) (lf 1135020364117164060) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068054) (lf 936826794463068174) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17248985305) (lf 7969732111551181389844) (lf 17248985305) (lf 17248985305))) (node (node (lf 17044242358287) (lf 1026915279751708677) (lf 17181425852) (lf 17044242358287)) (node (lf 103916332548268) (lf 9298122870339612098590) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076771388835266596) (lf 846758103201513484) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 7969714098252183502870) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3440961) (lf 972891874627551258) (lf 1630343)) (node (lf 12416524453) (lf 139646903238732) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 8855473078959908634670) (lf 1695947) (lf 1695947)) (node (lf 8389501029) (lf 936825694615896076) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198697611) (lf 3457387) (lf 855775199671664676) (lf 113811198697611)) (node (lf 97318524510351) (lf 810742494416699420) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823360086160) (lf 1135024762163740748) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 811091) (lf 7674728318260832927758) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 131948911755271) (lf 882809992380973104) (lf 5972893719)) (node (lf 99517816152213) (lf 1144052852273938460) (lf 99517816152213) (lf 99517816152213)) (node (lf 14765670602) (lf 12617277466) (lf 14765670602) (lf 14765670602)) (node (lf 1040507) (lf 7674674278363839266836) (lf 1040507) (lf 1040507))) (node (node (lf 2214846489) (lf 837765197128482862) (lf 107764890976324) (lf 2214846489)) (node (lf 21475295264) (lf 9371729710346070769708) (lf 21475295264) (lf 21475295264)) (node (lf 108203214782563847118798886) (lf 747674506507796492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 828744801116946454) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3490125) (lf 6494001599448057430048) (lf 1646727)) (node (lf 12550774955) (lf 1080981567239487574) (lf 12550774955) (lf 12550774955)) (node (lf 100344827885064449117683724) (lf 8855364995867386429492) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211023) (lf 5903633721598635327502) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 3449251) (lf 1153022670682914852) (lf 5436088337)) (node (lf 1450033) (lf 1035923578652311580) (lf 1450033) (lf 1450033)) (node (lf 6241853461) (lf 9298185947122674466894) (lf 6241853461) (lf 6241853461)) (node (lf 8389566565) (lf 7969669061156398088212) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 86870344695838) (lf 936845485825196080) (lf 14564139161)) (node (lf 3422871575) (lf 9297942726354516951070) (lf 3422871575) (lf 3422871575)) (node (lf 1576329145188204574) (lf 140749300326448) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 1139544861982818492) (lf 104463537520660) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8338730055520019054755) (lf 837768495663366196) (lf 891820484667686980) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 8412643133699505373228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 855771899526119436) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440927) (lf 1153035863883120662) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 104464745021466) (lf 1335429)) (node (lf 1368103) (lf 1026922976333217797) (lf 1153042464174211142) (lf 1368103)) (node (lf 8486466157489704943750) (lf 9297969756748374245422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909421) (lf 846773496364531724) (lf 909421) (lf 909421))) (node (node (lf 9597722763) (lf 3277145) (lf 972880884343177248) (lf 9597722763)) (node (lf 103915460059277) (lf 1080990363332509798) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967751) (lf 1144016568389828666) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856913489) (lf 6493974567954688507918) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 86870344319004) (lf 8560118003799113007142) (lf 12013723795)) (node (lf 1080961228892078224) (lf 1144016568389681180) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511405016791359471638) (lf 9372026978707803340900) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023655) (lf 846764700808249364) (lf 2023655) (lf 2023655))) (node (node (lf 51129237020685) (lf 1144001175697211422) (lf 8117540271112959230008) (lf 51129237020685)) (node (lf 11585104749883086422042) (lf 1080950779504328734) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 811075) (lf 5903597691702104670220) (lf 811075) (lf 811075)) (node (lf 17249050865) (lf 720658405899059222) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 565253) (lf 3408183) (lf 114361826410522) (lf 565253)) (node (lf 7046766631) (lf 117653516156935) (lf 140752253075548) (lf 7046766631)) (node (lf 14027399365) (lf 8412643134799017001006) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 990895281510514700) (lf 1958115) (lf 1958115))) (node (node (lf 94567463469188) (lf 3408231) (lf 8117504229121800667168) (lf 94567463469188)) (node (lf 8707709976289488437388) (lf 783713199668314140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418129) (lf 9298194943326812946490) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464107210014896) (lf 7674638246268285353998) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 118207768879251) (lf 117653515763717) (lf 8117396151526836600880) (lf 118207768879251)) (node (lf 29140480991253) (lf 1080981565829988380) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 792714906532446228) (lf 1777753) (lf 1777753)) (node (lf 16443449529) (lf 1153012774004375572) (lf 16443449529) (lf 16443449529))) (node (node (lf 10551960966121102950414) (lf 1035922479140667397) (lf 140750643232836) (lf 10551960966121102950414)) (node (lf 105015911243935) (lf 9298185920734395400222) (lf 105015911243935) (lf 105015911243935)) (node (lf 134705812644005) (lf 7969660049559096819724) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 1153009475603660822) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598021) (lf 3178821) (lf 990910671452045338) (lf 598021)) (node (lf 15637881001) (lf 1026933973664432206) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921925) (lf 9372026949020989390894) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389500973) (lf 1153040261258608652) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842263877932630150) (lf 3441009) (lf 6789194542823244169252) (lf 7600842263877932630150)) (node (lf 105015240155279) (lf 963864884028997660) (lf 105015240155279) (lf 105015240155279)) (node (lf 679955) (lf 1080990361923141708) (lf 679955) (lf 679955)) (node (lf 2023669) (lf 891790797853736974) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 138546786828295) (lf 7305793455477668479024) (lf 3825475609)) (node (lf 134702591025317) (lf 7600833264370896437278) (lf 134702591025317) (lf 134702591025317)) (node (lf 1720522) (lf 936838889090973732) (lf 1720522) (lf 1720522)) (node (lf 1711436586065756268) (lf 8560117993903508357140) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805829785) (lf 1026916379263352837) (lf 114361960742992) (lf 10805829785)) (node (lf 4765294659) (lf 837764093791649836) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 104463000092684) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326229) (lf 103364160110614) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3490127) (lf 747685505382268960) (lf 1646725)) (node (lf 11745452171) (lf 1135024762768031830) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 9298122882434240004148) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 7305586271203111387150) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 3391869) (lf 104464611262500) (lf 11879456911)) (node (lf 7583703087) (lf 837768490630152220) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262711205956) (lf 9371981930616901648462) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 7852564533) (lf 720657306387431444) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 963857187447488519) (lf 990888681353740336) (lf 32437673631771)) (node (lf 1396180759429300246) (lf 7600869293167915466782) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 14832836769) (lf 107764756799556) (lf 14832836769) (lf 14832836769)) (node (lf 1720444884832141406) (lf 8117450179329202356244) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 55528894308389) (lf 1026919680013271092) (lf 936856480941473860) (lf 55528894308389)) (node (lf 125357748953220) (lf 8412679162496524402732) (lf 125357748953220) (lf 125357748953220)) (node (lf 108807456308923179341512744) (lf 8117288045344570212364) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244321) (lf 1153042460952985622) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 103365904564250) (lf 1597575)) (node (lf 127004935774371) (lf 1080966174076698682) (lf 8560262142076933308496) (lf 127004935774371)) (node (lf 5973286983) (lf 7896044228741662457902) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 7969786150348663422988) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3244383) (lf 140750106132512) (lf 13624270987)) (node (lf 103915728511117) (lf 1135039055815114757) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405532684431) (lf 8855364999165921312826) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225344864161882050265136) (lf 8117288046444081840142) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1946329107) (lf 94567060045852) (lf 140750106181670) (lf 1946329107)) (node (lf 483379) (lf 126450682920988) (lf 483379) (lf 483379)) (node (lf 119311441748119) (lf 9372081023002843512934) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 7969714097152671875092) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164982626875768844) (lf 837764097616855084) (lf 1153042463234687032) (lf 10478164982626875768844)) (node (lf 104466222637234) (lf 8412643126002923978782) (lf 104466222637234) (lf 104466222637234)) (node (lf 1859779) (lf 639588119208902668) (lf 1859779) (lf 1859779)) (node (lf 3260675) (lf 990874387567820822) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1613957) (lf 3359035) (lf 17181409306) (lf 1613957)) (node (lf 3825606697) (lf 125351037075463) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 9371873826633658515502) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 990896381022142476) (lf 1859755) (lf 1859755))) (node (node (lf 81604190059559036492267526) (lf 3539303) (lf 8560262115688654241824) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 927828389891653660) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716465226405969936) (lf 9372080998813587701818) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9445818463007429755056) (lf 828740403070435342) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7895918115861830975622) (lf 125353251864604) (lf 882808892869345328) (lf 7895918115861830975622)) (node (lf 11363716797751741530132) (lf 1080989262411497500) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564384969) (lf 1022438071625023508) (lf 14564384969) (lf 14564384969)) (node (lf 15638143161) (lf 7305703368091958116372) (lf 15638143161) (lf 15638143161))) (node (node (lf 105014031999119) (lf 1080958476085460999) (lf 990910677894529112) (lf 105014031999119)) (node (lf 105015844126878) (lf 9371981904228622581790) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074085041039229124) (lf 1153002877862707212) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260685) (lf 747680007824130070) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335897) (lf 3227975) (lf 120952588042266) (lf 335897)) (node (lf 3959791659) (lf 1135020364117164037) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688525) (lf 8855274923874838855732) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177901) (lf 1153049057351761932) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140973581) (lf 3539313) (lf 7674638258362913259556) (lf 1140973581)) (node (lf 105015105872015) (lf 1135001672419213340) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 1144046255204073548) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 972855591146553358) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 139646432673799) (lf 882802290296651824) (lf 10805780631)) (node (lf 6936804533563976614036) (lf 9297933719155262193694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389369885) (lf 936839988602601510) (lf 8389369885) (lf 8389369885)) (node (lf 1711436585663037532) (lf 936852086518841364) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2617548835) (lf 1035923580733145134) (lf 120959030509660) (lf 2617548835)) (node (lf 13624729795) (lf 9297996777246626889772) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 76972122390540) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277079) (lf 990896381693231126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384601) (lf 3260753) (lf 7969786161343779700768) (lf 1384601)) (node (lf 1417261) (lf 1144031961552699399) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 8855473082258443518004) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 1153003977508569102) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 3506557) (lf 8117450188125295378468) (lf 14026940557)) (node (lf 7583703057) (lf 1026919677798285340) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262308438036) (lf 8855464093750886432854) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2007221) (lf 103364025335828) (lf 2007221) (lf 2007221))) (node (node (lf 85231410240267290920763402) (lf 1026907583170199559) (lf 104466222612536) (lf 85231410240267290920763402)) (node (lf 3825639465) (lf 837756397210255390) (lf 3825639465) (lf 3825639465)) (node (lf 17248755921) (lf 120958896332892) (lf 17248755921) (lf 17248755921)) (node (lf 141304358887615) (lf 8117504222524730900500) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414891845003001860) (lf 1080962875541815348) (lf 972885277960503364) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 9371909854331165917228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 6493992581253686394892) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195173) (lf 738678302235164698) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 104464342319130) (lf 90119)) (node (lf 99517413531813) (lf 1144013269854748679) (lf 1153042464039993412) (lf 99517413531813)) (node (lf 127007486189767) (lf 9298194935630231552044) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145189) (lf 1153011673955860492) (lf 16175145189) (lf 16175145189))) (node (node (lf 1006739467) (lf 3490133) (lf 855785095008026656) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 1080989263820882020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232104501263) (lf 9372080995515052818484) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911055) (lf 104463134310414) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 3441023) (lf 6789194543922755797030) (lf 1204243)) (node (lf 132503030833321) (lf 102259682131996) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 9371981935014948159574) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 81370168901652) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129505521691) (lf 1080950780913909790) (lf 990896383974932536) (lf 51129505521691)) (node (lf 12416622761) (lf 8855274911780210950174) (lf 12416622761) (lf 12416622761)) (node (lf 120960776274080) (lf 17181409403) (lf 120960776274080) (lf 120960776274080)) (node (lf 140204243271870) (lf 8560262109091584475156) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597587) (lf 3375413) (lf 140749299908634) (lf 1597587)) (node (lf 1035920284480454790) (lf 1135009369000722439) (lf 1044949469739335760) (lf 1035920284480454790)) (node (lf 5973352521) (lf 9371783754641110941742) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 855785093665849356) (lf 811051) (lf 811051))) (node (node (lf 42334217805837) (lf 3375461) (lf 1044939577892864032) (lf 42334217805837)) (node (lf 130303739076749) (lf 1144046255204073479) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416623758) (lf 9298122885732774887482) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507191877809) (lf 1153011674090078222) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83572884127876) (lf 102263507337244) (lf 1153029267886997542) (lf 83572884127876)) (node (lf 12550840499) (lf 1026933971449659420) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 103363489062924) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577798329) (lf 6493992585651732906004) (lf 16577798329) (lf 16577798329))) (node (node (lf 18144022421519) (lf 963864884028997637) (lf 118760008024152) (lf 18144022421519)) (node (lf 139100906021045) (lf 8412679154799943008286) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 6124985642184786214924) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 6789122477532624715798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3350935) (lf 12751454234) (lf 1171591)) (node (lf 12416524455) (lf 131948912148487) (lf 12416524455) (lf 12416524455)) (node (lf 5167996995) (lf 9371909855430677545006) (lf 5167996995) (lf 5167996995)) (node (lf 8389533805) (lf 1153029266142167052) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124972175) (lf 3342697) (lf 140748226543648) (lf 113810124972175)) (node (lf 11142328842320922066958) (lf 1134993975837704220) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132505178595473) (lf 1026938369496236108) (lf 132505178595473) (lf 132505178595473)) (node (lf 974947) (lf 104463134867470) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 126452897726492) (lf 103365904941104) (lf 1677910037)) (node (lf 101716973740197) (lf 1144040757645852700) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777865) (lf 82470016630806) (lf 1777865) (lf 1777865)) (node (lf 1153056760108089528) (lf 1153018271562596372) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 104464276177038) (lf 1144008871808172039) (lf 17181409374) (lf 104464276177038)) (node (lf 3825606689) (lf 8412499018511429255212) (lf 3825606689) (lf 3825606689)) (node (lf 1892455) (lf 675616916227932172) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 792716004097916950) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187975) (lf 3391821) (lf 8117306070738196004896) (lf 1187975)) (node (lf 3959775243) (lf 1035945570965700694) (lf 3959775243) (lf 3959775243)) (node (lf 51132458639373) (lf 1135006070465986612) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 666610816484802574) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 3506547) (lf 7231952429390097743908) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 927837185984806940) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6241804309) (lf 9298122896727891165262) (lf 6241804309) (lf 6241804309)) (node (lf 1728691) (lf 1153049057485979662) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 783713205641134110) (lf 1153030368069730352) (lf 14563877013)) (node (lf 9002857885867424645268) (lf 7600842271570151194654) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364418591) (lf 936845486160740400) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153060609204256988) (lf 140750106034196) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 11476983971) (lf 1135002772535476270) (lf 140753059168360) (lf 11476983971)) (node (lf 5167980613) (lf 1135001672419475500) (lf 5167980613) (lf 5167980613)) (node (lf 9076870067985174806694) (lf 6493974566855176880140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277083) (lf 7674737329858134196246) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 87967238717466) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 102259682131975) (lf 936857580453101638) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 9372080991117006307372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145161) (lf 8117315066942334484492) (lf 16175145161) (lf 16175145161))) (node (node (lf 1812062219) (lf 3539287) (lf 1153022670414479392) (lf 1812062219)) (node (lf 103915728511147) (lf 1144039658604183652) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644899552838074382) (lf 1035930175722324026) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 78071634018318) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 131950321729543) (lf 8560081975002093977638) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 1035930175722176540) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65427317907479) (lf 9298194966416557129828) (lf 65427317907479) (lf 65427317907479)) (node (lf 974951) (lf 6125039689778361270292) (lf 974951) (lf 974951))) (node (node (lf 18143888187405) (lf 1134993976442454046) (lf 8117450199120411656248) (lf 18143888187405)) (node (lf 1414197357163462698) (lf 963857187447865374) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1153042465383121056) (lf 140752723673156) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 17249067249) (lf 1044916484390502420) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 106501) (lf 3506485) (lf 990893079265738778) (lf 106501)) (node (lf 2751782949) (lf 1144016568389681159) (lf 8560280160873489334360) (lf 2751782949)) (node (lf 14027399367) (lf 1135002771931103278) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 1153022669072302092) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017453136398098436) (lf 3506533) (lf 891800693458386976) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 1144052852273938439) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 9298185936127558189114) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057660081) (lf 846773496498749454) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 113254932381701) (lf 140748629196838) (lf 1237015)) (node (lf 12550824083) (lf 1144027563506122780) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 140752723230734) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248985273) (lf 8560027921910960783380) (lf 17248985273) (lf 17248985273))) (node (node (lf 52228882915351) (lf 1026915281966759980) (lf 972885284268736580) (lf 52228882915351)) (node (lf 138551150198964) (lf 9371909846634584522782) (lf 138551150198964) (lf 138551150198964)) (node (lf 130307766132933) (lf 855765302456254476) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227913) (lf 8117288050842128351254) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204807) (lf 3473729) (lf 990906273405468698) (lf 204807)) (node (lf 15637749925) (lf 139647037456460) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 9298194936729743179822) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 1153035863212032012) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198828687) (lf 3285391) (lf 7674593222366639472676) (lf 113811198828687)) (node (lf 105015240155303) (lf 837764092583575580) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1144031961552699468) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 882783598598979598) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 131950455947292) (lf 990896383438061616) (lf 2214797333)) (node (lf 103916265447589) (lf 6420241643651337650206) (lf 103916265447589) (lf 103916265447589)) (node (lf 1802450) (lf 1022413883174158368) (lf 1802450) (lf 1802450)) (node (lf 1007675) (lf 7969822183543728963604) (lf 1007675) (lf 1007675))) (node (node (lf 2214830105) (lf 95666437718062) (lf 140750643249220) (lf 2214830105)) (node (lf 21475229728) (lf 8412526040109193527340) (lf 21475229728) (lf 21475229728)) (node (lf 108203214782563297027211302) (lf 792710503452590092) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227925) (lf 104466222333974) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187973) (lf 3539277) (lf 6789149504627947126816) (lf 1187973)) (node (lf 11611234443) (lf 1080981565829988359) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 9298086853637220974644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 6493929531958414721038) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219409) (lf 3187075) (lf 104466222448676) (lf 5436219409)) (node (lf 26941189365801) (lf 1080959575597105180) (lf 26941189365801) (lf 26941189365801)) (node (lf 5973254165) (lf 9371972923417646891086) (lf 5973254165) (lf 5973254165)) (node (lf 1024117) (lf 8117243013746342936596) (lf 1024117) (lf 1024117))) (node (node (lf 7969822190145161576596) (lf 86866519113735) (lf 8560226095687728234544) (lf 7969822190145161576596)) (node (lf 1396146674166186006) (lf 9371729702649489375262) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 12913288357382309134366) (lf 140749300523056) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 2089087) (lf 140750240251924) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 98964972601396) (lf 1153030369411907652) (lf 1351717)) (node (lf 109964384813188) (lf 8855364991469339918380) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454243881) (lf 7231844329804901122060) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490079) (lf 972859989193064470) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 990883183660941338) (lf 1597573)) (node (lf 6912548903) (lf 1026922978548154426) (lf 140750776680518) (lf 6912548903)) (node (lf 1646665) (lf 9371756733043346669614) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 7231916387398939181068) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3293529) (lf 990895282852692000) (lf 11476770955)) (node (lf 103915728511141) (lf 1135033558256893957) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 7896134307331279798330) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 846764700405596174) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 86863432089607) (lf 1153022670817132582) (lf 14161207443)) (node (lf 1466419) (lf 113254932774940) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 9372081021903331885156) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023639) (lf 855771900062990356) (lf 2023639) (lf 2023639))) (node (node (lf 10478164982626875818004) (lf 1144001175831429150) (lf 972878680890736696) (lf 10478164982626875818004)) (node (lf 105016045559987) (lf 1134993975838081054) (lf 105016045559987) (lf 105016045559987)) (node (lf 811043) (lf 6493893502061884063756) (lf 811043) (lf 811043)) (node (lf 2105585) (lf 792716001010728982) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1155205) (lf 3424567) (lf 118759872987162) (lf 1155205)) (node (lf 3288670245) (lf 117656804573260) (lf 1153049062720471132) (lf 3288670245)) (node (lf 14564270277) (lf 8486430111093989425198) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 140750105968652) (lf 1958091) (lf 1958091))) (node (node (lf 94567664820356) (lf 3424615) (lf 936836689732173856) (lf 94567664820356)) (node (lf 1433647) (lf 810734797835190300) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 9371981919621785370682) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8892402629997261095088) (lf 792711606051405838) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118208171548823) (lf 117656670355484) (lf 8560118009296671146032) (lf 118208171548823)) (node (lf 31339638464533) (lf 1135024762163740700) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401673) (lf 103364025933844) (lf 5973401673) (lf 5973401673)) (node (lf 17248887001) (lf 6789194534027151147028) (lf 17248887001) (lf 17248887001))) (node (node (lf 88521357582479) (lf 1035922481221517356) (lf 108864268386374) (lf 88521357582479)) (node (lf 140200551866543) (lf 9371972897029367824414) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108474179749) (lf 8117234002149041668108) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178765) (lf 846766899965755414) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204817) (lf 3195205) (lf 118753564753946) (lf 204817)) (node (lf 1400875) (lf 1035941170838618117) (lf 1400875) (lf 1400875)) (node (lf 51132727140427) (lf 9372080992216517935150) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315497005) (lf 990868890144440332) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574581174406) (lf 3457393) (lf 846773497975144484) (lf 7600842271574581174406)) (node (lf 131404458762415) (lf 1026915279751708700) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761491) (lf 1135033558256894028) (lf 1761491) (lf 1761491)) (node (lf 2007267) (lf 1153030365788028942) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 138547525812252) (lf 7674728336952530599984) (lf 5972959257)) (node (lf 134702591025301) (lf 7895981169550786134046) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 140752723410980) (lf 1810525) (lf 1810525)) (node (lf 1711436586065756252) (lf 1153022669609173012) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10805829777) (lf 1026916381478387758) (lf 140751448555600) (lf 10805829777)) (node (lf 13356277955) (lf 7600896322462261133356) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 936825693675929612) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162391) (lf 140750106050582) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3178833) (lf 1153012774809681952) (lf 1253521)) (node (lf 12550758563) (lf 1135024762902249558) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784587) (lf 9371909858729212428340) (lf 52232238784587) (lf 52232238784587)) (node (lf 8523735119) (lf 7969669057857863204878) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 3416479) (lf 140750240383012) (lf 14026940559)) (node (lf 3288702993) (lf 98961147199516) (lf 3288702993) (lf 3288702993)) (node (lf 12544200349672228290580) (lf 9298239990318203011150) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 958517) (lf 747678904554307604) (lf 958517) (lf 958517))) (node (node (lf 32437539397643) (lf 963857190736281630) (lf 1153042462697816112) (lf 32437539397643)) (node (lf 1396180759026647062) (lf 8855247890182446678046) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 17248788689) (lf 108864268427334) (lf 17248788689) (lf 17248788689)) (node (lf 1720444884832075870) (lf 1153029266679037972) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 55528894341157) (lf 1026919677798285319) (lf 8560226106682844512324) (lf 55528894341157)) (node (lf 1630279) (lf 8486466138791496826924) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 720652912501719052) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277089) (lf 1044917583902130198) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 936845484885409818) (lf 1204363)) (node (lf 127005338443943) (lf 1080966172666970119) (lf 1153040265822011472) (lf 127005338443943)) (node (lf 7047028807) (lf 8412553062806469427246) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 8117360102938608271372) (lf 909411) (lf 909411))) (node (node (lf 909820592747806859) (lf 3277151) (lf 936853186835775520) (lf 909820592747806859)) (node (lf 130304812916909) (lf 1135039056419192944) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071971074416656582) (lf 9298086856935755857978) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510795824) (lf 720654012013346830) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1946361877) (lf 95666437472284) (lf 882809991709884454) (lf 1946361877)) (node (lf 417827) (lf 131948912148508) (lf 417827) (lf 417827)) (node (lf 135804250415303) (lf 9372081028500401651824) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001705) (lf 8117288049742616723476) (lf 17249001705) (lf 17249001705))) (node (node (lf 1302559) (lf 94563100622853) (lf 140749837156408) (lf 1302559)) (node (lf 104466222637226) (lf 8486430102297896402974) (lf 104466222637226) (lf 104466222637226)) (node (lf 1859747) (lf 1152999579327774732) (lf 1859747) (lf 1859747)) (node (lf 3293443) (lf 82469680529430) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122887) (lf 3391803) (lf 107764890763290) (lf 122887)) (node (lf 7046832169) (lf 126450682920965) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 8412679163596036030510) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 104463000649740) (lf 1663147) (lf 1663147))) (node (node (lf 81605370651179753903570950) (lf 3178857) (lf 1153040262600785952) (lf 81605370651179753903570950)) (node (lf 11142049619144025096206) (lf 963857187447488540) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14027448521) (lf 963883575726948428) (lf 14027448521) (lf 14027448521)) (node (lf 974965) (lf 1153022669206519822) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 125353386082332) (lf 891816092124102704) (lf 963853893275631750)) (node (lf 93091568007182266614972436) (lf 1135032458745249820) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1777879) (lf 990873290137108500) (lf 1777879) (lf 1777879)) (node (lf 1153056760913527000) (lf 7674638249566820237332) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 87971601760398) (lf 1135001672419213317) (lf 118759873036376) (lf 87971601760398)) (node (lf 139650796044462) (lf 9298239963929923944478) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229092) (lf 5903633720499123699724) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326221) (lf 846773497035620374) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598041) (lf 3260743) (lf 140752253059098) (lf 598041)) (node (lf 3020251147) (lf 1135020364721520718) (lf 3020251147) (lf 3020251147)) (node (lf 51132727140421) (lf 9297996781644673400884) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484325) (lf 5534689832924518449166) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 3359091) (lf 7969786163542802956324) (lf 2214731791)) (node (lf 131404458745999) (lf 1144008871808172060) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728659) (lf 1144052852273938508) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 1153040261392826382) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 139647037456412) (lf 1153029268558086192) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 9371720695450234617886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718491165) (lf 140752723427366) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653533) (lf 972880883537870868) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3422855203) (lf 1080959577006932014) (lf 1044956072580546652) (lf 3422855203)) (node (lf 14161600707) (lf 9371783753541599313964) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 1044912086343434252) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326231) (lf 104463671738390) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646745) (lf 3342673) (lf 8117360113933724549152) (lf 1646745)) (node (lf 26941055082509) (lf 1144031962157006934) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 9298194940028278063156) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114734831) (lf 720654007852548110) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 3539325) (lf 7674737337554715590692) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 1035926877187244060) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308438262711091220) (lf 9298185951520720978006) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16980549861) (lf 104463536963604) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404098780955983101962) (lf 1026907585519583262) (lf 936852088934760504) (lf 10404098780955983101962)) (node (lf 3825639449) (lf 7600896314765679738910) (lf 3825639449) (lf 3825639449)) (node (lf 14564335777) (lf 12617277534) (lf 14564335777) (lf 14564335777)) (node (lf 140754603131118) (lf 936830092662407188) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 88255274414894044227608580) (lf 1135006070465789957) (lf 8560262135479863541828) (lf 88255274414894044227608580)) (node (lf 98531217821732469624815622) (lf 8486529189186280128556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 7231862344203410636812) (lf 15638257893) (lf 15638257893)) (node (lf 3227941) (lf 747685501624123418) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p39267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fc410c85ce90e319dc3a686b30956292c22293ef091221c443a88ed114a222448593f30e7e1c143bc53f38a6a14fc53a870925bd4fbe1fb93f10e7e177c29f93eea7e31c5438b93ef95324fb61fc8a74a7d316649f453eb916e23b443853e98df6181c2de53e791b222b29f2c6710b951ebe47587af00c51fe643f81d3108e1fe243dc4bb10f6018a9dcc063277207e29f1c8ab11da23e29f0c15f01054f7e44887d791de1f5a9eec54901054efe0b493be91c323dc47086d2a793074c9e487da8f9b23c43e653db80c602a49ecd3c30f594b3e08481328f734b3c3dc53d7882212a29eac54927a7132c04153d186e6241c9e7c8ed106d4f3647688e30da520a647b8828912723ac44953cb8fe21f0647787c0a79323ac3fa53c7a72e210a9e2c70d0a224b9c2e5487990f24f0e47887b8a78305ac9dfc0ff01054ef60808082a777018c0fd93b98ffa1eb29dbd25f106921ee3d788eb10f54ed6199838a8fff23ac3ff53b3951e2a4404153b181ee020a9d7d24907954eb60b68082a7570c0434182e6a753052c0ac8512a74f135c1ef840ca74b1b7c2a647598caa1d62994c68d26514dfe388937ea747097413281f8a74323b4444539f82da09449cec10301054e6e4298844a73320e49cbc8d911714b8e31592e310854e5617882c2a72718c4316849f0afa14aa9c8c40b0bbd4e3e480883d0d971d343b986cb071d4e3694288f2a717155436f8786a5c31d3c97053898c964bf2974c59325d14e1e38386710ee14e1607a80d2a70718ec3718552a7030bb41e7537f82620dda9bec3f90b954dee2f5869aa6f30ed41cf5377830e064477f5375814e0fac2385373920621229b8c2f1079d4c7621c8082a48b48fc1d09245065a4c729b7c7f10fc323bc3f0536d8fee1ec63d88062a47f18fc13b8279247d1ea63d48810a6d7061414353698d061ae29b3c8cd0c554d9633f877ea6c71b642a6536182623fe29afc71b0efd4d760e58131017606d29adc74b0e121dd29acc6e7065a0cbc98dd31b0aa91e863d088f4a6af12bc34f53558dda4d4e3d488f30ea94d461398640a69f09cc1db868d0f0e1b841d1534d819e1292999d33311114d2e2299281269309e41d047778cee1dda9a3c67f0f094d163a5865505e21d641e7934391ea23dc42552bd8d024af29a0c1311fbd4cfe3858774a67b0e8c373854ea6770ee43c34311a5b62072186c31100f20c3299cc6ef0a63194c3a9452b8a621b7c29553378cf24cd63a6870b0ee54cce47689068ea71d343a99331a5ea4cbe3a687070ce21dca996c5930b9d4cae329875d8dde1d72994c3b70f014c9e12482430b7d4c962cd859f044923263d488c90c55232e31582c1119623dc40f53238eb64c8631588f31206232298fc86d114a206298ec32f2637114c228802aa6330ea433182aca62f0b3c189531585f21a6a989d2ef120d4c462ce859f00554c3e38485630ee14c3647d886b91b221aa985c64b095e1114053846ea6131a6c983c8f511ee234a982c38306ea05241e85303a48e2342980c66b25ff1d343b952fd85f21a7a97dcf6f031e390297cc0cf04e60ed417352f784e60b9a97ad2db12014b963a6825925c94bce2e692f190424bbe47688b6a5db098416052eb84b20bcc160524fa49e18aa974c3f90b9d4b9e45c88d911154b96178877925ae0b02971c8d911994b8618e838ea5bf134428847718e9a1dc296ec26105ea0b0296dc90311e54b663a6877925ae0b12411c8d910454b5e41188d912114b561118689044d4b4e02582230d124aa23d8c8cf0f614b461eb840e86cf00ec12181e104210d761ae86db06cd4b3e47887f2a59b135c2a752cb8226044437452c9864e0e6a963c0390dfa04b2962c03902ca020a95bc5d908664ada961c59b0bb61902960c1e1041d4afe37e8360a57b09b432052b384d24aca95bc04b256d4aee025824701054ae61de868d0781002e0058001047207e295bc2270052104295ac16903b14ace34482e4a193432434b90b8a563166c38c86e8a55f1bf41b252ad869e0e2a955c0f903b102c601b80b08ffb23c43fe52a780964a9a954c2430096078411352a7844e005404152a58096091411452a3801a001c000806307f61eac42cc8ef10b14a860fb87a2a53f1d343858778a53b10f4041529b8dde1d3438484d125334a4c3ad929791e64a563d4883d11be0e3c31386d2a527185c30e92918da60e3c47188ed10814a3e087812a8f47156c1f586f3014e16442d688ab0f462054434928da4ba18a4238528b8d1e12a2944c4d724aa1554943c451081d4a16481883ca507111423752818dce155293fc27704f248f691e8554a4fb468c7188461234949ee1d891aca4bb195c92e52598b221bd43289258a4f30dec1e65277864e0d9293ac5990b7949ce319876ca4e31d340ba926f84ba0e4a428c90d079e1e9e3d38850a4db10dc39f526b8eb218741c7526989ae499e226854ca4cb11342aa52638de219543aa5261920a497e47b883ea4bb029c144525b86360e3a92cc1f70b59495e1f591b090ef1f044778876a4ab1134929c4d70aa949463a6867904b21dcc3158905249f23dc465524d87ae10b437d83f0a4970bc433c83cb0ee649264249247920624023d2c7a5121549162a986e70741490e0538198a483135c2a6523f8aa648f626e84df005548ee03b807d0629) (ReplayFast.packedGroup 6 0x8643b98a83120219349aa50d3a19a00f49f48065002a01cc11193f9117301940398015044622e483bc9d713ba384632686ed0a3522e63a58039007622e44fd86fd064e3cd43858363074a0de492589b6917319e401c803b0e0e4cbc48089091206236442488b920ee1bf4193836306f238440e483cca0ef27d410c90d29e6b00e401d86fd24ed3846997890911b222e43838679007200dc10c8f351c22434c83b818f127943369b9806500e6005411193f9007a4fa49f8806500e60054111803b007a27a45478a9b077e28b42c886750e1e086488f90cd04c2168c97093c70b994dce0328073002a088c9fc940103924fc440ec039007627a45028a9b0dfa0c9c33a821906ca0d8c1d28379138a096417882c107924dcc40e540180ca01cc00a822327f24fc479953ffa002492678881891bcd3cce0328073002a088c0378039006e00ec4f48a0515361bf4193821906ca0e9418589c512b60bc47048f33031e41b2865c481007a4fa4032801500e6088c9fc90cb222f445c0e49248a4b71a0426184a6a4931bc492d874b0cf21c2c1bd877324920f3288bc071066601cc1c5806500e6005411186f1222e496e4eb93fd13b9445e01c803706f6423c7ab8e2f222e063c92d53fd8c9a146a865c06500e6005411193f9007a4fa49f888bd80e20ccc039838b00ca005411189e9151e2a6c18c837b0b2219d4387821921960dc42f4883b0b9a214c45e525b8432250a7ffc26125c11d5e3a587569e1f098492d4de59ffe37940c48f0ea7f7072c01c803726614fe6300871523254e3e1478640a6a7473c10a82ed05814cc67928dfb0312404a96dc68109861ae28e7c6010cfa1ad2877c7551a874b6c9c74d39a3ce168c8e7487391b221ca471c8e31bd6062480248e38306063c6e9483fa6a620f22e7c8ff0f4e0f2a28dc74b26621d52270c51b0dd1120624086e50dae173c3008a990bd200f49f48a8d007200ec41f8d5713821c3c4668a0106c61cf42708a251a863c32270c6f30ca216443a793f7063a20f4420890311da229c47185a70da613a42708d389a871b7437180710026019495383b512a6263c09d81cb1a8614b40988a74919b07dc9fe48b783ee22da240c03d27d22a3441f8d570b9e00ec24093f91402233478683b121dd4fe64e085e927f9120641f8d5713821a0c24085cf0c022a6401e93e9151a00e401d81f714021bf44668f0d144a4fdc4228853121a4fe41b186e127f54fe64e08a2527ee20f44818849039200dc1bc83c904fe0ec47184f0d84e60c9c1d148cd907e355c240803900764a9c786883f1aae270437e8481254e28949fb884111da238c41e8903114e0c743a785cf0c022a64387803d27d22a3432885e900721cf439388cca54f01c403783b503b13ff63a78261071d378e486932e8c574e649fa44818076120487b803d27d22a342e785e9107e355c4e0848100de01cc038860100ea4a9c32886830b22378c35c862b144a4fdc41e8903114e1bcc2d44f0d87620d726f1c03d27d22a342e7883f1aae270424086510d06180454c859127f2263c01c80370076254c0e58de31e1a06247fe53fd8ca2164437a831906f616a419d88ad915a2364416483787660e6a240c83f1aae270434185cf0c022a6401e93e9151a01c40378039007601cc03a81f714021bf495384810d7220dc1b186e1064e28949fb884510a624349fe53fb8f024fea9fed36527f74cbc5564837938207dc50086fd0e1e17a42c883790e7a1c9c9fd82e30f0209cc5568a250e9a19c418e93f71086210442288d911da214c45c8837121a4f941b9877907ee04bc286852b14e94fee38789c103ee280432880390c5628943a7831d27ee20f4420890311da229c47188cd8b221bcc2d386d3099e13a427086e9068a3d7a315c06f0022019413983b505ca190424980d28903173c3008a99007a4fa4546883f1aae27040fb8a010dfa1c3c32886830bd2164401c803b0d624fec1b186e1064e28943a7825d27ee210c42288d910a622e4466890d27fa1e0455686710ef24f9431583f70886120424f8a5ea7fb355c4e08a2527ee210c46c88cd04ba1d3c34182cb0c82110c3158673089a297a9fdc73d0b194fe616583b5077619045128aad08861d3c12e93f70ce24b8a9fbc25d25c1355e01b803b060209a415748b78dea164432882f104b216a414288ab11da205241fc5cf0c022a644f386750bd200f49f48a8d0b221c3c10c85cd116a22dc45c88f711da236441f882110724fd450093f71aae27049f6c2f127d94fde4f3806f006e00ec03982ed06160b0412b826105660e9451253f586320dec1b853f38c721ae2979c8231085364633a870f04324bcc1624d8f920620726abc03700760abc12b826d25c228922e7c5cf0076355c2e7803d27d22a346c785a31b214f669ec8062a3430b3416a83a2a223018c9ec80aea1db19fc3c045cf8b9e00f49f490ed1519432e01d803d219644542d19110a32719f42f050ed8dfa2804038803b007a01cc1bd838b234243b42d191928b9f173c55693f18e264d929f7d2851091173e2e78a5f224f1a0426186b2a1a7164401d803d21a617342d19126a7db096416045cf8b9e158c53a88718e2e14fc39f45cf8cee1d3401e93e9151a1644438867d0d062a644f387070ef2242448388d911da22e444485cf0e7e14fc9f693f28b9f)) (q (ReplayFast.packedGroup 6 0x22a647b88a88f67240c3d948a5920622ca419c90310651fae48187ea801f233c0074801919e20023dec8cf0f7921f646788c28f8f233c3e3485f919e21f242ec8cf10bd202e475880a8fb723ac3ed47cf91d61f3a429c8eb10b920ee429883a9063214c418481b90a6206a446c8a51119221e452888690db229443647ef914a1fba3f4c8a50fd1231e46c93669157236446b482b91da20aa442c8ed1109228e47688aa908f211c45148c5908e231a44cc847113121fe423887e90c7211c43148a191422312412c8a110492036450880c90072284401479b91e21e6a42bc8f110ad1f8e47887e28f3323bc3cc489b91de226a403c8ef100d1b4e47486d291bf239c36947b591ca1b4a3d9c8df0da5018e3da80628f5b1ecc03147ab8f5a018a3cec7ab00c5003e3ce800e8f3f1e7c007479b8f36003a3bbc74d0eed0e3e3a7838e87231d3c1c843958e9e0e523adc74b0eb516a62c885a88b5716442d545ad8b2216b2950c657254112460268490a5e3011c97848bd8cba22f29c2c0472709464e2cd9192a74f01349d353ab84d24eaa969c24325a54b5602592d4a64f166499352d1809a4b4298cc26d26314be634792f8a61f19dc98752c184864b0295bc249256d088e0258222844b012c11242278096089a115c04b045510460268410882b013420a440f809a103a206c04d0819104e02684128453012c114420f8076083a05ac037016902ce01b80b283db167c0f6412b807204aa093c039024d035602380d481b3011c06c45e78b36179a947c039251d04f6024813c827f012409f41438092050a0a0c0490281035e02380d681a3011c06840d3808e034a05bc037016d04a601c81288277012409d412d807204b22dfc5990b7d170e2cc85c28bcb166c2f245e38b36178a2f0c59b0bc1177e2cd85de841b00ec10642138076084a108c03b04210fbe01e83ee87e700f41f943f1807a0fc21fac03d07e9498e3a592628b8316642e045c58b321712943c047250d4fa632c93e89aaf19746ab532580964c92926c03d24991e663cc800e911323b444492dea7f31c4c3bf53dd81a2026c9ebc09d0c814f1e03181250f9a1eb29c8d39105ea0be45e5539198a60bc46055373882216741ef86e89b7f36fc77481891f294d5626c84db005518f631e863b013e4c4243ad10922620dac7df47a5a13a46141e3914a8b9b19c42e647798e9a19dc24687790f4a21d2943c0f709264bc2248c491250d4bc604e80d2a54f011c02582e4a3ab16642df8741049a357a88fd11f0ac615a45d6511f9746445e2b38ce6a1df1bec303873ea1db19440fb8284a1a71c5c340859b0c024e4245ec309117943368cf83c7218d432e38387091a0941de0dd858c8b7b1bec93685bc9e673ccc1e38f79a04e06147114f339eae060c81847498e2e14b436c87428a8b04dc2a287489e1b008c22793d68e931c5c295852d085e0f7c20747478e8e1b543a44e9d889e032c04f4e618a8e4f726f1c183031e376a6c5c16102be1d0a6afc73f0e82356e0b6838a9a9f15242c64d4b8a8a14aa69ccd390322064c6dc4d399f12063c72b4d219efe399c23e8f7893033b1c8ea847d23a1240673f8d950312398247ad00d1f5e06b474e48bd8d02131c35c44c18d02183c26086b2908b0974970884510a6378a41fc5930cea1c3c10c85cc907b1d2c87747a98f5220f241bc6d90a3a1d0a40ed2f105811dce376864d0eab1d2c3aa44818b364fe2164c81d1aae1a0c240874b007a4fa441b883f117a285c4d7825d0e164b844228853121a4cbc3b98a830cee166c30087150bc2473c52a86b30bbe0b2424892c2917b120441f881d1aae20dc32686ed11ea1d2c32686ed0eaa23cc481883d007600f428d90f7117a180469c48f59aae1d2c3aa88f3120620f428d88bd0b361c5469048bd936e4fdc50c483f890220746ab883727e220fa45cc1cb1e2920fe3a5803d27d228b454789c50c9a1bb441f93f6906f22f440e8d57090200f49f48039007634c46a588370dfa0c9c1b18379120222e43a58039006e00ec4d7893d21ee3dbc720827f032a0f2c9a187589173355c3a586ed0c9a1d5447a88f7109600dc01d803d21ee390428d83cb1a7209fc45c490180760c9c37e803906c60de401e93e9076a4a9c480897b27f624f2480c74b0c9a1bb43aa851b11ea23dc42583cd07960bb48e789810396250a41bc481103a22f46988d4b007a4fa44fa864d0dda20dc38a851b13f520de240881d117a34c46a582730e9600f49f489f50dda19343aa88f3120624046ab8d4f106e01c403986db07161d04997860113f5353e99789fb0b3634826a5ca051e1a256c1da92a727f62652698c7132651205e46c8816917b2074038833300e60e2c6ab83b31179348634186010bc20b3c8e748bd807200ec8788f67066e461245cc601136d207683b881d1b161b749b283be903b41dc36e859b090200f49f48039006e22f445c881d21da0ee46ad8d4f12ca247c0e58d311a4206246a54d4f8b3622e440e83b91a9d356e038806f03b1353e0328073264a166c0378d5b1abe08644fd8981074a0c2c4db894305e2072c6a74d5b8b36356c79a821913f5207679981c9103922f683b859b090200f49f491170dba166c01e93e926ca22f283bc481007a4fa486590cd21a61dbc032801500e6088c1df93f9224a41dc33c874b0e16) (q (ReplayFast.packedGroup 6 0x7749dd821b100e1fec3ce85f103f5558eab187faab0b10f421d808100fe0e2c37e873ea9c301f4a705583862609441298746ab031eec055557f8866104aabec68d07761e12abdd28510920f3291cc69724714eee01985ed0bd64eeaabcc4d70a5155dea8381270dfa4b2aa9cc6472a7155d620f87aeaae702041895571a4f24d0cab7c6472adb1bc43aa556b8c6218fc15655698cc61c043b65567847200cc020814b0f6155962d783f0aac7201c10d55618b6e0fc2aafc1e504210d6e127802525960d6c2dac5b50421557601383eeaab7090c11155598a4204faaabc6fb0b7d555639286e8aaa71f1c44f555190061f4aaa7c087017e02acaa6d3c30f85552e086817f02661f6c3f245b38b660fc2aa4c17f0fc21edaaa3c09501e2034a365d247250a1b2aaa2c84b1092497c92386caaa871d3caa088c71086242436555418d8e1b3ca9fd2ff2a7b49841c7553b81fa02caa9cd3090eb554de18c837b067554d60d381492a5204343e287db02654c7601e931caa67109c076887aaa630efc06783c0aa5f185497f552da7c6169aa95c0e101be41eaa94c08f017d549e07680e31d293cae018803500663caaa92c2dd0789548e34084a4aa4303d416a9288aa3f200c3d645fb8f5a22842fd551d89ae14b2a8dc6ef0ea9546642387deaa2f4d54296544b8de2512aa8ac707265e4c4c474551384c20b0aa88c42d25d5543e0ee81f8aa1b0b5407a830aaa171c2ca595509864e51ae1d0946b0739541e0b3812caa0b4bd43ae55038e2204c40da847d0a31540697a8756a9ff03e405b54fd82ba0502a7dc0f301ad53e63438640a9ef20cc41354f581e202daa79c6790ee153c6415833ca9df1c041d383270ed218cc1d054ed905653ae37b94e986f60c64a73c1230679539611d87b0a9c7193ca5b54e180ee0c4aa6fc12309f95376098871129ad536e37c873ea9b3198c1d48768815b21e405654d786f60c641b9548b84b2522aa6ac6390745534e03b8126a9a307bc2d454cf8d0e1c7420585dea99b048c5a554cb83ee1bd42d454c98e56177aa63c6ef0ead53163808768a9871be43a154c184d20ac2a5fc26905cd52f61348640a97707dc19d4be58ca62f92a5cc68d076e1e1aa5bc3eb0b5952d641d86d2a84b1c0ca1254b38eb64bd43ba439b8f061e14370839aa9631c74374545f8d0e517aa57c70324e952b637d9444a9571bc4a1154a98e261e0a6c8c0bb1b21529e38a85e6a94b19e462654a38de21d6aa41c31d2905528609883f90a31527e38787111a0552760ad813aa937082c2df549984320b025f2c65517c9525e989883ea92b1c3c10c883f27334e641b854938b261c3c9e65491864e0e7299fc67b267d523e2f485e0a91b1bc43ab548b817619ec1614fdb83423f6aa44c7b311e5521e3d787c4a90b0c749bf5483863231721c8c31d072152060b08140a8ff20c4369547d848e08a21cdc639073551ee2b48776a8f30a94320547782ba04eaa3ac20b28e719842e254718d1e1902a37c4d109e951b619386e8a8d709cc1e25469920a1e843ad54678c9a1bb43ad546584da4b22a31c201055951860b48082a88b1c54a22545f8816127aa2ec6e928b70f6c1f754598e32515e342877ea8ab19543aa5333a666144aa29c5e907ee177aa22c5ff0bbe17943168689264e51141115451a5ea1d52a27c6890bbd51360f2820ca897048c27e875b2893221c47e54478cca1902a22c1e10b7d510e1eb840ca8831d549c68390a80b05d4a02543f8a8e180c39f543d83423f82a1dc1e9044550e631b8554a86f13bc7c854358cbe1bfc3b350b1a17e42c42838fb48b7b182c2de543391c22412a18c27305d5507632f941ca6471114991542f82be04eaa16c2550c2550ae128838aa8530594094542786360e42866d0cd22f14efe32793bea84b082c1af54238caa1d6aa10c3eb240d507e3cd87c2a83b1bfc93a541b8dfe197c94c54198c621d9aa0bc68d27f150562f494138a6a1d1aa08c68d26bd503e2d384f5281b221c457540b8ca61d6aa02c261280950269af863724a5501e22685610a9950163ad938d0725500e07b80d6a8031a2c9af53fb8c6e1dfa991c74b04c24c8a9f2c6f90e814f76013813aa7ab14ac29484db02754f163268752a77f0fac2d353a384c20e529bec71325b14d9e07a80d6a67f096446344a18c6e1282975c3d708214b9692788b4a5b31a2c3bf52cf8f321e72956c6f9253315843b35111805e4442949c74b253149ae3a5926aa513011c9ee454580d21512786c0191e1949be2c993c4a49713249ea4f0f8cf24b6230cc6192525378e3a6924a8b7b16642de4d918b263642481c70d26f923de33c92e491e3013494447a38cae1e8a2e6c5930b9920de36f883691df06446f148ed8e9e3c3a475c041259d23a62c993e491cf09449df48e580664e8a46cc74f24dd1d663a5875891af057c1c548cf8cde4baa461c74d267d22ce12692ac87271d3c1c945a78b22169a092c0310249172e2c985ca83f700cc0fd41fd806607f20fcc03303f10fb601a83ec815b00bc05640a9805e02a2055c02f015502be01780ae8267010409940bd807e02f205fc03f017d030601f80c08437010c10d41ff806607fa1fec04507f90ffe02283fe87f701141fd4403808a100a200c04508011dd63a68774902723dc409486791ee219a441c8f71105) (ReplayFast.packedGroup 6 0x54d606f95348daf198c36b96310f261da2b2dc85907f902be23080e9015d596601d80370565595e04480a8acab056c0878126aca70eec3c3565181ea0b54189564f8032019c059564d812a03523dcc0e501121ee2b18c6d70cc658c494c564b82c604b2b24c0dd0f611ee605487b903a5591e9428826ac8b007c0595643829204cab20c0b3003e04a2b1fc0c70949503e32783eb281d58f618486b8ac7722843d6563986f20f2a315c70f107e0864315491f923e24840415637886a0fc2b1ac30704aa1ad2b19c165025958c63b19382ac5f0934157562d900e1e72b15c301077d58a618086b4ac4f18ec3718554ac4709541c5560980fe01f430955598dfe1db2a4dc703293527de02089f71cf93b46316863305cd3b2633092749a5f0584aac49f79a5e011476b89f7249a3b424fbcec91cd2011476b89f70a4213bc76f4ec99a5e1bf49474ea787ae0fc24fbc9f71dbe011476b80431d5a4adc7539609027d3a9e697810f1cd2011476b924d09de3b424fbc0451dae010c75692b71dce34bc0b0813f021e1bf492687350df639a47688ebf06ce3a9c19b85a313ed34be0218ead008a3b5c6978ec902c21484218813f004e56642ee8410abff11342524ec9abfe3a8c0218ead008a3b5caf480431d5a011476b8d2f1d92009c0128115044e589404084109d93057409d81b91d9157fe0228ed71a5e588cb1295ff008a3b5c02195e91d59589629285270dd1588e0218ead2c46011476b81e92bd2089ab11c245048e3ae41e38ebeac431fcc3e68124abff010c75680451dae4adcaff960982be1d1aaffc13f256e00943a38247044d57be087815b027d57a62ec85dd0e7d53260f0820c95d71c54a6486e895cf1c8c39786e88d4f1abc35386408fa7012402381c68efb4d64b0c41f3abfe2bcc1098af103e62b9448f89210ca61df42ab92448efb57a457495c7123e24843ad88f3248e57bc3738321a4fe0e820f9d5ff15e6084c57895e915d21c243a6877d15de571c2688ae50ca61564573851b0eaa196432e88fb11f22bac56583b327ce22142c883eb06664f3427a85ad09fa169c1908539085607cc09285f911421f4a573d5ff15e6084c57896092bd22ba4384877d15de571c48f89210ca6156428d94b315da158c33e8ae7089a49fc3205619874649fe31f927eabff1df457793f18f1e4fc2afac3eb21f557a63be8aef2bd22b9c261962115e6084c57895ff089a2b94a2f865315da19c4afa55e9abd25884579867704262bc4b0c88f3248e588499a8af2ac431df457795d18f165742b0fc0250421576624091cf2c360914aec561d8df25362b0dc67d0c021aca8eac6fb0c0e4752b0cd5c70ead5826ae3859b0b322bb49fe8aeaac0f1f1c3f355f78cb60e9ca6246bd83ee49b235dc6bd0c5a1aea481c59312051df6afb8af32c0e0ee455a960909ae2ba409884df02861b7cb01868b0efa2b9c2b28ff8ac2f057409e56158d164ceab09c8ab26295846a2a93072629583e18c87110f6507ee11d81faac1b04c47d85609abee5824579560b82be0502b04c7130f1a50e43bf5607abee2bccb02c7130f1a1e0ab01c78d0efd580647d88ab0d3157fe38287070e122bb4574840b0a7e55e2afed45125fd57ee10095b0abeb084c57895c72be957e6205871d0a5157de385821315e219acae386472beb57a4af9c75b2be356ac47955efa61e499457355eda4a618fc1d155eba8a21dc2af4c21315e215645725437a41250dc91855e7a736243497f55e5889a127aaf1c5eb0cd24c52af0d4551595577e1098af0abbb1eec05442138df2084aaedc30d05f2452aaecc1030615575e97f8623071d575617c8284a62b192c98a55d3a50a4b822a0c1d50a821632ae8c67f26bd573e2b0876aab9b117414355cb91922042a3fc8c70f69084e2b08212a4db54dc18c947ea1f7169c234886d115d2b861fa843924d9084e3c98ae52b8e1d9c3b5862d0c86198c32f865b15962bac57783eb04260e9c57193f7063a210c42093e7279e169c2f485eb15da1c542f0873f0e82085429f837915d21c441b8421395ca2bac1f585911596571c57081f70b5a229c45893e7106243ec109853f15d213443bf8af30e121d3418c87b484271cfc10990fd88720fd287dd5c70e0a1c4c38b8af315d21d3426883190f65084e39f874306f209541a1821321fa13b487d55c7ab8e1bcc57555c98f2a4a62ae3c6ef15e2197c3758793253157162ff8744ab870fe49878563121221cc24455c18f2e196430385bf06a61d1a9f7d3ef0795236e43688daab7f0be41e555bd84ba0e3aaddc5e905da1a6aad2c2ed2b4956e632395b78aba1d72adac2f92b67072c42892feab630c9c93b835f02ca049aad7c6470eb956b645488d2ab57491c97f55a98bd6169aad3c6df0e8956960f782acab47172491b55a189ae1ba2a4dc661293550ee302943b0bcd567e08a81172aab1cc4aaa5517831a06b4aa74135804a007c09a9516ab3b4b2cac5559b827e566608b81150dd1565e04a959581e202caac9c3fb2b23218c3e454a7a94e184a3fcc0ed0ff212daac7c3290715563619682770741562e0b18126901f172410d840110c6203aac4c02f01d21e722eac5d50a3e1042ac3c6a90d4219029ddc3530251209638185c4894f218c3ef44a18942129a3fdc04500823fa217fc7ad104a0bfa0fdc0430066)))) (q (q (ReplayFast.packedGroup 6 0x14847df9721228d245e83c80ed1e7200c41ab80c7228e5ae448b971eae4301040d4971f8f625b9e3fb81d2ad933ce46ad913f0862009c2b8914507de13cc89e4d5b822e41e4b75835b22923ce401883572dce450421d8d5b1f7e058480e96af01b603dcaba8eaf0f8a5b84a948487228d356eb73914108765b2408b90792dce450400f8f391ab6063ca9d8e14ae3b452cb8bc72d0e4256626adc04506ae0d6c8a4841f2dd63ce401887b10fa2041c092833306f6356c89856e7822e41e4013971700fe01dcb6e8f39006201141ad9149083e0d5cb7580ed0f56215c00f96e6ae2f3ce4018804506b6452420f83572dd6045c83c80ed0f56215c00f97172d5e10dc89e96e787aa5b9c1f6804506ae0d6c8a4841f2dd63ce401880ed0f621f44083801f004a16842d190d704220ccc092818f2dc95c5e022835706b6452420f96eb1e7200c408b907901da1e743eb95750fea01ecb8b8fbf2e3a072ca2288eaae3b41e40e981a9228d5c660c181a103a55c5e08b90792dd63ce4b87901d2e175c2c0e94117a28e5c5c89f81171f7e01041ad91492e0e4504214816b2dd63ce401883570a1a11ecb8c8437227a0f541fd88592e371e74ac4970d81c65c32b8cc47b0a1a01041ab801b002612e40418e1501b603ccac492a31d5e1f040d99690ae2f045c7df804106b64524b839141085205acb7583570036004c21884b90106385406d80f32b123abc3e08087228e06cc23f80beae2306b40bf4117822e15d42a753d98312022407493d92dad5bae79c814702a605447df91432dd644c2b83c43b2e0d5bae6b196ea86b73ce4013835b228613bc89e956788720fba1add71106b6435c79c8d632ace567c7df5567887e041c012812f028e1cf439b9131066e04943e896c910ea1e94b8095672e0e44fc20d9140ae2b10fcb5857119e725c4483c971383064072b88cf392e22407215ad55522850aae155863305695c4600f96f0ae1f006c80e8183031241e470a815d09715ba6b3d847508fa5ba2b7dd14101d25b921adc0272df60d6ab86d6bd1c295bee79c96fb09de450ab85c1a5228d5beeb7d8fbf1ac6567ab83c16b02025abab82c7270dd15bee79c80272df65c148a156e9833e5ba2b7dc0252df60844195873d257d5b26097801b0026009406d808302da05ac43a90790446037cb6456fb825e00942ff82270e7a21d2a22c50d228d0d6eab0913c86af0d5c8988241229208e486b8233221208b40128d63288a5c1c1ad544586ae44c41199109045a00941138357226208e486b82412292009411694450bfe0842b58c16b097151161ab832b257d0d5e013944506565bec1ab8f392e1a0d94ab0913d09de1cf48a14357adf65114195822d004a358c08983572d621ba488497078bae089ab7dd707045a00948a4970b046a442438a8226a88b5c1c11680252e1a5bec8a4823b046a435c8848211288a089ab7dd70d2e0e08b401280271ac61cf48a196fb288a089c884822f21ae558489e970f09de3ce2b87c72725955bee1168025004e358c10890d7045e442411385d725963ce427796faae1b5c1c01286d50e665c2e1169149046a442411392d50bbd5c1e11680252e0e452411d90d72e161bec37e8210ae1708b40129707229208d488482270e2a358c9658f392e165bceb799142ae175c242169702ae13009cb6f5707845a00940138d630e4e1ccc39e97012596450c8848f39045e435cb82d5612e0713bc89e57018bb2089ab10d62103a55bfe2829146adfb0624b6a56fba27a5be621c83f0adef10cc20856f5841a3b2410856f38e76452ab78c1892dda3852b77c01b002610d49de56ed81f202cab75c7290e6a5662b64d6c91d5d5ba60698eaeadcf1184b72c0b31c295b8e1139108adc3068c80e56df89de5b761f7913cadb70f5cb6cc42d07dd554e071847f017e554c2b656d781d2118405556d5811202aab69c41b07f54f260a481a1279204cab68c25501055b3e123838aad9b0374230847f2a9d5b2e04380dd017d5b2616e913aad8f181c32c86b4ad8b566409e56c38f164d1ab60c43108195afe0d396bdab2e3abab5dc50d07f55ae60d2901cad6f265c4ca8082ad6b1a2c3c256b38b02452ab58c233045e44c41a990d6aaeb0114aba56af8026006c04156ad83ca0cc2b52d6a5024d5aae965812686ab0d541a386e8ad53238445a932cad4f04a4b52d2c725955a8e38b871508215a861a38210ad3f04a41a483570dd15a760d49642ad371314730569987ae544420696978d0e1782b4ac51f0e2a544204bc09701321902b49c47f035602faab0c4392ac1532612194c8ad2311f405f568f835a0af405e568d80f20204058802307dd5a2e0d69528ad130a7c186563d8cba58f225cc03701f2020a056c42101c6118404380ad09715a1e24984990c815a161dd8222ad07097436556818e160dec9d792feaad30eacab4567f87b60fcab3ec659224d0b6624d849d0c810b3616682d90c8159ee28381328517042c19b812485070a0c30e828aacf300a410854e580660534020842b29c959de01180d4aceb059c0935673844a00840685671845e07740fe566f8d521332b36c09b059a035294ec103253959ae168822500420352b34c43d0999599e01a84230f61599621a83eeacc7023c05e566186ae58cab2fc2ad056603ec059565d84a2235ab18c6e324c9) (q (ReplayFast.packedGroup 6 0x435c20885c7226201e41ab801f1ac617dc46087cd0ffa5ba49658f39066e0a2c0ff818904fa02c470a563bac7617dab6ec027018202048a496eb084a5b72b75c0c1004e020408b8501288a356c12190d7006610442e3914900820d5c3d688a10bee44f62d085a307e244f2a22c117288a44fab74c0c100fa04bc36c86db0dfa04b408c56e58fbe5bca6adc40d2d2e10423efd6ff022d16ce04387de822f16cc08b90790b06452a3fac0c101025c223efc0dd015516ce8a085b3028e052c0a68f392262450c6b196b28b67009c3fa8f390222044c2d98041018201e41ab8107003e1f7c09987d71ab50a4e1498640ad730f54b69491788f65b4a3fac031008203041ab80270fea200448b835b0f6244f421491490492093c12a910921ae44c40ee833703fa1684b7c47f58fba23ac3efc19f022e41e406085d580fa01e40ec4117a03a045c0728e15018201e4b224117820e045c9e4435b806a10843d84117818201e400f81852dc90306060810f203a3efc1ad90790342052408b91410fbe3abc04785d522861fd407e8e15030a5ae489f94452a955ae61ad90790182407408b91410baa450c3fa80fd1c2a0614b5c87df1d5e043c7df801b0026009cb7485012d361032b74c08f2d7f05240d0954a8bab5ae41ad90790fbe3abc06f8117228203040878fbf029240740d0804106ae041c01385d5227e599489e80350846599c3ce87dd0f825ba22eac35b20f21f7c75780df0182043c7df8149203a06840208357020e59ec3ee96670baa44f2b5cc35b20f21f7c75780df022e4504060810f1f7e052480e81a100820d5c083842f087610d489f9143227a59ecb3387dc8fbf045c8a080f70fbe565c70a47df8182043c7df835b20f2052480e81a101ca06143ef81d28feb006c00981670876020a3efc5d5227a00d4060810f1f7e0d6c83c814900820d5c3fa87f70f5e599c20b914302ce5aba2eac11722820ad60139664822f0d6c83c80c1021e3efc80e811302220d5c083801f004e16cc2ea8e152b2a045c00282b52292009c0608111022616cc1ad907901da043c7df901d0342009475796bf227e1f7c23e87c510a65ae41fe56bf822e00d489e80272db1045e01380c10222044c2d9835b20f203b40878fbf029240740d0804106ae041c6b1879d0f821f5c09985012d7e44fc08b8eaf2a5211d4206841500fe1c54b5241178182043c7df835b20f2052402080270222044c2d980ed06ae1e74b5f913f020e40742ea8e150036004c07881172286059cb6fc4310105045e0838357018240740878fbf06b641e40138111022616cc0a4804101da1e740d087d7022d5afe060810f1f7e041c1ad9079029240740d087d7288a04ca3efc08f2d210ad601380c10222044c2d9835b20f203b40878fbf029240740d0804106ae041c6b196bf0f3a1f5c3ef913f2cf60ad2b5fc027006a00cc89e956121ad1f7e219810706ae030480e810f1f7e0d6c83c80270222044c2d985d51c2a03b40a481a1003600943e087d702661404b80840d10ea11d4962968b01e23aba2d9c4170852106c8a485b3227d17560c28089005e03b40a481a100821e743f0817e8b67358c2108427227a16cc8a1435b8182044c088801b004e358c0b1835b22821f7cb5784b91c2a5afc2148421084e106c8a4913d228644fc2d9c5b30baa1ba2b5fd01d021e3efc0798eaf035a022401780db00820d5cb6f913f08fa5a44b5f87c5228a1ebc0a6857522855ba6a94813308ea140420656df805e043c7df8041203a044c0888357004e358c8a3847f2d161f143d7814b22625984b5186e8ad7f118ca8b56b38e521cd496547df8fbe5acc8a147df8fbe44fc216913d09d645142bd914a8fbf03040878fbf029a105c03d835b22824074083801f004a141c3ef913d08724524b5f88590fae59ec0cf81ad1d5e5ae4069847508015afe0878fbf029a105c03d804106ae007c6add5892dc91f7e0878fbf0a0e053420b807b020e007c1ea87df10b21f5cb7483fa8fbf00d40878fbf029a01041ab971a86b703040b197072dde450c89e84eb1ab503063ef970302ba03048a18f3909de44f41ad8045007e44fc757842d01e65aba1adcf390182450c013835b00f65b7a1adcf39020e007c3ef901d2e0603048a196f12dd60d6c8a4842b06ae5afc01887b10fa2049419987ab278600940598e15011202a413e820d21ae0cdc46b9130ae075afc1ad91490182450cb758f3920f25c0c80e818300620d5cb84842d227e55d43fa970aadf703f4b2256bf8fbe03048a18f39004e13bc89e96fb20f203b4b5f56fb81b6007c0ae96ef2df55b8e217849708195b863d896c9912a14eab5fd141086a5b7a431c86300c55af638a85dead73171c2e496e29ab715e48a2491781d25c323efcfbf0fbe245c8a381af20391f7e1ad91490182450cb7587df1132451c282842b0a75245e7df80c122865bac0838117adfe04ca060d6eb06b6452479c803106ae041c0128027022e41e46ad913f08625b248a080ed0852245cb87818f1f7e385402096bf0f3a1f043eb81330a02103420884750d0e5ae411182b701825af2b5cc8750e52178248bc35b22925b248a08429022e41e40768d5b227e10c4b758f3900620d5c01396b9081a11d4b908fbf02c24074b5789171d5e00fcb7094872a515c860188357228e03b4b9056b981da) (ReplayFast.packedGroup 6 0x303c17c86fb15562abc2d0913b01820ed462b97ab2f2e213c64383cb064e56c41bc955b06c2595443a579987b20fba964c3b52591407ebcc8327074e2d3468f8c0f05f2407c5e181cb079e213c4358c0f1a3e5eac62b8273181e347c5a683a31f8a0b5c91d82d52f265ebc2ab857719be4c2caff8cfaaf5f2f0c5a692cd028223d4924c55b19bd3f165e18b4d1f8a15ec8409001035e06c47d28e952caa53d49244fc597864b34686813119be156c83f94fd1f89407ebcc83a71a3e303c17c87032f5e0c3462b97ab109e0f2c1e7837907020e0c80f502180c621fc25b501f969a0744607825905f22aac55797b10ae615dcbda9787030a063c80f902520423be421396e10a0a59547cb57b58cde204440d8d8f11ba233c98a82190bd25ece68e87150e895ec66078b4d0aa2114c66f80b50ab6029c70f57af874e2ac455697ad876a1df2bd5c823102e192c12c88cf050a086468e97a983de5e9e37d85ff295a5e96b6d85c2af4701ec03f81d8af435e7c0c59000af3f3be40c38f10af3b41fc7a1818320455e6e0e5833d079a5e3e414884aaf135e3cbc48c0caf331e4c1d9563b885258eabcbc2590cde1bdc32582f906f60c641e5884f109a205c41188ab10565e1c14282c10d3e1a6c19e80e90476086421481212c755e5617a8f36a873059c0944409809a102401547878dc21b9ca1c8786af0b092cbc25793a4765e4607f81d8af1f0be41788c54af1b02041135195a32a3d44277918eaf17012402381c4a67b4cf431f8550a99b5334642578985ea2f32aacc5612ab14e16171938505d55e1e3258286af0b03d418a578383de170abc0d39726595dfe2b3935aa69b1a3c9a6577d84e60ed41d1577ba62a23244685779864e56c4107807d049a049c1b057778cba1ae2bbac37105825dce4118838a8c709aca3155bb8d120b8cadd85e0aee317a434d52c984e64b2240ec67505ea2072bb7c10f02795da62f481ef2ed15db63859247250a4bfc31192e0aed70bb435d57698c9a1bb42d4531b830a0f3a195c6e706564c6a9b5c2f126d64dc2bb3c3cd06de072409781beadd719bcb7557658a9e154426f845300555d3e10081ec903b086440e974eaec719ac17c9680aec30bc412c90ecaebf09843b9938d25c15d763aa88f3250a1c2c97086232bf94d4e9a98480aeb709a432e8640a6f70bd49bd5759a5ea230a95ec65d089a4af2babc5612c315d56010826b2cbd5d4e3a3857f0d754f4e26493d2aea355b49c688ecae9f17ac41f55bd863656f2a81c5652a055aa62c996a8a8d3191ca34574d8c8e5142b4fc1652d3d2bae2cd8aeaa8771b84a1d553382ae54ca9b9c04d26e54d762b2935cabcf1c2caf3546f8dde51bab78c6472de15bae32396eaa79304349e45553811e554ab47c08f2d1d5c660a497188f7306143dc551781ba545aae0c6fd2b8104d60388134a93b043ca4e55c38cee570aaa0c61f2a815d2e3359334ae5f1074b9753bd80924ef2145c15105155a460719690ad27038cb495699885a5a62b3dc14d2cf5358e2288d62acdf10f4b37566b81ea59aab1ac65d2c69553e06e954ea87f1c54a1f573981f65ce2b8ec24f2e39559621e9564892b10cc24a55a9874e56a22dac24f0b695a8612696a0ae030924b805749886e0fbaa87c22f2a1d4eee0b293ba920719cc48157478aba1d62a95c0e32a55549e077952697cb191c5f245cd8e0e1732475c14711d523a638388e895c707cc571573181e25cc2b36c0f52cd927de01f89f6ae8b10b4753564d81e25932a3ac70328e9510e2169442892310bc24852d383c24b4a968c42d25a14b0601d92c0abcf579c970574385ea173cab75469a8d24cd2b84c32b2e115146a289334ae834e6c47f8756ae7f072c1e6573d813202caa62c3ab29895cee30a861d2a7d4eb612893acae73092c14c8314ae6f238441a8370acc30594b305735884e03bc3ce573381fa02dab30d6612d555cc604a95470d1e0342b97c50308f60feab96c025027d5cae020814d0f5d52be10694af041d5ca6040807b0d1e5c9e3408312a7af03d406a966d27ad5c9634086b72e4718c425257218d1e128ab8ec5b704215abe093812d003e5abc10380b0ae370374043847f2d2621de43b84b6ae1f18b431c82acae1b1c5c299570b81ee035294ec253253912562e88495081d4c9e9938226ae130ca401557078052083aaadc1e12ab55c0e1eb9664a77b05749de53b7863a0ddc9db838ea6cb1e2c9b247818d1a0eec3c056ff859a5be607a9288a8df1564a3756f3888a11a2b78c2f928aa5bbe983869eadd70bd434d56e9a9460c64a4456e58db21b7c3a148378a561c5c41b8528adbb10bc20742e982c60762170c2e90c720b82b5dc66f0585586637c876aaab3197caac55a9a5921c049395445920a497c1c851498aca02ec73d8edd0a0e3b5289ec20303d944c632295a89ac713742a9480f8dce5862137c26f013d1fd676e921b08fa484a3efc17f0fc21f2a1abc42107aa11ecb5d41ffadb61282060cd6301823efc0ff971d228507fe0608fbf021e1fd479c411781a6034423a82b7101d03066b180c1028e052c0a68f3922625acc8a140c18fbe450c060872122950306b7280c1025e045c1248874822f045c28080c10102009c8a494451ab6090c86b913d022e1404b729149288a030401380811ab6090cb6e805b203a))) (q (ReplayFast.packedGroup 6 0xd0e3c983428adb01dcb2243438ada0d0a694d2cb02550d0e3c68c87169a048c66f855b06860ebcbf4831b0dee19241bd8fd527de0cf48c08bc32fd620b4413882b0aee226c4359285109a33ec1c883cd095e11140c2846e91ab11342a8456d8f2615b2437c27504e200aa2b6c3430f1a5fa466f8b4d0ada303c12e82f92f76213e408928527ed15b61a1878d2fd22ac455688d50ada15cc2bb884f1a2e5f04a3a802300520f6491e484f99be2d342ad86fd0de60fac437884f277e34a445386232ba5213e66f86490bd217ac68e87150d1217843a2822106f20f2c6c6884f19f621ac855c4af2de536365588aad0d1e113425280cd247921be17e82fb19be0fac3798b4d0ab619243a7831d10de4efc45388af250a21b41c892e102ea18a45e1889b2f3a11a244dc44d269921be66f83eb0de616445a68aab155e17a434b85eb0be234742cd87150d121d142f085df06f2598410a96db1ee247c408f84e32dc21c44b9b456d8f1a15b4437826919be2d342ad86490b420fac6b183f31b1a456c8d8829f2fbe33ec33684af088a1a7c46d84688adb1e342b6886f9a2e358cbe0456d8f1a337c5a6855b0b42358c1f9878d0de6164432483432fd215b431486212f6515b61f5878d06865fa48e583c12406067cbf691fb0de60bec3248aab155e21bc9df9205115e1ce4436918f08d20e0c2579735113615b2437d1cb063a19242f486970bd611a48f98d1d10d221bc2c187150d124f3c3d390ab0bc20f1c10a82dd2ecd5fb62be873723e61a5c90257b3863a1d3c97088431082231c22192410a9a34342678711279923561a1878d2fd2337c32486fd18ae0bd433797ed0ae65fbcbd98d17293617a42ff869b1a3a2354977883eaf6734a42f485eb2f655fbe1bc831d27dd5fb666f8b4d0ab6358cbe083f31a2e0fac1df91ca9a531bcc3248d29277d5fae3c98c56afd31e4c65e439384c20e4abf3c0c502095f961f58d1691bf221c46f57e38b2619cc46357e1a7920f32becc66d2fb15f7e34797dd889a1902bedc817050d45168a2979f1c695f662578698a3034604b198f60afaf044c2a757d5acaa0702a47c66f104622ac467948f26295f4e38693ccafa3208c45582c10d36523e10a948ea7df098417a93ef071d1e7e401879eae9f17a4a4d519586525d3a8c6c6850e3217827a5d18d1e964652ba7c26b2e9d5f3e13497a18b321984a3a97a12f815f3617c83ceaaf7072cabd8390af9709c411081ecaf9300ec01b82aa803b51d4be0803d003a5f1e011802908a248f2be2c4590d3d559e41295670b7d5f0e1ed9566af8351d4ab3949aaf7f19243228cd286871e5c1a155ad8b2656b2bdec1cb079d5eee0538657050d5ee603e807706155ede2228470af6b3d8471a818f212d3e968409001035e3e92bd8c657118d5ebe128830a86871e341a1579b832a425a8c6d19509da13cc8c64fd58dee048cbcd4ec1977e0bd45b64e719d823f540d58e709d8306a40d38ec09e973d2c2758f4ea0db0dac83657ab84da0c9c1d283a0a8cb0e94a3253578cda4d5a69dd27f1a755e5e2a785510dce18fc1d0538b874618e431f938aaf2b1b7c2aa4d3f977608645b643619e86408c0c48e1e86870d843c983431a7d5de62c9870f2b5b0864b9b4d3f95622ab41368d3ba6b20e821a1cd3b0aee15ec1b087930aae2d341d28c871a3e2ac45568cdf26b20d0c096812b2c6601dc012801f016648f42268cfb095e0dec8168e2b030a42221a1c3a5190e0dec13683a3169a0e9464381231a7e1cbc39c8343109a0f2c1e682f50396315c1da8bc286871bdc442882b067a0d0c36881ef09fa0f8c1f585c31a2d34fe5a68f131df6072c0c28bc31b565df414e979518ad34ee1b08793074a2d3464381230dee337c2ad95ad1a76592c096812b2c6601dc00f80b306f634f6817908d030a38b269dcb4d1a3e2aac5578d3d1a7634fc1bd83191ea20cf4391872f0e721cec413882b0dd23e2c7c1884d099e10ac1e583cd0f660bf417d81cf0e225b82af1d4e12f2156b61cb832f02563daaac6c5612ad1534604b80b29f8b13cc7aa4d29ab5a1a6a40ec7b3114d0d863c9881d1a52321c193836104e60e821b0c7931a52321c37e881d181e347c17c8361061a0304ac697789a531e4c6078d1f05f20d8468b86f32f2d20763c98c0f1a3e0d8468b86f307662074186923b04e62d3437e832705f21914bbe83a317860b5c16781cb079e213c9f388ab2bc634742cd87150bc25a942f4873929a20d8a40ec7931a3e0ecc1938c0f05f2207462b8fc5169920761b087931a3e303c6948d1707661bf412c881d1a3a166c38a946d0aee0be42cd8d1f1562345c5568cdf0cca59fc2a5927f07d619048ab86872f3b12bc67d4d298f260d8468f979d061a09cc5a68c0f1a2e337c33283eb014e156cbcf8d291c8638f41f982d72f430f64320579f81f602dabcecc0f05f25e727e2d77d1786072c7e2579d969a303c68b8cdf07d6029c2ad8e1f22b602d401183f2af2f07dc1bd95372f1f5e3c1e555b187b20fca939d27307415566bce979f03225e8280fc66f0d3522e62ff88758e2a17821b0d01f2ab2347c1b08599169a0c34139923b07420e7c3708327076a5a946438bc32f26048c45c4361981e0be41b088751785450e102802a90eb2d340e580c120f216042bd958b228645142768f3886c3) (q (ReplayFast.packedGroup 6 0x5f045db417980160d0c37786470f1a05e418e944102ea2c8a0bcc00b06861e340bd827d063a05e20bdc78d00160e341e083430dde191c3aa88f3250a1d441d889eb0af646ac84881a5072105e62ac86ef0c8e1d54479928511f622ac4359441071e05ec0bc81750c5209944ae89590f6e2cbc22692550aaa2ce42679804b02b05d41c858018dde1d2c2689180afdf189c367838e8f6f12bc9ab82fd0f6d5ece377874b17fa0c7497084d10e22189c9e6514f8dde31dc18e97ac93d70d0c2ac878d00160e341e086ef0c8e1d5447f87a711e64a144f582f911b20f3c8a781a124764b340a08fdc93d70d0c2ac89eaaf5b1344c0247b788d21edc237571b89665c7a3dbc3e501521e643db55a7aa6e0f2c0f7951d85da0abaa87c53f284b1c5ca8e439f87460e7c19383b2a6f30de43a2536b88525c7a8a2c6d92b4d28ae21487ae818306246fa400b86861e3437798150182002c3a886470eb623ec40b88ab11fe1e9c64a8bdf05f20f3c9ab8ca1089a2c541d880a703965eec8a28b8b04b215dc9a68c2680171e340608c9501821e3413e8a2b145e0d0c3778647302a1d6c47f87a711f220ac44288fb115621ac9f388f30e962c54a748c610dfa002c613826926d6328434797a1196216449df83eb296e17cc2f585f10bd232dc38a980119521344388946f0a721ecc29a831f0e8a07e41bc87fd079a07443d5536b8cda12bc34c96f30bd20faca4d8cb08017318413e8a2b145e1bbc323875b11fe1e9c47d88ab104621ac9f382f50cde5bacbde935707960f3c34f85e904820554bd984b329361eac3d78cb10ffa1f14a5b950f001602fc16252c9895e0c861f596f281830c8406083430dde191cc0a875b11fe1e9c47d88ab1046205c3c68b2325920f3c0e5936b149a293cbd68b98a6d70c341e7864718622fa433796eb04b21a7c161936b050e4094214971aa5930be45f4432181820d0c3778647302a1d6c47c882b0f1a2c8cbd594e918d10306c0a832106861bbc323875b11fe1e9c47c882b0ea21e34060827325920f3ca1283b328ba072c9bc9826a8bb608458254258686191c377875b11f622ac9ab88ff0f4e1e341e58379079e09cc3a886fd064e5df4a128b2f03962e92a12c68f089a49542aa85510dbe1b8c26e85730aee1d14bef849f2dee17fc33252c986861bbc3c680c104e60adc3a886470eb623fc3d388f9105623ec43582f905f60bf44e189c5138e272456f94e917a61bf4193977d074660740e5973f06f20e0c4f585730af615dc9648bf30d1e1134aff855505ba033436f86e3247a1d14bef81ed26db16c433252c9895e5bccbce90b307ce1594b7049eb8aa2153c966844d09be050c5fe89eb17e503063a886470eb623fc3d388fb115621acbc4830d079e0724bd992c9076644ec060934b078a04ac05a819f1e72407447198212c414b26323875b11f621ac45588ff0f4e0f3cbd983cb06f2205c37e8327259250945e697bb2616188c61e93150bd24db2a12c6470cde5bac34f85e9095e4db4bf78bf2a6db113493298290aa14b260aa895b12be2b7c4ac8af324fe0e0433783a32de20f14259819f26d927ae09885651fe50c861a186ef0c8e60543ad88ff0f4e23e441588fb27ce1e3419089eb07960f3c1bc81c928ba072c9649827076a5e2c3be94e914094b2637e8327074a0d7ca1292c903de52dc5db545d86f65eac58249eb86861e34c0a83210c8e1bbc3ad88fb27ce27acbd588f9105622ac43594e904da281450493590746517463d85990df61984bef8c710cda12bc34c96f30bd20f8c93a545da77e0fac2f585e90d2e11a464096f308861c5434485e118e2154416e85772bfd27ae37786470eb623ec9f397ab05fa09f447c93cf105621ac4ad895f160a0deca9b9571063207bc19e814f26b25df456489eb1682166437d86610b7e171438f860b28b927ae15b93bf07d617ac2f4869703f62d1cb79937f0e2a1a242ef8b2f08162ce2190d81506861bbc323875b11f220ac3c6982515e627ac4f494e9182e0c9c1d28320b04b0d0c37786470eb623fc3d388f9105623ec455886b0f1a0bd433796eb07960f3c34f85e906f20904bd984b3095e6094bd594e918e2113493285510db260a636f85730e89609ea748b7ab04b05544ac936d06f6067c58283c528c9608e21484b6b0432b7c1bd95beb03b2f34c0e8bd2b03f0c9cbbe581d864e5df45af581b82aa5c7ac0cc043007e0b129b6c1d312ba4db2c0bc6db0dc21d12c0ac3430f1a604e2ac855d164560469c69454b01f1114463580d835a3b82991c6530cf64c8a8fdd52902aa47eac05c37b29cd60269df83eb08e211a40c298078d2e0f3ac02c71125254c6e12e82f911b24c6cbc3580387ca4b3ac00c4d724d215ccafc57ff809601342f357fd8c7e0ababfdc2f50cde0e4ca8981a3079d5fe634f8479118d5fde0f781ecafeb020411257f396b60bc45b557f187ee4cb2a5cc6df29715fbe12c97baafdb0864467487990f212dabf5c1e104495fa662d949b19315f4e17a97bcab7f51549a195beac5b0dcc1ba831f008658b410d57b3896a039434f862108dd5e76bce857b0aee42dabced2210b064302bb3c0bf2796074ab9ac10b02495886085814f2c413636018803509f90d0e3cb878d06863632ae9c6f31a2d47ee2149486a39719b434d51818b265f4a6c6c7931a3d) (ReplayFast.packedGroup 6 0x7760ee956303f9629e06782e4b14b0bb41e558a38cb61e5496d58a1af5a2412ae4c65b2b9150662a785510db25062c4fc4c30b15625633c9894b13b0c74c16589b89ce13947bb4e259c4a42140c29028b13309a417258978c6218dc35a428d851a0a6c32058958cee30eac49c55d0ab22c7ac48c66b0cee2e8218fc597063e1ecac47c6e703d962362b18b08b1170caca58588984b20bccbdd54058aba5012c43c65922871c0c8a158858dbe1dfa40ed3bf09a22072af9c2612be5620e34786d6a963166ca58588187c65bca9b1d3630ecd61de00d9876b0ff04540a155f3871e4e343ad552faa5e185c30f95f2b0fb1564a34574d8cd65d32c3dc567296561e6323875ab0ef01a4094587584a24b12c39c27f1cb105ce32c85fd02e553c6a7888f8a963135ca58587184ba579ab1ac24d2e1e58d22f1c9070ee105ce0b985e2a8a7111434c945309115e06acc814291175e04445586fa8164bd4987586d8aba51a2c35d597055d61a62ae8198b0cf057c09f54698cd651a2c32c26130b5618e3a7825d2f631114bd85861849208a2c2fd3592bd954be3a588e1279a241447c952eac8f591c1a0576b814e0fac32893e710d6205c9df84732f7617a4255976aaa7f19e4130953e85cf18fc173547f8e9a164c338947eb0bb4a14453585b8cf6111446458598aba5232c2bc63905611236255848cb0ab048cc2858538cba0abac28c8f9110a13e2a97d52f0eb5575e92392852bad613e32e82b0b09b19c4996584b8c8a231ac24c3f3088159ae122966ab08f509c041584581e6034ac21c2692fbd61062ac940ab07f56c4b3f8554a6bf490431b935eaa3354642b5583dad0620427a5c03d00723d2a8a1d427228560ee21a849ea93309641789498b073491c40847b78f6e494ac1bc1831ebd60d6b9995fe86cb00ec01c8364b06719dc2229542aedf056cbb7548b85e2522a465c5930cea08644655831a1fa0fd421a86b2b05f133c2a658278e9a609ac16d73b2eb955ee0ba957aaf5b1d3c92f97aca70719e497f486fa70621bc2a9582b8cd6191cafe58298aba1d5aaa0c8412a81609e31386d3279a4e6caa0c9072bad189e3139540b04b05d480355018cf2540497f53518d064d42c10d1c1303b46d42778f66b0131954afe575b8d065d6ac02c4330a551366296852b09b2103ac01c24506155f6e193938aaf8f0bd4a9c557380f655cabd9d34307990e161c283a2a7170ee49c5574184c25d0497057adafde2382b2fc5fd0d6d594e268861890df137426f886f0c81588621a83f4a97b20cc42445df8d0a177a36bc6630dae52f280fc2f5203d577621b83f4ab4b12ac25054b78e364d52a2ec2f50cde1a7aa13c03d007617128a1d1432acd4d56346965280171e5c0055297830658828a7c1e1055d344632a945505e20964bed88fa97a720c447f4a918d060f12527c3c7205127ae02693552c4a04624cbc25905e25eea1a1c097016905ceb6d92748017002c3c6834302e615745a5417380161e341a18173190a1bbc3ab88f910561bbca748b4a82e7002c3c68173132e0d0a30cc74b063a1c4430c92970ea9265e65d8cdd0ab21bf45528aa90332342c38b88e589ae15543dbc32b0d2b18ec3744199863a1bbcbd6417988565b820b9c3430dde002c3c68b4b0aba1d5c47c882b29d232140b8c6fd19ba1574377875711f220aca748c852f56303419388fb102e2a8c55381791782029c32986ef0aba1d5c47f87a711fa1fa447d881710d6072cb9f8199079e06741bc8383070205cc0b882f702360d8c0f7925d0c52096c23883e730050e1613683b282f30c9cbd5977d181a3154bc482592f762d2a005c3430dde191c005875511e64a140bc862925c105e6005834311ca191c377875511f220ac3c68179164631a418e980a82f30d0c3c6800b02f2239437786470eaa23cc9429813071a1d441d7874b11f61edc0cf88f910564fdc1c883850d2a265c37d859927ee604c1c68751075e1bbc18e92e13016095c8a78bd30e2e135c929950f0cc21ba422981392d5a597a4cbd4e918f51a56323875511fe1e9c47c882b160a2bcca2e8b4106f654dc13486612b4a0f2a1c2c6ef0c8e1d5447f87a711e64a1447d886b27ce60241c2869491cb002c1a186ef0c8e1d5447992852fde1e343a588fb30261bf447f87a7102e21ac9f388f911ca4c6c4cb8a9113d660245268a4f063a0caca1384cf09a215546888ccea84f524c9e68cd90e0a1c442cd86e909ae333a4f5c31d13d52a461a1878d0dfa1bbc323800b0eaa23cc94288f90b320074bd989c513921c5c26b832b0dd127ae37e86ef0e962a3c548832b13d6133c26885551a02344631d87170dd127aea4993cd1a221c14388859b0dd2135c680432b86520caa4cbc00b06861bbc323875511e64a141c848e586660d0c37786470eaa23cc94288fb12b6257c9fb8adf2f8e2c8cbe088e516811ede130866f2fde231a1c2d3bf07d61edc2388469284e1a5c1e583cf070a1ee234ac55910d64f9c32386ef0e9616449df83eb0d2923962c8855910d64f9c32386ef0e964efc1f587b70d2b11a434a88c68f6f099ca5b93bf07d617cc472847108d21ffc25a95dc82f75c24374417980161e340bc8343159215744ca89970dde191c3aa88ff0f4e23cc94288f9105623ec43593e7304e4b849fb83910c522d7cbe38b993012))))) (q (q (q (ReplayFast.packedGroup 6 0x155492984cf1886340ca4f95ac97df2cac5d0936319ee2fbc63681cb24f2212c3d094a319812fbe9b18cf71742072c1db8c392f5633045f7855f26891e1e3c3938ab2af32ec5548aa50ef9655628185071ff15d9e0c780872ecd654e05980b70cba025aaa7c47f2a9d5b7e02696deb2a30864c2588b524be3ffaca7c6630ed95dce9bf9773058d46c68d88f6109de46f2162c31923010afe1628623057d5cde18c86f706f65cda979c67525e5653633c883cb2970bc48a959498dee539aca3c1a31d8d651634584a8b2874cbc98985ccb2831afc97f593f885e1042c96c5e91205612e38692e8a71b4e34bcd417b8dfa18ec229817a8d2b1a542aa47b78dfa135c38d87b6aef713443849826a643137426f863132594a4e2c8984a8d9f03d418946cd8c965dea363c5910c9a4c843b9461b91e61d72239c6cd0d821b1c367929288d711cc30d846ab27b532c9f194e2aa7b1bb4bae483d907a64f4362953cb27b4bfc35f883cb277191c3aa52f39ffe086497982c0b273093c1075087865a09dc1d14e279c4e06148435929814e372a9b8c67926e264a442486bf2b55232e12c82f111954ba633992e8b26f1bdc0918340a947157c32994a2b26b491c980593383de538ac98c6d10d921b0cc16592f8dfa00ec01c8362b25b114c8a14b4f85f22d3abd2c7190d0a177cbd285e0b2573d7c27991aeb25351549a19370b23b1644c8e58658e9e6192c90c62d093d4bb6c9093be862319bc976803f0621649e8af85a321c9600e07a82d1300564969338b2cb24710bc2c6544987d6532ca24946eb2434f8ca65591f81de03a4143591d8ca24cfaa91c44d2a45584eb098908b2371564ba3976b11f5646612c924eb22f1b549b259158cba5c3c35c59138986226a445c88b0a314a463a6831d25216446322855907d6630ec6194cab21f19ac94f590d85e65aea188c26105ea1dcc18882c2b21717ac48158fbb1f6502a991c55f2645642608184ccb1874c3485558bf8ab262fc9df55138bd6630a976c2f50cde1d2c322859104c21dcc47d88f311fe208c45588c7250a1e9c976951328ba407c1c983cb079e08d407184790be254a40aa9486b13b1c2cc4e5907913615dc93359058d5619026a1c67904c2350cbcd59038aba1d5c9a1973eb203002c3bf54b78af6396a3c1c3b90f0532de98192fe996b23ec45596ea996701fc03e8cab8c261d1a647c6fb191d328e30386ba991f19fc389939e961f2c3c6478ca3170a32d42b08d630f2650d465583f32841328e2ad8c8e970b2e146474c9b8ace1c243b84c21886210425c2d4cb11e61fac92388f9274223ec4558559296e2e1458781cb3202326ca3d8ca3196e002cae8941119663084c7bc2f526ad328ea5b8b85194613442b2800b246a431c2bc98f6b20352dc5c294cb11e6491c92a8ca32efe32dc005937cb1ff1c5c3a2539f8cb2181cb6390ef0b7a1acc9cf8740b1fb03fc18a58fba60e5172adac66b2b6963d632998f4b1ef328c0e494b7170a53f409895031fd95b4621e96d0a96f323ca5b879331ed63e6324901eb18f1134c6358f7a96e15846b19435161e32ac1f9855b2841637e17c9356a96f32d4a5b8cb70f1a52dc65b98df196655f4610937d19360bd4647935711a61e84a6558dfb1be52de64794cb11e6491ca5b8ca3261e326c226870931ee30840679523260232cac7bd8e529954a2e067934d251612fc20858f58abe1d72c79c79721dd52dec708cb7259a1c2c2b08cb5191e52dcaf894cab1e309c4bef58ef8ca657f2c76c3190dee238297ad2f5299563ae1bc9144b1d317a49df58e78f421d72c72c8f331c7491c99b58e18f1a5022c6ec37b2e8552dec6e8cb30cd619bc65b94b718416376c6e8c210cf2637e9f88cb6b1bb52dc65b867724aa326ac6dc873091d5c9e04380bcadf303d4b7c972701ad63660a0813b0e2e5662c6bc6f90ecd55668b98f4709de457a7e5c1af1f9504a605a80b72f3e53fc00f807702525562c26cde9032a3c4abf8c2190cea5fc2c20c8fb281551c61399470b023029c32c87030bfa49d42df83e303de4a32bdfd81127ed58d692f87a125c218743aa422f860e58d20eec22f03b95e6e3779828add3063cbcd55238986548aaa9c1b12aa55a3e070968e826b01a409a565f8cb2597aa71c6f329c55a86383984ca9971bbcc2053bf8de64efa9fdc6472f7d4e9632894caa6c71e249b141e583ca5a82860c6f12dd1045e11a81169a7334e48608f21032a37da9b1c561274a1d9c9b186d527f54e963168631274a1dfac6ac6832f9d177e38c85deb1a7634c2ad85591605634e57b855d18cd6346c68855d0ab22c62c68cb370ab6333295cc77f25721e0ac62c07f31895e96aad97a4b19f079c11558cd859e600ac65c65f284d57e626b945f889a49a4afc857128bd632605a845324a5631e067928ab18b01dc26658c38cd21a62a0ec3e30bd25072c60d25f1ff94d5e3249356ad3b5464b4e4e31ab2e38c2c5fd3e30eb558a632e86832c5162f634186b4b17719ac34c58b98c922f9ab2fc67d2cbd62de329864d163562d6021804106ed603e329980eb1671644327876b8e9e19e413088c68e031c043b558b1899e1552c57c049026e4f4a0b9c67d02e562b62f49126a98b198ca6258a78d1e629ac55c2690d060c041715283814e195c94158a98d060b92ab1c63f05c9) (q (ReplayFast.packedGroup 6 0x1e4ca0c42f785de347c6858b4b05ee2f042b28cf90ac2501c36c8cdd00165d5ca1a94d9074e345460692a119090bde5548aa516961df469d83b507520e9c62a8c0d190a0bc437b837b2f1e53a2177c2ef2b5a347a177c2ef0ad256b492a8cf685df56b43a684d7177e2a7c5508b4924a649941778d3b0886114c67b83b50cee314c17b83a51906189637b94e931c6209a17bcc5319b62d2460580b5061a4e4405389970cae096469195ca85df2a84c2f4197814a232c0cb82ef05ee243c31249e38092013429945318dde14c2487c90f24a514c652285311529243e4878569089a2cac66086ef3126194c3cf8c6d064e52c43a98cf08f3f1bbc3cf490f8dfa1bac2b4875113c6243c63298d318da194cafc875318f9278e2b48b2b163e57e4c4986530ea62d0a487c5693126243c66095f919aa1bac37d93c519a1243e375879e8c4b0bdc0528197158a2e5431286eb0dfa2ddc3cfd4a311f220aca7446258e2e261c4c584d726b21a5229bc2152fed0bde0cb88cb05ee0292269c6870821112637795fc87cf1bbca80437f86fe159c2b18ba086ff2eac2b48ce485ef0bbc1bf82f70dde0f9c5d58b35268a31ca1f3c6ef0e16159c5bb989309a20f9618c952e86ff261c2b38a6c85ef0bbcbd58be50e160bdc3be83c506fe2eac6658b3514d629bc5fc85690ab21bbcc049423014e640c311862111f60e0c1c0886b102e11c423783e7323e21ea1bfd27f0e161d442b38563172a2b145ad8ba10dde624cc049423089a499434783e50c4623ec37186411772205c26942f79316159c53842ef8dde2f045538aa3154a2aa49ac8b4b0396157466e86530eb623ec47c88fd11fe21ac40b882b0fd21e9ca748c850dfa5eac60680a7033a046c08f82ef06f20e041b181ef03ea0a241418d0b0c520bdc2b2847108de0f9c43d42ef97825cfc5a541f589ae1c5c34a41f18e2e56820cbc0a51196065ccab83b503e2321418c837b16961bc4a738bd3305107c662a97ab181a5e245a5855d04b21d6447d88172f7633720cbc0a5032e4cf43e9877d0aae00b448781f114da494c92a95ed0c62291452c86db062e0c9ca1386530eba27f454388fb11f21bc49f3886b110a20ac4a594e30642048ca7383eb03ea12b4258837f2dc213fa0f8d33d0aae1f4c3be85010e1207c493286e72efa1bbca8089de832f02941da81972f2e155c37782ef0e121344a978317074209b45f2875b11e6491c9c189df13c649fa177c6ef089224143d094cb30522c7a0cbc0a5076a0bbc4799247032e4b3446a8537266e310a29bc7090ac64e0c61c4197814a065c17788f3248e23ec40b8399076a1d2c3a8855708921c242b192ff270630e431186150c3e199c6268c2d15c61134b18864109a2430460997ab1792134e33297a924b9112638592ff270619dc26942ef8892158c29b82ef2599112622494cb198114dea658cca89a7310c92a8c3888932354177c557298d077ea0f80be832f065c0ef854f0aae11241f28049008e0134177852b0aea06fa224c557267229121f2cd3b265e24143d087570eba1bc43298be5074a31920efc6ef03bd0bbe538856314b507c6536856314b1077e26b81970ce21c1cafe86531982158c665419791aa155c08ed32f120a1e84a6340a5abf632e44658cbb014a2e1c2b38569194a3274afc8b0f1922194c377851a814b57ec65c97a50dde32443298b110aae232c65d874d1436065c37e81f1194a1c2426880a5195a16441f5811d27ce538c9df81ef04761d6c47c88ff110a4f3c9e687a709fa51bc18b811b023e14dc282836306f2540428d83cd03a258b208ec6ef30810296afd8cb92f4a155c64886ef3082232c65d95fb19725e942ab8b111922065c37e81f1194a158c38486530e9a21ac40b9397265623e408e85370a0614e4052949b17b6029c177846f08d618a41f1978324b9047640b886b0b42134419986ef0ca6287c50d888528de13e41f183e507ce047408f947517b6029c177846f0c521894224925d050e4f3411b81df0f3e07f2177cc9d143e286c255889b18460964143991f05de21ea0f8c1972bf632e43778c910ca6232c65d86fd14422874c45851b161d065eafd8cb919222c4462e94a311f220ac62e86ef2906602a052c5e90bfe23a458740a38246528c47e87e90336028c052819711f2221447d93e70dde194c1f598bf29c6512c27f823b085607c426984d502ae4b3abd2c8cb1976235464e8563259a3292afdc8cb19761584ad68ca50ac6235464e55ad8ac24b32465c78d2c0a232c1dc9363197256b4a048ca4ab5b581446583b90776308ca2c8b0f1922194c5f78c9d0432612c45a87a10dde15643ad538b8df64e2aa4fc8b90cc217fcaad9556a71717fcbd248cb91962e1c5f78c9d0aca638465248cb97de232a9a2c37b32052fbe389878d25b1232eb02876f17de232c9a2856527161c6c929863732014e2e9b18d08a68b4d8c5df48cbac0a2fbc1db88cb1316261c5b593590e264d1426b92cd0f6e1a542ab8b9516ee1bac329837b06321d6c47c882b067a048c562534597562e54329878d28b21dfc5dc863704321544c25855731ce22d2988d3110dfa1ba426e95fb0055232eb028bef0aca0edc389878d28b21dfc9a286370e96494c6218d0318e65eac6658be517f2111446553458e261dfc31b94590e960edc378837b0632) (ReplayFast.packedGroup 6 0x1da20f8c1f114f62a9c4e28d498cc634562b08878954f256c37f8a8f140a4a845264a7b94f6256a54dc6fb28e529ee0f88aad0aba2814a6389b1a9da23e24cac3eb014e385a0f8c00b03e229ec55686ef13622a3c3268995138a26f4516831d28822a6c01c80371f1a39640c4895a932b1bbcbdf8a2d064e265253dc06f00e65314c6b89c50cb629344ad83150ab634520f8c1f10ac22ab2532c3a71e6907c62ab86ef13622a3c0f88327145a5efc0cc941f14f62a9492a8a65322229320f8c6fd2c4e2654516819903e229ea4cac33329e20de4377977d12b6640c4ca4a9b8aba256a544cdad1e2a061477e4a4782aa3d3a51ec3f925bd287e50b86ff144927861d486ae937b0e9479a49b1807600f437f93e92f4e1bec5568aa51536509c2e186690cc217a4b0889c491931644464881121d9268e379940e929b1e44c6b48798f26635a3fdc6470ea51bfe37f98ca8d9f1e4c92e46af84d2198cb2c46098096011c31f863705d5176e37e931d28ea0c5432c8609308d102e2d9847d10f10b1e16387fb081619642ed86af1fd6010c7de8a1f058e102c32c92c11f721b3c6e38461134628f413f85a31f8e1aac7fb46af80863ef450f82c7081619649608fb90d9e371c3fd842f0d5e1aa47538fc71fee3f8c13f85a31361102e01f8e7b0ff6102c7f585af81ee59aa205c5af1fee102c4a645af93c2287c3678dc730820b1c01f8e7b00863ef412485af0b623f8c7dc8461134609fc7e380f5061d253650f86cf1b8e26f452380a71299278650f86cf1b8e010c7de87fb258229bc7dc8ff708162a2452385a313c23a9c7f14a1f8d9e371c16380431f7a1fec32e866114de3fdc50f842f13c23fac2058a46943f0b1c330865d007e39ec3fd8ea71fc6287c7f580f72c91287e3fd80431f7a0b1c32e866114de3fdc3678dc70816118452346cfb0820b1c01f8e7b00863ef43fd964d092e3fac50f82a70cba19847dc8a6f1fee102c3678a8894df092421985d90c25287e01f94f51cf52786217842d1fd611847f146cf8b46176eba28fe2858f00fc73d80431f7a59dc01f8e7b058e03dc7f580f11b8e03d47e3807900863ef43fd82230452556c0f385db0bb23ee41578ff70d6e09fc20589bc858f00fc73d80431f7a1fec6a4984125860b640f382c70445102e36786971f8d0b1e3fd80431f7a5fd42ec8ff7007e39ecc2092c3081617746a482d904ae127494484971fd609147e386b70d2e27845378711058e2a9c99d93b7143d0b1e01f80430cf20b1c96b8770afeb1fec0218fbd308200fc73d92c31a92633c16c52c381aa008c010809b013a4b0cbfa840eb08300fc73d80431f7a59de16e8fde865f0cbcbbe46cf8d26010c7de803f1cf60b4412286ceacd710bcb24c497099957d607b842f092e59dc20753d785a20b64b3585db27ad5576017803f2c9152fe96a94bf044547b603e80812aba049a586c6fd15ea1b5437c86fb075e2c4c58695f5162255bc47d939730822c5400592d928b247b45848b0f32162c2ac20d5f516221bf457a86f916266076ab7980b91e65fde923974aabeb57d458484c30df62c3437c8b13322e2c543b988f3248e1e5c8e391ed1616159c3848ab92706226c57151ed8dfa1b6436a91ecabeb1bec58686fd0df22c4cc8b8b150ee623cc92387970db21b549878b0b23db14fc294852d23824934947981ca3d3193cafa405b80b647d423e91ec80b7121c23f91e880b3016c02c88a10bed5ebe02b805b02661f7442e83faaf53107c3d857a5833e50babc7c7ab27865e0e0c296d4aecb095498e575784aa4b12b91c10103b1552e286954aae1b134427e42e981f20ba2b2bc0f902d60762aa6d54d015114be024804d0a5d58b60c9814903a516762cd859d327d57ee9e19656a64b09141689324a1f7193c87d55ed82d250aaae5c0f3256956b607681d2ab57010c11a87aaa78f04249e3552f83760762a80c6e52ef953c6c978a04a9d303cc17454db830e060c65654d98492089aa41c07f01020e2aa37c3512c654e969d2985d2b79507e6ab89c4861701cc037830aa78b05740ec53b18cd219b467a539580f601e430953458cd2584299ec24b041d1236341848ca6730c14c5e525d8a7e536a881cc8702462d32860c6330c721ad2835d06b202606346fd506b830e064c6f04edb81fe5eba715c43b276138369c393132d410e76409881e815b489491b91772206481c72c8ee3246a11fc34b827f01590e161c2839c9c0f18b4b914d2f807200dc01d8f311c0e063c8354d15806e00ec881987322ed33e633085ff2aad335617882f913bd32b6a78875a98fb1c4cb014c2d8c1e18440414bdba1862f4e0c2905e97933b6c2439210955348a490b847d1dc92a8e026804909ae5c324f1c71b09ae278a550c44d328929c622295c28bcb1c542ff85e48e331a1438c97fe94d7358cbb24a5b8c025af2510cbd30681286e32a9918891b197418093ab0d7202e424648cb886234bc2908027081913e67068e2b048e088a17bc25927290bbe38593f4832f19549c182f104b24dc44848905102e1e8414381930eb9029646580a5032e0bbc17b890f1a122a7c55087090ace158c5df8cf70efa499446a8d3b076a133c2ab8c531692286c1d28c830dee048c18c837b29d2209c4178833110e0dcc28284f8943719e466d8c0b132e56ac408490f8ac2))) (q (ReplayFast.packedGroup 6 0xc9c26a86ff024207c401c803b30e2176c50b837906ba169e30f892689d30c5c090832709aa07c433586710b4e0c9c50e84e91431169e0f886770cd60c5c090832709aa5dec2d384e90c4229b22d3c1f10ce219ac37f81210dfa2a0c54a87910cb61da452085a71285188637384e928be2962274c6e10dfa1e4432d860114f64f9226ac4e903e22894c38977b0cd619dc3388a75153e297c8698a9886cb07c427284e902421bf41b2895314ca249cc38831d0ce25dec4a194b1126d0d962728121325e13a41b284d48bb70be49d7974a89ab139409086fd00e201bc0328037007600f40398a4b1bde029c54694f10b86176c17c87391c450d960f88121325e0de437e836509aa1bfc5328a170c3f169c50644d58e160974313987127ee0c74bb6957b252219dc420939b2ef6212426a93cf121a0f341b9969d1185169e01b803d07d6029c2ad8e431c8d13a6a2a88f3248e19543a8812103e21c2cbdf974d0eea602428d80a50cee13a42d38327170a434c50845a78e2e1bf4ad0862f0a631e5c16444e983e21c2cc04861f0c425efcba6945511e6491c3ba80a50caa146c47d88ab09d223fc3d388f9279e21ac090896d03e21c2c3ba85a7042a12045878a672efe14c24b6c1f10e9a0c5c19393cd09a2284a2d3c1f10e160484c978379079a0dd40d48531142e284c5068505289114c632a977d122a25ec4b6855d26e913a609086fd007600f49f4853089cb04840f884e513821bbcc4e899d064e64bc1bc891b2efa640c4b044e583e20484385874d00de00e401e80750ea21bfc53289af133a1644379831d0ac2611c4dd86452e962424483886b279a13444d492691342269426683eb095e42ac2738f70824349b42728f4b024215844e041219e9613949368f4f00e201cc1c58f57283e2424483890527ce20ac9e786f303e2004c00a812114021be44f089ed06620c74bbd81f513e504860f8870b0c8a19ac37985910e9a0adc01b803b007a0c641bd82ef31da0cf4274812121ce169c71481fb01ce5a027abcd57007227f454f837b0d5e252c3b181231ead3d2e272855724da3d3c37981f10c9a519c47c88f3279e491c7a5974b03e21c2cbb68f75814a52ca7a5c1f10d26355c4cd82ef1c22085492e44e5a4da3d3c0388039007a01cc2728fc51aae3d2c4cd83eb327a15647ba83370716463a7e2c4e51f8a13947a78039007a0fac2ac8f7521da46464fe8123129543b627294ab29953f160f889ef303a29127a5cd571341357e335869a89cb49b487684e524da611c7a78d5f153e1c5434481f10e164c04484890727ce4f3c17782150bc263a45254d5f9f8a357c936984713763d3c379859103e21d340388039007a01cc1c5870b06320dec9808f4b120e1cdc9e6989b2339357e37c84e50e2a01cc3c98d5e89cb49b4c238f4f0b4201cc03a861309ca26dc7e28a9889cb49b427290ed933628047e2c66310f113967e281f10e0e49b4c238f4f0de600e48768a9f144a19142f5831b304e550445185a709d213947c550ed83e219c49368f4f00e200dc01d8073071643b42f589bb04d26102876c03921da0dec7aa50ed807a0dec8cd84f323213f1693698471e9e01c401c803d00e60e341c5985d1f8a43b2c2ec039007a2a7c7e2c5eb06f6466c7e29190b08f355c4e097f58cb62532936d7f51e9e07dc379859103e21d340388039007600f4039838b0e160dec9368f2909d2439abfac27d1e9e01bc03997f51402611c18a89fd05f227bc01e83eb0f26457ac23d7f514021be43c8865b31ae3d3c0f8807100e60e2cc2389fb265e24249f3985d0bd24efc4f7585d8d061acc2b88746b08f1c543008d5eafeb3d3c32886f303e201c403997f513fa0e2c38595fd1c2219dc4fd89f10c02533c4f789f3289214d43cb8746afeb1bcca2a94ab91e6491ca0fd74b03e13d3e0f8803b007a3d3c4fa86ff27d21bec2e18a9b140227f42f4899b0dde19acb084f4f83e200dc01d94ab283e26bc7a782690cd65fd454698418cc64b0c15757f5b03a07c2a0fc6f703e200ec01e86ff0df6170c2ff8a9b283e26844db89c10ab21feaa55c1f129565fd437f976329e15fd6a558a8d14761e4c49e8039006e048c0538dbcacef190c32d8a3b04fa07c40378037007a01cc18a8a870cd60be434f87932cd7457c2308e22aca707c401d803d0dfe1bec2e194f10bd24a82a55c03b007a498c47d88ab2956594c37d85318a621712b29d4ab03e25d8c54345318ea209f40f8803b007a199429886fb0b8615642f492a1148952ae01e93e92ca514c63a8827d03e200ec01e86650df6170c2ff85e90a624a863359314953700ec01e8a9a9c6752ac9f192589bdf292c1f589c100de00dc01e89532542029c5008e3307620c9cbbe992f131e4ad40e58deeacb3195c9ba565383e2195493186f111f2146c9e78a8305de592610a8480a9e300f454693e9153d507e01d803d1e9e4fa42e286611375503e3359315276f4c0cba5533b8e2a180439f52c385da5a0292ec9bb090226da915c6590b813d3e7a789aea4171c2c9484e438ec6390a876ca1d13c226ea805c037007a3974905846124553ee632998e69e9f355c5434f358c8619343239427150d37ce78e8df30312402a74fc1b1035a3ec2736ce9f035e39b20f8caa703e13a9e377965281833c7c060900c954f1a3463e4a7b868a) (q (ReplayFast.packedGroup 6 0x28143c582c90cba0c2c4cd82f122f50d9613d81f7140a04844e583e9007600f42f4836513ea1e2c164865d0616266c178992686cb00ec01e922a83ef0fa413d8121007a4fa41b28aad13ce2a343c586f5059219744e0976103ee2054298c82b2a6d0d9613d93f1149a09ec039807100de01d401e93e927660fa41b289c50cba14c24a1c12113321bfc4db493d8242335417a8998925b063c0c18dce9247088c8c648c9824201bc01b803b00e618e433f892c875b1d9c33183ac8dff098497946cb807200dc9ff46218dea52ea1f4c79307d2196c95645a58432612a02dc05b1d9a3b3c23d8eca87d3158413d812126c627a455285a5149a1e4c37c806f00e61d9c33189c5061e0bcc1f4895a8b4b1bfc13d807300e201bc03a936327650fa601b803d13290a0634084c32bc909ee090806f00e60a0418985a50dfe09ec33c83e905ea1884130892313c255141e783cb0d9627d449e879312991b2e13d862104c219e4090806f00e60a0418986cb11a200ec2d283e905ea00f432288c9203d248e310838d04f60fa417a812100de01cc14083130b4a1bfc33c876f007600f41df90d9229a248c468894330e226ba4a1c6450b46407a491c62104f619e492396831285188613d83e905ea0484037807305020c4c2d286790c421dbc01d803d124629944f08a1f133a0efc86c914d266e168cb09492384f60fa417a86792d0209ec1f482f5024201bc03982810626169401c803712461e4c489cf471226388a464c793324d0fa6090806f00e60a0418985a50dfe09ec33c874d006e00ec01e8a8707d22874532931913fa26ec12c865103ee33546fe90db1192116c52243e98b4a1bfc1408a870df209ec4de89fd0dea23b418d884310820fa49f3888510561b24382894b2322539c1a0837913424efc52249bd8b4a0a0413d867913c261c44dd472d8c8a19e49bd9303265d16962d28281024201bc01b803b00e626f418990e50e5a37f24dec62105022a7c17a827a8b4b18841408a9f04f60bd42d28037024201bc03982810626388c01c8f470c42254c489c189204d169639685a48fff00ec01e94270b86190cbb8472d8c420a0454f827b024201bc039831305ea1ffc01e80391e761cb47a084eb1e8615ec788895311bb061477c47ff8c420a0454f827b05ea1ffc0c783cf31c621223ffc62112a51cb601d803d0e6e15cc396857d0b862a3452583eb22b61e4623191568b4b18844a987910c420a0454f891304f604840378037005a00f4039831305ea385c3ff89c115362a342d285a3203e388446888dd0e721cdc92387a71c26387498083cf04720544211870903a25b823ffc62105022a7c13d82f504b25e1cc7188108f2318841408a9f04f604840378039006e01cc18982f51b510fa618d953e8503188413d89f3137a096433c82f10e164e0c484882305822844c0c82f7121a1e9c13e8121061600e401b802d007600f43c890e51e8e457c7118d6d1bc60f3c11c828101ba021c0a8818f24a2116c05587bb0ffe1ebc1f49670942308542408219153127ce4de827b05e219e431089f30e0e284432d86ff04fa0484185803b0f22576487281f7150528463498a9929e21204bb082151022363c9f649f384f626f413e812106160bc434986211bc64e0c484890d102e1e9cbb083cf29e21bfc3c8894d127926a632d86f9135126f613d86790c421d8c4e0865d137a0984af349bd84f619e431080370076289413689bd055e4b0c500494d807207241e38d2f066e3d1a3b1c65b0ac2253213dc6210242279c3b189f314220eac13d89989423196c37e89a884f7188409089e70ec627cc13e8011002a0e9c4e6827b30e2188409089e70cb6199c33b867113a227742cd97dc93e71d8c090862113ce277c33589e1133228441d389f29423048431089e70ec627844cc89df0cd61bf401c803b24ee27cec3889cc93c30484037807307560c4cbe449a98f221da23b1c12100de01d40398071123e1d8c4ef89cb0c42279c37f89d7007200f409187911eee0fac4e747638d2604844e5862113ce1bfc4eb806f007200ec01e8073062626a44cc81f705f2439486d90d71e4e1d8c27990e09353048403780730d260c4c31089e70cd600dc01d866326320abc4e682572bcd26862f485a30e8a14d427d497b8dde61b24a1c121266e2662496c313055d18864a186210dde61b4496496d8dde51a24a1c621126f1bbcc3e49278c8e5412032c0650026004400b98868d5f19f452d462f84c26532310c1210c42277c3779337120a1e84c14894a8c431884377812100e60054111848113ba00f49f493fd13ad188601e9337120a1e84a6593e90ee628ea30fc03d27d2120454144d58dde62721b2c3eb0ab238ca0f8c6fb0b8504860f8874d007a04841b28d5728ea26f426a861f153e2a34512870b2e961644379831d12122414470886b09a229d401e9475151a191492a8a5f259a292c2ab92c88c3f04841b289bd1aae1bf40f886ef1e6a187cbae8a1c8c3f07c42d3d80b09cb1bbcc9d44d586ca04841d586ae86cb139409081f106ca1bcc37784d5143e299419394f1325e13a61bc85da89ab07c4c38976d0cd619dc33888d129e2594cb3b8a55150e2a0c3c88601224d0d962728365062e048419384d50dfe1bf40f884e90c3e61c450b8a1d0f22196c2d387688c3f13941b283170242) (ReplayFast.packedGroup 6 0x7c400b86fd007200ec93b83a5024201c4037807300ea004448f82f11235004600b86fd007200ec93b83a503e20b240388013027601bc0ec80110242034401b81cb061626646df8901139e06b4c94430b83e2005c37e8039007649dc1d282c9039601bc03881d900e6048400a8223006e0bd4178925d04323792164c12112ca0bc44b041f183e22fbc00b806f00e21bf401c803b24ee076409083a506160b24365801702421bf401c803b24ee0e941858037061f0c3c4968da8861f063c46e42c980e2004c09d801700de1bf401c803b24ee0764008812101a20e94185807300ea247c48a893101763a5473781a11d0507c6bed8016805b005c37e83e904f6048401c803700762ab44f38a4b059200b493b83a51382254c32b825905e2029c4cb8d231a4a2044c2d8a5f03e21c4cb0a41f187d2292c00b802d0dfa00e401d9277074a27044a980a70242279c17882c900e201bc01b898f03b2072c6f3402d83e20fa451280730242005411189e704f62ab437f8a99231a17fc240802d153d07c61f4812113ce09ec55682f505e22a7c0f889c08593005c16483e904f62ab401e9475005a2a7c0f8c65d03e10b26090830a83ef0964bdd87a91ffd07c61f4878b059100b61f4812113ce0bd4349812100de01cc18983e904f62ab4546869300e601d401686130d0a0fa413d8aad0e266402016c3e900e6048400a822313ce09ec556918d153217ac10c910e802f00b42f4801703e209ec01d803d03ee28ec2e185c10daa18b4c8041f7802e07dc5228121139e0bd4016806f00e60c4c0f8803b007a1e34c93402d83ee005c522830f002e00b41f48a4b06cb32d4ab7430f8242005c4e742bb943217ac50b42b98de257ca00bc0170f1a07c200bc1f7024201bc01b803d00e60ae400b83132cd5005e1b2801703ee296415c812113a201bc03a84cd03e201cc1798697134a402ca2c82ba85730d9400b81f714b204844e882f500de07dc090807306260d940fb806f00ea13348b84017857204840fb89df0cda00b41f489e70de212bc00b96f113310aee54d8612802f07c400b812103ee0ae44ef84af0cda0fa44f38653005a005403982bb11f622ac34c85e912450aee329956c802f04840fb82b913be12bc33683e913ce194c01686f100de01d41b284cd0022035401b8015002e00f40398225081e277402d830f0576121c726912b08ce122a15dc12103ee0ae44ef84af0cda0fa44f38653005a1bc4037807506ca133400880d505763aa4245c75b0b925802187c3e90242279c32986f1006e00ec72490ff08ce1d6c47d88ab15361a642d189d685730c3c15c445b890e4582187c65704b211140f8802d03ee0fa418784af153e1d2c93188fb2fc62a5419cc78d28b10c3e03781f7024201cc22d830f00ea0d94266801101aa00b401b833905e6122c13f84f91b350ce632b825900de07dc090807308b60c3c33d844500ea0d94266802d07d200e401d8d691e7e43746b38339249e5ec446988fb0d3e1d5454f42b988b607dc1f489bb0572270227cc121007200dc00a803b1b66380470d8337057a13e22efc77f0c5a232222dc45b03ee177c1f48a9f0ca607c40168037007a5d4450e868b017611fc4c383b91c7e11848e6468b802201bc090836501aa1a2c0fb81f10772261c008806f02420d9406a8071007200dc4a581d903962402345c037007a3b142308d988bbf07dc22d802d00de01d41b284cd0022048406a8071007201cc24585df1cca0cdc1c58eba8bbf116c0fb80bb130e07dc1f48a9f0ca601bc03a8365099a07c40168039006e5d4450e83b9129638e48eb8f690abe063c8e9857b213d122e0fb83e9153e194c01686f100de01d41b284cd03e2004409080d5006e00ec01e8d5521f23a9470080bb08ce261ca0588f330ca28741dc90f288b701bc03a81f706ca13340f88011024203541f48015007601cc25782b908b63a9405d898f21e65a148678313057a437222dc1f708b60484037803900e60c4c17a8f3e88b700b40fb812100de01cc19b845b06260bd4899445b88b607dc1f4812100de01cc18982f5153645c454687390b4645ba22dc1f7024201bc01e807306260bd48ab42b98c9200b43a586f105721d5215dc037007a3b342338d9a857312bc324867b088a01bc03a81f706ca13340f880110242035400a807311f623cc43988ab0d3e1a642f482bb091634b41fb985b0bbe0ae41128ea8857712bc3248121002a01cc15d82bd30b6088c6ae436597de07c613d81f7154a0fa4556812113d200b4ab788fb11565bac2f4806f00e60c4c01d803d06ca07c4547436584f604844f483e9155a55bc47d88ab2dd60bd401d803d0016649a188c3b90f0d00b609089cb06ca09ec502845b00e60054111868b033e07dc4fe82f507d2280401687132c2a27b418886ff13ea22e44fd445b93e20044037812101aa07dc4fe89cb05ea01cc189827b140a005c03a845b1d7251648bc8487081e459a22dc27b0f1a28121b2c1f713fa04844e582f500de01cc189801100ea03444b4845b13e202ec1b2445b84f62814363845b25b11b1e13d800a88b709ec3898a0486cb27bc26684af1d6907de1b283e903ee28043a58121139609ec502803d27d21e2c30089f5059227ec376865d0d5619d44f7899b04b20bc468886c708b6457a1b2c3e903ee0d9409089cb04f6)))) (q (q (ReplayFast.packedGroup 6 0x525251dc34114762972510ca2113ca2a9c5558a3baa2a0fdc1fc853114e5288617a8d9093f319c41fc856324dd276e2b381312666326a4dad5632e412536303967c9283181c52145318e2e55e2284c5030a1213ea27ec035006214d429f84fb09a229ca1a0c03306822a5c4a085610f2628fca1a98d71502198c3d189b4868313f44da86550dde1d5447d886b0682295c51d8a25147d13f651f8531161e5eac4fc86f10682295c329875511f621ac27e8a248a630d0452b853113b619ec1308a210d821b141c7894d1085288629889db144227e4130834114ae19ec52697ef148a23ec4a6c94d147d29165258a81041664ec5224a4d94962a0451089f9293617a4105884311565bac522c0371525288601980310de223b418d96468a6300cc0188531161e29344fc86f1063628845224a4d94962a04c6a83411282295c01a8a930c8e28fc2af98c2949719343b98a41a7c62902298c5312f5627e2298c0330de2291429888f8948b1bc43aa8653147d289601780352f6d13f62af89408683113451f8653144a2a4c340802f006600d401886ef14761d6c47d88f927ce21ac40b8885105616b4235847109fa2a0425586290da20a241a089b513f2127cb6d9474948300cc01a86ed0b5928ee2ae8940945b1bbc48d4a25928228fc32380350062157c3ae88f9110a499426786ef09f9287ea4380be80e3057c0dc8070802300447154a1d802230b23dbc0110f6d286e008931082f700440bd4a1980225b7a50bc01114d5284e0088c8e942300449cf4a0d802262ba502c011311528060088d3a93fb0044c2f48e580222392437c01110dd27ae00889ea88130044204477d80221df2195c011065527ee00893d293eb00449de49f380225c224f8c011275927be008969a901f004440749ed802249fa4f4c0112539279e00893588c7b004431e49e1802239824efc0112781239e00888e693bb004492549d7802248fa4e9c01124892746008923c939f004495d402b802200aa041c01101051e464e7879122d611848ad479188ce1e424e7ce1f1c36117c70b49cd843227024e5c67f1521271629f87172a1e55e40dc992311e12706c2589bda6264c3a4ddc22928fa09243a349b98b221bd418c88e0936f1b8c36f86d92f0126be0ea8d4e934b137426b84149343004421d939c933b0204b46820907e9266e32998fa91932324aad4999a64a4f5a15cc31b05712656072962c8643193c190498f8dde50120f8c4af03e1261e326953c9247051c49144f781ee13da032c44f00c925a606e972692cb1bf4a36435f8dfa0d7a163c041058d16d637e85b492c305940b3874692b71bccbb54117883e045a4a9c70728fd25363a5980e9297192caea47038e06559a4a1c7972ea524f62ae944a92631924855443f802210fc12993c0925b5a4c9e584f89247042409242b388c20aca48fc61d071d246ec72940a922b1c24c16476d8df21db2480cff5035a3b8a46ec1a31cf1128e31686310945233e02680490a550b3616696f89193004434192a90e2a1804b1494c925821bf49cf4813854a0a4416c43638dfa0d8a3ffc18305151ea639787232b311e1e00896d083f708c4020814d085607ec17f46cb8a1a4f22363c02f2f1d1b0e0d081328d171f1c42e80bf001a0fea30fc24711ad177e01780e90f59170612683532c3e4eea27fc421006a03b40aa87aa89f306ac0e944f7892e034a245d73301660a8404b43e9953a198c4dc43dd84b20bcc467839d2f750c2e2e593eb09110b2600886df0e7e5b9412a94608577033c34783b528610ace072978284f7059cabb42758cda22ac43984af28a507c6222866d09110486325825905e60a1203acf67031e38da039c15f00e3235c37e98d880df0534099406584ea033404f403da2ee5e7c72c403b89fe1b0c27b40398022020c9d682530e8100de32c86072aad00b61ee96f6802f004402493e0802b062414540138c5a18e415940118022005c37e8121007600f400a89cd005a275c41285c328ea1964009899913be4fdc2ff884313ba22ac33487fe805b00440908015139a00b40378037007601cc37680750626277cc9d97bf11e6266494292e104ae0abc318925313a615542678618802b01d400a80390e2600443c685df28b226740098942802b0194090802d0072004400a807300e2285c376822300ea287433796110bd2463415d4075a7e200e2038c06504b20bc40168121002a01cc03880750ee62a1c11186ff0c3d01d600b88f311fe4a143d3838f07960c5c1bc992e80e309640168655002e01c4adf875506f223ccc979285062e0e3a038c6ef00590196032803b007a005c37e85c30bd2209432c825905e200b432a80110e962874506866f0ffe584446986c10f42204c50d95cd0eb9019601680652f7e00ec01e80170dfa170c2f488250cb21b147fe88430bfe4e5c41f8a9480cb00ec01e80170dfa170c2f482f100ea00b201cc011005a005c37e827b024200ec01e89e9145a01c44e282f100722a3c03285c3154a17a403ac66f0ffe584446986c5318101c613d801700e201bc01e807300ea51d49d98039805a004413d8a2d02425d7c4f44011805a005c37e8039007649dc1d2827b0022271432a895b024227a4526855f132e205c47d875c8023005c37e8039007649dc1d281f100220ee4b6180138242335449e89ba8023) (q (ReplayFast.packedGroup 6 0x20846028ad70aba531c479924728f62fb492a8bf50e12159c3ba4a418d0257fa51dc9050f425e6a51cc90f18061bbc410989d18092896378989c841f0ca41074a21944a300451d8a21076628e251dca3b104230143858ad7064e208460287631806270c33c8bc704e60e8a51dc763076228e63cb91ac944b2084602870b260224145108c03144a2f643779634944b26cc3be4a2197c61e4c56b855b0ac24782410c78d104126fe06c80d7004201e41114821a8b22ffc3b793f1282e4df46008bc717da0bd450a8bd906222d6405d870f04320afc41092ef25d226fc5fa4a1585ea1bfa1c7c31b071d05ee228817a937f3014005940117da26fc5e395d118024d8c9af8be3180627fe2ab84af0dde266a4fcd4452e9527963899354938757c4bcd49bf980a002ca0849ad80ee0e2a4cfc66b04ba0be4b4186c92a862344be2461b8e160c74bb6973b0c35252637b831b2ef520f612e883c92833fb42308dc89277093c12a8362925f195c97e492b8ce219aca52491f84d644f2488c43907b70f6c1f848bd81fa5342458c64911565f1446348af829a14ec9ef806e914f0434b8848a58b321bec37448a38d26576a444c6612aad213e018814f01d61e721cdc3b9073520b60e09531037d206e0988d08902b1c542ff86fb0e81144638a86af0c020fdc39f85350a211b2612e866b05f260f4bc346c384865faa263c4c72c7d19fe1298245232519462eb92a88b9711cc130874b0c8e19bc17a875d11f623cc47f88231156231c94287a72d760b04a2e901f07265fec1e783cb01c611e411a91fa8b5b195c40b886b014e4a32284c0b5016e007ca6944fd8e4209ea1fdc6070d650fa638b853f31e50cfe3c6819d8e261d0a0cdc607293504a607e84cc823b10d42664055849a0e2a002d2ff120a497c3d087570d8a49aa001c129000615742ac892a800704a41a08003000a24bc5f7811d12b10016377892b0ca62894986875a800704a41a080030002014c02a802f006a00c4377979b11f623e447988fd10d64e5c44293cf250a1fa46c6803b2e1a066c0ce86c90da214d429d81cb112221643eb87e10d860604c98800b14960cfc32380050cd2172c2f4874706f20dca002c00500aa0fdc1fd8531144a28ca19fc91f005e00d497083730c520de42388747128228e2144c64d1482519a094c341067e04a401980350062345431886630cb6197c1f4899f135a1bcca7185eb114e22bc2b093632482491c45288871386269c9c3850911d104a63b18793005e00cc01a812914860be414188151146158451d9435147104a63c986f92b9e00bc01982890252538c3d188b110360a0c17c894882531e4c2b0943504fa00bc5428a1505f20e9c49d855b02523962144c657005e00cc12e884f051113ee34196c688db1e4ca0d433f8682244419f85350a7e29cc38684fb153a1e5c33f89bf08da13f4545894d0cb2284c52e8aab07f2158c96f888d1216181c35994f30d06279227ec033006a1bcc32885ad281a13f2236c53f14e61c3429a802f006a12ac2618a4914ba4fc4222865707f22aac2368563111221a233fc797068214fc539870d0a8e1524488865d0b56297420983f9105a58a44f288bd13c20c1c35a86bb0cfe12ac5248aab088a158c3bc9165057a270245ec4cb06121aea416c9110a9216ac52e87970a7e29cc26885350bd2184450e89f913ba58f433f8aaa8b5719743cb88bd143a449a27dc53f14e613442a385490a6a0d0401a9627006600c441689bf0b56242448393e7110a28ec27d8a8b0dee27fca4d820b0e6e1c9413d8f308b5714fc5398535068229144348a210b562972522c4d1006a00c4451888525de28ec27d8a8b0dee16ac4ff8a5d325a526a416c69314e613441a0870d006a589c018827d05f220b452e841307f220fc40a8885274213ec96f86eb0ac6295c555830d0e265aac79e483f85f200bc0198282905b0be40178033107e16aa19fc341105a0cfa41fc909102e0a0a416c82d24aa29ca416cbef155619c401a85ab121224149f38817272e22ac4168a9d14762a2c52285e9262a26fc3309627107e610c4f24a4589a22fbc55587070e9a164c017803331da27fca4d89bf05f20a0a51dc6f3226120b60198797129a293454545ab97de4cbc555433f8682297451d85ab148a29cc52c8a8b0bd62a743cb8a55105a242419f930f13fe2aac37e8a5a94ab00cc52a4a598df629649878aab0016296e389873e94b313441fc870d1212241c482939710564e8492f92e90432279419f89ff293626fc9fb8a23064e295c28c81312efa263252bc5630aca2aac005957d13190cfe019803106f60c6437b833e948b28ec38b8a45153a1e5c877874710e22a2c1bc86eb0dfa27fc019803106320cfc4168a55a7ce2936a718a48948b28ec1a08a5d0bd62a2c37d88710f1a2aacba5890910d628865248645805e00d42228649095e11b22d5ca3b14ba0d040198035148a2a745108a8b0c8a29542d54a218682297451d8a21148b24443cb8a4515161bec5098871155626f45394a4594aa291251dca3b151617a452e8341149a295645388a5120629cc339870f0b960fdc2984a4d8bd2291601980350b56193c5244a3f83aa075c0414a3b8bd2181c510ca21153926f64de890294431bec52e83411442263451d8aab0f1a1c4c188957d0e86288c4f28379063a) (ReplayFast.packedGroup 6 0x3e8a7e2d92722f53f0e9b7817e9f830bd4b5d4f698346068473e4dbf81ea00e265ac30f196a41b46df4e6f9e8e1a5c7c94db79cde409a546cabb0c922a32060cdb701812a3655a8ab9158e0ae455b48f5a1723e040c1905291bb3da454688dd11e93eee52f8fa103063e027d9c60501053eb61cf83b09f573d1c0c190269f4f3df47258189209d3e8686490829eab571caf08af095b317ac56c43b787660ec419383b72ab60d8a2cfc59f0c763c2600f89d09d6b3d5471a81852071377e95481e906c536ee6dd8f09031e377a6ebcabd095e2aea22dc45b1d690d760c1818f1bad09e613c80d4841f4afc107835c9f3727cc95f4f979f6643140d790109f2b1a341898f3a9eef10dcbcc4f718c6e15427b4ca8d1f393b3e7888ecf1d993d7621b945a9d9b3b340d481a120493d5e14f938e9b6f23bc78281851b6d3bee6e8818f1df539c67388d149e833d0455a4dbb830606146dd4f558326061c6e94f4f9e720f1c7a44f4b84a62a127a1cac731ba2ada7a0cac715862adc56085eb06c93aee75d90929e7b3d740c190349e7718b4c2b4f379e6e5ed40c881931b593cde6f596e91e29399615494d09c87390c7324f2382c2566a6fccf231bf206248084f358862104a798c29128f137c60c48df09e5f45441e390a4854f19ac9d84293854e0a4a794c6312ff93c9e323864b317136c60188035005e36c26cdcd9b1e4d39967328ee902963c4a6cdc0eb1b353c9e6cd80ef01ce37c2788cf11034206947fb4f119f4206a48304eff835e3eaa767c6971d9d37be11e823120dd0d6e076804102920d6cb7340f181e202546f795469d9f3b3c0d081a51fd539ae0d58e6a9d773aec8bf4b4f85ea2d3a77cc4a51ddb128422584109d9f41440d48f9a9d5301047544e2b81d638aa70bce171c553b367cb81a51f8d3b2e0d081a9208d390e0a78e429c2f03bc70b4995835226526add6f5005207846ad4ec5847209048714ebb878e4502754c04500863eea752c7fd03f93a7e11c824120d13a6e025824501053a3e7478f5504763ca2747c23904823cba741cfc108c23f0a737d08303423f22523c2d9148d39b6043969285370a6c9b64e6582a2053c0a38fa6950b011c54242b3a04e388c159915e9cc344cc7e1836b2215386e0d7954a9bcf1bf41c387449b37366c07280ed1c35366e6f380e920f5365e6cb8e9501ba379a6cacd9b1cc203a40718d949cc337c406e8e9a9b37039407680df1b3539268098ea3035a3ed2721c15502923baa719c04701e2020a715d52b2a4e3ad26cbc0e501be365a65bc66b31761c2c65b4e298ee61bb4a964e2185f20bd45e241058192041270ed053217206847f64dcf829e373a70bc0e11d35384e026842d010538060f492a9255d37fe07080e71b2937f6aa696ca9bdf4d5406a4dcf82a6051c7d64da98292055c7764d99808a5ea26c8d717027935a63308d678df649d26aec42127b1355e0de949c9aab06e4a4e434d8dfa0d3437445bb8b760fd26a7cd4f226a08dc8744d4f847208f48704d3b9a76353c11f82312229353e69d9107046a44da69dc233048208f48874d2f8372585a696d625136d28ae1208a2a9a4b0b441228222951313444edc70913b511ae050846a91c7238c5444d23830a060c6de4a979a2a2a5c0d081a51cf5345668a8a971cd9345673f8f950366403a66ac1bb29f532d67098f370312406a647d7c30dd1307e60f8c8f1cb2117c7234c8f88c2118c9034c1fa3f2393c2339224959f07b44e84acb955211fc23d8ed68f031e0456a8c1f15b22b3cca88aca985b08e411e90e4983f4b645694bcf843215941fc8bce980b430c0c58f24980714fc2c64a118df62842600c9b9120911a632488ab10d611a4a0e869894271bdca6f478b8f16284a5ffc797239d2fd62c4858517db05a4080878697c709a42cc86610c811b5e34486d697b3525c99b4bcf817619ec9bf9773107218a4c6d4bc7829a141c29d4011808e00425c2c24b052e0c52106c1e304192d660868427115d0b660a9815702b23c4a147c28f053e0b6256bc5b72e0e5582556c0fd086a058ca9d97332c9e020c01182092c6d07962db81e512221ba2552c1030d6259a254fd5992c2d245618d86f112292a6e34488b895334ea41e6814902ae144a54bc1a31d3d2a562688a94934717a44d14a6daa0e29b254ac55b13452a4e2b094189523134438894a0951f3bfc803818f1ba9089e8518f6b030641120f4c1e9044d2a3609788f50342069c7464a8ba07e41042308dd4950f06240c28f16950b03d40414a839506395c6dc818b1bb92a0e541905d032a3c1a541c189031a3e22540c7d3038e0704079808294f715842c44a75809609240414a73ae8a60ec1fa48df89a2237cb864a6d9a5258cc0968715196529ae26284bf010522b68d98f6309de46fa310c621115a4962533c4af1915299628288ae94bf409c829869720c9296e38b98050e7d296601a8033005e37fa52bd2a503d9295605c8778949b0fac78c4a4b9f3e069c7474a49a39a478c2d190f4948b086460f4a398b4610942fd4a218632318216dc2db250e19024e9c9dd0d7526ce37e8327074e49ca410ca3917b2208460289b31442300c2b08ad711aa274c9668bed074e2fd42b18777179e290ea768906944328845218b5894431bbc51c8bd91442208460283b5178e2f8c2ac891a9487))) (q (ReplayFast.packedGroup 6 0x8ec1208d3b06ce4352799c0b30133026492945f38be60fb277fc0f7037d0cc619888ef0d2e3bfa27cc0df09f124b6076892c8817106c2054f09829e3c22797c55b2cb13b161229316948f053c5234e298c9a38a214dc6ab05352f1e20e8bc694430c7451044c78d02131a4cfc649133d232602588c88f0303e43c04da9847a3b1256bc14f1b51278e1278ad68a6314fc298494d8f2e25323dbc6df04f51b3e38b86ce8c1b278c3db42098c1a0822792c66f2fa13c8e32b981081470a24051495b8ab6256a4f5c02513d507ee01981fa9e371bc4a6d4f118de6646a185c67306151b1e07286c6881703a42054cad8de232b2784c0e52ecd239637e88e4940b1bf45024f019fba41140d791dc9deb1f5c4754e179c2e475a741c75d0dde6142299d45b2db614ca730cf911cc2467a453c08f114d39be46a92f10aa1398619b91049c9b48a491c917888cf119c79499209c8b15742ad8b9690df39147fe42e785ce21ba722cf81032a3972710cf91032a396a6e9c4290bed117e22f92211cae11849014dcb9e5e46226d2d3012606357a233cf29055e18e424f445f88ce391422f8e4c88cf118c23391f49a4718b431982e291df43148408697216d0cc680090110d2e4022156cf451f1e1a5c7bf41ebad5a0cc40f582ac818303044778d231b96065477a4d23831a062c6d2444f889e09ba104c20911112b6656c882099ab062c6e94bd3804202ca5e4cbc920263ed40d790c697933c940d081a51ff123d683590c317a639623c0d6452b15081e21d878081e32d945c986ff16f900e601c878d27f218d4389827a807300e40b080490f1a4fe409f8637004a3c2201cc78d1a4603c43498207282e03ec186829d007103c666a85710f1a4df4103871301e22f2472494591e6a505c69188f515862afc55e8ab507f20bd4759916508fe458247ac78d26fa081c38980f11792516479a94171a46392447a8b6705ea2b2e7d5908291eb2b2c47a4cd5840e1e345e48cd50b161a4c2a3937d09992f2610380f902d6348c0ec4aa995962f2455440398e26505c9fc80390c721b6c1d092b89baf0ec41d782a306c536de07180ef1d71348e10395971bfe06fa66ac0fd0b1532d621d99088fcb3c447cb47bd87621e923c2c0e701d245c203ac07521391e0e9988d231ff63c2a3c0c0f709990eb61d683ae8ed30ee43c187850dc25352103c7130ed21e349fc82070f024ae431c832707411e063c694a90772081c3899459282e375c3de87e50ae23cdc3c047e58f1a1da46db87bd0e7a1a4ca0b8dd7061a067c1998d9b1cdd1ef6389878d27f218b431a87691b6e388434994171bae0c340cf873d0dfa081ca548f23066651649be8f350afe335472e8f8114be042c0c480890d260c340bf87e50fce1f3c3de8923024a015cb7e8e83196a3f42710c73d086e516caee83552aad375e3c6871327f218d43b486fd1e46081ca0b8db7070e05b431686390d260ac47ca9573150a03fc0df4db78f1a081c9fc8769257e18dc9404d5d9b92063c77942078ed21bf43c6941729521c4c3498207061a0e941de803903ae3c021dbc6470c922c82103c7690f1a4fe431c862d0e26516434983b70a8e081c9b183b0996b2b2c71042078dfa0abc1a782070416184c3a043b78ed20ccc3c693f90c6a18dca2c937d1e6a505ca54871312ca0e9c1dc83a52902151c001945b1bfe15442b88d9b076e26fc7548cb50e7a36dc7374cb5996a07cc78d8b4f1bad32d66ae835c876f366c1998e49169e0edc39e8e6e876f0edc65a8dd79bae39826ffc78d1b474fe431b85750aa1365e6ff8d968ed31e349fc86370ed22a3636c85548ed31e349fc86370c721a4c2a385491f4a155c2ba85711b46238c2aa84df0dce516c09f83a11e663c049be94a9206a4fe431c83a111c618b43b494171ce22a32780c549282e1c4c78080f500713cce3c693f90c5a1da431c941728b20ac479987a50e7a36dc6b38f409e671e34a0b871328b21e026d1cfa50ac2368a792cfa30352418a77dcefb030a060c6d54f01a7f218d4389959b037d368e7d285710aea1e34a2c85490a8e4fe431b937d1e6a155426f945b027e516400193f90c5a52a4a0b87130d260ebc1d983b91e02368c0f98f431e370bd47664f018a9250ac14b80390e8217149ca4da386ba18e43168da3055e1cf49698ea91abb390c7998d5d1e4900e62a48547007137c682f8f8d031239621aecdf11e020d748044df19be20d740c28db29be337c478d4fa58f1a3dc49fc4ecd9d9a3e922dcc20d0b721902837c0df01ca367a7ddc02129b13e860c78e229cdf297c7d092971f0130168378c051f1a061c7854dfb83ce088a6f7c18320790c3e18793fe9b473e8452f8fbb030639ba6aed0ad1bf6420c8098def1ab923be47780c1030e064c6d14dff81d637fa837cc050306064482f4c05980a404a6e9c1951ba541b60c48e369ff7063c6f04e2b9ff63f2434b8fec9c2f1a5c8f348a39c56385a3c0c8a30f0141a61b5918aa0cb08cc88d4039807201ac1895053964240fe2578b2c9203240482f503585aa4d9a70eceb5212d36de7d08a5f034238746db86971ff5406e126944c9ecb060c7b2500ba01642a272ece231cba1a5c727500ba87a41227c9c1612e593e067a38f930d2e3e027fed22522ee1a5c91b4f69a2ee3d1c279915e9c9339247b48e93034e) (q (ReplayFast.packedGroup 6 0x1c2415386448ee31bbcaf546458c8e11220bbc1770c8a34346548ce91a161574ad788f911e620ac94294eb27ee31dc5fe8cf91a026444667464589660c966738d09194e19dc18e870b2bae61c443288d117f63334c688649095e24c419098bb07c60c9467f44b392f61354652432387c60c920bbc1770646347c92484d1197a1d3c67d87112262321c259886b0c8a337a3b5d2852fde6192322c4af12624c2c19083e3181e3e5c68b439399f6337c324839289670c743a7884327ee5fbc60787b519f2574a1c9c4af0cda21ac455893126160c8434c83e3181e345c192c5e91ad10c8e7538cbb19425e6c47d88f910d622ac41594eb18c2099e64a855d0cda191c257991126161a64658974f17bd05de8d987090e2a05dc64f8cb90cee158c3b88909192622ac32484af04ea51743448c2482ef1c240bb8cf7261e13444a489091906336c33b862730c6302c67c83231a2505de384819f26022424482890d102e497c3d3931b02ee0c942b18709260224343d3890727422424455887310d6189c2228649095e19140f89357306646fcc5d877905f60bf413380bd0f8a134454c9574864b1c24980890524be2f9c268894918ce3ffc617868904d25e841918cd282ef1c24268894918de4c044848817121a1e9c482925f26362fc466181770d1209a4bd08ced06471bcc18e982682ef192452e8a61260224343d3890524be2424455862722fe30ec191832505ea51741c9876b203e0f3c1e584b5096605dc2238241039e4b3a8dfc8ab1046098417a945d0ed611e4b5d51b3b0d246c48c88c9ca3631c248c9519d8cee270a8cdc2052f4d464e323866b089133e61058cf8a32328ec987518f987633b426882610b221bcc905518b8abe246a8c4d301120a1e84adc51838aee0d728bfccfb2a7e30ea6adc7150df652b42ff97a7102a50fca21824d1ab545ee17c8f40a2df0c049d598ab2eb6565c9548f28a2d71c4410c9399309532b61bd8caca2c31a1c43a51578dc21d0a843d8df11b64c2a304c6712d010cbea80832f076a5d6c8438608a29b58c495e487781c621dca945147876a1f4a304c45308a2182401547d38fa61df28a0d1c11fae14148e3439d932e0e74a4c46b58e8e1ad41bc98a4a27b290cba551378de647a213ac64904e90c2e1fc830aa26b1a24b5e5133875a5862898c31d0dee53ac94a88269e370c7432386f106f655c478d9440a25764d4479509b8e961bbc26894892f353c4e38a86fb2b893bee77d8f12a07711cc9914f65a0763d9484d50b586f60c64bbc50998e220c749e6504fa16a413c0c28e4a9e9f1a0c18097769bdf3d9c6f7909c949f3d3c0c18a4e9ef33de48414ded85ea5a026d7c3a9329d2a3ea798a87b072265a46bca8f150e37b40c18dae8dcb235c0df4329875e0ec4194820106c51b8e89590988dbb1b8c36e86e49e273c4c6f48189200509de13b832d03d91b963728694a1d700a4b60459d8c6a16742544f818c6218dc359459fab36167c09f4e658db21b7c3a04da99da24da21b3cda906ce43ac11b91369c2f385c8a94e5d9cca02da69dcf811a763972896c6310c6e5342873d0e7214944ae8c183c7228d446e8209006a22b4fc4a0b9582a2232b5c6e78f1ca0df41bc06e8ea286cf08fc1b34fd99fb2427a7edcfdb2141443e21a945aa1c710d4bcc4eed9dda438cb92510b8c6218dc35b4eed8d021294b9286011dd9441e077823d22213b56022803f1da93b1e7639047035a3f7a2dcc3f50b7200da775c14d02a6056477551058856109c91150ff89ee008cb7150f9b28e411a873d0e721e73b2c7cc4f0983563c22876c7332e0943a6aff926509421a1c26e96f7228904960a98124a08306bc7d447df82161f7cb9a501d8e461cbc0af96c49fb341040d08fd8949f293c80e50e783423f7a453c8a72c0e5a2a7edcfdb208537f60438dfc834f3b1c7ef81a72149439619592bea1c710cc2504f5b9eb646c27b1d1c3237e13b47b150e1a79654a2802c6030e2a101ca274deb9bd6063480250dd826238aa7add92b09d613b47ad50db87ea0fcc0409678a1b31a3c5f1408d8e561c7c374408b811a022c4634f8f8caa3e3a86bc22105c9435631982e4a19f33b467f95c31a1d432618e9432a18f2e0c1f58b7c907b191c335883ca18b195441e4fa187123e82861c6d90dbe1cfa85cca1d0e7d28e611d8a38a15b5384a1550ab83de00da356cf6d23120cdc87a46a58d4a1ab24fec3b513f9425e31886370d713daea7a98349e43418c72d81891f2137de7b59045031238f26eecddd1e4237dc0c4900e9bbb377478381851b7137760c781831bb942067f9980d20b91ab63568640a0ff106c21091ea9c3f387c83f80e71be9387e07580e51c3d18ee31d9252a0f7011c02684a0a0d70f141d15013860e0eca808d2152b4644b2804c303060a020a184c3b1060f0c1c1848082a0030bc437f4ffd8aba0f9a7fdcd171fa30f8c9f44fb99f7224127dac70b13853e861c380829f2f17fc6b44f958aba5d1ca3388209f1f19344104f4da5da20824a9c25d12a535766ae8fb49b7f011c6df42d78c8e4c24ad742cb85960b5c3204f4385a20c4a7a0c6472dde56ba5dec66b0cd22ef274cc1b11d313cde7b78e4103124122496c08f125939ae1ea841907fd34567d08f46952f060c7a64a4b952e345452581a91cd534ee0c48a5e86cf) (ReplayFast.packedGroup 6 0x1c4466f874f0f2e13442ad9131190e0a9c607825d27ee195c053884310d6256c7fd8470854f1a0cbe78d170de60fac16540c585d6099c3418797018a339c53b8ccd0cee1114c6882a719fe166432c860727d25b1c99c86b32c520c0c4f084c921c61d1c7d085b8854f1d3c2c8864f0de60fac16582a717f50b2e341865d060258a435c85e9095643ea062c7970d061c241f380c50cee158c987844512122414439939724be5fbcc3184d1091a123c28a83b11042360416545158d0619741809629239e5b1c2f489031a1d123e379831d2f5912368d5848d07610316341879707ce1c243a78a6309a244c463786fd0dba03142478cf30a2a0b2c67645158b26156c268831d0e121d3c32786f307d6482ca4988df0c5221044348391031211c2062ca630dba1e5c062916f19e621145f843e78e121d3c661930f063a1344482913124be5eb463392e127ee1bcc12b8be72f42334a175c267077e0bac65e8ca7193e30942b189cd161e19f451487970d5e120430087152886556c5088a49195d0bae1df826705d6315c6868cfb04c219ec3cb99511ffe337c68e8843102e208c4cb93530cba303a175c3e719ce311466684451ffe0bac4218c75102e62cc4cb8cff03362fea1f3c74f0e120f9c61d930f0ac60c7426889052f5a44c48d586f3182a0ec40cd8c4887cf14541f387090e9e3ffc2688843231e44c440b803718de265c1058bf08a2b330c1f3d30f24c23ffa192d45b10c90bae18d88ed10862104c59882b19fe42acc9b426784ce0c941f38ca919423254329855d0dde1d6c47c882b11f64e5c435800b088a28c4341874b29d6318437e82eb091e2c3c28a890307120e1c2f489fb2c521acc5ef86591e5e32c2247c4810c02087c99d82cf13a50bae9cb8c95088a28c4b138683018a2c3c8b797e330962f7c1d88257042a029c71882ea818b120410f943f267615244f089dd201203146d443e78f2e0f9c64b84738e1646721f3c70907ce11cc2af8fb9261d11ce2af8653091e1bbc268979b0ea624f447c8b0f18b6221435784810dfa13d429a95e887cf4674644432584ce1d2c1928c27195232845178c950e221bbc2ae84d10ca61d6c47d88f911e6205c415831f132e53ac5ef8c6103f2066c65841f98dde194c3ad88f9110a23ec43593e709a211141f592ed0642538c27a8471095a08ec0fc85391006177a192c4730abe0f9c384832487cf307438583e688e7322c384847289671bbc8c5448f87c60fac9f48c9888e73ff460c4325a65623cc923930f2706306a133c26730d20c9466786530abe1bbc3ad88f911e620ac942879729d64fdc63b8bfd2c5263542f483d9a5da3402192c55d0c350b2e32c860727d25b1c35990e305950a9e12e92e327ed099ec3482671856311c2af861a84cf61a46a18ce9199e1bbc0bb41f7a5da33ba0bbc55f2075007600e817703ee329c13389e51849099e65c8c9f0cda1e3463e94590c6e2c3c2a882190aae612c64988b5095e0e74433882917ba24c419094eb07c632bca3a8c5e83ef1e344f2945903ee34246828a15188907de3c6945913ca07dc67b8d1932a2314a0fbc78d18fa18dca2c89e50e261d3c01c85510aae07dc6278c3b185e1c3426884af2262305437e873f0bd2240c45a925f10ce4fdc498832117960f8ca3a8c4883ef0bd47ff86ff108621046798cd710d620ac25781f712620c84a758c0707c6343ca3a8c7e82ef00740bb8267194a325c33689e5183a0bd42ae8a671e81099e3c68c7d13ca516431b800304ce310c9c68ffe84cf51642a8855704ce11cc387831d3162123a133ca690b9631020bbc01d30d21d2c3c6871318fa2794a2c86670c6a2c3c2c9870d02ee32740528c2307f2086437784d130965cdcb5488bb18ba0c5c44686fd25be1ba429a89a5137644a20bbc78d28b22c3c63e86670c6e279438980390aa2155c0bb95af11f64e5c481984b321617a452281f18df61cfa0bbc70d0b261d2c60d8c8905ea08641ce86ef09a254e45eb97370bd217acbf4401d82ee00740f88d070b2634346858647054e33a4654855d2f3623ec43588ab199e12bcc88986312621a64680832317f907c600e83250966007600e81f102ee099a1c9d7c128ea008c01483d913a1099e68e870d0b26347c65e92490e9e13448988c87063a0e4c42187b527ee4b843798c0f04ae345ca3a97a1293618dcbe1855483e305dc00e82671a361c342c981f11975145626883f90e1a23ec47c939727426004481984b06da17a4a09851484cf61a46508b0f0c8e1bbc2ae875b11f623e443588ab3002099c510448f8e961bbc2ae94892b5d07c618e909a803b05dc322801d197233dc68c83f90ac619dc54e8709033e4c3c4de8e0d1212241c482823510e64e8492f89cd25c20e4431495c3091e10a4071966309a24b7c3e2972b0a3100763228177003a327c58783f90ac64e1c484887303e2324a00ec01d0ac64c3c4848905121a205c439939724be1e9c52e83f9137a642c0f885e9153229848db83af2936334a54cd31b17cd2986a888d6919a5297600e930f121a1e9c482925f1212205c15387092636301c18e95e72e7618a466b89492ef612bc63f86f3196e5d3c867401d8e124c044848905121a205c92f87a726362fc418e89492ef631bc379801d19d92196bcc85548c8b05dc3228709233a33c433889c28c8b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9487444b3871a1674258c0a526b5123e1da80cf091e070a1f2cc7731ba311a062c01d062203120fcc675293105ce33c83192926178a062c4b3003a07e43e983b507ca1bf4bd584b119f6337c62b8c0f088a265c33d82f104b20e744088819018a34746c7886d1a3e4fb4797821502e6345a258d7ab0dfa1f4c1da98950a6e12c46228ccd17f611142ad8997014e195c385881110322a3c6c7886d05ee11fc23744b1a61e241c9d0890910d612c42888c2f179611142ad80a70cae3cbc2388fd1189114462b18709139a13442888c07151e335a29bc7d3076a5eac31a43e587ca34346438cfb19be315c881831906f61bdca75855b22d620bc68e88871ab65f94b8643e5b12a0f9463a94eb104e11ce923933487cb166498783e5121a1e9c483882b12124e5c2b187090a6e11cca75865d17a2319c5478c148a6f1694a758c1488e753ac5018c7f09022ffc33e86012c3609144ee86b487cb2424455859e83f312cc00e83e508e60c9c19997ab2efa14dcbcd88fb11e623fc435881710464e5c3d3864503f20c7e6238ccf132e2ff20fcc1f90caa0c7c618855d088a029c79784711fa2312a18fc67b0b4a265c9f6964919b107e6388874b138e27245e68be90dde157426885a5063e30240fc87150cfa28444104645af120c341e79027030a3eac2848e228a6f331461e8bf30dde1b72239c01d09660f94239870b2f560c9cbbe86452f361bbc2ae89c311f614dc311867110d6205c6148bc51e2230dc7918c348ecf3374a66855d0ecd0f961f284b3003a1e5463b879f199d1e563e98795076a1d2c4018c1718d22824503855f2f361bbc2688a010e2223ec479831f07664e5c13e81f918f6356c2d28c80900726c4c2c479598e21e7c66247678ca60c6465643e5803a11cc1f246ffa316332a1f2c7d30dde0ed429b8c3318221574268870b07c914de33c8537231632fa29bc709138512ce29b801d0966002c19397ab2efa625431a933512121e5c258c86b27220c3437f8bcb18a612c461746ff9156205c3a68767199a1bfc2b18d6a8ecf265c9ab8c0a8dff22ac4118be719b60bdc12c864b2ff118d65f88cc318762a1c99b44b38016007429b863508e612ca36ec0a71a2112ce19386dd2efa32fc2598c328dbb1c243cb8645871a2f94377855d30563dd231ac5370c0b5eac00e45378a6e00722dcc3b326965e5c50080b50af661dc47145378a6e1f4c00583b5312a166499a890911561e5c2cfca4318ce3054c7b8c828b33339c6378c3b0e12290c9c145378fa60ed41c687970a6e1664052859d0eee002a2cec907120a20ac3d0951b0ca653ac632459992f6002a29cd183018114de377800b2e9a33048c58c388a2b03a481042858cf20bc49f6853705090076487801c8983196c3ca87668963156c98540c58ab60314bdd44ad8df244ca062d31f261500760628bef00390a6e84e8e37030a40f2062c01d05360312138c27121ad123e34787152ffe12b214dc89b089a0a6c2bc85508537226cc63804d089a12fc34780cf05361044786802913a10a6e44d829b098a123c25842eb8dfa0baa258c4b1019e06fcb2a87828963033c0599265037e007cc3396e48537631c02680cf089a16743478577320e358c50b86e7251663c413882212f9621d414d98a6895b1a3c802821f147d101e72091e1032a3dba063d6f70941031600e80c5080e15e446a40c5803a41ec06280c7089a101c0eb81d5077e12b425889bb0a2a2874ac184c124ca1b6436f96e50b3e588c0e391950196274228ad0c324c913069c883b1227512c62ba88d4895b15ec46a4407877e070c0e096552b2e235a10ec687080e180cb5e40c78d0e1c54bff80c7097e087451f84ac843b123c34387152ffe181410e9697142e091c2bb8746895b031c26284bf077e130c22686870e2a5ffc2cd83130386125cacb94ad2d7a50ec2f3955b1bf6190433282ab075e3e841b195ef0381123e34387152ffe15c44f7821d142d031e22686870e2a5ffcaff849f0196101c4e8821d147e1a1caff80c7089a127c20387152ffe032c4e8821d13c20efc2c687972b2e123c39c81c12bde0ca4471448f8626113434387152ffe166cb4b955b1bf65e9c320866505560ebc37e8fa10e89087638a8605043a5a5a10fc21f0c0a21d2246c2012f95031600e8bef01890f9e1308fc0854f56c453940c5803a0314261889b077e0a9a1b4c4c3019e381c83d8797135e3bb42609008854f130c83d8797135e16ac93d40c5854e0314685986919750316153874b003a031465486ef0aba1344a63800b11f623e447f88ab10561e9ca758c6106d23254347800b089a631c44d842f095613145188fa106da32c440a8be3161e2f7c334892e86db5124a0a92ec86d332a43888c27077e0bd46c491ad22a60f3c1e593cd07620a7497d83692bde3f82062c2a7003a61a453f80c51e36002c63b86fd24ca2354c63889b0dbe15c421784c505d73e843a142cb82be566a153c97b09aa32940528a3b26b5099e4f0873e842f1c248c440c594f2342c53e8c470b96157c667401d803a4fc400e8267018a32f464f8c93088a329c2b186770e121d345138a230d261e5c268930f1212241c439939710564e84a758c5f0dfa144458783f91382240c24492df0a32085c25684b10a720db42fd86f3230103161758267018a33ec66f84451a1a) (ReplayFast.packedGroup 6 0x21a634b84bc90cf3a5483e8865807e5b82422c8411b6a06147814841831e060c6ec48399072369c0c28ef69073063c0c18dcc9033109c40c4829a05a2a5c84442d9948e0b64414422b845608a4010807901a919a63349094905320a4845483188fe11ec759482f94ae0aba414c15102aa3c7240cc421085247fa40ac47f1da5204636e88749007556c96992f68f3f108c21591f68f2b05bc36e478986f60c6437f4767a12240cc0c18f588dff1c2c9e893348dbb180c7d946b58d6a3c540a990948da7109c21091ae8d6b055c0a78f5e8cfb3cf48494669b06e40da32bcfcf06d64462322c5d10d2118d65278ebb0dc611fc74b462ba0523d240c190848c4b398c0c18e84826b04b4095950702691826856962f07151816213853a8bdf15ec9664173843a05ca2f6c3b92d8516e60c48f608b3f1da400e459980f226b2288c1632d4d0b163e396ca82e70b140b944b385ea0f3a162c2c5152512c60c48f82891f0ed43be43fb8e1a28f21eec5a30bed0cbe13983b5065e0e7a1e4c01d04c60ee43c496b4873b19641fd4369842a4582135c26b13a10c7e1ef8414858b1e4c13142bf9a7a0afc0c981871ba10afe15f9002832306447a8908d031e38b20c8d84d0322064c6d542bf831a37a2131c1cf043b0c4400e4217a7064b5c9f641cf803a03140e787970439073e00e80c502e6085cbd581cf057e0b149c8830d12561c2c1318c0b1a32336c1ce8c5284c723549328f2725fe3694484890d0bd222ac3d3869f0956098c1e5857331d50b16bd5859b0e2a1a1cbff844d13da3dac74e864113a2466c33242bf803a03140b982172f56073c68f8c57181e19bc15f8d1d073a337a15fc01d018a085c3438c0f1a3e2ac4b13844d13da190466f8665057e0f7215dc6811ed5098e1e782c514bd085e131801d02e6031415d8217043b166426187d324ca548c14084dd184241da10bc0c5003a085c062801d2f56087215dc26302e6031400e82bb06d225342cc97ab1f2a23ec435831f1862312c5e68f110c523cba18fc81710464e5c18f87110792265c0fc8cd887933024bf882808577007410b860505750b160e48fab030a57bc71194f5037d0aee46a855717ca1d749a1864484c705cc005801d018a1e5cbd58263039f0ed406792f9039e0aea131c0c5003a1e5c10ec38d11aa2f942ab875d11e6491c10e98e51f6a19ac621421d8e124c042584217876a033c97c82bb28ca073e12298fd038505ce10b80c5003a14440e7821d04c6451c0b9426394ee0b14684417382e6280c1628c8282e7098c93284cf0966314c3a681731a31098e2cd86870e2a166424797ff1a12320c62987090632098a15fc2151171098e641874d071a1134052926513da280432094f30db2133c1d981230dee19844838a6d1a824f3210ec01d018a085c28881cf0cd60874865826318fe5d2c4848823272e22ac15f914718290afe17a8219057e0b0499680b90c3a0fdcad2869e84c7007406282170a22073c10e90cb14864c0210ec1cf0cd6166c3438715091e5ffc10e8c152e960bd4484948f11562f44a4f8c7927f61a6c2f496bd10ea5d14aad8fc5089a3d5c500421d891e073c335821d1bda311210ec6870e2a5ffc247859b0e1211344f68a010c820ecc330859e82e71bdc0b941cf9562073c1628d1e839f321c5578aab1a1a11d40cf8711043a34740e7914718ad073e334837b06320bd431582190bde17b49fa977510724f3c1318823109a0afc1e481d1039e287a10ecd0d0e221a4c343821d091e315c17a8c8706322ac4b13844d13da2804932910328b619041d98f310db2133c37b94eb28e65a2453688311a6634d436945118f2e085c062801d0016144464185b925f2123c17686091a3116e63cb862518a5144600e80c5042e002c335851118ea5a0417682f525f23112288c01d018a085c00585b90c6a451cba58909104631fc60a81f90e5a2f442888c788c6b00748a3801d018a085c00585b90e1219ac3cb863527225a0231ac59f0a2323542bd85770ae614422dcc66b0d0e1c5424785b9182a5d2c17a8909291e208c4558bd1293e4fec34f901f095617a443a82152bfe02e415f45b98e1216e42478687293e167e2cf84cf24c9167e3a6859f1892178e600974a8b3f19ac6f6459d86f60bd410c83cb297a4fd20b9c2190ce2164c18c870902e62384b5488350a1a0dda259c4c320f60b168a6829f8766280210bc217018a167414f801d058a167c2598c728b3f1bc48a384b30dfe310a162c97b053f0a7c10b80c5003a0b142cec4c30d0241ec4d785ab025a0ecc7b583e59ece41b481e42c5a28e0b143b38c84858b0b1460b844d24ca154433782f50aae1bbcbcd953911fe17a43d396391cc90b161f2956f11f21bc43a59265099e0b141b297430bd20de4732429f818a007424780c5042e0a7c2ccc4c32c361204300865d1c0e14dec0186ba853f031410b801d0d0e1c54bff821d2c4e14dc60b8c85089a49944f682f50cde280436c945b0c821bbc2ae83b31e6251cc14f9539324e31ea29bc53718aa26c4ab745378d0e1c54bff87672c4e55bc47f87a7089a49944f68a010db219041d982f51a520f3c14f8faa858b0b146284217803a451c3cb801d042e002c1c6870b0b3a12c49c18c42842f085c4bd83e4842f085c0054511a0f64994373844d041208a448f89d10196)) (q (ReplayFast.packedGroup 6 0xed40f980c7027e191434880771e2602dc1d2836500160e8e1d18b3f14862cb21b2cb21163e0d9457b4139a4a604e42e2d5970ad90a4e3248909120a22ac3d08699299640fa09cc58d0e5604e414986390e72565c2e985ff0b8a5ce43fd84a1018e0f7c2aa47fbab2e155c456863500161fec1bf4635958e18d45d147fb8dde60ac3fd87091751174e2c68139052618e4acb85570aaa174c26e80c68ba71ce416c878d0e3e1cacacb855514021b9c26f92bf02e62914518867d0c56168c33486d301c6291c34485d30786050c1ee4a47ac4e00fcb0493950d225b1405982b70042021405e87c511261ebc29d822d047222b428282111f6d29160058b8f171a158c4564293ac4e0d0c04b82932eaa274209cc58d0e56155437381f50b1a1554514863909ba565c06381390adb15b45254a4387d6016a1d1c6ef0ca64bb4a6595fd11f61c244558cfd203e30fa09cc7391452199c3c6872b0aae0e8c2e282a3027228e499a800a94732424482886b0f424cac5df8ac717464c2c5ae413980162aec7da8b96818f04e406343a38c7217a42aa86e71bae0e8c521800b14721a241e24a398cce28e499a4a4380162e3c5c88b95172e1c24379982a947b39242b6c1410ada050a51dcbb725da2f0a51cc90927ce4e5c9df8ba71762240c5ce4a3195822b1c5629911157928be55f8ac3157a26f45644a29ac4e0a541a14293ac4e0a4c1a14869885221a210bc679042d289e0d29040944702848374a2181ba37f250fc66f25b91d263c98748843f1a2410f42e79da20b9a50dc3271435028e2af80a2941b00cc51c488b8e1a222a164c6d9059128262b28a90940f040c21d89f0940706dca4e49ef820e04fa4f2cb350ac62caa3c3c0fd2c9e1e1a4e9c34f055d272600481d8936b1a3c4da49c7803601a409349c181f6654a13cc3b11f5a0c9cbbe827893632d3cbf949af8d4664124d6c241046608e486846578cae42fa4d2c1851c1d12c672884b120a9265e859904d03063dea46fd0a12086061471d48bb91720dac7059071030a405245ccfa91b8206147cc463d9c4e40aa312d12520d23f822d1c6251d2d166e8488fcf034240ca1f2c8df0d2e22ea144ccd51b5a063477e4271a0f25c4c79c417392f20a244c641398b361134a7c413580f201f4b20409997a652fa004c173026a02640b480092c461b3a004c1730e2e04d404c8169001209c429f81d70a5a012409c81b9036e588c31e88710db60e141f2427182e609c404c452d8e2e14ac36a852d009a296c1644099813214fc0b9409982e604d404c82511172509204cc135001205cc2c68997008e03dc04c86cf04aa10f43c388b91a96125c2a284cd2cde473a04cc997001205cc09a85a30132238c1d783b304da543c09b81bd2c460e8c36d8870932f002453d8173026a168c04c88e30dca0ecc1268f2924a50266004817301321632433c867243d144611a8d9887cb0ebc28883e4889f3c1c82584ef20ad032e065844e925703540df4135826a002454947498e2e14fca61429da11e40c40c28e2e826b265c3a4892b026a26941d9829d00121d249478782934b1d240248a01132f00240b98749132e04d407f83af251e3ccc1f2499780121d2494783af1bdd1d260b980090e9104d60048173026a1c5c29f87490e8606e436d8385127b0ebc8d6492b83721f4a44bd1c51c6e06547b3456fa07a3d9c0c591c48303130c2c2413582e600242b783af026a300c04c8782826b04d4370977d030121063088a0c8adf00243d242c58ade0b1444f4181a51e04b40c09507026a1504420852a90cf1a5c9194845908a37ca432cdbb1bf1210638e95f48e9314fc3a448398c664fca417cfa3030a372240cc41d084647ba32bd05b030a395231dc24120c9182607d94d08bf3079c8a745a38e2e04d229cc3c7227500263cb800887bb195c8be4099813254ea1b3cad7103109c607c8f3283034a3c0df400982e64b340b984d70a02067c2bd85610ae615dc46787172a1e14c431d8135027204dcb6d8839030236c492988e30a723774318863f08a2114c1d7802b071a1f4c4fe89e7014a06f4304808d1b2a0b6477d879f04e20c3c14b882f0b8e0d9c0048e8f048208e40c78e04801336c44cb8897001221046e98f730b463cb21b3cdf31d3e24f2138c697047a265c432418182e618ec0c080fb225a494a0c0c1732b2e20e43c685312db6543c09c8717026a15cc467863b0aee15ec26b8501033e228c49592530c6e1144229912d005601ec2cc88f105b2171c7898271077e0e3450089e70546023479583670f3e219c4cb8897001217e41ee91f10d2e4562004c8bf118a1f84031803f000e00240c08e8a87bb17e41ee91010d2e437a44bc53b2dc2225c448803f000e002445087e103023a041ee8e88932f265c82c81831f0d265e29d96e1112200fc00380090fc2060474848679146219c432893d216642ec4adc697014924f629d96e1112200fc00380090fc2060473f48659d42219485e492bab2e15ec0e1483982e6158438b81350af60eccc6488e2855320e46f24295852a0aa432046d58daa1b6429648ed88fe54a22dcce350b7240e246fd2191efa13bc8f948bb9f1648bc2779204917304dc1c5488d9c3a3ad46f54887a146061471e486da00e062c78b44e18a3e138240ccdcf22220534774479f90321e7c90e842523e1) (q (ReplayFast.packedGroup 6 0x234b2a85e90aae543c04b858d0f1a073c00580c3105a09aa04bd627011a5954a87858d0e561c7c3c68d29012e002c0b9809903d610220b9c173081259540f5c3c10357439c51390f3223505ce2f485570ad9025eb13808d0b1a1cac38f8d290f1a172cb2a950f012e113404c80c70656565ca98817306be38940d58687093e4adc45d41aba55222ea0b9d6270f1a1c7c3958d292d561134b2a950f018e54c4acb85cb076251d4b048687093e4adc45d863c8133113419380c7140227b43be8359078a033416e8ace812f589c046858d03561cac38f96ab028a01dc03e8d290f1a172cb2a950f0bd2155c19583c1012e17fc2e8835f0132166c0b981ea81330f04b2a95970a120a6404c83dc8ba3589c2ff858d0f1a0f04395871f2d56051403b8d290b965954a8785e90aae0d642e88a5903d61916873911b1d9622e20f5c3c1001618f446f846703d6191454586bf1c711746b1385e90aae171472e800b0cce119c0f593fb0e164bfc484890527ce1e849df875d1769025e1e096552c1251d41d8859b012d06aeb13872b0e3e5aac694878d2caa543c2ab89650a9628044f697ab06b214242e881ab0bfe1a24a2341abaf5617a4b0488250c86025c00581ab06fe159c2b4940f17d506ae36188c3120a1e843ae881b196e04c40d546c39f3e371c0c28fb0812f002c0f5870b012e28e4980837e8d7f061484f45cbac4e1c9cb30446797562efcc348b8688670ebc14d4365adc20f1c85842a58492377a149d3072fb104e64719597027109be5ab856316a9031e2269265094a381c26e8639018d06ae66684af19cd04e609c81ab1d32401a0d5c1a503563a1a09cd0f92149032e3c195971479025e51c8774811b155c04b808d019609bc2c6871f2af2238c0058a0107ee36c42f48293113657e409c42938bd21c2c149426f811a032c500858d0f1a09bc44d83bf0c6909be046858d0f1a073c005855704d70a842f4826b0bfe09bc38482928197589c046858d0e3e1cac04b82a50f1a1ce42f48557039e002c06183b1075e0ca4a3a826f0e120d9422680cb13a10d962f4855705270a8497f82930dde0d92061c77d076a07cc3619336811b023492a80c282df25142e58aec8187023404b858d0f1a05bc00580c31402499420483c1136e439c513856715162c62137cb19166e4bb459840c3ac4e025c2c6878d02de002c046844d0e720b6421983b1075e0ca413e947513a2070c137806501860d8c49d83c306263cc4409868708ce58243098141082e3aa420490e71fb2289c7668a8b1baa441c8154433ac4e1634005844d0e3e1ce439585e90aae0e3493289e708121afc0f994710d1e381c24f89b7019210cc3ca93728d7f1afc361c9050d861e8459086d3ab5e2c7a35fc679253e4bfc64d80a50d7e5f1c59b46c39212241445587a1265663e45a44467893e119c34386c288132afc56391b1158905be046809711c616343c6873902de113419489d100ca0f0c46b416fac4e11342c687390f1a1c7c395877d24ca279c26f83c5028651c4347816f1c0e127c06484330dba4dca046d627012e16343c6871f0e5617a42ab808d0da655e4a8795a12b32238c0058409078218d67ac91a309de469a204c3f726960cb420482a12a2a4cd431a8b428da702342c687390bd2155c369800b21ca0a8445187fa94532b1c0028ab89147228c1b246d3811a025c471408dac4e163438f872b011a0a96ad081c393ce0cac1d7408d812e16343c686d30016589c39c85e90aae15b41d883af065251d4195836303860234152829109ba137c2a58641005609bc45689b721ce25d62b48567164922b616f83c28adb0a843fd890506ca1e8445197ab0ada0a4a451c63516921bc458047fba53e4bfc3848abf0ad22c92369c0970b1a17a46d887390da51b8e2b3856912f6339a369c58d0aae002c16c8ddd108a0d7477d837f084e19ac32285670ad232fc6738a51096a5b84377823d2a7119163228691974612bc5cb46458cd6109c32395af11f623cc45592471abe4bfc077823d0e1225d4b704635920a1e84ad782928c572c4c5968b3716060c6c2688709261e1bdcc5045d386364a6a2b6cbe50eb90a86335867716550a5636d9156812f565c04b862d0c620a842b6858d1c0e1ce414a873918fa494c0e7800b0dc63aec4f285a720a50a56b1386310c5a0a5433283b30b620cac1b1456d812e155c2c687390ba6565c70382a10c62155450084cf0dce135c95f856d0b1a291431a932b115a1bbc47c88851b1a18ac0058ab9157e245455b462b85b2228c33e82710c56168c33486d3047a00fc23f96e100162dfc48a8b748ba7589c39c86310c5a0a542aa866507661b9c2d8836285430a84bcf45d1878a3eb21d1cb4125da2c8a1b2c9050f421d5c149c29316410d0e51d8b9883d72e544bd8b96838728c455d4097ac4e565c04b86370a9644b43048c7d0686163404680790e72279c19583af2ad607acaaf81150bfe06fc0f483c107b9025e9298096827354545768b0f128a2d0c2e58b44812f16343c68139039e002c39c9597038615540df86e709ba137c2e992bf012e18e406386672b2e17a43228f130d1217441d1836515c91916333826ba66a24143d0826b29960a4e1498b4884d72c5c58c89bd1639025eb138343012e09ac32045d38f1a073c39c95970bd228a46eb86390cce) (ReplayFast.packedGroup 6 0x5f0c03f80810efa04f40e1456d811a1e7c2c6800b2db614c43719627033e595430486fd064e1b7437487052b6a15b42cd479f811a16340cf85572db614c4409808d0f3e16342ab95af11fe1e9cb9f837910365f0c8a2481badb614c4371800a8f3f589c0cf808d0aae5954b6d858d0a56182437e87950dba2594382879f1027178c005479fab5e44ac00546e3a4ca1554229979900f602cc3718ddc8f2b067cb2a950f07821714322478980fe0fba36ed6270dbe5f0cb3087448d7f1b4444545a391c6565c2d146b7a7d262dc348c6ef2a15199e32a865315a118f63bb9387165118d6a33875b0de22bf2315c6590d6d02d6acb80b5016e292c00f80770279023604686278f2e16322e9cb9916e62df42e98b8e86d32e2cc348bae8553589c1d9836928d60aa414a88e30b32654a1cfd6272b2e270405a86bb1f760b921b4c63913960e7a0b7c16f161d0b6630d8b10859f186c58342ad89a63432154d46b2a120444a14829484034ca40f940a38fca292cacb835d0c8a1a5c0e18251061d02361b4808d163e2d2437784dd25ea0aa2046c4dd011a028cb2a950f06d2155c15682cf05b225b45898b210402267c59f8d6915b90b6616c877c859f1dbc16797d4855b1dbcb2a950f05591826b2a812d025601dc00f84df24ca034c525436989ba0da405196552a1e155c3b781cf0bc62efc2b68d088bc71744bcd88f3248e4a144619815014917463858b95175661a437786531ee90da61b484dd80161632227cb8b175e61a45e1436981465954a87876f039e02341ee836907821374335874d175a2e24385974b063a1344c388627120e4f345ae86f31ad22ed21b4c08d01465954a87836907ba113c2b6870b2b6a166ebd58bfa8adb159c269c1cb2c19113eb2a950f0ede073c5cb974b0aae0c9ca3597ab06a228e48a2926486d35954a87876f039e155c096812b00fe01dc4b08027003e044426f926501a610345258555088618dc575896d175a2e8c34895c317750d9e1c680a51bb90cc626b85c482430ec473840a38b1a028c0058121163e2d24a6583298dde23cc92382a99186627405241218b1a028c00585570242543c09787170cd623944b682998f122c0a090c08d0b1a1e34051800b0aae0484154877d053218d44b683b10402526c59f42a985520b3c16cc66b12da2c8459b8709042e2c4c1009871167e51d456e4217ae9624143d089091156208c1da97ab1eaa2b74bf698f7042e2d141b48b2c8553589c80e8173136e050c0a083c130fe5d2c2aa802500fa0aa431883632f5652ba090c08d0b1a1e34051800b0aae0ab409081c0840316443a6820082431e34005879f02420b3a100cb3716261bcc38484d121925d2a090c19f06ce002c4b6895512a25d2c48681bf02421e9cacb86df228a379c1bc965107960f346cd82fb2e3d0486b1386fd00160cac2aa869515ce0464318845108a61c1438a836321ca450c015930103de08041948909120a607c06188170f423d540908ad8859f0b6450083b31ad2169c16742d9877e226c2d3862a859f1d3459b8b03167e1c2426885e2855b155c0b9974b120a1e8415695af166e159c9a042ad878204e41e242a9920e24149e787a12b5e2cdca6e8b0282731f9452589e7234204e214cc3af0c6907d6c468b0a83871f94525965102733b347678330814702342c6878d055a002c14c871709ae1e7c2ab85550c62110c0bd8d670012028c0e18a01078204e20e1d62709ae1c5c2aa817b00121c2ca87812f0f1a0ebc0e183b3071a1df40fa8ae7014a0f1437588c30552241c4828215279e1e841bb87570632320a051c00913122efc5ca94c716ee2ecc329812311f60fac051886b1e32061423842ad8b1a002cb1382992a1e1c5c046856d033e0ab437e98ff2b3250ba156d6270ada067c14c84d7011a16343c6879f0aae49542aa86310c6e134c1d781c307661df40fa8ae70dd60f14a3482a9059e0ab42b48c6f06320dec7ea42ad889e23bc0c182ac8553589c16c84d70aaa18dc92a85310a0221d4478800300f64bc489698991df621141548d95170a26b402196e08adb0a6438b84d7011a16342b6817b0aa915b692a96270012135c2aa86310c6e134c0e181f515ce1bacba68b790d220dec41444d3ac4e238c33e8f650c121a5c13842998b1a1e342ab81cf0532134c00585090ace029430d8d088a1317146ee44d38f1a073c005835f97562efca6388f3248e230c0cc80a4853302342c6878d039e0a64269835f24ca171436f89b706ba21946f38a4b0c8a1a5cb28830e86bf134c14c808d0b1a1e340e7835e89bb5d2c48687a70396427cc0390a686bf589c226926509ba45141af901d075e1f94525877d2b2e0d7434b8ecd04a25942269c299011a16343c681cf0aae002c26986fd0cd61d342269265099e13748a2835f06f20d3c2e1896d175a2ed438493350bb61644379890716ba4f341d2831d1711134e2ab83dd175a1c242688b79172e19ac226926509ba0d7c1d98d69176a4bfc1f58907110a284a1eec55712d90d7e471867d1eca565c34b84a5094209c4b9484d2853316343c68557039e0a642e28ddd0dc6002a14cc1cf001625b45d18bad0d22158c4cb8f7f09de47d2135c569222d07ae5d18b79175a1a4409185631efd05ce563896d1591026672490352015025e8738a270ace15a45458cbe811b)))) (q (q (ReplayFast.packedGroup 6 0x4f426484cb0aee10cc3a3963310ca0ebc1e0876690cb1df450083c52c520eca40ccffd16cd1adea0182df05b510ce350886508665d5c35883af11c51ac6399872713da25842a589e70d2910ce35086a90d625b942aa863f250e10cc3be82a9078a626446482ae800704f404085770986132426584ab0aae1bf47d0933b0e8e17a430380030c8b0e4c1b2c64506ca2ccc7088b308c8b2c5c9768b2687272cbc5a08b230dde0fac22290fa86cb4c3c4848905272e1e84481946716750c8e59c819916290a762ab82170d6e25d4517421796722cbc56480a3168d000e040813d099615dc2648fa10e8e28740a286a110ca181c35498310d621bf499d80030986104c17586df039e15549438d970f06195c14e8f7913ee595440c823d06c904f609e8217010215dc2ab829f0a6210bc38b84d706ce12ac92a84cd0646166414a87470e8622942f486eb0eb623ec45598bb163e4bb459e4329963e28b4577432386ce2c8c5a58b2f2b5e644433688fb168222ac37d86990bd221c214fc71711c9085e09e80810aee14c4a87842f2caa4954094878280eb01d438b86fd0e860d144164211827620a401288e30aaa1bf437d82111e520eca09ec557027a085c1918329053d0c8e385912b053d085e10b813d010212ac2ab8b2316722d2c56486ef09a2266c579848f0c322c5210bc13d06ce02042bb8557042e1c2c4b68b350dde61ea10bcb3909a21bbc59c819f0c322c541c9819f00c904f60e7813d042e155c4b6835e827b073c04085770c8a631409e4217839e02042558557042e247c5cc8bc1174a194c995908711f62d7cc88886b11562edcb7983232fb1247e0408217318a073c2bb813d9792527409e43698aaa4a1c5254217839e02042bb84ab0aae12fc262864517324cac47c882b06d253ac5bd82eb0e2a5eac10b4645839e247c1e092650b8a26dc322491f810215dc0e78065898a12fc2cd89e714021df493285c5078a1b6436f84df136e5b94347806505d61cfc0158a4b2a4a0ecc12a891f21fe529a09ec13d2df61e0a1c9c393099a01fc0a08bc88d871714284976f0d852586b13958692b7589c4d744e1ac4e1382165d62705952556b1390ec869b589c1a64951ac4e63c2352d6270d492516b138ae69277589cb6248efac4e566a46fd6271a5922f6b138d909173589c64742dbac4e0b6a456d627153d0a3eb13828e83cb589c0f248a3ac4e22f2038d62700e113f6b1384fc80e7589c03947a9ac4e1ea2245d62709152226b139470851b589c14647b7ac4e1eda13dd62704f52196b139952908b589cb7f482dac4e5682414d62731b1206eb1396f89027589c9a847fbac4e27aa3f2d6272fbd1e7eb13975a8f2b589c4b24789ac4e5a1a374d6272d551b76b13971686ab589c1aa46d3ac4e5a7a35ad6272d651a9eb1396a48d23589c353467dac4e5892334d6272b311906b13959c8c4f589cacf45adac4e55522d1d6272a411676b1392888adb589c96544ddac4e19021d0d38719e50e4e03b80f702823922166c71705d5085e5af8bc1177a45ea104ca09168907ae30d8b08818761e45a540a394124b9c481408d87aa0ffa040c1eb011a5b6c2988557011a028c06184dd2db60f8c2c68797010208245908b3716262d243849301121221ac4118931165a226c2508af101720f9a104c29f11f623cc4359247042e0a8494f92ff13ca1c241044217889a226c24f868700064cbc0b7c16f16850206b1387970aae1374b6d83e3042e102423a844d24ca128424f945b2f864514343868f115a01ec0409573203a000cb398ecd21ce446c7ec8ea91fb61f9411f8ecf2a65085e15087fb1212241443587a1053e2c8459689311691082658c89311649030e313808d2db614c405183e30aae1634005839316422cdc5a48709076e08243be80c3307e0ed4a5685e903e6085c5a2859d16050826b13866b0e122b1c2b38775121221ac41188ab12622cb422684a1093e02e431686870d1e2d140f9872d203e0bd417b8b3f1e1e2b742e48209059a45921c9c0a30b1a002c1c68557072625b4052439386ce155c34843678c8e194c58f429fa6561b4a138c6330c721aca051c0a303d71e342c640a38b1a028c04685570f2e5b6c298826303d60a7c18783af0ada1ad4c1f859b11c6168c334867d0b420fbc01f80e3084e10e47b288892e7209c434b823f130a17ea1aed7c107e50c3e1c9983e853f16343cb96db0a62098c005846712da2e5c5ae899f171107ae1c6858d0f2e028c046829f04da5eac2b681eb0dce516cb3f97c3074201ec4448b8505460c3c6ee835d12b621920f5d7ab0ada5b6c298826300161e5c2ab926506be25b40f5429f8b1a1e5c046829f0db2516cbe186dd00f6020405b831506ba2194187869706cd0a7e2c680a3011a5b6c298826300161e5c1f186e9053e589c2ab832715ce0d8c0f7835f12da2e5c5ae85ad0e0b2424ba546e98ada1554c1f859b140218c41ac87028147189c05146e390fa5b222cdc023005211444e8456d825604b40138788814702343cf81cb0ada16343ca96db001614c40518cb91a1205d42b3900e81475b6c298819f0dc6137ca2d97c300fe451409e80a28adb072c3cf808d071a1634b6d800b0a6215b40528d09217642dc85787090a0e1dd448587ef036a02e423e84a119ed15b604696db0a62067c2b684df28b6) (q (ReplayFast.packedGroup 6 0x1a3c7b587828187134437785350aae04c409c8b230186392447c9597110a250427a413982720f143be4139827207ec724413984f61c9409c420f88e623ca104c66b0e124bfa0fdd5971ab907ae5cc8b7b0dde6154a51417780ea025c001853f0ea2155c0bb831104c6123c1948b4a82ef0e34052853f0ae614d4a4081770e262fbca2c941704f607ac59a8509175507ae9b08b6b17422ee42d292e707f505de1c680a502ee342c5e084d3169505de3a8855706be05dc2f18b3482ef0e34052936080eb025c001853f0ae61d442ab807528b207ac131817680eb025c001853f0ea2155c0f5826302ee1c4c5f7935500722cac0f980751622654459a417782ee0b645a541eb800615cc0658097000614fca4085730ea2155c0f583c123ca42a47f081a902e610245e041eb812e000c29f81eb0aae25b400183c10a7e1d442279481035507ae1e094810ea206ac233417792da0c8a090c6530c9a334204bc09709021abc30087150f2e000c2b8853f0a8e1524b0d86bb0cba19fc80498030446381c87541058d023be2078d45b1149025e078877d012d03c6001853f0a92151c0789009012e4fc42b887970ea20f1450090130dfa04847c085550dbe36fc08241218e4a3d2c082c8ef037d03c604b877d000615242b887970d76287484b93f101e216ac15d84c7020a0f12078c0030a921e5c2b886bb0e4a1a9c29f873111de17a465193f10ea2155c078826306ca0e8a078c6bb0bd220e44e583c52eee0e7c5e48783145d025e00185470a7e025c140859b0821025e001853f27e215242a385710f2e1d442ab81fb012e0c24804830702ee3e04bca979f0ea20bb40e28735059636fc0e081210b3603c4ba4927c838b39942aa41778ea24fc42f486070c221cc439e87251e9623bc3538121038a083c0bb40978f2e000c2b885470a924fc40fd853f0d761844398872511de1a9c5408ca30d7643f439e86110bd220e43a893f10aae08247a78097075e6454c27955f0b5a0cc40bb40978e7a4fc4872873d0bd20cac6eb88d703d6025c10b42098ea21ef20fdc3c1077e1a0c7a790090d7620e450e839f2fcd05de2e9817725da2e0a0bbc6ef0ba64bb45608b9d02ee2da20fac4af1262236c34e41a7a7aa10bcb6e93dd09b105be18d8952800715840014005a9d653dca6e400380064fc40024075868205ba002c0810aee000ca2c8005295227140408577000600149fc863700ea1c4c5f798c5034e15543d286d92b0a0b2c77f84cc83e7155c5788ae903322b8a0f5cac715862ae455f8abd15762ad43a585930ce60984329844525ca1692002c0810aee000c00281eb0aee032a0f5ca0127e263140d3d4590e2631f431686370aaa1b64b72910f0e7e56144599623104a50b2065c713257101d60819114800b2fbc001c0810aae000c0028075165a2c845a686770956032c59b950f025e2d3414f82988197111433b930f0ac6242443588730642122459f83f707f252b45a24075800a000c5a680810aee032a002c0050012073c04081a7140a002437e85770e2e21c42a286e90e861e1c03a41a7800a00240e780810aee12fc26282cc800b000c04085770aae00145a681a7158e2c8459684ab088a15a433b947b1212241c435887327420c842448b3f07ee14c4a568209166d069e5a680cb897e130c262844d16920edc3358b2109565d2c484890727ce22ac9e7945d125e62ec34f8af115ba17a417e90d90e8e588459f8fa107d6538c5818299240207ec1774005800a02042bb84d70a62543c2179655034e132c0f582cd03e500160408003000a15dc2558557019607d45cb8ba3175a19dc222930f0ac624244358873064212245da83f707f252b45dd41f584d608440fa86090a1107d61c481f4842305042e28ddd06d21b7c35341f584d61d1c55290cc8197020400180050aee12ac25f84c3098a032c5cb8bbf2e9619244848907115620acc5d94eb0bd22de47d087468197020426284bf0aee07d430480ca83eb0bac032c6df24c900160018cdf178602042bb81cb00ca132c26484c319f600141f4950f059a588468b965522062932002cbc31a1a159468680051785019604080650a62543c2179655034f135c92a98c5099a04a4c848079042101960018d0d178602040328cfb318a15940a082ac80cb000c5e181cb00ca0f04c128cbc80cb000c5e180810aee019209ec70d0615000e040813d0006069c26484cb0aee0b34a878841026e1d1ca15989724a5069e0018081027a13242658577034e0f04166893c834f02042bb813d0006132c26482cd0a6228043be88f1034e0eca0f5c2cd03d507ce1d785552e7a238a0f5c77d11e20aa40d3c3c50c0258a2002c1310d85000e0d38433000604f40408577098613242ab829d000a07cc19182cf03d6194c33b86ef28a107ce1978a0103e6166c1d9840d07de35a435798b70c6a23ec4799397248e4cdc59c8b2f0b4a2d1a002c4ab0aae17a430886070d620e4c38582cf03d6111433b86e501721de400281f4853b130c25587470bd2181c3008644834f10cc0018081027a130c2bb84ab0aae0a743a3960b0d421c2c43283c1059e07ac2228677145225d452a8975034d1a863a58b39165e2c1456485650dde1344388813129ba0c646a394b4853b10cc09e80810aee130c35486070d4260c430085e9053910ce0e780030102) (ReplayFast.packedGroup 6 0x420c07681290aae05241ee8d6f1ada3d1c08483e71c4634540e987f10fe61fdc3e087d727861f3442b885f2c86248c2688711063263b437b87b30f6a234c44080a91d72011c001853509ea1084230835b2dae02bc3fc84bd001a192c2f991ca815316cc4b496cb010e1164232933f01510f9e7a383bf210603b4094855707ba35bc6b683e922e645e48139719252e060c3f893c90d961f04285850f22ce0c6437b84310f66220427a835b045a0df489c816d1c660f9a1f4c3bf095614d42c643e791da3ae21dfc3bf0aea45cc813810d22f214141f39171084e06bc45743bf87de3d1c0b19177204e04341f3917122f206bc1f48e2301f20efc20485012b2e409c75c8db72aa6229c3b781eb03b10efe8b8847f077d10260d7810d0ad6227444f87db0f8e04cc02b968b077d0fbe81383e722e245e40d7840922ce11ec28683ee8813046cb6d8f6887df546447543e78afe15e48b9917707ce13ac8af43e78af2438c2a84129a1060f742c4858b204e043484183e722ee45e40948e23132a02247e14129a1060f9c813843b22f204a426183ef0d960ca48b343efa106037c1df4129825211d41f786cb114e459c24b8eb887df04340a480df1d7216bc8b3850d1c360034bd743e98f0a063404484632a9202aa1f3d177030e409a1eed179034a409a1dfd5971d710d760b480f91e8e409c0c591770aea076400495590166008c1ae80b687471a0c4fd90090d710e4e265963c866319643cb91d4834f14fc3cb83930e8e0cc40b487170992130c26589cf0902069a1cfc55928410cc629f87170f2e0e4c43886d90a5e0bca040c53f0e2e1e5c1c988710db214bc1988081312e000c9204081866214fc38b8797072621c436c852f0e8e1b3c128950f02be27ec040433187261e5c19898970d7615e4920433187261e5c43886fd0a7e0cc21c9c6010c1e23c429843698ad20cf21b2cba514862eda1afcb4d166e2cb44e68b44810302042c7433d80b6348427787f4866357b43a3432b8a7e63fa194d3a70a9d0c8e95481e125aa5af2185c59f03d50c2601f80e5005e5c7a182cead06d639f2181c53f00710bce001858885b3362c49d42cf88fe3c22166d6db0a66150c29542a9914a1bec2e18ec9302e0d5480d41438cd2050a135c99f04d50a76b40837b2e960bf437f890d13f21e9cbf04299874e0022137c6492fb107ae0f581ce84d719ac325825d0d920be446c894b07961a7c1e78239085205543634223844633343c98223199a15841118ccd0532318ca628be116321bf41358ccf04de32fc33b870109820e9c6658c8b003a0be412e8b8f2a8a5ef214cc26b199e088c6668299191658745f097630ec6332a14cc38d053109be1118ccd04d60a74a778c6304de331cb0e8be1199e5d8c46682a9199509be137829d04e6088c666865f0fc90aa632d98ac853b322c1358ccf0446333414c8c63298a2c645f0801d171e072c938928510920a74111856119990a661118ccd06661584256426f84d6333c615867904de332c14c8ded18c50a666658c2b04463334a628be105e62c64135830d2296652c1d3801d078509be6158223199a09bc63186fd2b9109be1118ccd31460bb41378c8b05322f8432d91270bd24e94a0d8cc6853309ac667826104463334a628c6305320e3a137c26f229a2f82137c223199a57dc631865b224e17a445b894d198d09ae11193631999088e1358ccf04461d44553826e844709ac667822327e2332a111cb190dde09ac6678223171e64ec47f87a72fa64d3c615426b84d61354645426b84d6332c1118b8f05520b34479924728f64cbc65f8cc9098618043cb86ba859b2c641118b8f055a318c154826b19961c2c3b98cc72f562f840cb8c2b0f2e13ea156c70b0e961bc418c837b055a1d543ab86150c2e4bfc483882b279a0b06273833c855b1c2c47c88f311fe4f3c92387a729ae230c0d49278855309ac66582ed055230ac1808be1055a318c931837b0b9d0ab6176826b19960aa461582ad0ce233241828303146e1bf43cb89e126750ab61118b8f0e1656cc58c42a985da1dbc11182b70cf20f141548be128ca5a0463142a98e16065c58c426bae9624143d0826b2ade318a135c223171e1c2c1358c8b163256d4bd58be084d7088c5c7974b120a497c13542238ea2088c0e78b18853f000c2c3429dafea5f34665426f84de333214cc67910864e6c411890d265e0b04b248cc884df322c6158261146a28dc519831d25c2210c9cd9285104622ac486884904de331c99b8ccf0f16332c17a866f0c8e4fbc50a84b307ce5bac34f838102aa037cb1d426f98565d7c64542238622088a135d8151631088e00e8b1884271e3406541f383e6088c57441f3abbe2b8cae3826b0a02577c1098ae32b8e1e340f993f90c3218dcc17426bb13a2bca111cae32bbe2b942ac98e10c362bca108c479267d07ee13785670ad22faa0f5c009136600720bbc907118505ce071847d0d1504e641c82e4818757fc25086871841025e7c0855480eb05dc32380030a7e00e403a87510aae025c0cf8263091e07cc4b6875d0cde2c8c4ac895d11fe0bd43d383cb1e820f3c1c08155096a5c6a04bc097000614fc0bb80750ae215cc1ee94810072030c5e48bae8187191c29a87510aae13440618173173207acad788fb1d06205c08d97ab16be421cc448ba516de))) (q (ReplayFast.packedGroup 6 0x5adc0248927261d031600d8aa304ba0874062826312ed087600d8aa304ba011c02680190942098c4b940c581662a8c01c871904ba006402680c513060fe410e920f095e25c210ec019009a011c16b8505065d031600d8aa3043902ce023804d00321284059801b04ba262c55180c4809309742414019803601a4033804d009200642bf85790b0614ac18581d88033097400d804d0032011c02484652a7615dc2b881bf0a5625dc32b84592162141441744658166019c03688d509990d6e6e381ad1b3909760cf825c8167019c059801b00d24fc423287510102073c0ec4201889a12a2059d3f100d2019c035806d04020d6c05996b686b708040238049149611941ad84838036157c4b8435b8e161194026804706b6258c3ac88f3248e4bfc33b925b12e50d6e232827d06b6259c99b89050f425234a33897f12d6066c4b1446787720072232c46509061d8c00d806900ce013402381d9003a496cae8846714c5120e3b1806900ce0134023846503b2496c53185ed08cf019c00d806903b201340238049039e14ac2bf8581155111963b18047009202cc0df899288bb39942a64459809a012421dd23132aa485a1cacfef035a3b721adc26906021a0c953432f902a483218ac909261d04e6341813885af013402380491fce11fc73a40998876459200dc01b12ae1e4c00d8a9312ad006e00d809884bb019c03481d90167011c0248a4a8037006c4af825d129e011c024974b120a24343d087a72ade24940598929303e10c40df81c9079d02ce12e894f0036257cba589050f4255bc492925f121222ac335864700ce00648628987123a4b8449f82570cc2526c10585e9016654746af425d8036257c026804724b624cc33b825d03924cd4482890d24be1e9c93c892505ae24a49fb8987123a066c49f42d7809a011c92d89330036257c04c825d0cee4cd40e4890d0f4e49e44928751065e5eac0f993711239097604c8201808e01240df4099808e012448c8a4b00d2019c0ec404ba48e4cdc0f9401b80364fc44a7401b8e2601a4025804700921e345f7801b1252097448e820112421a34c4c93552f22026448c42018d26019c03582b705ea0d6a00dcbef12661e34389804704020c4448c80bb003509761c6874b0ea2019c026804b0032011c024806b04fa097432a80b10762116438c89470b261194233894f062a0be470a8fbf1d5e442489f85c905ae1a6c9a286cd11a61b1422e848324be545c1ca446788b201a4033846703b21e3c247934688cf119c48c978b091f116438c8947077640040f944678ea20e3413e83b1008e0124738446588b21c644a3804d008e19cc550893288b301344af90c50ce219ac4a386af129d0c16b05942f060a0f02227c4d70e2e229221dceb708fa45b2219c30d2f1202a2178c2f115b510c617a81f2881300740f944018dfa27cc34a43ef8bd644da1f4cf352afe1cfa1f3c44d2a461a0442292da87bb118428a43bf861a02a21aed47729fa0c1638d866884d719ac1359314830f16dc488834c82fb061c9e4410f821e05f409f401b80ce0efc6cf83051d7e01a403593b5060a3afc00d835d1cd250a41a88ec286bb0c1475f804d1dae012473e8067028e0f7449187cb0fa21f543eb889907ce4ad40cf835d11d50f9e01783051d7e013476b804b1d5a012473e8a230a223b9c39e8bc71dbd0f760268ed7009239f40ca818f1dc63a8c7728579094215d42868aa90a56294a182c04b00920c121dfc01901650d762868ee486b70c4c0544329ab2654a2162c50516b10ace46a832885471c5c3a1924d106d05f6291851d0da502de06f90e109f102be07b8e6e815302bc96680a91f9202bc05b917302df0584024813f004a285a05bc0a91f9202dc7a395ef015e4b32094c43d14e902de05784ed22ed02be05791730aea15c48b880a91f9259547a380b71d722b2c84180ed07ba053c0e987f3278615c48b88575210602a47e480490b36565cba482b2816f420c8bc9027029e060c49640af81523f240248535000615e48bc80af0a02140c8b395ef01523f248139171084e45e40ae85351e8e00c40a980b71c4603e4acb89f71d7236dc23f81b12a521f143d7822d1c26556205bc03101523f24813917922e205743c28189016e067c0eb81b713ee3ae423f95292d9a1f148af87af045a384a05bc0a929fa3f22057c0b701523f240248535000615e409480af204e388c8b8842722f202a47e4815d0a6a3d1c0a984f12ab2138c0b78eb901e606dc0ec416f8216022423f81b12a9e2884b6582c508b211943e287c32db6214c3e787e322ce5cd40be816f080104a681380a91f92012429a80030af245c48bc95971d7236dc23f808f036202fc3e2889302523d1c0a98604825302a47e480490a6a000ca4e81b922a502de0548fc9009214d4001857922e2109c8bc812901f2565c4fb8eb91b6e11fc813808f036202fc3e296ed016e007cac58f4706ba00c40a9913922960a8c61687ae8253244c057c0a92caa3f22054c12f077e420c09483dd015245c42b8917922e614140018047119e06fc4bb40a9815e02a41df8129138e000a057c0af1d7202a41df908322f2409c23f95350a1a459cb3a827b0862009cb5140afab2e0efc7118f79077e420c076814907ba074c3f993c3015e5b5c8af96db22ce45e43659026815f022481340a9877e) (q (ReplayFast.packedGroup 6 0x178c384919306e25d8c58186fd0cd6326c482925f27ee2c4c161940f0bd20be413e869307960de41dd83d1167e17ac5a287150e8a1e5429a84cf13b50f463358c9b120e4e842b3870906e2503c2f482f907a213448c981310a320fdca5683cb31d619ac64d890727422d14504992487a319ac29a8a888777067c2b980a924765e4400180750a6a2a2459b43738782159c8f2437188da067c161940f0bd20be43b783cf079607241bc87930e8e52041b9976306e10dce3c9819f0aee0f0480543718586503c2f4866b15f62bf43848567193617ac4838aff279e4e8438a837103e61a24a27887507ee04c410a85190da24dfa1b8c66b05862bec64d89090c960be412c83731e4a1a1c57c42c385f2503c2f482c30bd64cbc48687a70cd62424455938909560dc43678b3f0df60cac1bc83d1039216ca1b8c2c3265e24343d3940f0bd2192c17c851b07961bac1bc832a85870b0ca0785e905f219ac1dd8371079a0f3c1e581c906f216cc19584ab0dd65bc21e6c66b109621243d09247328251521ddd40f0bd21b3a1b8cb2d299e2d12161c37103e609f4349830d0cd61d3438282590c960be441188ab05864e2423c847f1ad64cfa1b9d47b25ae522a1b8c371034e192c2b4940f0bd219ac38597630d9e13a419586eb0dfa57ac58143718a121c5ca0785e90cd64cd4482925f27ee2c3429f84e90e890dbe8a381a6867f547c0fe42fd81da4daa0e6c10d14c9024e19f836f05fa2c2c59b809303990dbe17e936316710cfe17e8b3927e22cd217ec29d166a1d8c59b822305fa2cc44c38b0a85fb0a7459a8b0b05fa431456a833f16661c1c2d7819b15f50cfe2fe949b144a2bea17ec29d166a19dc4a68b24853b19ac585829d0ba661c456a429d8cd62c2c57d831b0539099600181030b1d073647984e481270c7459b8b3910664a147ff839125c24fdc0f9809304ae188c132868d05fa139447f81cd0f4e2ccc1e583cd0e1e0bb41b88373042a068417183bb0a650bf601c837906f62bec37e833e839b23ec45593e70e262cdc3238039126a24e40e6837906f60e041c18f1315f62cc437e86ed0e8a17a434d86991c5216a417e8421277107362e388ff0f4e23ec45582b70e262cdc323893512720f2c1e682fb05fa0dbc10a821b231a2a6cadd880d0bd22cc41dd86991c52069c21081cd0f590dbeb5f836e895b4d2425645d3af56174c2f1c5a7166d174e585958d15aa267c11145cf8af2000a296c30104d2614a27cc37b2b4d1026afd87aa838f071c0e080f301a90f7621083dc8787181c31542eb85d601fc27c43bf8d260be41df420f878610241078c250f261be41e187170a7e1b3c3a484d3000607cc32081d7001214b4a6281b929fe3cda107c5cf184e174c60e8081184619ac0f9820f2b71174e1e1850108110f0e5b185cf184e0f0c2f18c1b0ad2174c5b185cf184e178c60d8569184a1ddc48287a1299630622f1c5cf0786309c5b185e3183a159c2f68c252efe479448287a10f2e308cadc81f28bdb2d8c2e78c270bc630742b383c30ba5178e2e78c2709ae57e458786710e0e07cc4e194071849174e3c991e48b9f638420485c5877a5812113c22726ee21b2237c8ab10d61924237869f01420bb4a6045b38a7e0a7a2d7c6f131dd166e31c863301ee16722a2c161097d069e0d38ac50b362b1c2a288f3248e14ccba58ac88b5715d403a432d82c222f20d3c5331592069c0f9859b158e63942a241a78b362b1c2a288f3248e14cc56488c30a662b240d38abd0ac6020455f41a7834e16bc56185ab1566166c563854511e64a1447d93e7089a290406693f71572204c0248abb0cb20cb4be599331581069e2cd8ac70a662b240d397590a89069e2998ac909862af42b181a7157d16be2cd8ac70a8a23cc9238533265e2b222d5c59b158e151447992470a662b2499b93352e9607cc33b8ac50f3e113455e459b8ac23524559859b156e14cc56497f52ec62b122cdc59b2b1a2aca2cdc6fd2b922aec2998ac9158a267c55c85778f2653ba2b9c5770af615cc14f4545a9962aea2a1c2f5015114ce9f88ac50ede002c3499363158e032c69881f331ba0bd455b80a92f560c32200c56d2851006600c840085e70064179429f80320a7a1d1c019074514c600c88e4800700640014075803201d2297c0190b35147600c8a0685d70064175430f80320c3a28ac01917d9143e00c881084cf0064133450b803228fa284c01913f913ee00c987489f3006485c44f180323e82273c01920110c1e00c830685cf006417344e380323e6a26cc0191421134e00c8bf4898f006453544c580325d92260c0190b550b2600c82c8897f00644d044b980325ac221fc019087d12d600c97568967006450e44ad8032286a0bdc01902f512a600c9320894300643be448f8032285a241c01913d9119600c8a0088b300644fd432f803227ca185c01913e10b5e00c84b884bb0064b8a421d8032203a062c01913d102ce00c89e68107006498e406d80322782035c01913bd01a600c88e680cf00644ee404d8032275a024c01913a1011e00c92c480570064015401b810600660248047009a0064250825d00ce25cc3c9801a80cf0064026804700ce2aa200dc01b0012012455194ef0039019e3c98049808e013400c84a11546097400d806900ce01ac03680b3018a073c4bb89731326) (ReplayFast.packedGroup 6 0x10c0318d2b01c2023c96740638b2e13dc08b8d7680b334dc00f822d0b26164402c8d83049e04a46a98d59066e077415b82bd01a234aa02ccd37003e140421a85950b2610ac0a988bf118221643fe83ff02aa35dc6a985bb0ff5005e00b843502ae35c40318d5102ba27d4062822d0496360c6a980591af6054c46087fd02aa094e69b8d551ae501660ae8059027e1b746c24063802e055c6b880632bde34dc06d82531af61514116824b1a9a354c145955102a9094e03195ef1a6e072412984ed1af9094e29a800280c7005c031805982c21514062822d0496360c02c8d5282af09440ab418f80a614ea031c017086a063c0e48062834755846a9418f8a02040c029815b09f6031400d8d711b0608b41258d5300b235ec21586e302a5043eb2a8d3681b7060c6a640639a6e35ec27680031af9005e0318017053d020e0d181a6802f018c6a880171ae235e40b0843701b6360c1298f4b010634ac07d8d27021e189c09f410f8b2a14042908d7f1aee39b4ac8891681b7058407680530b2e1654120842901b6354c125801b150a03ec6958d27007e00bcac48087028a27bc3cc40db848200cc0a295ef1a9a34dc0aa95510ffd018e00b8d7100c635ec21b843f00d605246c1863b0496354c02c9481012b06e46b940598066164c2c8805f028a0164430406381fe057400b8d711af2014c2cb8593084e036c74d801b1ab208b4129824b0086360c6a98153006622fc46288a100c6201c2ef80e30436349c69582b7012a06dc06840db8b2a10e42168d831aee054c45f88592e5e35fa00bc25101b6005c21b810f1aa201c46b9410f83920a7a06dcd7900a6165c2ca80db01fe03d407d8d511a56349c01f8087005e043c6bd842704ea0bf43ce8d370f32063c08397a50611043e0af82cf021e34da17ec06101f6349c07a8d2b010e03fc6a88d7904ea34dc167c2cf1afd09d62ca8593293a57bc0cf8501251e1bf41a4867d1aee0ffcac8969082af10d4081801682ab165c2c8833703f9054e2c98591048210ac2fb41518b0236120a4c24500d505162908d77008a014c02f841f10c5017e2ca85930a0214846bb841f07fd015e2bf8d7880a7014c6a881491a8a053c69b81551ae2055c6bd8145021d014e02b805f0b2a35340298d7102b205440a58d7b1a6e3514a4e95ef1afe067c0db85010a4234ac6bb805d890e0ca2029cd4d00a6013c2cb859504ea34dc0a9810b1af6017445f82c38f32023c0448d2b0553565c693405d8e7a360c02f805d050b164c2c885f684eb017c2ca859304ea216c1428d452bde4a3c28086fd06920ffc33e8d76850b05346bd873b1b0909d602e87fd2c6608262cb859106660d4c0fe8d52840f3b1c10381b1035e39ca103ce8703663e620fac1f5050a5d2c103811d04122424482886b272e1e84a6582750552155c96642a989ae1c5c32483212de62cfc1f1853f2af20aa41fb85e90bfe23a45a24275920a1e844848207023a0824a658b370ac629c45a2871504ea0b0c7b84285840e082408e866d0c922d34377991129960a142ac96f1168223ec2f48adf10d662046b442ef8ad2159459c42c3853a15cc9144293979e04c42b283f90d7d0a163248293299507d61038fa50ae6505c0f993f90c5a0a142bc83030e26082408e855728b211141618b4505ea07d41f78b3e83eb19b432486fb0b7a1cfc3a186410bd201a479f81f509de45a2161cfa50ae6505c0f989ff0239081e2b08879040e1d943af820923760a762b885ce840f18c43498793053a081c2bf8101099a10f4861854c840f0a7434993630cbe198c316811d088a082432482ef0a7e151c1038cb52c420bf456f82c30ac62b5217ec11d009a0be45a083eb22ba3ac42438d63081a4552177c7930b110b0e3368adf2e96242443988ab091262ec1fb85e92d7a2b6214ec6630cbe1e4c2c594ff0b0a1e4caee8c1e850b0c0c001411d823a2cb41429363165d0a1608e8b2d04121924335804d2e962b4c48489070cc622ac9e7945d0d3207cc2f4828516521a2436b8875088608541778af92ad20eac2ab846e850b0474596804d15a60824ba5890910d61924455945d03e619ac34f82ed0d3217a437c86632a262c9c93a83e3050a0ea4584949b15f2241492f838f0c5211a42ab8878850b198c3b694c10aae11aa08ec11d126e2cba08ed8e10e2608243498b2500721e34a2c93f9295218b414285850b12040408e84cd0b7a0e7c593428580ea15e4914921f0a0a140c7f692111a5e009c20a4209850a532c1044285895e0a14597878d095e23ec14e84ab050a2cbc01c8209053e22aca0b869303e60bd4b7580a90bd255cc0348746853b12bc14298e1165d0a1649b8209895e2cb49b18b2f095e2cb437c8793009a2b4c3319298809b0134a07837104121c2417c866b266a5d342ed83cd1212241c362824107060f3c40b88ab279e62d441f82fd2711082602683710586503c17c866b127224d49db93890bb60f34120838305fa0f3a026c2c3009a2cdc14e879329de5d8c57d404d8e12192c13e820906de07cc1df8259270615cc4848817104602cc0268285091d0dbe104837106dd08261b881a70cd608244848905102e208c455925f271212ac1dd93f7160e12bc1e843bb87760be413e866b03e60efcc0c826b0f262c4a1e8c89b16110dc61b883bbafee21221b8c2c306e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3cb3280232a76003a00bc0111aea003c21a801502ce005c69380fd2cca0fd400d80272d1a50e4031949a802f005c0088d75002a00a46c1841f1aee5a5413d402980fa005200bc029002a011c0008d450082014c00b8d6101ce1eb4450805700fa360a02bc0290509005e00a8167002235d400784350002351428e81031d36005a014c0111aea00540b3800f045a12fc6b0823d047e08dc6b88d831aa616dc2e04015801e00446ba80011a8a014c6bd80292e0635dc20e805f0029011e0088d75001e00c469b80331aa600bc693805701fa164c1a08435133a0fd40238f1280af03f421a8167133a006a007c59300ae35ec0078031068234dc38a827a801f01846a88d79000235146a6810d0342003c695808f010d003e6a6800f010a0224aca8d26801f01846a880011a8a068408680410b2e165400787e7055206140bf4061802235d402b8d7b0aea10dc7bb945b0aa5015e02b80011a8a35340d78d7e80af00046a28057021a353202bcd7900ae35440308d3702c6109c0088d75000235140418d2b01e600a403787dd10ba00546bb91ed1c25020e6bc80571aa2018469b8163084e00446ba80011a8a020c0438033005e354c69380f9005201bc3ee81732d5e10b46bb4029800200a46a2408781c600446ba80011a8a010402985970b2a1e6c04387d908ea11f40998d770a02510a030c0611afd021e2cb859503bd020e0428087012901860008d450212109c5324057839214d414f40158b2a164c28383fe802316542c88011002a35ec21184ef07da34dc2758d7d00ae35e42308d270f02000a02bc0151af613ac2e78d7c807f59ec253803e802b005402b8d37006a00046a2804100a6164c2c884f31afa01846b885751aa203b46c287371b060904b1d406180ae34dc2798d7d00c215d46a8406180c203b40b685950b22004421083ed08c2349c01a80011a8a010402985930bd258ec1168235047e08ec6ac8d611aa603ec50c832280af059c02b8d710d6a049a02bc07d1b06090402b8d510b221654008842507da059c01a80011a8a01042cb81270f6e353408380831af2118427f8d270f36565c0478d2a810715c42a740578b221654008807d1b0610941f687811a4e118402b407d8e6e3612031c0011a8a059c25a8a75002d018639e8d8280bb00046a281a11a9900fe2838e6a805314146bf4011806a00446a640179ab20dac6b8401190aa00046a280410b2e165408682c2800300441298011000235d42778d7b09e615d46be40119a9a00046ba80171af600442778d368023004403195ef0a0235fc0008d75002e35ec2118011033e354401a80530b2e16542c8803f01be4a3c19986fd00ba35dc29385250cfa0d341a48d531ae208e419f40179afe005c6a68d512bde34dc0c18011033e00046ba8053005235dc4658475016e018a014c0530b2a164c20c84f31afa15c46bc95ad08f6596c3f840178022067c0008d750b2614042908d7f1aee10640468853113a15ac6bb847b002b35e42be8d84802300a46a84001802252740008d79002e35842c9859100c253f4a3b8115002a21f4400807d1b0608fc21486970be901f600f8025004e34dc0418d7109c608f40aa971d1aa50056008806128ee045400f8025004e53f46a6949d1a6e1f4403e8d83010635c4271971d1aa6005404ad6ed1a4d020e26d895480fb2254008806129fa1404a4e8d370062005c6b080011af203bc029823f0852051429d8d7a80c3004400b8d611aa20f1c6b88d850f5250ba02fc859112214ea008cd4d021e004404780628023042c04a8d51030600c40cf80011af2014c2cb85952b5a1fc43cc80452db635da000c0011af6004402cc57f1aa100460088029a93a35346bf8d37034a036c0d34011821e067cb818d77002e358407580011af6058402980db03a61fc442c88071afe004415a813e802305842ca85930a02017c1ff84031b06018424380bd1a5635641248010800310d400b8d61022e354402c80290002020c0af807c826f06940d340839aa2527469b80db003603dc6a680831a5500a6018802f1a6e349c0ad80fd003500060008d830856005c6b0823f033e016408b8d5101d610d402981a31aee0f5c0148501026e006c07e80f71a4e34acaae8895031d00a602995ef2dc634dc69580db007e5c7a000c1171aa2005c6b081530002356409d8d770052068c11e82371ae2354c0f085b50ca20792014c593006200cc1a081571a6e354c2eb8029030e5c720d1c04501d6014c2ca85930f3a21641ff85031afd055e01981a282770f5c24a956502750006118800082a7067c00b8d61022e3544075805300c210746bb83d7092a559409d8d59017a202440387fd0fe2074c1e380db001235c41048d3682775c042ec81e70922137205ec5970b2604ea02cc0171ac2045c6a88059017a360c12a807c8277086c15e8062817b08b421580011ab2091c03ec3c71ae100060cf80eb00a60004031cd2b037a35ca000c0430b2e164c15e821b100e202c3ce87c5000202f202cc22d00fa01e408b8d51086a005c6b085970b2a04ec0a0949d1a9a007c08381150a0234dc02c80311ae213144e78d831ab210ac0218063109e34ac0478798822f10d400b8d6100a6165c2ca815d13ea04041168d4d012a53f4a3b949d0a02007c08381151a6e00c402c8d71098a273c6c18d590856) (q (ReplayFast.packedGroup 6 0x52c03180f7010a1404099807101aa027404d805386d6014c03e8e1f0105021623381ea810708e401987dd0f62105c26686a511e901f63488ec480c7016401181bd008e006c030858703d609ec38e80710456018a038c2dd00c70dac02940618b0e162c3bd827a80bb008c02c803f0d6e006c0378586807f008c02c82bf007e017400d806104f61c842c5403f80b22234011801b001206f41ac804700a2052c11c8bef00b2006c446800906b201440198023037a011c086804106961bf40cf81eb0a0204cc3ee87d700c6413c2c3816709c2049c013974920fe1ec4ac4803e80c71e241cc953080c3161c02ec49905b6166c3c440598046006c07981632a5d008e00d9655235201648f08023110d00fe0768df48047006c079816303b2002437e835906960d4401f816301e607642c0852b0a02160c01186950e3a0174067849d09366184c6784dd0ec23f748c391d923a6477c7d6804102960a3c71e8d4f005e03a40bc405d82c6008c34a871d0a56562c01380252f1a103a02cd1e10036016402e80f300c652445018fd3021a018495a85830b02067c00e91bd0a021ce488288ae80c3018402e40638036017402c835100c3005c8908fdd06d6461a02ec05d00360184b2a804680c304bc0e0405d803601644468351057e527445d405980364a3c02c805d02ca22ec15f405d825a006a02cc01b02c603cc4e44053934a41ca028d067030a380a023cdc5030a3eba011c6df0dd1006e060801b004500fe004803f29220072011ca83018203cc011801700a2011c7d385831be1014677781891b89011e06081d902d6015c258403f801200740f595a92f560f2413c4023818203cc6ed8f05007e008c0ec403f8182075401ac0f31cdd008e08d80a10182006e0dd8df6802f03cc0db93c4802b06e4023400d8b320762000d03d0002470400691b9083a005c02c8fd6801b000401196db3041000600b8fd700463d9c0a38d870002003484e8015003600d401f81d30fe21fcc3eb87cd11d6248c26886f706320df4b079185104e1cf419d823b239100fe011800d1bdd00d600680231bde006c006909d002a005c7eb80231ece051c018804103a65c7c3f880350fae46ec4758571238e471428684f323725b6c8da4035883610848dc91b507ae5d2200dc061001b005c7eb91c7001a06bc81e400d8aea008c2b7803502d6075c0118f670aea471427991b5086e006c11691c70afe46ec00b8fd70212051c81e800d056646e201ac035034d003620d8e1b08f6143400697af254500d62ba816b00464aac44b4023a07a005c7eb8023035e471a011c0171fae0434029805d2376008c2bf80171fae018c8e0402380464704029805d0afe46ea011c05300ba46ec01185792389008e3ec80231d861f8c01a95971c6d00d600b8fd7021a02240c6817e8047005c7eb810d00a601748dd810102c6023c01a805101ba038471b914b018a00fc8da84352a76006ca7f81350046526c1f8403f80ba46ec0298163018a47243ec80171fae01c488e803f237210bc034836b230900fe2e4803e80e3014c02e91bb0202058c00b8fd700823a6c122842f23720f5401f879b0b8e076c11282d3091500d604780171fae05343ee87c70fb20434029805d237604040b180412cc60adc038914b018a4724a7290f10496006c21a842f236a46e401a83d5007e14443cd85c7223a076c1124071802e3f5c0a687c700a601748dd810102c60104b47911d02524724215823f29ca599caae90f1236a2ab471b405d80a601742ba805d00df1edc2a74063a28201ba02ed1c1084e005c7eb903d00b3471c0d781cc80af06bc162405385e6059c00b8fd7213a471c0d4801500a61404093827b004e041c81e851f2c8605f48dc87dd238a21742b89749237646d423d96b880a7471c179909d002a059c00b8fd7213a06a4093827b004e007c083903d00a646e4365850d0536590ca9d87dd2e9246ec42e83572369014e38a8c20802f016402e805300ae42748e3801700c65204af78f67207a053c05b8ec3037a46b2031c05700c3427403891c680bb015c84e80611ece053c02e858d0a4246e48dd8501238e005c0318071834a40f200bc057002d018e0298057213a56b43f888592d725b4c8da83d32e91018602e80570b1a148c13d405d80ae0bcc2b892cc80a7595402b8def00a642748e381372079014e0cf8057213a59547b3814f1bde014c00a81d30fe21f847b3903d0216015c6f7817f010a0224a9d8e3680a7015c23a91c72376163423d8052802b039406f80151c6d01661798057a38e01848dd805700b211fc5018ec280b3015ca4e903d00c246ec8e3805d0a02067c0db8ec301c654a43e488470ad5015e02b805d304201648d68047054501862bc92cd00b9017e17d82f908110176a7e8057238e06dc0dc95ef2382017c2bc805c80bf3d9c27691c480bb40f47b3810b23823b0c0cf91bb084e038c23f952910ee1f143e487cf10fe12ec02e8009023a07fcc10405d8666524400e812480af015c02cc1b92359015ea4085752599014e46591b8808f01c403c92b4805309f41df4017acaa37ba00ad5971d8500460f182913271003e125806a8003005400b8d3702a2354406d80291a4e039400780111aee00046a2805303a635fc3f8850d1de9003e007805d00b100460088d752e06003a014c0111aea) (ReplayFast.packedGroup 6 0x45e87e833c8223037c07f8797021615e435d85e919464fc408b8561022233ea08bc0df021615e43cb80ff0d7617a46518081022e159c2b0822319c24bb4673411781461c1c06f80ff0f2e03cc085857900ba04e435d873303ae020439382d90c0255fc2f48ca3107203e408b8223164a30cc6708a8f0eea193c5f589090cba0ac4c2993e703de0d3c2d486f518d5045e3cb843a8147037c07f879701e6042c2bc805d02721aec39981d701021c9c16c86012afe4fc408b80a319ea014467140a3814631448a48d0681470f142b4898080bb037c08585790f2e03fc35d873303ae020439386012afe17a465180f300f201ec9f881690392004c1bc800f042a07a445c9623137638041d186430eca0174051811795522e7a051d9430685017602e81151a3a34340518cfa822b043c08881138aca0cf2088c1f71989043e1ec822280bb0174bd9875c80bb447c0878909270e0174682410fa7ce4e5c2e68d0f277e335a085c7970216132c2c2410b81be05a43cb84b32186042c2a640df8f2e0bca009c7970026037426584c909e258ca009c1650f2e02043c096330b964b1c093946f070e57041a9933b004e116400983f30d763e040348edb2f221104945841480271e5c06f822f0026116407e410d89921e5c55284e70a921d1a02ed30f0741003e2ab8797021a03ac007805d0c22019c2c5405d821a151c2a485570f2e017435d98972182132c033810f091e15344e7824d311d01763cb810d00ba147473285570a9d0176086855701d61e5c2c5800f8a8e15242ab87970afe075c25986bb04e2123c007814900d201740f6410f8f2e625c22e40eb821a155cbfa93f102060204c6880eb01ca159c084410d8aae1e5c2c2858909961324164854e82171614264858909a601a4c4b4109b0262d32083c21710a218f2081ce45034d03f635d86b30cba3b6a07dc037049a4fa43cb96c7073a040c26490e30d2213c4146820c81d703ac07280970a921e5c2c596572f221e5c04b93f12fea1aec651860121fa117c58d8b21163a384459140eb812e15243cb84cb096603ac2a484b30f2e625c04b855081d71474732854e81cb025c2a3854901ca5e44183979f00de0302072c0970a921e5c07284cb0966625c2a840e58f2e025c84b855081bf1e5c3419629072612ca04bc561012d02d614c801c812f15d403a85710aae151c2a485350f2e020404b80e5166e2c8406f84d1060e02d2072c0e5012e15d403a85710aae151c2a485350f2e020459b8b2109a2158c05a8b2d09ce0c1c4a68a4103e62b7459f80b90cf21bcc1f582f709ea220c40f40e5812e15d403a93f11699025e2ba807527e215c42a385490f2e020413180e5060e025c075911f178634342b28cfa81d729042268f4b01ea0c2c0e240e58102098c2ba807527e215c42a385350f2e328c35d85e90e7a180407290cd00ea020488f82810a5e1042072ccdf1a1a2a5468b40978f2e15242b8857500ea155c2a385350102025c06fd3f1169a2cdc56e8b210e12134405a84e703e623dc33c94f3042a2424483848110464e845a282f707f602e40828b2c816b328c35d89a3167d025e3cb8571012e15d403a85350102098c6ee979f016a328c35d8bad176a2e5c2f48a94812f09ec3db8725012d0376001858e81b701d42c5405981be113402c8b0501ca036c58186f92fea2c04ba5804d120a2b3492f8daf31062bd47ff81f281b7016458280df01ca49a457d87090ea2036c37780dd0f2e0602072c0e50ac22c0c06f82812a4602043cb8075129a5d1457d8af70aea2bf400b83eb241248042828fe481cb15845818059160a2c0449b8af681bf037c5818af703ea1d8c58040df81ca2bec04080de81cb2be402c8b050ea21bbc57b98d330dd03861d7800080b31e349f88b0126fa016206fcaf703ea2c0206dd25515f61c2458186ef01b60376c158b0081b7495457d8b0301ba036c57f40dd8c0212042a484c30f2e130429b952281b71c2437786710a921304c048acc81af34c40f940d5964207d45a440d18e2607c2063c0cb0781031618680a9017b07cc21882f0816f43f4b1086ba8137035c340859c80c305a403040958dfa0baa047c74f2131023638b82cc810f4954063408584860c8a041c0ef10d101f6323812080e305640bc40638db2237a030c16b1965017614a86db0dc210fc3a0405983ea2bda029c43f018a1612028c567087500fe14485b880471964422965e8037565c00d8023007e0024028900d111a0d4481780531aae3e741e3902301ea0dac80b98cd1d8a0e949f8962a80a7008c8224051804600fc0dd9044807f006ca74803e808f0b449b3403f808e008c00d888d007e0d44817900d078e408c07a82d101a2008469240478046006c446803f06a240bca4e8f9d06d6405a01fc01b02565f5c00d402380360164446802306a250a408981110d6a2514179402380b20afc011801b007e014446a805300c2527402380710789014e02c802300365274023807128050146319863100a2014c1e481ea80a718c4319805100b2006c446800906961bf431680530b0e138424f405380b2008c0de86310c66014424b939311e9014602c801b111a00241ac8051004606f4023814b021a01040cf8063010a03dc2808053026500fe02c82bf111a008c00d803f00ba067c00481bd06b2011c0288041021a))) (q (ReplayFast.packedGroup 6 0x3b62a5817a81c72cd40a98b38817f1344047c6f3011d02d65a589491621024634982b7005215cc05a80ed04fa0c3439682f90c9619acba5870b12123694455804d271256d42f882590cd61d344119293321a038c04880bf0f8a1f24429887f3046111c22b845507fa458cba2915a81db09642c8864b0cd61d34076945d11a6234492792471b1e643c242990c81db09642c8864b0cd61d340768909321e11dc23f924f103e0bda076c2591046647423c990c8157192c17c870b1b4a19acba5890911564e24214890d0f4e241c9e788172ec65d34045883f0bb60f3c362825f04b60e0c1c080ed316a1eac9e187fd0156050205ac66b009a02d49db92a1271210a417c864b2ec65d2c2ed8909121a0e0c1c08817272e1e9c41f828705060f3c12d81d103fa20143fe88c52b561eac6e980452d4102d617c80b50cd60f3c2398848816b028405a804d000215cc75a40b5816a09f40aac90f076502d648786fd02aa0be432585db0e160de46d2804d0bd256d41958bb50ede013405a81ce82ab0554045c2f90c9619ac3a6940f0bb65d2c38583831212241c482890d2bfa205c45593cf0f421e9c36086c5107e5e1c9c495af079e62d407488b10116064c515958082ab09f412c825b121e01341d9833302aa31244ea89d902ad0556487827d07620ecc193815502b65df45da415b921e09f41d883b3064e0ccc0aa804d04b65df44be897902af0be4335940f0bb65d2c1c0838312122414486881711561e843d393892b5e0f3c21481d103261eac752828282ab013438595b482a7013456a40538b16161484b8f8102d6014a0a7c1f5029d05460288222829f2c8c0268ad08293181c04b8118828b0be43358909121a22ac3d3938925420f3c1e5842901da0904c0d414183fa0a0a09dc0970005026604c883108b504e62b980a8826f0e94000411d823a0492028c051053a4b32028c0510ae64b32028c1370a82047438b950f010216cc29881b928122a4c0048059094201445a58a25162104de08e84d70e2e543c04085b3259a0574a3b85ef0ac214bca04801f0032002402c81a716920ab45a5411daa1e135c96685570ac24994c7081370272057426b855508a61c5c08e800882734b3414e85b2826f1a4c0fa80d512da2c8a09ac34f28fa07b2099c1af036239e2097cebd035a3f32096d02f1f964662095c4272e5501fe1228f4280f718e431689d3056100ae301807f00f61a2489a850f080a088401541298f765b52093c4530055049601c82f28063051c01840f78e521a5204dd28701ee204c04d412180064902086c3b1000100c60208031278d03ee32c86830c0e25343cb80fb2d8e0434359410b82d2042a08ec52f003104663cb80130e8d01de03b815d0af637240b580770af6395403b857b1cb601dc2bc857b00ae393a03bc1d5023a058c0b58121024a01dc725815d1b8a015c72b4077824a04740b18077034e062c08c8e6f1b2504660b1818b1b66109c08e8a8308fe0462092c11d02c605ac09081250b063962092c16309da160c6de41219ca236d40c581a6823b04740b58163024206bc6dc8e5709da394a090c11d02ba058c0b58da11b8613b46e2411d82ba04742bd8dc8823b06bca5b411baa1a594416a865d103504662ad8876822f06340c58dbc822b06c40d78e7c81cb06b4772403f9d1a06cc7ce400980120764085803f0f1a368c3c6819d0e8e1bec9f89459272900fe09680092f46175416b80e5007e04062bd800081cb042c0728009020215ec3a3829503b203ccbc88561075e0ecc08a88370102113c5379395070a4acc1e24115801204042bd8561021603940ec97a30baa0b5cbc88141075e0ecc13680092dca0a540798115055e045c1e281190a5e155431b845305ca17e401541179006189208ac6310aa90406072800903b2040407997a30baa0b5cbc885850f260ebc1d9826d0aa2358c2a784df094218dc2298f2902360f12072c00903b2040407997a30baa0b5cbc885750b0204b408a811707820f141c68273112e0ecc07283971506029469d85ad0aa2358c26f863708a63ca408dc2e503c200aa08bc5810aea225c08a84a1075d04562c08575283103c607883f4822318b486a410f8af63c82085c0090019041e170973105c504160b4805481fb447c081855d12e9016e11e82332219014692a80d4805b5a8c3a1401181021e5c00987470c1e184428594fd0392181c87e86010bd20a5400797910d461aac0b182a506c64afc0f78011052e256cbdc933d005a03f408383c10b460e9c08280510686045468b8c0f0f46337a028c05b00a20da408586ef1f1e4bb43a98cea821733b43d18bf080a30144111405b80b6088c5c685630875016e02d8aa91739016e1f592ed00b62e8a083c021020d03f601080fd020f25449c240fd834e0bb42d18105042e25d408340df882a6122009c0df002603f4079952281fb1a0426181690f2e12cc0ec8f81269a03f2009c0df021605a400985790f2e12cc7c090c30aa9028e040805d84c602d44d4401381be042c07f81d701e601740518013034e02043cb80df0af24fc435d8ca30c0255fc09c810f0e661c9c16c8aa90f2e020421d8b9a821f158487e810f0e0e447c5548818821f0d945cc401381be03fc3cb80f3021615e435d80810c0255fc2f48ca327e2004c08881170aca15a42b0810f1a19) (q (ReplayFast.packedGroup 6 0x55e34184d9164e519c47d93e7021a02560ab97692c51019e329800f032a0004086875d031223cc3b581f30d063d3c0ab96290726093c033809483374fa401b860721de10dc3a0833128b60d520cac1b3162a4fc40cd81948367066c584805101264c3c48287a1036506560ca8b108367085ca658b0683372fbc58a80510126071c0cd8373034d066e5f78b15042e071c08681b90366066c0ea85850982155c4b68b10838f15cc46a41b98366066c14f41b3842e16ac46a419b97de2c542618b11042e24dc583419583ea022a0c3c2bd1cf505ce0d38b2b16862cd40a781f282b705cca7d800281a7079c0f481e103c6053c0e94027876a50bc0ad8073043e582c26d801f004e1c5c2cc94830e6a187cb2e818724aa034a0c3c27305ca1a3c207852882f7055400041578d0619747a788a30a5905464818b46824f3a9c0f8408b81162c1a055c4eb1fc5022e0938c95037202ac0458c8d0dda61b2055cc91024e32540dc808b191a193437681510e161dcc70895fd11e62c3c33c924721a6083c46182230ace644c5be408b824e32540dc808b18b21bc4ba68c91006e07bca9b88271056491c47c817a811706e40558cf917aa054419985a1024e32545058a0f0116253464840ab82a2049c64a870b03722c3c055949b033617a4648864717b2650c6d2820f042a0bb43478269313254c417140ab824e325419985a11416283c0dc8bd5030e3244045c0ab0116096c0ab4187929a05420bdc7550c2a4cd20b4c00f0f2e4fa401b81490c0e4b44954901082a32c1c0938c95191201441118563261e241c9d08127192a1c2c6448169161e05446488051044600741fc89bd16fa17a409885170a6a04620a8cc8902f623cc923815082f756e40dc4169991205a464881b90c8e2c1c0a889050f4256da0a8c127192a4c3c0a841698c021abc0408119012e358cb6041658c02003c3cb8119012e47820a7c2190cea0a4a093c7130f1a049c9b28c90824f1a4c181941705e6083c17a80a9022f03fcac141138e8a006439f40ed8d76069c86e8b1e80df15d403740e5a0c603947fc40df83b203060e7801d0b020e6a05acfa303663a4a03ec1171be101563a185150e7d00ae18e81da80430c9c256401980aa0e1c1c4873b0032000c0108587098e014411f87970055008602a80210e761cbc391801900061e5c1c38389053e131c374878d00fa00ae00582a10e1600ac06a407daf560f0411340218e761cbc39180550032000c3cb8387071201f426386e900425ccc06040218f1a008203ec73b00320a7a015c3670891008606a800b029e0a8438586ef30122b6a00cc055070e1c8c39d873900421134228845302f60cbc26b84a9024e1e5c2c1801900d203fcc7e8313091a037a00cc7970f1a0084391805502f6049c2298019089a611407686370c620e24397882900561194a3183c105ce081c4d8913a80571c8c02a802102f612a4ad884d708a60064226984501da18fc318838906a20d3c95582af00565e8c9d3402b8b061e5c3c6873b0e7200ac541800b06fe03f41f283608057069c071811302c900862bd8550803315ec2a8878d0b0600ac02a87230af6358c2478021003212a4226872f07120e1cac7882d0e72442c11f816501aa002c33b86ef00fa5142015c0550e4615ec6b1848f00420064254844d0e5e0e241c3958f105a0b2c012873b0e7201a407f858301be00ac76d8313038e5eacb154055816a065412586e7043a0e640c3816900aa15ec2474187832a061c125859909ae137cc3386e72efa15cc46a855108a624aa125c1950166251207ec90f01f90926487911e8213243c08440d5921e0352122c90f06bd090e4878342847f243c1314239921e0eda0e7c90f039d08d64878ec08467243c4c84231921e2632117c90f076108b64878bac8457243c5d14225921e2db210dc90f15b9085e4878b12841b243c5a24209921e2cb2101c90f164107fe4878b4883fb243c64141f7921e2f0a0f8c90f169907b64878b8883d7243c5dd41e9921e2efa0f3c90f1a1107964878d1283c7243c67b41e1921e314a0efc90f19bd07764878d1e83b7243c65c41d3921e34620e6c90f16f107164878b968373243c64941a9921e2d720d2c90f0cc9068e4878bb48343243c59f41878e5e1c8c0ca80b503420e5c200882d02b6061c39d81a3021605a495a97230af61e34bd1879711aa03cc2a882b32f3205940bf833c8347292c2b9855111aa114c2cc80d2834312840cac90f075e02d20c9ce090b9238620c7c0e727b5062648783ae80ab0154b6781ec8207243c08141878f2e15cc00588d531224cd448287a1121e069cbcd8bbf227a2de20c0c90f041e2dbc5b08a2516d902d63cb857303021cbc3918401016a1cec39c81870aa20a7c8718f5a830f243c2b988d5259a042c049800b0a9e154438482a10c62049c0b280d50b7e5d542b18f8f0ee102d62b981810f2e1cec39c92cd0a9e154446a84df024e18c49dd878d030e080c6b390e3053e042c02c8093029e02d20c3c73b21b63d6a0c0c5732f2d05fe4ba82ef165d049e1f084df024d05f64878d3e82f3418c2b9905c82e7500ca7d858e82db006c46e4167856e0f148f04117822e3c2c0ca8de082cb2c5c0fa8b2a821b243c08640e1921e03820b0d0571f0a0624729415b82be20a20a9c6f50d790506848853922f9) (ReplayFast.packedGroup 6 0x56b028051001e16040b5800908ce1bf41a292ab01ee01ecc42400f8b02003c082834f0001003e02885810afe1cf42a380690d761ca4007806f0aea05ac00a801d1bfe0104071817b018a0e1c3ca83b505ae3d7460f80ec80830e3403486bb00120e1c16b886f014a2a0a00ec059003a031a007c00f006703fc128806c801f16042bf800f01461aea007c00f056e01bc2c0857f015643dc7b780a9046e00cc8eb80ef06f21cd4394873d0596385c8f38fe1085201040a380310bf6283417f83350c4102aeb02806f0b0215d42bf816b039e0024bd185d52b96043416b838d064e1ca439e886f01e2029471080ac801f581403785810aea05ac00781cf2f46175416b8406801f3b6c2c085750152478400780bc810301540fb404b800200640a04013809619740d3879701024fc41f380290026088c8c88b988027012c32e879707ce00a49f881a7001e0204c7a88f3248e02dc5d78013176e03ec0a4816716dd004e3cb944906da14d4009404b801e012c3ac88fb11e623f443592470fd21e5c040800102aa1bf402581a727e202ac1118b990e12065c987932f16ca00a45c995230e2a180410f80c904cd02ae9f8804b0caa069c0078081014e02ac05f8029088a3cbc23883e327d22e9c9878bb6817f012c0538797001e548c15d80db039203cc0ec8077248502de33b9334815712ac26192830051028e39e8012813f014412440558f1a015204cd4eb034d00a6115802916fe02645d2861b034e157c5c64099842600a604c8ba10456027c5ba80a3174a1e349a78137005200b2051c0991742069c115974b120a1e84c7a8b8c813f02645d0822b31ba55bc5b388f3269e491cba58ba4813302045cd8b8d001e08ac37794cb09a223e44428099023214d4a2484f51fa22e7204cc22b0bd2181c9768b9c81273fbc0558ff280c31bec37e82f300c21754bd1838b195501569f88051282e51649be822d046a08ac0f581e90606056c1798055034617acc8588b5115201c69df81c480ab5164389937d01a21bec305957f033a015403480988097012c011809300762b7a025c0230146003c02c86670eba451c02588f2807701440e7402380465e6ca6386ef327603ac56d402380a200b404f802317fa00ec5f9856509a2002c47987eb11f24e8456f81cb0aba48d414e9503245100ee011800b000208bc0aa8327005a027c56f81cb089a2ff447f87a72e7e0f3c1bc82ed0076303421988890aa20a740d2868f05da1134aff849f01b60324b6d801729d207641b1816b0b6250dc43385051c5500ee26186810d721aec32c8be90bd23d32011c8f3248e00b4a3d932f2efe01445f58bf7089a1a1cc058bf90076130ca91802310420a9c11183eb0ab247e42b991f2807723cc923802d2efe51ec997805117d62fdc34384ab2bfe11344d389ab17f2008c410822307d61564976993d04762b5421488ff0f4e23e444281cb2e7e0f3c077887b00e2047c01d40b39fea48d40d7905e80fb160c02a402d834e024c5af802d0f2e02ca016cb5f016e069c000802d06a20e2403e8075037202ce4bd8b5a80fb069c60292ab00f900b65af80b70dfa01445ab81a7005a23540fd80b3118500b602880750aea14bcbd194fd2dca00b493281fb087502de5a881550de20004ba6879716b502ce48287a131ea2d4a049c093013f02dc2e280b700931c4c3c6877f0c6e120ca2c92d908ca02cc2aa855102aa1b6403a857529f653fc04f8049026a067205bc78d269e043204ac72f0609024e028808f8622019a008d621016e5774008858e80cf007402c403fa10204cc01f40658b2202fa02cc05901ba01940f88bef012a0352032c0dd040601640ca876f00a2024c03280d50412019c38a8245041a07cc2c9813c80cb014404980dd00b2065403280e103fe0434ba5890709a20c3ca3a81a10b22023a032c05900ca019a02cc0dd0ae61e5c0ff80d5024e0164934809280b303743c681f12e9624244558239203e07cc347820327ce013410d80592f9e4efc0d041278f2e037406a878d03e207fcba589091046013410d81950ae617a4934809300b2526c0d085eb041a1c5434385e1042a287c0f98221091d01660ca80dd0f1a07c44a4805881bb01440498ea70329025638980678102024c00781950e9e055c03380950406068406e85910c9e01640c4831b0dea049c5f781f10e1205442ba95dd24ad05462c8820300261d1c2f4881c824f080c10484450335025603381570102024c0ca80951636037402c891527e22d0206ec6fd037206ca04ac12702ae62dc03380810126003ca3388fb272e025402c86fd037206cc3a18741162e15fc2f4860101ba4fc40a841b980261cf41c385470afe01ac35d4095801e0654a3388f3250a23ec9f38157316e02040498915057256f40f9809527e22b7a0d9c15715c21d0c3a085750afe184412e8c1e824f130c0ab98b701ba2fbc0408093024e065206ec1950c5e04347a781f280cf019c26180dd0a921304086406782ae0204049800f00ce2c6c1018b170c9a1bb43ad88f3248e4d949878b2280cf055c0408093032a019c104844503421644327819b833607cc09e93f103e104f622286770ac64c3c484986304363d3cb1484ab0bd2180409e820c83371d3c130867b27e2231c18a81f082af1bec0cd4067801e0654329806702ae07cc31793f1165d)))) (q (q (ReplayFast.packedGroup 6 0x597c00240b7b1560012056c813000902ae3498234814b250c00240a3a7e2001204ac693294d024e9f48004811f1204002407fa756001203ec607000901ee3cb800480e71a0c002406f8cba0012034c6590009018e308800480c3183c002404f8d260c32025c301000901262618004808f58141de80458e264d94015404183e60c4401d402b80821c4c002878d0ed2502406b802b2c06119401c94590a5e1754bd1862d0c6e2a3408987430c26042c1a7870280873f1c81281ad1d6d01063c682b7000a0c0c17a80a9022e0994ac1402d8afe01f2010c3a5004100ae3c6811c804f167c0e74023805a06a200ec6e700c5001e0038ed4803716440a94005800a014400d838d014a00ac013801d166a5d64bcd401d800a008c01580272efe24143d0979b29962c7a00dc059004e1574002802b0e161bbc00d80a5296618544e1401b800a00ac26a8026800b1e340288023033e009c0028b350aba5164681801d071a4d3c9be80a51886339410c80bb003601d42ea94fb04523aaa00dc01b1dc1007602880050f1a009c59a8023194a505c621898f0ca6088a002caa7000a01643c68023004e61a4107937d28b232740a78b0e800b1e340288023033e4d3c389937d000a515c0b94005804613440288005033e04c43c6937d0e264d3c1c680a528b2007461c8c13189a1bf43ca83f902860c7c7f4401d871a02940cf81310e221e349be934f004e00749ae8c6d2f56012200ec78d28b21fb49d085130a6a0bcc0ad89bb00c20d74af1801d1f8d00ae0138041005605c45a5402b9696321409180270aba008c020838d014a002c01580752c963e42015c1cb0056592c7c6404180a2342c0138cbb30d22d2a011c04300a2069c02080450f1a2eac013986926fa00a426886ef00460ce45dc4023970e4d3c5b5878d26fa1c4c5d580270e96171c2d283f9216a22d45bb87a10dfa508c1f480a500460e948db4045834e009c02085d11781010e02080270dde014404781cf01ba2d2c8a38b1f123607ca020d893004d00ae78f928f02d9009e028802703d208fc0ff4027833e00ac0ee878d004d00ae0cf81e70e22159c02281e10eea241492f804103b600ac02193a28083079c2b38711008a1dd448393a10ede04c40cf84d10a32011c02083c51fbd01160f38567033e012c0ed804502ed012e0ff81cb03ce159c46181e709a2159c0988711120e242c9d087ef0a3206d41fb80b9008e1a3c10040478ede079c0f1804707f2074a023c1e303ba51ec48393a10e2a079c09881e30aca067c38884d1009614641fb94ad0bce07942c886f3008d012e0f481e703c6159426881310e22085402781d30096079403481dd28f619dc48389db279e14d41ba83791e2501a602581e503ce07a409884d103c6159410a804f03a64d3c9c5404b83ce078c379859103d204c42688565042a013c0e980470e22012c9bf883511c21d3463e81dc809f0fe4339888a80970c640fe86fd062e1bcc2d08591042a07a40f381e30aca13440988711008e012c1fb85dd256e146434a888f07be20ecb60937906e9012e18c81fd0dfa0c5c02581dd256252e437e8713028607a40f381e30aca04c40f089bf017639ea025c31903fa1bf418b821503d2079c0f1856509a204c4388947b0cee241c4ed93cf0a6a0dd438a96bd06f21a540a186030e860f6c2b98092808f07a42b284d10e2218e4344868503ba1dd43a6890511c20c5c835404583d2079c02381e30aca0112023c1e9071a079c0988bef03ba159c02083c11fbd01169e79485042a4e84098871109a22824032851903a607941fb85e4808707a40ba81fe804f2fbc389877f28b21a34069401f8a7e0482003c027003e0b1c021801f000e009c4df801f000e009c02382c705ba01a46e54043848e01ca013c01f058e06dc0de802705a20b1c6e591e50c3e1c8c37e82c702be01148e891ab068a010a013c01f2ab6012c003964d058e06f40cf804f008a47448238e3f21ea009c8a8827f0f71012e16381b7008a42bc00381bd003e009c0258dcb0c3e51f40af86fd068a1774021c67d11dd009eb3680f5300601fc32e8998803f001c1638027003e06dca7d401f80860b1c03d804320ea001c013936701b2443400f8043058e50bc037402780860b1c013807b837a448a013c0432246010c16382d5221a025483a807b078e444c013838700e501ee021809505aa4434021807b20e9025600382c700d301a4c22407b80860b1c1e39113012a44ba037c3c7222501a600f9476800f495403482c7000e013c02195ef0082067c0db80cf24ca1b6436f82cb1eda411c89190a52ab6060c35687de80d30b1c0de9255008326dc9324033a86e278c730401d830e3ef200ac14b028e3d4a007c55d01fa00362ad81de801316042ba816b0012003400a800f0baa0b5c037889700b1003e004800d002a003c2c0857502d6075c07089cf232a123a00ac53d2f46030402c400d88ca00260048547001a075c285857502d6273c1268277091d00360078009074a05ac00640098a7e01bc39a80090b0215d41d68059070e005400e8406802b595c25c853d039d002600a800f0b020024128824d2e1e4fe2004c051001e16040b5803308ca016400480df0dfa03e41558f3b068e1dfc36f80f6806703fc03640158066581400a804100b20ee42ea4041801e05ac02c83a50715) (q (ReplayFast.packedGroup 6 0x340008a4b00a25202006c0510026006400680010036162c2c3807b0e6e02fc03c8e6e803715cc5e440198026520414f4013853a02ba008c09d09265c2a006c1ab03820002005c08702250016084855d001900060028013000a0004008802b00162decab788f910560262008c005000200445b8956f11e6491cba5804717150006008800100322e2c3c68011000200640658b8a8033006c005c5a70009000601b80190dbe499c0148045034e0014009855d2b5e23ec479886b248e5d2c0058b9900024c2c1d280228033014401b81a7064e1bf40028795099e137c2ae80210046531c47d88f9102e22ac442801305f220fc00e800b00324a8433585e922f6044c29a8581065a13f4721836303de0a0c05080a71a7206444b782230ac609041ee86ef09e9007617c801d17b600f201bc051000a15cc0008075006e0e94011801d002500de0088005170214bc086808b2f820fcc5c190c72892482428294fd1fc9007617c80c7015100460248005006e58d441a989d003a0044011838d07822dec0288baf0e2218649fa821500960134ab68653173101361bd831d11f220ac160404b800a58d4425989d16f60dec1e582ed071a1d5cba088f9030220ac1348d23020e13e2024c01d071a011e3c680e08073505c023401d834e00440118037000a62742ae801d173206643068222803b00142ae8757313a007401c819900a22eba01cc0490bd21bf43068713022600e40514049800a58d4469989d0486028c1378bef00510076330947504160f8c00e40378dde001200ec8f3250a4b8430e855f11fe1e9c479928511f621ac970839104ae18a423880a1030a4e041574011800a006c41e800b0021006e0098004802309f41c6810c800b00140d1804b003a014411681c507d6134400d81cd00aa5eac0d38103035201ec053801101b253fcbd183f51c8d004603d8011240d006e040870b0e9a26e400d8905004601bc024401d81021c2c980801d039a0dec18c8907105665240d3401d81021c2c980890927ce00140d1803703d600742f48070806f17ac038401d803a012c19386fd0102001438a868910ea5eac0d492c10bb60de41b187450ada59d200ec0050096015404083c5044a519404881a8800b001402b81a9010219ac3859301121222ac9c484ab05f2192c6d285e9272e00dc0f5801d042a4aa4996955707ee18b431881c531be127c014401d81021c2c00293011212015c0d488ab009a0074040870b000a4c04484882300ae06a401b81eb03f2089433588ab271212ac17c864b1b4a013c4da81a905f202041198231038a53d40c980a70289013e02b800503520204bb181cd0e1619ac980890911564e242558823006e07ac0fc8225009609cc00e804f09461f92027c3272341007602580810e16001498089091046015c0d4803703d607e4112827305f2192c6d2866b11564e2425585e92ec6073437e804d0d1e007422583d71112170c0e2804f017a381a027c0a9009e0b9200ec0810e16001498089091046015c0d4803703d607e411288ab2ec6073417c864b1b4a17a4026868f0cd64e24255804b003a1e5438b95111ace01940e281110152013ea7a85730f210076040870b000a4c04484882300ae06a401b81eb03f208944559763039a0be43258da50bd20134347804b04e619ac9c484ab0dbe007402796d900cb1bf46b385c30c6202f4252404f8d1e02a42b982e5019a032405881c50f220234b4c404d8052637c0e24037800a015402b81a9010219ac3859301121222ac9c482f90c9636942f488230e9a00dc54d9161078a0894027802905ee359410840378b8e02043858005260224343d38907279e015c0d482f90b42085498281a9010219ac3859301121222ac9c4890d0f4e0be43258da5046608c402685db079e0e040e8963a800b015c0258069000a073437e8327012600dc03e820500ca4c9c04285dd085a03c2032c08f03d602ec06a404981021c2c99a93830cee0894014844d015900160d480810e160dec6f18225000a08549fa93cf00910016039827300d2020404781eb0ce25a0417680050136031202bc04b2f5607341bd81a729da0126040884d120e0f2c99a974b265e0bb433b81eb0052012405c404b80aa0204385823303da0f040259301121224144868817272e22ac92f87a704d6008c03f82ed015609a402b8065034619840c4949b19f2082c2f481eb055e173410a810680cb012c0f680810e164c04483805100c9015e02a804b03da02044fc807f05da1c2c980890d0f4e08cc4848817120a497c455826b0046241c9e7831d0782000406d801906ee05042c08583234e469402b91aa80ff012c0f680810e164c0448687a70466242440b890524be22ac1358023120e19ac18e973b07965a046d28379039a17a437e949b0656068c032c0650459012e02a83c101ae015404081ed0e160c74a9f8225078207ac33898712bce008c12b806f016e01fc02592a930d5036e10a82ed01b602ac047817c81b709a4691810729810016c54800480571a4c01540138026001206cc13b0009035e0b2800481ab05a4002401180220012069d89f0009014e029800480bb017400240d18232001204dc09b0009025e04b8004819f1a4c06a40c78d265e4a062c3c30009030634998c4817f1a4c0e140bd8d265e1205dc94d000900de01b80048173) (ReplayFast.packedGroup 5 0x13bc1928fe4801f0014000801b000e06bc0d880291cf90026002800d0baa5e8c000801b000e0074004811513ea14fc2c24009803a0014003800d00023e942a788d500261b6436f800f115a2402002c00d0ae600d400685730b02000400d8007035e06c400c803f1cee001436a871709da190472f40058f1a15cc0028007801a008c0048001040e001c00694e91eda00542768f00802b0024006857b23c9002600680010012008400a857b01c90056163800700360034000803f01ca160c015835b006203a423196d50f7e21fc276801502c65e440218083005e05640a6812f0e723fda017c463084e03a4b6a87bf10fe12f4017805e80633b640d68fea8057001c00d800d00020ba427680148043002400d800d000203942b9803f031a062c1ad82e9002b399c0d68ef080130034acb94e90012043c5414009801a565c00d80f303b201dc2ea811b2b9653a40038001001200540108eeb058e07242c18031006600ac77884ed1fe500ce7a284ed22e900ae11e802a80633d4c276812c8057039c017802b1f123dfc231812b025100ae0738089005e00ac13e818f084e13b4bce402b845e05541cb833306c600c42158423084e489c4f191f48043003400394e900023e4427680b2802b006c006959701e6076403b8089000e572ca748eeb058e14d42bd829d02721d1c7fc919f047a039c017853524523e44213818f006209f40194009801a001ca7481010a6a3d8a003c00d0baa5e8c00080070afe00242c0806d0a7e01ac07980150e4a1cc445680e4802b39340524007803600340108007005652740b04007a46215cc966800d003600847298037243603a49188573245a118cb6a87bf10fe1eec03d97a3000e0acc38a800d0036008472980e92daa1efc43f85d52f46484c20d840b096e3b7423a95cb29f6476c78982dd05be0254a274007801a006c0108e53243603a401785d52f4600e425b84750826001c3fa801729d2572ca7d91db1fde00548cb82dd0236016c3d740398836108490992eb23f900de0068583246100ae00d800d000200847f78161035a53a476e40218baa5e8c00082d72b2e05741ca401b801a006c01085810b0601ec0bc905720a200ac812869720c21cac38f84ed0c823c1a015c01b001a00842c0905702f25e440b184ed1e0d0086831801b8042006c00080b500530034011c05129f9008600d800d002e572c01c8fa3209240c41b583c505ba406200dc00d0ae600d400d401d806a003200dc001003215cc01f80510f1a15cc002c001000a004a00cc5730031004e46a817e800b15747d288d5013e0012006c013001a00040018a4b0033153c96689b68027))) (q (ReplayFast.packedGroup 3 0x4004800500ba01648a3800d053a00442a8400d80120a7c04b807b0b15002600280030076001e0fa8223040646c459140018012001c000400b8f1a0492003c007149500260df8007800a000c0038573004e01d406780d8800f001c0b7829e800f0a742478f930b12123c0128003027e030403d4003889a2fbc003801f000615242a38009000a2354932852f00760a742b986d90dbe030c02c889b1b7e150c02040098006001c03d809701a5000e003800311a9001e5f7800700b200ec0024007800a1f4c93288d503761b6436f829d0aea002a002c01b0002001c0d7800d000a0024007801729d215d4bd18ff11de6) (q (ReplayFast.packedGroup 1 0xc003857501a20184031850b0009001e00180010a9e154436c86df00f600b40294003800a01440018067047e0114003400180a2000400580a28003) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39267 : (runProg 6 (evenMask 217) (s39267,get4 s39267 0) p39267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [60] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h42 h64 h77 h78 h91 h96 h102 h109 h111 h112 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u106 := (R u42 Z2136 42)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s39267 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z7295 u77 77),(R u1 Z4 1)⟩,⟨Z895,Z4306,(R Z7811 u64 64),Z895⟩,⟨Z1790,Z5179,Z1790,Z1790⟩,⟨(R u124 Z2697 124),Z6800,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3707,(R Z7431 u111 111),(R u68 Z173 68)⟩,⟨Z1095,Z4673,Z1095,Z1095⟩,⟨Z1988,Z5411,Z1988,Z1988⟩,⟨(R u117 Z2835 117),(R Z6918 u77 77),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3880,Z7552,(R u68 Z378 68)⟩,⟨Z1212,(R Z4795 u78 78),Z1212,Z1212⟩,⟨Z2189,Z5806,Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z7062 u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z625 u45 45),Z4102,(R Z7693 u30 30),(R Z625 u45 45)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z4970,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u112 Z2499 112),(R (R Z6558 u30 30) u111 111),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R Z3259 u125 125),(R Z7162 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3539,(R Z7338 u77 77),(R u65 Z29 65)⟩,⟨Z956,Z4408,(R Z7837 u111 111),Z956⟩,⟨(R u4 Z1831 4),Z5230,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),Z6827,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,Z3756,(R Z7456 u31 31),Z228⟩,⟨Z1118,Z4716,Z1118,Z1118⟩,⟨(R Z2025 u111 111),Z5541,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2891,Z6944,Z2891,Z2891⟩⟩,⟨⟨(R u42 Z456 42),(R Z3984 u78 78),(R Z7601 u31 31),(R u42 Z456 42)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z4847 u78 78) u102 102),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2224,Z5970,Z2224,Z2224⟩,⟨(R u124 Z3084 124),(R Z7079 u111 111),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z706,(R Z4142 u102 102),(R Z7732 u64 64),Z706⟩,⟨(R (R Z1498 u77 77) u125 125),Z5008,(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨Z2560,Z6731,Z2560,Z2560⟩,⟨Z3331,(R Z7186 u77 77),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R (R Z7364 u31 31) u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z4494 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1865,Z5280,Z1865,Z1865⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z6855 u31 31) u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z306,Z3794,(R Z7483 u111 111),Z306⟩,⟨(R Z1151 u31 31),(R Z4745 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2062,(R Z5659 u102 102),Z2062,Z2062⟩,⟨(R u57 Z2916 57),(R (R Z6998 u30 30) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4029 u78 78),(R Z7646 u30 30),(R Z544 u91 91)⟩,⟨(R Z1313 u30 30),(R Z4893 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 Z2275 112),(R Z6157 u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u124 Z3100 124),Z7113,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),Z4182,(R (R Z7762 u30 30) u64 64),(R (R Z754 u77 77) u111 111)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5053,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2609,(R Z6755 u31 31),Z2609,Z2609⟩,⟨Z3382,Z7230,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3649,(R (R Z7395 u77 77) u111 111),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z4547,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,Z5339,Z1937,Z1937⟩,⟨(R u117 Z2786 117),Z6886,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3835,Z7508,(R u4 Z340 4)⟩,⟨Z1176,(R Z4768 u78 78),Z1176,Z1176⟩,⟨(R u42 Z2138 42),Z5719,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2938 121),(R Z7031 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4050,Z7667,(R u68 Z581 68)⟩,⟨Z1337,Z4921,Z1337,Z1337⟩,⟨(R u112 (R u109 Z2377 109) 112),(R Z6453 u30 30),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3199,(R Z7133 u30 30),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z840 65),Z4239,(R (R Z7793 u31 31) u64 64),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5129 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,(R (R Z6778 u64 64) u77 77),Z2661,Z2661⟩,⟨Z3441,(R (R Z7264 u31 31) u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R Z7301 u77 77),(R u1 Z9 1)⟩,⟨Z903,Z4312,(R (R Z7816 u64 64) u111 111),Z903⟩,⟨Z1805,Z5186,Z1805,Z1805⟩,⟨Z2704,Z6806,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z180 1),Z3719,Z7438,(R u1 Z180 1)⟩,⟨(R Z1101 u30 30),Z4679,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1998,(R Z5521 u102 102),Z1998,Z1998⟩,⟨(R u117 Z2845 117),(R Z6924 u77 77),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R Z7568 u30 30),(R u1 Z389 1)⟩,⟨Z1224,(R Z4815 u78 78),Z1224,Z1224⟩,⟨Z2200,Z5812,Z2200,Z2200⟩,⟨(R u57 Z3011 57),(R Z7066 u77 77),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z657,Z4107,(R (R Z7702 u31 31) u111 111),Z657⟩,⟨(R u124 Z1436 124),Z4977,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z6597 u31 31) u64 64),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u112 Z3293 112),(R Z7167 u111 111),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R (R Z7343 u30 30) u77 77),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),Z4416,(R (R Z7841 u64 64) u111 111),(R Z968 u91 91)⟩,⟨(R u4 Z1837 4),(R Z5247 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),Z6831,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z249,Z3776,(R (R Z7460 u31 31) u64 64),Z249⟩,⟨Z1122,Z4720,Z1122,Z1122⟩,⟨(R Z2029 u111 111),Z5558,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2897,Z6965,Z2897,Z2897⟩⟩,⟨⟨(R Z490 u106 106),(R Z3996 u78 78),(R Z7615 u111 111),(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),(R Z4854 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2236 u111 111),Z6014,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3088 124),Z7084,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z712,Z4154,(R (R Z7737 u30 30) u31 31),Z712⟩,⟨Z1535,Z5024,Z1535,Z1535⟩,⟨Z2582,Z6736,Z2582,Z2582⟩,⟨Z3341,(R Z7193 u31 31),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3614,(R (R (R Z7369 u31 31) u64 64) u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4505 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1881 53),Z5301,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2756 53),Z6863,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z317,Z3801,(R Z7488 u64 64),Z317⟩,⟨Z1156,(R Z4750 u78 78),Z1156,Z1156⟩,⟨(R u112 Z2073 112),(R Z5675 u102 102),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2921 57),(R (R Z7008 u31 31) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4033 u78 78),(R Z7650 u30 30),(R u4 Z551 4)⟩,⟨Z1317,(R Z4899 u78 78),Z1317,Z1317⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z6222 u111 111),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R u124 Z3104 124),(R Z7118 u30 30),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z758,Z4188,(R (R Z7768 u30 30) u64 64),Z758⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),Z5069,(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2623,(R Z6763 u64 64),Z2623,Z2623⟩,⟨Z3390,(R Z7237 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3674,Z7409,(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),Z4603,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,(R Z5362 u102 102),Z1945,Z1945⟩,⟨(R u53 Z2807 53),(R Z6900 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3841,Z7518,(R u4 Z347 4)⟩,⟨Z1180,(R Z4775 u78 78),Z1180,Z1180⟩,⟨(R u42 Z2145 42),Z5724,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7038,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z589 68),Z4058,Z7673,(R u68 Z589 68)⟩,⟨(R u27 Z1344 27),Z4931,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2421,Z6471,Z2421,Z2421⟩,⟨(R Z3206 u125 125),(R Z7139 u31 31),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u65 Z851 65),Z4250,Z7797,(R u65 Z851 65)⟩,⟨(R u42 Z1726 42),(R Z5137 u102 102),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2666,Z6782,Z2666,Z2666⟩,⟨Z3456,(R Z7275 u111 111),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,(R Z7305 u77 77),(R u65 Z20 65)⟩,⟨Z914,Z4378,(R Z7822 u64 64),Z914⟩,⟨Z1815,Z5197,Z1815,Z1815⟩,⟨(R u124 Z2710 124),(R Z6817 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u1 Z188 1),Z3725,(R (R Z7444 u30 30) u31 31),(R u1 Z188 1)⟩,⟨Z1107,Z4692,Z1107,Z1107⟩,⟨Z2004,(R Z5528 u102 102),Z2004,Z2004⟩,⟨Z2857,(R Z6930 u77 77),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z421 65),Z3966,Z7580,(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),(R Z4822 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2210,Z5856,Z2210,Z2210⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7070,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z665,Z4115,Z7710,Z665⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z4996 u102 102),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u124 Z3301 124),(R (R Z7171 u64 64) u111 111),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3570,(R (R Z7352 u64 64) u77 77),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z4420,(R (R Z7847 u64 64) u111 111),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),(R Z5257 u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),(R (R Z6839 u30 30) u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3783,(R Z7473 u64 64),(R Z275 u78 78)⟩,⟨Z1126,Z4732,Z1126,Z1126⟩,⟨Z2034,Z5576,Z2034,Z2034⟩,⟨Z2904,Z6974,Z2904,Z2904⟩⟩,⟨⟨(R u27 Z512 27),(R Z4006 u78 78),(R Z7633 u30 30),(R u27 Z512 27)⟩,⟨(R Z1282 u91 91),(R Z4870 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2240 u111 111),Z6110,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3092 124),(R Z7094 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z720,Z4167,(R Z7744 u30 30),Z720⟩,⟨(R (R Z1550 u78 78) u96 96),Z5042,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2599,Z6740,Z2599,Z2599⟩,⟨Z3355,(R Z7199 u111 111),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3619,(R (R Z7385 u77 77) u111 111),(R u4 Z148 4)⟩,⟨(R u68 Z1013 68),Z4519,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5306,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2760 53),Z6874,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z328,Z3826,Z7499,Z328⟩,⟨Z1161,(R (R Z4756 u78 78) u102 102),Z1161,Z1161⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5694 u102 102),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2928 57),(R Z7015 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4041 u78 78),(R (R Z7657 u31 31) u111 111),(R u4 Z560 4)⟩,⟨Z1326,Z4905,Z1326,Z1326⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R Z6309 u30 30),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨Z3158,Z7124,Z3158,Z3158⟩⟩,⟨⟨(R u32 Z772 32),Z4210,(R (R Z7779 u31 31) u111 111),(R u32 Z772 32)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5086,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2645,(R Z6768 u77 77),Z2645,Z2645⟩,⟨Z3417,(R Z7251 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3683,(R Z7414 u31 31),(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),Z4608,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1949,Z5372,Z1949,Z1949⟩,⟨(R u53 Z2817 53),(R Z6907 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3868,(R (R Z7530 u30 30) u64 64),(R u68 Z361 68)⟩,⟨(R u32 Z1184 32),(R Z4782 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u42 Z2152 42),Z5743,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u57 Z2953 57),(R Z7050 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z600,(R Z4076 u102 102),(R Z7677 u64 64),Z600⟩,⟨(R (R u27 Z1363 27) u31 31),Z4938,(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨(R u112 Z2491 112),(R Z6493 u30 30),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R Z3232 u64 64),Z7146,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z873,Z4270,Z7803,Z873⟩,⟨(R Z1762 u106 106),Z5146,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,Z6787,Z2678,Z2678⟩,⟨Z3469,(R Z7286 u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R (R Z7331 u64 64) u77 77),(R u65 Z24 65)⟩,⟨(R u27 Z935 27),Z4402,Z7833,(R u27 Z935 27)⟩,⟨(R u4 Z1822 4),(R Z5223 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2723 53),Z6822,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3732,(R (R Z7450 u30 30) u111 111),(R u65 Z208 65)⟩,⟨Z1114,Z4702,Z1114,Z1114⟩,⟨Z2013,Z5536,Z2013,Z2013⟩,⟨(R Z2880 u64 64),(R Z6937 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z436 u77 77),(R Z3976 u78 78),(R (R Z7588 u30 30) u31 31),(R Z436 u77 77)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z4840 u78 78) u102 102),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2215,Z5864,Z2215,Z2215⟩,⟨(R u121 Z3036 121),Z7074,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z676 u30 30),Z4122,(R Z7727 u111 111),(R Z676 u30 30)⟩,⟨Z1475,(R Z5001 u102 102),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6722 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3317,(R (R Z7179 u31 31) u77 77),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3577,(R (R Z7358 u30 30) u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4489 u102 102),(R (R Z7852 u64 64) u111 111),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z5264,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R Z6850 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,Z3789,(R Z7478 u64 64),Z281⟩,⟨Z1130,(R Z4737 u78 78),Z1130,Z1130⟩,⟨Z2053,Z5582,Z2053,Z2053⟩,⟨Z2909,(R Z6981 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z532,(R Z4015 u78 78),(R Z7642 u64 64),Z532⟩,⟨Z1308,(R Z4875 u78 78),Z1308,Z1308⟩,⟨(R u42 Z2246 42),Z6150,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u124 Z3096 124),(R Z7108 u30 30),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z737,Z4173,(R (R Z7753 u30 30) u64 64),Z737⟩,⟨Z1595,Z5047,Z1595,Z1595⟩,⟨Z2605,(R Z6745 u111 111),Z2605,Z2605⟩,⟨Z3373,(R Z7212 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,(R Z7390 u77 77),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),Z4538,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1928,(R Z5328 u102 102),Z1928,Z1928⟩,⟨(R u117 Z2780 117),(R Z6880 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z333,Z3830,(R Z7503 u31 31),Z333⟩,⟨Z1165,(R Z4763 u78 78),Z1165,Z1165⟩,⟨(R u121 Z2123 121),(R Z5701 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),(R Z7024 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4045 u78 78),Z7662,(R u4 Z566 4)⟩,⟨Z1331,Z4915,Z1331,Z1331⟩,⟨(R u42 Z2365 42),(R Z6409 u30 30),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7128 u30 30) u31 31),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4231,(R Z7787 u31 31),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1692 65),Z5109,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R Z6774 u77 77),Z2649,Z2649⟩,⟨Z3424,(R Z7259 u31 31),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3690,(R Z7424 u30 30),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z4617,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1981,Z5406,Z1981,Z1981⟩,⟨(R u53 Z2821 53),Z6913,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3876,Z7540,(R u68 Z371 68)⟩,⟨(R u32 Z1197 32),(R Z4788 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u42 Z2159 42),Z5749,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7056 u77 77),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z611,Z4097,(R (R Z7686 u64 64) u111 111),Z611⟩,⟨Z1394,Z4950,Z1394,Z1394⟩,⟨(R u112 Z2495 112),(R Z6545 u30 30),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R Z3237 u31 31),(R Z7155 u111 111),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z885,Z4293,(R Z7807 u64 64),Z885⟩,⟨Z1782,Z5161,Z1782,Z1782⟩,⟨(R Z2691 u60 60),Z6791,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3475,(R (R Z7291 u64 64) u111 111),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7296 u77 77),(R u1 Z5 1)⟩,⟨Z897,Z4308,(R Z7812 u111 111),Z897⟩,⟨Z1791,Z5181,Z1791,Z1791⟩,⟨(R u124 Z2700 124),Z6802,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3708,(R Z7433 u64 64),(R u68 Z174 68)⟩,⟨(R Z1097 u30 30),Z4674,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1990,Z5413,Z1990,Z1990⟩,⟨(R u117 Z2836 117),(R Z6920 u77 77),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3881,(R Z7563 u64 64),(R u68 Z379 68)⟩,⟨Z1215,(R Z4797 u78 78),Z1215,Z1215⟩,⟨Z2194,Z5807,Z2194,Z2194⟩,⟨(R u121 Z2981 121),(R Z7063 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z653,Z4104,(R (R Z7694 u30 30) u111 111),Z653⟩,⟨(R u32 (R u27 Z1400 27) 32),Z4973,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u112 Z2500 112),(R Z6561 u30 30),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7163,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R Z7339 u77 77),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),Z4413,Z7838,(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),Z5231,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R Z6828 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z237,Z3757,(R Z7457 u31 31),Z237⟩,⟨Z1119,Z4717,Z1119,Z1119⟩,⟨Z2026,Z5554,Z2026,Z2026⟩,⟨Z2892,(R Z6945 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u42 Z459 42),(R Z3986 u78 78),(R (R Z7602 u31 31) u111 111),(R u42 Z459 42)⟩,⟨(R u57 Z1253 57),(R (R Z4848 u78 78) u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2225,Z5981,Z2225,Z2225⟩,⟨(R u124 Z3085 124),Z7080,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z707,(R Z4143 u102 102),(R (R Z7733 u30 30) u31 31),Z707⟩,⟨(R (R Z1499 u77 77) u125 125),Z5010,(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2576,(R Z6732 u77 77),Z2576,Z2576⟩,⟨Z3333,(R (R Z7187 u64 64) u77 77),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R (R Z7365 u31 31) u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R Z4497 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z5281,Z1871,Z1871⟩,⟨Z2753,Z6859,Z2753,Z2753⟩⟩,⟨⟨Z311,Z3797,(R Z7485 u64 64),Z311⟩,⟨(R Z1153 u31 31),(R Z4746 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u112 Z2064 112),(R Z5661 u102 102),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2917 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4030 u78 78),(R Z7647 u30 30),(R Z545 u91 91)⟩,⟨(R Z1314 u30 30),(R Z4894 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u124 Z2276 124),Z6174,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3101 124),Z7114,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z4185,(R (R Z7763 u30 30) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R Z1603 u96 96),Z5056,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2610,Z6759,Z2610,Z2610⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,(R (R (R Z7396 u64 64) u77 77) u111 111),(R u4 Z158 4)⟩,⟨(R u53 Z1039 53),Z4548,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1939,(R Z5354 u102 102),Z1939,Z1939⟩,⟨(R u117 Z2788 117),(R Z6891 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3837,Z7510,(R u4 Z341 4)⟩,⟨Z1177,(R Z4770 u78 78),Z1177,Z1177⟩,⟨(R u42 Z2140 42),Z5720,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2942 121),(R Z7033 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4052,Z7669,(R u68 Z583 68)⟩,⟨Z1338,Z4923,Z1338,Z1338⟩,⟨Z2418,(R Z6454 u30 30),Z2418,Z2418⟩,⟨Z3200,(R (R Z7134 u30 30) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z843 65),Z4240,(R (R Z7794 u31 31) u111 111),(R u65 Z843 65)⟩,⟨Z1712,(R Z5132 u102 102),Z1712,Z1712⟩,⟨Z2662,Z6779,Z2662,Z2662⟩,⟨Z3443,(R Z7269 u111 111),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R Z7302 u77 77),(R u1 Z13 1)⟩,⟨Z908,(R Z4373 u102 102),(R Z7817 u64 64),Z908⟩,⟨Z1808,Z5188,Z1808,Z1808⟩,⟨(R u124 Z2706 124),(R Z6809 u31 31),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3721,Z7439,(R u1 Z181 1)⟩,⟨(R Z1102 u30 30),Z4685,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2000,(R Z5523 u102 102),Z2000,Z2000⟩,⟨(R u117 Z2846 117),(R Z6927 u77 77),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,Z7572,(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),(R Z4817 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2202,Z5813,Z2202,Z2202⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7067 u64 64) u77 77),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z659,Z4108,(R (R Z7704 u31 31) u64 64),Z659⟩,⟨(R (R Z1441 u91 91) u96 96),Z4978,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R (R Z6598 u31 31) u64 64),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u124 Z3295 124),Z7168,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R (R Z7344 u31 31) u77 77),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),Z4417,(R Z7842 u64 64),(R Z969 u91 91)⟩,⟨(R u4 Z1838 4),(R Z5249 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),Z6833,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z250,Z3778,Z7464,Z250⟩,⟨Z1123,Z4729,Z1123,Z1123⟩,⟨Z2030,Z5572,Z2030,Z2030⟩,⟨Z2898,(R Z6968 u111 111),Z2898,Z2898⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4001 u78 78) u102 102),(R Z7620 u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1271 121),(R Z4855 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2237 u111 111),(R Z6061 u30 30),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3089 124),Z7087,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z714,Z4155,(R (R (R Z7738 u30 30) u31 31) u111 111),Z714⟩,⟨Z1544,Z5025,Z1544,Z1544⟩,⟨Z2583,Z6737,Z2583,Z2583⟩,⟨Z3351,Z7196,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3615,(R (R Z7374 u77 77) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4506 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z5302,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2757 53),Z6870,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z322,Z3803,Z7490,Z322⟩,⟨Z1157,(R Z4751 u78 78),Z1157,Z1157⟩,⟨(R u112 Z2076 112),(R Z5676 u102 102),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2922 57),Z7009,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4034 u78 78),(R (R Z7651 u30 30) u64 64),(R u4 Z554 4)⟩,⟨Z1320,(R Z4900 u78 78),Z1320,Z1320⟩,⟨(R u109 Z2326 109),(R Z6234 u77 77),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7120,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u32 Z761 32),Z4190,(R Z7772 u31 31),(R u32 Z761 32)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5071,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2634,(R Z6764 u77 77),Z2634,Z2634⟩,⟨Z3412,Z7244,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3675,(R Z7410 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),Z4605,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1946,Z5364,Z1946,Z1946⟩,⟨(R u53 Z2808 53),(R Z6901 u77 77),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3854,Z7520,(R u4 Z351 4)⟩,⟨Z1181,(R Z4778 u78 78),Z1181,Z1181⟩,⟨(R u42 Z2147 42),Z5738,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2946,Z7042,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),Z4060,Z7674,(R u68 Z590 68)⟩,⟨(R u27 Z1349 27),Z4933,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6481 u111 111),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨(R Z3207 u125 125),(R Z7141 u31 31),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u65 Z854 65),Z4252,Z7799,(R u65 Z854 65)⟩,⟨(R u42 Z1729 42),Z5139,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2667,(R Z6783 u30 30),Z2667,Z2667⟩,⟨Z3460,(R Z7280 u111 111),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R (R Z7306 u64 64) u77 77),(R u65 Z21 65)⟩,⟨Z916,Z4386,(R Z7824 u111 111),Z916⟩,⟨Z1816,Z5204,Z1816,Z1816⟩,⟨Z2715,Z6818,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z192 1),Z3727,(R Z7447 u30 30),(R u1 Z192 1)⟩,⟨Z1108,Z4693,Z1108,Z1108⟩,⟨Z2007,(R Z5530 u102 102),Z2007,Z2007⟩,⟨Z2859,(R (R Z6931 u64 64) u77 77),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z422 65),Z3967,(R Z7585 u111 111),(R u65 Z422 65)⟩,⟨(R Z1233 u96 96),(R Z4824 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2212,Z5858,Z2212,Z2212⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7071,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z667,Z4116,(R Z7711 u64 64),Z667⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z4997 u102 102),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6713,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u124 (R u112 Z3302 112) 124),(R Z7172 u64 64),(R u124 (R u112 Z3302 112) 124),(R u124 (R u112 Z3302 112) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3572,(R (R (R Z7353 u30 30) u31 31) u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z4477 u102 102),(R Z7848 u64 64),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),Z5259,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R Z6840 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3784,Z7474,(R (R Z276 u78 78) u102 102)⟩,⟨Z1127,(R Z4733 u78 78),Z1127,Z1127⟩,⟨Z2042,Z5577,Z2042,Z2042⟩,⟨Z2906,Z6975,Z2906,Z2906⟩⟩,⟨⟨Z515,(R Z4008 u78 78),Z7637,Z515⟩,⟨Z1288,(R Z4871 u78 78),Z1288,Z1288⟩,⟨(R Z2241 u111 111),Z6121,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3093 124),Z7095,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z723,Z4168,(R (R Z7745 u30 30) u111 111),Z723⟩,⟨(R (R Z1552 u78 78) u96 96),Z5043,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2600,Z6742,Z2600,Z2600⟩,⟨Z3357,Z7200,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3620,(R (R Z7387 u64 64) u77 77),(R u4 Z149 4)⟩,⟨(R u68 Z1015 68),Z4520,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5308,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2761 53),(R Z6875 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z329,Z3827,(R Z7500 u64 64),Z329⟩,⟨Z1162,(R Z4757 u78 78),Z1162,Z1162⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5696 u102 102),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2929 57),Z7017,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4042 u78 78),(R (R Z7659 u31 31) u64 64),(R u4 Z561 4)⟩,⟨Z1328,(R Z4909 u102 102),Z1328,Z1328⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),(R Z6361 u30 30),(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨(R Z3179 u64 64),(R Z7125 u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z780 u48 48),Z4218,(R Z7783 u31 31),(R Z780 u48 48)⟩,⟨Z1659,Z5087,Z1659,Z1659⟩,⟨Z2646,(R (R Z6769 u30 30) u77 77),Z2646,Z2646⟩,⟨Z3418,(R Z7253 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,Z7419,(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),Z4613,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1950,Z5386,Z1950,Z1950⟩,⟨(R u53 Z2818 53),(R Z6908 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3873,(R Z7533 u31 31),(R u68 Z365 68)⟩,⟨Z1186,(R Z4783 u78 78),Z1186,Z1186⟩,⟨(R u42 Z2154 42),Z5745,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7052 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z601,Z4080,(R Z7681 u64 64),Z601⟩,⟨(R (R u27 Z1364 27) u31 31),(R Z4940 u102 102),(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨(R u112 Z2492 112),(R (R Z6533 u30 30) u31 31),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7147,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z877,Z4278,Z7804,Z877⟩,⟨(R (R Z1763 u102 102) u106 106),Z5147,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2679,Z6788,Z2679,Z2679⟩,⟨Z3470,(R Z7287 u111 111),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,(R Z7332 u77 77),(R u65 Z25 65)⟩,⟨Z940,Z4405,(R Z7834 u111 111),Z940⟩,⟨(R u4 Z1825 4),Z5224,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z6823,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3750,(R Z7451 u30 30),(R u65 Z213 65)⟩,⟨Z1115,Z4706,Z1115,Z1115⟩,⟨Z2016,Z5537,Z2016,Z2016⟩,⟨(R Z2881 u64 64),Z6940,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,(R Z3978 u78 78),(R Z7595 u30 30),Z440⟩,⟨(R u57 Z1242 57),(R (R Z4843 u78 78) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,Z5865,Z2217,Z2217⟩,⟨(R u121 Z3037 121),Z7076,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z677 u30 30),Z4126,Z7728,(R Z677 u30 30)⟩,⟨(R Z1495 u125 125),Z5003,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6725,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3319,(R Z7182 u77 77),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3579,(R (R Z7360 u30 30) u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4490 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z5266,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z6851 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z301,Z3791,(R Z7480 u111 111),Z301⟩,⟨Z1132,(R (R Z4739 u78 78) u102 102),Z1132,Z1132⟩,⟨(R Z2055 u48 48),Z5583,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2910,Z6986,Z2910,Z2910⟩⟩,⟨⟨(R Z540 u91 91),(R Z4025 u78 78),(R (R Z7643 u30 30) u31 31),(R Z540 u91 91)⟩,⟨(R Z1310 u30 30),(R Z4889 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6153,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u124 Z3097 124),Z7110,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z739,Z4174,(R (R Z7758 u30 30) u64 64),Z739⟩,⟨Z1599,Z5049,Z1599,Z1599⟩,⟨Z2606,Z6746,Z2606,Z2606⟩,⟨Z3375,Z7220,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3644,(R (R Z7391 u64 64) u77 77),(R u4 Z154 4)⟩,⟨(R u53 Z1030 53),Z4540,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1931,Z5329,Z1931,Z1931⟩,⟨(R u117 Z2781 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z334,Z3831,Z7504,Z334⟩,⟨Z1169,(R Z4764 u78 78),Z1169,Z1169⟩,⟨(R u121 Z2125 121),(R Z5703 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R Z7026 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4046 u78 78),Z7663,(R u68 Z574 68)⟩,⟨Z1334,Z4917,Z1334,Z1334⟩,⟨(R u42 Z2366 42),(R Z6410 u30 30),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R Z3183 u30 30),(R Z7129 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z811,Z4233,(R (R Z7788 u31 31) u111 111),Z811⟩,⟨(R u65 Z1694 65),Z5111,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z6775 u77 77),Z2658,Z2658⟩,⟨Z3425,(R Z7260 u31 31),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3691,Z7428,(R u68 Z170 68)⟩,⟨Z1070,Z4618,Z1070,Z1070⟩,⟨Z1982,Z5407,Z1982,Z1982⟩,⟨(R u53 Z2822 53),(R Z6914 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3877,Z7541,(R u68 Z372 68)⟩,⟨(R u32 Z1200 32),(R Z4790 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u42 Z2160 42),Z5752,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7057 u77 77),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z613,Z4098,(R Z7687 u64 64),Z613⟩,⟨(R u32 (R u27 Z1395 27) 32),Z4951,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u112 Z2496 112),(R Z6549 u30 30),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3244,Z7158,Z3244,Z3244⟩⟩,⟨⟨Z887,Z4294,Z7808,Z887⟩,⟨Z1787,Z5163,Z1787,Z1787⟩,⟨(R Z2692 u60 60),(R Z6792 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3488,(R Z7292 u64 64),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3496,(R (R Z7297 u30 30) u77 77),(R u1 Z7 1)⟩,⟨Z899,Z4310,Z7813,Z899⟩,⟨Z1794,Z5182,Z1794,Z1794⟩,⟨(R u124 Z2701 124),Z6804,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z175,Z3710,(R Z7434 u30 30),Z175⟩,⟨(R Z1098 u30 30),Z4677,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1992,Z5414,Z1992,Z1992⟩,⟨(R u117 Z2843 117),(R (R Z6922 u30 30) u77 77),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z384,Z3882,(R (R Z7565 u64 64) u111 111),Z384⟩,⟨Z1218,(R Z4798 u78 78),Z1218,Z1218⟩,⟨Z2196,Z5809,Z2196,Z2196⟩,⟨Z2999,(R Z7064 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z654,Z4105,(R (R Z7696 u30 30) u64 64),Z654⟩,⟨(R u32 Z1406 32),Z4974,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R (R Z6565 u30 30) u64 64),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7164 u111 111),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R (R Z7340 u77 77) u111 111),(R u65 Z31 65)⟩,⟨Z966,Z4414,(R Z7839 u64 64),Z966⟩,⟨(R u4 Z1834 4),Z5233,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R Z6829 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z243,Z3763,(R (R Z7458 u31 31) u111 111),Z243⟩,⟨Z1120,Z4718,Z1120,Z1120⟩,⟨(R Z2027 u111 111),Z5555,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2893,Z6953,Z2893,Z2893⟩⟩,⟨⟨Z461,(R Z3988 u78 78),(R (R Z7604 u31 31) u64 64),Z461⟩,⟨(R u57 Z1254 57),(R Z4850 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2230,Z5983,Z2230,Z2230⟩,⟨(R u124 Z3086 124),(R Z7081 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z709,Z4146,(R (R Z7735 u30 30) u31 31),Z709⟩,⟨Z1531,Z5011,Z1531,Z1531⟩,⟨Z2579,Z6733,Z2579,Z2579⟩,⟨Z3337,Z7190,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3596,(R (R Z7366 u31 31) u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4498 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z5283,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),(R Z6860 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z315,Z3799,(R Z7486 u111 111),Z315⟩,⟨(R Z1154 u31 31),(R Z4747 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u112 Z2065 112),(R Z5662 u102 102),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2918 57),(R Z7001 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,(R Z4031 u78 78),(R Z7648 u30 30),Z546⟩,⟨Z1315,(R Z4896 u78 78),Z1315,Z1315⟩,⟨(R u124 Z2278 124),(R Z6193 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3102 124),(R Z7115 u111 111),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z756 u111 111),Z4186,(R (R Z7765 u30 30) u64 64),(R Z756 u111 111)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5062,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2611,Z6760,Z2611,Z2611⟩,⟨Z3385,Z7234,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3671,(R (R Z7397 u64 64) u77 77),(R u68 Z159 68)⟩,⟨(R u53 Z1041 53),Z4550,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1940,(R Z5359 u102 102),Z1940,Z1940⟩,⟨(R Z2805 u102 102),Z6895,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u4 Z345 4),Z3839,(R Z7511 u64 64),(R u4 Z345 4)⟩,⟨Z1178,(R (R Z4772 u78 78) u102 102),Z1178,Z1178⟩,⟨(R u42 Z2141 42),Z5721,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2943 121),(R (R Z7035 u64 64) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4054,(R Z7670 u111 111),(R u68 Z586 68)⟩,⟨Z1339,(R Z4925 u102 102),Z1339,Z1339⟩,⟨Z2419,(R Z6457 u31 31),Z2419,Z2419⟩,⟨Z3204,(R Z7135 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z845 65),Z4245,(R (R (R Z7795 u31 31) u64 64) u111 111),(R u65 Z845 65)⟩,⟨(R u42 Z1717 42),(R Z5134 u102 102),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2663,Z6780,Z2663,Z2663⟩,⟨Z3445,(R Z7271 u64 64),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,(R Z7303 u77 77),(R u1 Z14 1)⟩,⟨Z911,(R Z4374 u102 102),Z7818,Z911⟩,⟨Z1813,Z5189,Z1813,Z1813⟩,⟨(R u124 Z2707 124),Z6812,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z182 1),Z3722,Z7440,(R u1 Z182 1)⟩,⟨Z1103,Z4686,Z1103,Z1103⟩,⟨Z2001,(R Z5526 u102 102),Z2001,Z2001⟩,⟨(R u117 Z2847 117),(R Z6928 u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3886,(R Z7575 u111 111),(R u1 Z398 1)⟩,⟨(R Z1230 u96 96),(R Z4820 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2207,Z5816,Z2207,Z2207⟩,⟨(R u57 Z3013 57),Z7068,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z661,Z4113,Z7707,Z661⟩,⟨Z1447,(R Z4991 u102 102),Z1447,Z1447⟩,⟨(R u112 (R Z2505 u111 111) 112),Z6614,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨(R u124 (R u112 Z3296 112) 124),(R Z7169 u64 64),(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R Z7347 u77 77),Z35⟩,⟨Z970,Z4418,(R Z7843 u111 111),Z970⟩,⟨(R u68 Z1848 68),(R Z5254 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),Z6835,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z251,Z3780,(R Z7467 u64 64),Z251⟩,⟨Z1124,Z4730,Z1124,Z1124⟩,⟨Z2031,Z5573,Z2031,Z2031⟩,⟨Z2899,(R Z6970 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4002 u78 78) u102 102),(R Z7629 u64 64),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),(R Z4857 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u111 111),Z6077,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3090 124),Z7090,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z716,Z4165,(R (R (R Z7740 u30 30) u31 31) u64 64),Z716⟩,⟨(R (R Z1547 u78 78) u96 96),Z5027,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2585,(R Z6738 u30 30),Z2585,Z2585⟩,⟨Z3352,Z7197,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3616,(R Z7383 u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4510 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5303,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2758 53),(R Z6871 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z323,Z3806,(R Z7492 u31 31),Z323⟩,⟨Z1158,(R Z4752 u78 78),Z1158,Z1158⟩,⟨(R Z2079 u102 102),(R Z5678 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2926 57),Z7010,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4035 u78 78),(R Z7652 u31 31),(R u4 Z555 4)⟩,⟨Z1322,(R Z4903 u78 78),Z1322,Z1322⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z6253 u30 30) u77 77),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7122,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u32 Z764 32),Z4198,(R (R Z7773 u31 31) u111 111),(R u32 Z764 32)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5072,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2635,(R Z6766 u77 77),Z2635,Z2635⟩,⟨Z3413,(R Z7245 u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3677,Z7411,(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),Z4606,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1947,Z5369,Z1947,Z1947⟩,⟨(R u53 Z2809 53),Z6902,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3861,(R Z7521 u64 64),(R u4 Z352 4)⟩,⟨Z1182,(R Z4779 u78 78),Z1182,Z1182⟩,⟨(R u42 Z2149 42),Z5741,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2951 57),Z7048,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4074 u102 102),(R Z7675 u111 111),(R u68 Z592 68)⟩,⟨(R u27 Z1355 27),Z4935,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z6489 u64 64),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨(R Z3209 u125 125),(R (R Z7142 u31 31) u111 111),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z859,Z4258,(R Z7800 u111 111),Z859⟩,⟨Z1735,Z5142,Z1735,Z1735⟩,⟨Z2672,(R Z6784 u31 31),Z2672,Z2672⟩,⟨Z3463,(R Z7282 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,(R (R Z7323 u31 31) u77 77),(R u65 Z22 65)⟩,⟨Z917,Z4397,(R Z7829 u64 64),Z917⟩,⟨Z1817,Z5206,Z1817,Z1817⟩,⟨(R u53 Z2721 53),(R Z6819 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3729,(R Z7448 u30 30),(R u65 Z202 65)⟩,⟨Z1110,Z4694,Z1110,Z1110⟩,⟨Z2009,(R Z5531 u102 102),Z2009,Z2009⟩,⟨Z2865,Z6934,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z427 65),(R Z3974 u78 78),Z7586,(R u65 Z427 65)⟩,⟨(R Z1234 u96 96),(R Z4825 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2213,Z5859,Z2213,Z2213⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7072 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z670,Z4118,Z7723,Z670⟩,⟨(R Z1472 u30 30),(R Z4998 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6716,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u112 Z3304 112),(R Z7173 u77 77),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3574,(R (R Z7356 u30 30) u77 77),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4479 u102 102),(R (R Z7850 u64 64) u111 111),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),Z5262,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R Z6844 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3786,Z7475,(R (R Z279 u78 78) u102 102)⟩,⟨Z1128,(R Z4734 u78 78),Z1128,Z1128⟩,⟨Z2046,Z5579,Z2046,Z2046⟩,⟨Z2907,Z6976,Z2907,Z2907⟩⟩,⟨⟨Z523,(R Z4013 u78 78),Z7639,Z523⟩,⟨Z1296,(R Z4872 u78 78),Z1296,Z1296⟩,⟨Z2242,Z6123,Z2242,Z2242⟩,⟨(R u124 Z3094 124),(R Z7106 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z730 u31 31),Z4169,(R (R Z7747 u30 30) u64 64),(R Z730 u31 31)⟩,⟨Z1593,Z5045,Z1593,Z1593⟩,⟨Z2601,Z6743,Z2601,Z2601⟩,⟨Z3359,(R Z7201 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3632,(R Z7388 u77 77),(R u4 Z151 4)⟩,⟨(R u68 Z1016 68),Z4530,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1925,Z5309,Z1925,Z1925⟩,⟨(R u53 Z2762 53),(R Z6877 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z330,Z3828,Z7501,Z330⟩,⟨Z1163,(R Z4759 u78 78),Z1163,Z1163⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5698 u102 102),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2930 121),(R Z7019 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4043 u78 78),Z7660,(R u4 Z563 4)⟩,⟨Z1329,Z4910,Z1329,Z1329⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),Z6377,(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7126,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u112 Z791 112),Z4229,(R (R Z7784 u31 31) u111 111),(R u112 Z791 112)⟩,⟨(R u1 Z1663 1),(R Z5103 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,(R (R Z6770 u31 31) u77 77),Z2647,Z2647⟩,⟨Z3420,(R (R Z7254 u30 30) u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3686,(R Z7420 u111 111),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),Z4614,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z5388,Z1977,Z1977⟩,⟨(R u53 Z2819 53),Z6910,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3874,(R (R Z7536 u31 31) u111 111),(R u68 Z366 68)⟩,⟨(R u32 Z1191 32),(R Z4785 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u42 Z2157 42),Z5746,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2955 57),(R Z7053 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z602,Z4087,(R Z7682 u111 111),Z602⟩,⟨(R (R u27 Z1366 27) u31 31),Z4941,(R (R u27 Z1366 27) u31 31),(R (R u27 Z1366 27) u31 31)⟩,⟨(R u112 Z2493 112),(R Z6537 u30 30),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7148,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z879,Z4290,(R Z7805 u111 111),Z879⟩,⟨(R (R Z1764 u102 102) u106 106),Z5159,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2689,Z6789,Z2689,Z2689⟩,⟨Z3471,(R Z7289 u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R (R Z7333 u30 30) u77 77),(R u65 Z27 65)⟩,⟨Z947,Z4406,Z7835,Z947⟩,⟨(R u4 Z1827 4),Z5226,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z6824,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3753,(R (R Z7452 u30 30) u64 64),(R u65 Z214 65)⟩,⟨Z1116,Z4713,Z1116,Z1116⟩,⟨Z2022,Z5538,Z2022,Z2022⟩,⟨Z2882,Z6942,Z2882,Z2882⟩⟩,⟨⟨(R u42 Z447 42),(R Z3980 u78 78),(R (R Z7596 u30 30) u64 64),(R u42 Z447 42)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z4844 u78 78) u102 102),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2219,Z5868,Z2219,Z2219⟩,⟨(R u121 Z3039 121),Z7077,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z678 u30 30),Z4134,(R Z7729 u64 64),(R Z678 u30 30)⟩,⟨(R (R Z1496 u77 77) u125 125),Z5006,(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6728 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3323,(R Z7184 u77 77),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3589,(R (R (R Z7361 u30 30) u64 64) u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4491 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z5267,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),(R Z6852 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z302,Z3792,Z7481,Z302⟩,⟨Z1135,(R Z4740 u78 78),Z1135,Z1135⟩,⟨(R Z2056 u48 48),Z5586,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2911,(R Z6989 u111 111),Z2911,Z2911⟩⟩,⟨⟨Z541,(R Z4026 u78 78),(R Z7644 u30 30),Z541⟩,⟨(R Z1311 u30 30),(R Z4890 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u112 Z2273 112),Z6154,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u124 Z3098 124),Z7111,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z748,Z4175,(R Z7759 u30 30),Z748⟩,⟨(R (R Z1600 u91 91) u96 96),Z5050,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2607,(R Z6747 u64 64),Z2607,Z2607⟩,⟨Z3376,(R Z7224 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3645,(R (R Z7392 u77 77) u111 111),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),Z4545,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1933,Z5336,Z1933,Z1933⟩,⟨(R u117 Z2783 117),(R Z6883 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3832,Z7506,(R u4 Z335 4)⟩,⟨Z1172,(R Z4766 u78 78),Z1172,Z1172⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5704 u102 102),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2936 121),(R Z7028 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4047 u78 78),(R Z7664 u111 111),(R u68 Z577 68)⟩,⟨Z1335,Z4919,Z1335,Z1335⟩,⟨(R u42 Z2367 42),Z6425,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7131 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4234,(R (R Z7791 u31 31) u111 111),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5113,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R (R Z6776 u77 77) u111 111),Z2659,Z2659⟩,⟨Z3427,(R Z7261 u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3692,Z7429,(R u68 Z171 68)⟩,⟨Z1076,Z4619,Z1076,Z1076⟩,⟨Z1984,Z5408,Z1984,Z1984⟩,⟨(R u117 Z2833 117),(R Z6916 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3878,Z7542,(R u68 Z373 68)⟩,⟨(R u32 Z1202 32),(R Z4793 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2161 42),Z5803,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7058 u30 30) u77 77),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z620,Z4099,(R (R Z7688 u30 30) u31 31),Z620⟩,⟨(R u27 Z1396 27),(R Z4967 u102 102),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u112 Z2497 112),(R Z6553 u30 30),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3246,Z7159,Z3246,Z3246⟩⟩,⟨⟨Z888,Z4298,(R Z7809 u111 111),Z888⟩,⟨Z1788,Z5164,Z1788,Z1788⟩,⟨Z2693,Z6794,Z2693,Z2693⟩,⟨Z3489,(R Z7293 u77 77),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R (R Z7298 u31 31) u77 77),(R u1 Z8 1)⟩,⟨Z901,Z4311,(R Z7814 u64 64),Z901⟩,⟨Z1797,Z5185,Z1797,Z1797⟩,⟨(R u124 Z2703 124),(R Z6805 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3713,(R Z7435 u31 31),(R u1 Z176 1)⟩,⟨(R Z1100 u30 30),Z4678,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1995,Z5417,Z1995,Z1995⟩,⟨(R u117 Z2844 117),(R (R Z6923 u31 31) u77 77),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,Z3883,Z7567,Z387⟩,⟨Z1221,(R (R Z4814 u78 78) u102 102),Z1221,Z1221⟩,⟨Z2198,Z5810,Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R (R Z7065 u77 77) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z656,Z4106,(R Z7701 u31 31),Z656⟩,⟨(R u124 Z1435 124),Z4975,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R (R Z6567 u30 30) u64 64),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7165,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R (R Z7342 u64 64) u77 77),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),Z4415,(R Z7840 u111 111),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),Z5234,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R Z6830 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z248,Z3775,(R Z7459 u31 31),Z248⟩,⟨Z1121,Z4719,Z1121,Z1121⟩,⟨(R Z2028 u111 111),Z5557,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2895,(R Z6958 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3994 u78 78),(R Z7611 u64 64),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1268 121),(R Z4853 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R Z5989 u30 30),Z2235,Z2235⟩,⟨(R u124 Z3087 124),Z7083,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z710,Z4153,(R (R Z7736 u30 30) u31 31),Z710⟩,⟨Z1533,Z5023,Z1533,Z1533⟩,⟨Z2581,Z6735,Z2581,Z2581⟩,⟨Z3339,Z7191,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,(R (R (R Z7367 u31 31) u77 77) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4499 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1877 53),Z5284,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2755 53),(R Z6862 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z316,Z3800,(R (R Z7487 u64 64) u111 111),Z316⟩,⟨(R Z1155 u31 31),(R Z4749 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2066,(R Z5674 u102 102),Z2066,Z2066⟩,⟨(R u57 Z2920 57),(R (R Z7006 u31 31) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4032 u78 78),(R (R Z7649 u30 30) u111 111),(R u4 Z548 4)⟩,⟨Z1316,(R Z4897 u78 78),Z1316,Z1316⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6221 u111 111),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R u124 Z3103 124),(R Z7117 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z4187,(R (R (R Z7767 u30 30) u64 64) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R u32 Z1623 32),Z5067,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2613,(R Z6761 u111 111),Z2613,Z2613⟩,⟨Z3386,(R Z7235 u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3672,Z7407,(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),Z4602,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1942,(R Z5361 u102 102),Z1942,Z1942⟩,⟨Z2806,(R Z6898 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z3840,Z7514,(R u4 Z346 4)⟩,⟨Z1179,(R Z4773 u78 78),Z1179,Z1179⟩,⟨(R u42 Z2143 42),Z5723,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z2944 121),(R Z7036 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4056,(R Z7672 u64 64),(R u68 Z587 68)⟩,⟨Z1340,Z4926,Z1340,Z1340⟩,⟨Z2420,Z6469,Z2420,Z2420⟩,⟨(R Z3205 u125 125),(R (R Z7136 u30 30) u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u65 Z849 65),Z4246,(R (R Z7796 u31 31) u64 64),(R u65 Z849 65)⟩,⟨(R u42 Z1723 42),(R Z5136 u102 102),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2665,Z6781,Z2665,Z2665⟩,⟨Z3446,Z7272,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R (R Z7304 u77 77) u111 111),(R u1 Z18 1)⟩,⟨Z913,(R Z4375 u102 102),(R Z7820 u111 111),Z913⟩,⟨Z1814,Z5192,Z1814,Z1814⟩,⟨(R u124 Z2709 124),Z6814,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3724,(R Z7443 u64 64),(R u1 Z186 1)⟩,⟨Z1104,Z4690,Z1104,Z1104⟩,⟨Z2003,(R Z5527 u102 102),Z2003,Z2003⟩,⟨(R u117 Z2848 117),(R (R Z6929 u77 77) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3959,Z7576,(R u65 Z415 65)⟩,⟨Z1231,(R Z4821 u78 78),Z1231,Z1231⟩,⟨Z2208,Z5855,Z2208,Z2208⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7069,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z663,Z4114,Z7708,Z663⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z4993 u102 102),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u112 Z2506 112),(R Z6626 u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨(R u112 Z3298 112),(R Z7170 u111 111),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3569,(R Z7349 u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z4419,Z7844,(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),(R Z5256 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),(R Z6838 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z254,Z3782,(R Z7471 u111 111),Z254⟩,⟨Z1125,Z4731,Z1125,Z1125⟩,⟨Z2033,Z5575,Z2033,Z2033⟩,⟨Z2901,(R Z6972 u30 30),Z2901,Z2901⟩⟩,⟨⟨Z493,(R Z4005 u78 78),(R (R Z7631 u64 64) u111 111),Z493⟩,⟨(R u121 Z1280 121),(R Z4858 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,(R Z6098 u64 64),Z2239,Z2239⟩,⟨(R u124 Z3091 124),Z7093,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z718,Z4166,(R Z7743 u30 30),Z718⟩,⟨(R (R Z1549 u78 78) u96 96),Z5028,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2598,(R Z6739 u31 31),Z2598,Z2598⟩,⟨Z3353,Z7198,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3617,(R Z7384 u77 77),(R u4 Z145 4)⟩,⟨(R u68 Z1012 68),(R Z4512 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),Z5305,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),(R Z6873 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z327,Z3823,Z7495,Z327⟩,⟨Z1160,(R Z4754 u78 78),Z1160,Z1160⟩,⟨Z2083,(R Z5679 u102 102),Z2083,Z2083⟩,⟨(R u57 Z2927 57),(R Z7013 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4036 u78 78),(R Z7656 u31 31),(R u4 Z557 4)⟩,⟨Z1325,Z4904,Z1325,Z1325⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),Z6302,(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7123,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4206 u102 102),(R (R Z7775 u31 31) u64 64),(R u32 Z770 32)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5082,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2639,(R Z6767 u77 77),Z2639,Z2639⟩,⟨Z3415,(R (R Z7248 u30 30) u31 31),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3679,Z7412,(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),Z4607,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1948,Z5371,Z1948,Z1948⟩,⟨(R u53 Z2810 53),Z6905,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3866,(R (R Z7522 u30 30) u31 31),(R u4 Z353 4)⟩,⟨Z1183,(R Z4780 u78 78),Z1183,Z1183⟩,⟨(R u42 Z2151 42),Z5742,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7049,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z595,(R Z4075 u102 102),Z7676,Z595⟩,⟨(R (R u27 Z1362 27) u31 31),Z4936,(R (R u27 Z1362 27) u31 31),(R (R u27 Z1362 27) u31 31)⟩,⟨(R Z2426 u48 48),(R Z6491 u64 64),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3211,(R (R Z7144 u31 31) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z864,(R Z4266 u102 102),(R Z7802 u64 64),Z864⟩,⟨(R (R Z1760 u102 102) u106 106),Z5144,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2673,Z6785,Z2673,Z2673⟩,⟨Z3465,(R Z7284 u111 111),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R Z7328 u77 77),(R u65 Z23 65)⟩,⟨(R u27 Z926 27),Z4398,(R (R Z7831 u64 64) u111 111),(R u27 Z926 27)⟩,⟨Z1818,Z5207,Z1818,Z1818⟩,⟨(R u53 Z2722 53),Z6821,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3730,(R Z7449 u30 30),(R u65 Z207 65)⟩,⟨Z1113,Z4701,Z1113,Z1113⟩,⟨Z2010,Z5533,Z2010,Z2010⟩,⟨Z2878,(R Z6936 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),(R Z3975 u78 78),(R Z7587 u64 64),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z4838 u78 78) u102 102),Z1235,Z1235⟩,⟨Z2214,Z5862,Z2214,Z2214⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7073 u31 31),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z675 u30 30),Z4120,(R Z7724 u111 111),(R Z675 u30 30)⟩,⟨Z1474,(R Z5000 u102 102),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6719,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u124 (R u112 Z3307 112) 124),(R Z7176 u77 77),(R u124 (R u112 Z3307 112) 124),(R u124 (R u112 Z3307 112) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3575,(R (R Z7357 u30 30) u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4480 u102 102),(R Z7851 u64 64),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z5263,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3787,(R Z7476 u111 111),(R (R Z280 u78 78) u102 102)⟩,⟨Z1129,(R Z4735 u78 78),Z1129,Z1129⟩,⟨(R Z2052 u48 48),Z5580,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2908,(R Z6979 u111 111),Z2908,Z2908⟩⟩,⟨⟨Z526,(R Z4014 u78 78),Z7641,Z526⟩,⟨Z1302,(R Z4874 u78 78),Z1302,Z1302⟩,⟨(R u42 Z2244 42),(R Z6129 u30 30),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u124 Z3095 124),Z7107,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z736,Z4170,(R (R Z7751 u30 30) u111 111),Z736⟩,⟨Z1594,Z5046,Z1594,Z1594⟩,⟨Z2602,Z6744,Z2602,Z2602⟩,⟨Z3372,(R Z7205 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3633,(R (R Z7389 u77 77) u111 111),(R u4 Z152 4)⟩,⟨Z1023,Z4533,Z1023,Z1023⟩,⟨Z1926,Z5312,Z1926,Z1926⟩,⟨(R u53 Z2763 53),(R Z6878 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z332,Z3829,(R Z7502 u30 30),Z332⟩,⟨Z1164,(R Z4762 u78 78),Z1164,Z1164⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5700 u102 102),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2932 121),(R Z7021 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4044 u78 78),Z7661,(R u4 Z564 4)⟩,⟨Z1330,Z4912,Z1330,Z1330⟩,⟨Z2348,(R Z6398 u64 64),Z2348,Z2348⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7127 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u112 Z793 112),Z4230,(R (R Z7786 u31 31) u64 64),(R u112 Z793 112)⟩,⟨(R u65 Z1689 65),Z5104,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,(R Z6773 u77 77),Z2648,Z2648⟩,⟨Z3422,(R (R Z7256 u30 30) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3689,(R Z7422 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),Z4616,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1979,Z5389,Z1979,Z1979⟩,⟨(R u53 Z2820 53),Z6912,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3875,(R (R Z7538 u31 31) u64 64),(R u68 Z367 68)⟩,⟨(R u32 Z1196 32),(R (R Z4787 u78 78) u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u42 Z2158 42),Z5748,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7055 u77 77),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z607,Z4088,(R Z7684 u64 64),Z607⟩,⟨(R (R u27 Z1367 27) u31 31),Z4948,(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨(R u112 Z2494 112),(R Z6541 u30 30),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7151 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z882,Z4291,Z7806,Z882⟩,⟨Z1765,Z5160,Z1765,Z1765⟩,⟨(R Z2690 u60 60),(R Z6790 u111 111),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3472,(R Z7290 u111 111),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,(R Z7337 u77 77),(R u65 Z28 65)⟩,⟨Z950,Z4407,(R Z7836 u64 64),Z950⟩,⟨(R u4 Z1828 4),Z5229,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z6825,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z225 u77 77),Z3754,(R Z7455 u31 31),(R Z225 u77 77)⟩,⟨Z1117,Z4714,Z1117,Z1117⟩,⟨(R Z2024 u111 111),Z5540,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2883 u64 64),(R Z6943 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u42 Z453 42),(R Z3982 u78 78),(R Z7597 u31 31),(R u42 Z453 42)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z4845 u78 78) u102 102),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2223,Z5871,Z2223,Z2223⟩,⟨(R u124 Z3083 124),Z7078,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z705,(R Z4141 u102 102),(R (R Z7731 u64 64) u111 111),Z705⟩,⟨(R (R Z1497 u77 77) u125 125),Z5007,(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6730 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3325,(R (R Z7185 u77 77) u111 111),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,(R (R Z7362 u31 31) u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z4493 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),Z5279,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R (R Z6853 u31 31) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z303,Z3793,(R Z7482 u64 64),Z303⟩,⟨(R Z1150 u31 31),(R Z4742 u78 78),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u112 Z2061 112),(R Z5654 u102 102),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2914 57),(R Z6991 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4028 u78 78),(R Z7645 u30 30),(R Z543 u91 91)⟩,⟨Z1312,(R Z4892 u78 78),Z1312,Z1312⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6155,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u124 Z3099 124),Z7112,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),Z4181,(R (R Z7760 u30 30) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5052,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2608,Z6749,Z2608,Z2608⟩,⟨Z3380,(R Z7228 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3647,(R (R Z7394 u64 64) u77 77),(R u4 Z156 4)⟩,⟨(R u53 Z1033 53),Z4546,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1935,Z5338,Z1935,Z1935⟩,⟨(R u117 Z2784 117),Z6884,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3833,Z7507,(R u4 Z339 4)⟩,⟨Z1175,(R Z4767 u78 78),Z1175,Z1175⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5707 u102 102),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2937 121),(R Z7030 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4048 u78 78),(R Z7666 u64 64),(R u68 Z580 68)⟩,⟨Z1336,Z4920,Z1336,Z1336⟩,⟨Z2368,(R Z6446 u64 64),Z2368,Z2368⟩,⟨Z3198,(R Z7132 u30 30),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z819 1),Z4238,(R Z7792 u31 31),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),Z5114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,(R Z6777 u77 77),Z2660,Z2660⟩,⟨Z3430,(R (R Z7262 u31 31) u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3696,Z7430,(R u68 Z172 68)⟩,⟨Z1088,Z4620,Z1088,Z1088⟩,⟨Z1986,Z5410,Z1986,Z1986⟩,⟨(R u117 Z2834 117),(R Z6917 u77 77),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3879,Z7546,(R u68 Z377 68)⟩,⟨Z1205,(R Z4794 u78 78),Z1205,Z1205⟩,⟨(R u42 Z2162 42),Z5805,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2977 121),(R (R Z7059 u31 31) u77 77),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4100,(R Z7691 u30 30),(R Z621 u45 45)⟩,⟨(R u27 Z1397 27),Z4968,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u112 Z2498 112),(R (R Z6557 u30 30) u111 111),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7160 u111 111),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z890,Z4305,Z7810,Z890⟩,⟨Z1789,Z5178,Z1789,Z1789⟩,⟨(R u124 Z2694 124),Z6798,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3491,(R Z7294 u77 77),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39267 ok39267)
