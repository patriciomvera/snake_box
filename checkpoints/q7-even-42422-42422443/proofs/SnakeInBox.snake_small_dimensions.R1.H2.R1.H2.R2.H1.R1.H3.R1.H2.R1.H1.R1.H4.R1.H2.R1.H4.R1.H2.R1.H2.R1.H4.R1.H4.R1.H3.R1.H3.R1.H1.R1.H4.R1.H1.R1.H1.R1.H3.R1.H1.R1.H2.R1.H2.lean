import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32171 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 990888685782564896) (lf 155653)) (node (lf 15637815465) (lf 927840484519739436) (lf 15637815465) (lf 15637815465)) (node (lf 1679563) (lf 1080977167783460942) (lf 1679563) (lf 1679563)) (node (lf 132506789404841) (lf 87970325725196) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624369291) (lf 5637505031) (lf 990899681972748336) (lf 13624369291)) (node (lf 3557187603) (lf 7527109347266800336942) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418129) (lf 9298276023513268551766) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 6493974567954688507918) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840614172431630340) (lf 1026922978548154426) (lf 14899871824) (lf 83418980840614172431630340)) (node (lf 16711622809) (lf 1144016572013559860) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348821) (lf 1044959917650018318) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164312) (lf 7969714097152671875092) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079639) (lf 1117010363385823237) (lf 4228079639) (lf 4228079639)) (node (lf 14161584323) (lf 8412679170193105797178) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 1022435875286089788) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 87970996813846) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3359083) (lf 107762877497376) (lf 1597579)) (node (lf 26941055082509) (lf 139650459451436) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 9150621001731984375886) (lf 114912724082885) (lf 114912724082885)) (node (lf 893003) (lf 103363488743436) (lf 893003) (lf 893003))) (node (node (lf 96216999387275) (lf 837765192095219717) (lf 990899682778054716) (lf 96216999387275)) (node (lf 31339638464533) (lf 8486421103894734667822) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 1144052858850607200) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 999895883829346318) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214797335) (lf 1026932874152804428) (lf 2214797335) (lf 2214797335)) (node (lf 846779546229620890) (lf 1080962874132299828) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136904298930377) (lf 1022401787874983958) (lf 136904298930377) (lf 136904298930377)) (node (lf 2072701) (lf 7969786154746709934100) (lf 2072701) (lf 2072701))) (node (node (lf 2885984291) (lf 139653009899527) (lf 2885984291) (lf 2885984291)) (node (lf 918844288368394372) (lf 8855473085556978401338) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 13959454800) (lf 1859779) (lf 1859779)) (node (lf 3473717) (lf 999917874599100438) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3506547) (lf 91270471270436) (lf 581639)) (node (lf 91277957943850287122169870) (lf 125351037141036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 1117015860944044116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 118756651761676) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 918833285130780677) (lf 118760007204926) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 8265105211006091182126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134467) (lf 1144052859253260390) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 104463134605326) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 1035941170838618117) (lf 12416458905) (lf 12416458905)) (node (lf 16980091061) (lf 9150620987438333214772) (lf 16980091061) (lf 16980091061)) (node (lf 122060556353690) (lf 1044959918455324698) (lf 122060556353690) (lf 122060556353690)) (node (lf 140203706269886) (lf 999903580813508628) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 810740302977712260) (lf 1135033558256893957) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486430125394151096454) (lf 9150512914241415659596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 5903624713299868942348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 990888685379911706) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3539325) (lf 101166210285606) (lf 1253521)) (node (lf 8781505959233624260750) (lf 1117018059967332396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 139654889177172) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 5903633721598635327502) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812111379) (lf 1116991671687872519) (lf 1044957172494827588) (lf 1812111379)) (node (lf 101167016493206) (lf 9150620984139798331438) (lf 101167016493206) (lf 101167016493206)) (node (lf 103367511405016791359471638) (lf 1022431474018287628) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 5903633724897170210836) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093861901) (lf 126450682986501) (lf 4093861901) (lf 4093861901)) (node (lf 12819341473) (lf 1144026468021010490) (lf 12819341473) (lf 12819341473)) (node (lf 17114587351) (lf 1044959919126413348) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 14899380244) (lf 3162383) (lf 3162383))) (node (node (lf 3288670247) (lf 139654620708869) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 8486529206778466173004) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 6789095450437302304780) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260753) (lf 107762474844186) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 990893083829141536) (lf 548883)) (node (lf 3959791659) (lf 1080962874132037676) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 8265105228598277226574) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388489) (lf 7010510422517748121612) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5167489035) (lf 125353251864620) (lf 14765391920) (lf 5167489035)) (node (lf 12550840499) (lf 8264979110216524578862) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461164236816) (lf 8855464099248444571744) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040714415) (lf 999887087736193038) (lf 16040714415) (lf 16040714415))) (node (node (lf 810731505810817156) (lf 1116994970222804997) (lf 14899937368) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 8855355988668131672116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882073) (lf 1022407285298987028) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496542763149099064) (lf 6125057704176870785044) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1288063580436119566) (lf 139652338728965) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1613893) (lf 1144031965579231290) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 1022431477373730878) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506477) (lf 7010609507207108591638) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7969930276531855818784) (lf 7158066364012550996100)) (node (lf 90673421184014633310388236) (lf 1008918473160097836) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121509793849485) (lf 9298239990318203011150) (lf 121509793849485) (lf 121509793849485)) (node (lf 811051) (lf 104463000387596) (lf 811051) (lf 811051))) (node (node (lf 783705509597364358) (lf 963865986829303854) (lf 990910677894496316) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 927837186387722286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353681) (lf 1144040764490956900) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587536) (lf 101164599672846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410069) (lf 1080976069681348684) (lf 3825410069) (lf 3825410069)) (node (lf 4094124085) (lf 8855401024664405458996) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454570648) (lf 1022425977131155478) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1711436586065690684) (lf 6936804515414115024916) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013838499) (lf 1080989262411497477) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878649892996) (lf 9150666026733141884986) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 15235530972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277113) (lf 14899396630) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1630343) (lf 3424633) (lf 96768029491236) (lf 1630343)) (node (lf 105015240155303) (lf 17046339628) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 1080989262411497556) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389533805) (lf 127552744914956) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 98964972666932) (lf 14899724350) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 1144031964773924910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369477) (lf 1144052860461219960) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007219) (lf 999907978457432078) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 1117005965339246597) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 1144046258827952180) (lf 1564859) (lf 1564859)) (node (lf 15101305037) (lf 1022418281220735008) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 999906879348441108) (lf 3227907) (lf 3227907))) (node (node (lf 1026919682362613892) (lf 139653412855910) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 1080976068271833164) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 7010429357724455305228) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 7969822186842263846938) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1646745) (lf 17046757381) (lf 104464745218086) (lf 1646745)) (node (lf 11215841098488869093392) (lf 139653412601900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8191291231262545068174) (lf 9150593984532266614870) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 990874390923231246) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 139650057412660) (lf 999913479773749318) (lf 14161191059)) (node (lf 1405154423310975000) (lf 1144046258425298990) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610110881991) (lf 124809469067276) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980582645) (lf 82473304375316) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093812749) (lf 138546787287045) (lf 4093812749) (lf 4093812749)) (node (lf 12685090977) (lf 8855364999165921312826) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 1022421580158320678) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7010456384819777716246) (lf 3375389) (lf 3375389))) (node (node (lf 3825541157) (lf 139654889177093) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 8855473095452583051340) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 990876589812301836) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424597) (lf 999913476820959258) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 999902482107170848) (lf 1335429)) (node (lf 11745452171) (lf 918836583665713196) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921925) (lf 1144031966921408590) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 96766418878476) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112709673787531) (lf 138546786959365) (lf 107764488110136) (lf 112709673787531)) (node (lf 1466531) (lf 9150422825756193669166) (lf 1466531) (lf 1466531)) (node (lf 114912858316945) (lf 9150621011627589025888) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992464) (lf 8560027918612425900046) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777027746147745798) (lf 1135009369739460666) (lf 15571075176) (lf 10256777027746147745798)) (node (lf 105016045559963) (lf 8265069185507607035956) (lf 105016045559963) (lf 105016045559963)) (node (lf 103971162662587912732344344) (lf 1022425976996937748) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136904835801273) (lf 7305649324896429572116) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 270361) (lf 1035951066443415557) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 9150593969139103825978) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 124809469526084) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457327) (lf 990896381692985366) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3441009) (lf 999917875270189088) (lf 565253)) (node (lf 1433647) (lf 113255335444524) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1144052857642647630) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941731) (lf 999906878811570188) (lf 1941731) (lf 1941731))) (node (node (lf 927837190347636870) (lf 1080959577006932014) (lf 127555966140476) (lf 927837190347636870)) (node (lf 103916265447589) (lf 9150512897748741242926) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609906966672) (lf 9298276031209849946212) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367650955440) (lf 999902480899211278) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5973155865) (lf 139651667558405) (lf 5973155865) (lf 5973155865)) (node (lf 8389107771) (lf 8486511179185817124916) (lf 8389107771) (lf 8389107771)) (node (lf 14967087315) (lf 1022408385213284378) (lf 14967087315) (lf 14967087315)) (node (lf 139104597410012) (lf 7010609506107596963860) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 55528894275619) (lf 1135032458745249797) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 1144050657277182010) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644037) (lf 5682236762817187397644) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440955) (lf 7969714100451206758426) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187975) (lf 3187075) (lf 104464611000356) (lf 1187975)) (node (lf 131403519221903) (lf 139652338729004) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920481182758518798) (lf 1080990361923141716) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7315693645) (lf 6124985643284297842702) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 1008905281503756340) (lf 108864805060676) (lf 10805715085)) (node (lf 12819308695) (lf 9298167915131978907694) (lf 12819308695) (lf 12819308695)) (node (lf 12544308436063486623764) (lf 1022401787203895308) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 134155586912434) (lf 114358739402766) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 12550627475) (lf 139651801792517) (lf 12550627475) (lf 12550627475)) (node (lf 2089151) (lf 7600977394952135344186) (lf 2089151) (lf 2089151)) (node (lf 138553499295948) (lf 124809469231136) (lf 138553499295948) (lf 138553499295948)) (node (lf 3547567) (lf 990906277163565076) (lf 3547567) (lf 3547567))) (node (node (lf 11745435815) (lf 1117024658043895920) (lf 11745435815) (lf 11745435815)) (node (lf 7047028807) (lf 8265105227498765598796) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 999880490532110348) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 7305757414586021543962) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597722763) (lf 98959536521221) (lf 101166881374256) (lf 9597722763)) (node (lf 11879702673) (lf 139654620708908) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 8855464093750886432854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 6051225688587089690638) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 927843786880041018) (lf 8560262136579375169606) (lf 12013756563)) (node (lf 1515701) (lf 7527109350565335220276) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 1022399588314824718) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 7674539170375017906196) (lf 16980549813) (lf 16980549813))) (node (node (lf 1279055281669701644) (lf 17046339591) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 104466222612656) (lf 1008908577555513402) (lf 104466222612656) (lf 104466222612656)) (node (lf 193520556769312) (lf 124809469362224) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490077) (lf 84672461881366) (lf 3490077) (lf 3490077))) (node (node (lf 7046897705) (lf 837765192095219756) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 9150666036628746534988) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 6789122472035066576908) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359063) (lf 122060555894810) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 999903581618815008) (lf 1335431)) (node (lf 26941055131685) (lf 1035930175722176556) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827885064449117683724) (lf 1144037464479629390) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8855486620552901755048) (lf 7010609501709550452748) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112159850864772) (lf 17046741036) (lf 14899675192) (lf 112159850864772)) (node (lf 1482805) (lf 918829987132964910) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 9298240000213807661152) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312604388730732592) (lf 8560036925811680657422) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14429642899) (lf 927853682484691020) (lf 14429642899) (lf 14429642899)) (node (lf 105015911211163) (lf 9298086853637220974644) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930391) (lf 124809334915092) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121530463204868280) (lf 8560027921910960783380) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15100813465) (lf 1135030259721961477) (lf 15100813465) (lf 15100813465)) (node (lf 97926090784102505085681668) (lf 8855464078357723643962) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827491) (lf 124809469542470) (lf 827491) (lf 827491)) (node (lf 3309873) (lf 999907978994302998) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613957) (lf 3539313) (lf 14765260832) (lf 1613957)) (node (lf 25841409253391) (lf 1135020364117164076) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 1135024762163740756) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958091) (lf 999907978323214348) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 139649654759470) (lf 999913479236878398) (lf 3288473615)) (node (lf 134702591025301) (lf 1080959575597416494) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 9298240003512342544486) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 7969849201842958352398) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 963883579015348302) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 1144037462734798900) (lf 8389107757) (lf 8389107757)) (node (lf 14832722075) (lf 1022431474957811738) (lf 14832722075) (lf 14832722075)) (node (lf 1139544861982818492) (lf 999902481301864468) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88253503491431971867082756) (lf 139653278367751) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 8265069198701746569292) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705543946405) (lf 990869992742436876) (lf 134705543946405) (lf 134705543946405)) (node (lf 3350935) (lf 6936714446720102334490) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 3416479) (lf 14765293604) (lf 1187973)) (node (lf 8781505959783715651750) (lf 1135030259721961516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967751) (lf 1135039055815114836) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315497005) (lf 999880490666328078) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 1035926879268028468) (lf 999917877686108228) (lf 14027071633)) (node (lf 12013854871) (lf 9150611976940543574062) (lf 12013854871) (lf 12013854871)) (node (lf 1761367) (lf 1022418279878557708) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 122060555796494) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214813709) (lf 117656804573268) (lf 2214813709) (lf 2214813709)) (node (lf 140200551866543) (lf 8412634134196832010298) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025162959) (lf 1022420480512458788) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227913) (lf 118757188632596) (lf 3227913) (lf 3227913))) (node (node (lf 15503581351) (lf 139654083944560) (lf 15503581351) (lf 15503581351)) (node (lf 5973352521) (lf 1144031966787190860) (lf 5973352521) (lf 5973352521)) (node (lf 1071984270166999238) (lf 999881590043754508) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3408207) (lf 7969849208440028119066) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10403045515) (lf 112155286667271) (lf 999903582692556848) (lf 10403045515)) (node (lf 1080961229026295952) (lf 8855247898978539700270) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62127843434573) (lf 1144040763551432790) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 7969687072256372719630) (lf 17114734831) (lf 17114734831))) (node (node (lf 3556941843) (lf 1008908577555300357) (lf 999917878491414608) (lf 3556941843)) (node (lf 2039993) (lf 8412553066105004310580) (lf 2039993) (lf 2039993)) (node (lf 972895731106496662) (lf 1022420479036063758) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147479) (lf 84672327663636) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214780943) (lf 1035945568885194757) (lf 2214780943) (lf 2214780943)) (node (lf 103366442483872) (lf 1116994970223018042) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025212121) (lf 124809469427768) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490079) (lf 7305631311597431685142) (lf 3490079) (lf 3490079))) (node (node (lf 11879653541) (lf 1135002771930857516) (lf 11879653541) (lf 11879653541)) (node (lf 5302214667) (lf 1144052857508429900) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404901) (lf 7674566187574735667212) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490135) (lf 127553684439066) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 999895885037305888) (lf 548869)) (node (lf 15637881001) (lf 98961684070444) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 1117005965339295822) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 6936714439023520940044) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7453250302387237781643) (lf 9060384812) (lf 999913478297354288) (lf 7453250302387237781643)) (node (lf 3959840803) (lf 7600896323561772761134) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192777) (lf 1144050659156230230) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 7010483402019495477262) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190675) (lf 1080966172666970117) (lf 127557308317776) (lf 99516071190675)) (node (lf 1531963) (lf 7600977391653600460852) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 15234875406) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164280) (lf 990879888884105236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228079631) (lf 1135024762163740677) (lf 4228079631) (lf 4228079631)) (node (lf 13624729795) (lf 8486466146488078221370) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 124809335242812) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375405) (lf 999895884366217238) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3391851) (lf 990900780410650656) (lf 1335443)) (node (lf 33538393350157) (lf 927853678659469356) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301387) (lf 9298194954321929224270) (lf 121510062301387) (lf 121510062301387)) (node (lf 892971) (lf 7969849200743446724620) (lf 892971) (lf 892971))) (node (node (lf 113809185431691) (lf 837765197128482862) (lf 8560172059089269456956) (lf 113809185431691)) (node (lf 33538661720085) (lf 8855355985369596788782) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556881) (lf 8855473108646722584676) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856689) (lf 8560081961807954444302) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825410071) (lf 1035940071326973957) (lf 3825410071) (lf 3825410071)) (node (lf 855786745484361882) (lf 1116991671688134708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930329) (lf 1022405086409916438) (lf 136904298930329) (lf 136904298930329)) (node (lf 1711436586065756268) (lf 990888684977258516) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3422855203) (lf 139653010219104) (lf 3422855203) (lf 3422855203)) (node (lf 8412634141899923931268) (lf 9150620990736868098106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 15235416144) (lf 1859747) (lf 1859747)) (node (lf 3506485) (lf 118757322850326) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1171591) (lf 3252619) (lf 6936768495413189017636) (lf 1171591)) (node (lf 91277957943849737030778894) (lf 126450682986540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 1135030259721961556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986468854513834) (lf 122060555780108) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3288604689) (lf 918833288956182580) (lf 122060556189758) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 8412679163596036030510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 9298276037806919712880) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 999906878945787918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 1035941172919189582) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198964) (lf 1144040761269731380) (lf 138551150198964) (lf 138551150198964)) (node (lf 122060556288154) (lf 15234973722) (lf 122060556288154) (lf 122060556288154)) (node (lf 140203706269886) (lf 104463537258516) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1026913085091496068) (lf 1135033558861054054) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466154191170060422) (lf 9298086866831360507980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 999895884634652698) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3383707) (lf 990895283255083046) (lf 1384593)) (node (lf 1450033) (lf 1135032458745249836) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 8412724221582542372950) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676941) (lf 7010438366023221690382) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1135006071070359604) (lf 14899773508) (lf 10134659219)) (node (lf 104465954029718) (lf 1144040760867078190) (lf 104465954029718) (lf 104465954029718)) (node (lf 12618104419007622332438) (lf 972854491970469900) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564565) (lf 6789077440436839301140) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214764557) (lf 131948912214021) (lf 2214764557) (lf 2214764557)) (node (lf 12819308705) (lf 927843783457488954) (lf 12819308705) (lf 12819308705)) (node (lf 17114587343) (lf 15235055652) (lf 17114587343) (lf 17114587343)) (node (lf 3195157) (lf 127553281785876) (lf 3195157) (lf 3195157))) (node (node (lf 3825541159) (lf 139654620815480) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 8855464088253328293964) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 6936669403027247153164) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 7969885237237047148570) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 101165807632416) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 1116991671687872556) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 8855401038958056620110) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 7231916387398939181068) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3020038157) (lf 126450682658821) (lf 14899609648) (lf 3020038157)) (node (lf 12148170915) (lf 8412553062806469427246) (lf 12148170915) (lf 12148170915)) (node (lf 114912858317001) (lf 9150612004428334268512) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762097385646) (lf 87970459942926) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 98966046916740) (lf 1116994971095728186) (lf 127557845188696) (lf 98966046916740)) (node (lf 94905178124558541550600218) (lf 9150503893848021368884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769429) (lf 1022413882368851988) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238745) (lf 6936714443421567451156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1288063580436086798) (lf 139652339114070) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 46734412128323) (lf 8412724206189379584058) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709622460577) (lf 972881979761164350) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522861) (lf 990895282181341206) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106501) (lf 3285391) (lf 990906277968871456) (lf 106501)) (node (lf 90673421238059478307651596) (lf 1035940071326973996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 1144046260572782670) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 7674728317161321299980) (lf 614443) (lf 614443))) (node (node (lf 927820697673220230) (lf 1026916381478387758) (lf 118759872987196) (lf 927820697673220230)) (node (lf 93091568025198314593222676) (lf 8265069182209072152622) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855446076609906966728) (lf 9150666049822886068324) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587504) (lf 7010609502809062080526) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893717) (lf 1117004865827602437) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860085) (lf 9150548929844295155764) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117012018962432152) (lf 1022435872735952918) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675347516) (lf 7969822183543728963604) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8338730055520019054755) (lf 1080989262411497479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 9298239979323086733370) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 1859804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309881) (lf 127553416003606) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335889) (lf 3449251) (lf 990893084097576996) (lf 335889)) (node (lf 97318524477583) (lf 1008923970718318636) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758551622) (lf 1117018059967332436) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194637) (lf 5682263785514463297550) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 98961684070407) (lf 127556100358206) (lf 10805715087)) (node (lf 9002857885867424645268) (lf 8412724199592309817390) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 1022395190134030348) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 108861181181966) (lf 1859795) (lf 1859795))) (node (node (lf 221203) (lf 1117005966212005966) (lf 221203) (lf 221203)) (node (lf 12819325103) (lf 9298276004821570879540) (lf 12819325103) (lf 12819325103)) (node (lf 16980386013) (lf 1022420480244023328) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 8560172037099036901396) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 139653412601863) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1117004865827668044) (lf 4899528773) (lf 4899528773)) (node (lf 108202919607636519910162470) (lf 7231790286609372577804) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3375437) (lf 990893083426488346) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646761) (lf 95660598984709) (lf 118758396592166) (lf 1646761)) (node (lf 11216124826914795094032) (lf 1117024657037197356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781587041621250719886) (lf 9298167937122211463254) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211047) (lf 999881590177972238) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 139650057429044) (lf 8560226107782356140102) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 9298276001523035996206) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110881943) (lf 1044959917515800588) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712114405) (lf 5903651739295679725588) (lf 16712114405) (lf 16712114405))) (node (node (lf 1279055281669750804) (lf 138547391594580) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 12685025441) (lf 9150512904345811009594) (lf 12685025441) (lf 12685025441)) (node (lf 53332287299617) (lf 1022425978204897318) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391773) (lf 7969687076654419230742) (lf 3391773) (lf 3391773))) (node (node (lf 7046766629) (lf 139654889250940) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 9150621000632472748108) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 8559982881516640485388) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473749) (lf 114359544709146) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 103364830920736) (lf 1597573)) (node (lf 12550758563) (lf 102260219002924) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 8855446074954330406990) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 6936804511016068513804) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 79174300680324) (lf 138547391594540) (lf 114361557975096) (lf 79174300680324)) (node (lf 1466515) (lf 9297996778346138517550) (lf 1466515) (lf 1466515)) (node (lf 123709085573321) (lf 9298194964217533874272) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992432) (lf 90169483231246) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893331) (lf 139650459451397) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648923) (lf 8412643138097551884340) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048106303450790821912) (lf 1022431474555158548) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905574121688) (lf 7969732111551181389844) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 270353) (lf 1080987064797626464) (lf 270353) (lf 270353)) (node (lf 55530505183301) (lf 9298167921729048674362) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714698912) (lf 15235317828) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506479) (lf 999903580947726358) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1155205) (lf 3457393) (lf 118757993938976) (lf 1155205)) (node (lf 34637904994343) (lf 1008919572671741996) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323533) (lf 1008923970718318676) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 8560172032700990390284) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 1135002772535476270) (lf 7674737351848366751806) (lf 1187857)) (node (lf 103916265447573) (lf 1144027566727348270) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609906933904) (lf 1144050660095754340) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085497268139327664) (lf 8560136005003482988558) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268893333) (lf 139651668025420) (lf 10268893333) (lf 10268893333)) (node (lf 4094074925) (lf 8855446060660679245876) (lf 4094074925) (lf 4094074925)) (node (lf 14967087307) (lf 1022418280818081818) (lf 14967087307) (lf 14967087307)) (node (lf 139104597409980) (lf 7674692292762348781588) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 29140078370853) (lf 1135032459349426276) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 1144052856300470330) (lf 118211393167559) (lf 118211393167559)) (node (lf 134705812644005) (lf 6124958620587021942796) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473723) (lf 990879889286758426) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253511) (lf 3219847) (lf 7969876235535350530084) (lf 1253511)) (node (lf 105015105904783) (lf 1026943867054456876) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609573945547) (lf 1117019159478976596) (lf 122609573945547) (lf 122609573945547)) (node (lf 7315693613) (lf 7010429358823966933006) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 1026919677798285317) (lf 990906280384790596) (lf 11879456909)) (node (lf 12416508055) (lf 1144037462332145710) (lf 12416508055) (lf 12416508055)) (node (lf 102762974708232082422267924) (lf 1022405085738827788) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 990910674807488526) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 139651802243150) (lf 12550627467) (lf 12550627467)) (node (lf 17114325167) (lf 918836584202731578) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 15235022880) (lf 15101321431) (lf 15101321431)) (node (lf 3383707) (lf 999913476418306068) (lf 3383707) (lf 3383707))) (node (node (lf 15503532199) (lf 1135039055815114757) (lf 15503532199) (lf 15503532199)) (node (lf 5436416069) (lf 8855401037858544992332) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 8559955859918876213260) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 7969840201240773361690) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10403029131) (lf 98964972404780) (lf 7969840213335401267248) (lf 10403029131)) (node (lf 16174686383) (lf 139654889177132) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 9150611998930776129622) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 6125012664882062114830) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 102260219002885) (lf 118760544075846) (lf 14161240211)) (node (lf 16711622837) (lf 7600896326860307644468) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 1022401787338113038) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 7969687075554907602964) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214813719) (lf 17046757460) (lf 2214813719) (lf 2214813719)) (node (lf 104466222612640) (lf 1026922976333430842) (lf 104466222612640) (lf 104466222612640)) (node (lf 193520556703776) (lf 1044959919931719728) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522845) (lf 6789122477532624715798) (lf 3522845) (lf 3522845))) (node (node (lf 11342766245) (lf 918829986595848236) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1144046260438564940) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 6936696424625011425292) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408215) (lf 1044956070164627482) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3408231) (lf 104464342564896) (lf 1597575)) (node (lf 33538124898341) (lf 1080966172666970156) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124497688531386380) (lf 8486529207877977800782) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9150634525732254580904) (lf 7969840193544191967244) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171471) (lf 17046011911) (lf 990896384243122236) (lf 1171471)) (node (lf 31339638579237) (lf 7896125293534955274286) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178595473) (lf 1144046261780742240) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 91268994875406) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963853893275631750) (lf 112155823800325) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855787295844221098) (lf 1144027567130001460) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709622509721) (lf 124809469132820) (lf 123709622509721) (lf 123709622509721)) (node (lf 136904768684216) (lf 90169885884436) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 15100813457) (lf 1135030260326170720) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 9150611983537613340730) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 15235334214) (lf 843875) (lf 843875)) (node (lf 3375413) (lf 990906277297782806) (lf 3375413) (lf 3375413)))) (node (node (node (lf 122887) (lf 3359091) (lf 14899478560) (lf 122887)) (node (lf 34637770711055) (lf 139651801792556) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 139652338729044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 990906276626694156) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 139649654775854) (lf 114361960628286) (lf 5435957263)) (node (lf 103915996881045) (lf 1116988373153251374) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933443) (lf 1144046262183395430) (lf 5704933443) (lf 5704933443)) (node (lf 974899) (lf 990896381156114446) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 1008919575289135182) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 8855464075059188760628) (lf 12685107381) (lf 12685107381)) (node (lf 14967005339) (lf 1022435873004388378) (lf 14967005339) (lf 14967005339)) (node (lf 17114710238) (lf 103364025614356) (lf 17114710238) (lf 17114710238))) (node (node (lf 125905424130211) (lf 139653278654564) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044291) (lf 8412643151291691417676) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 999877191997177868) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 90170288537626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3441021) (lf 990888686185218086) (lf 1253509)) (node (lf 8781442908838841073806) (lf 139653009899564) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 139654083772500) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177957) (lf 8559955861018387841038) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 1080962875541815348) (lf 118760409858116) (lf 14027202705)) (node (lf 12819161239) (lf 9298185929530488422446) (lf 12819161239) (lf 12819161239)) (node (lf 48934106488855) (lf 1022420478901846028) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 14765113358) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093911067) (lf 123151745449989) (lf 4093911067) (lf 4093911067)) (node (lf 17114325167) (lf 8486421110491804434490) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862871) (lf 1022421580024102948) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 122060555845652) (lf 3260681) (lf 3260681))) (node (node (lf 8486285992611741450374) (lf 139654083772423) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 8855446073854818779212) (lf 7047094345) (lf 7047094345)) (node (lf 1071984270166999206) (lf 82472767504396) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457359) (lf 999903581216161818) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11476787339) (lf 112159246352428) (lf 104465416306736) (lf 11476787339)) (node (lf 1466419) (lf 9150395804158429397038) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 9150666042126304673878) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194319) (lf 990876589946519566) (lf 16175194319) (lf 16175194319))) (node (node (lf 3556974613) (lf 1008908580038639674) (lf 8560262142076933308496) (lf 3556974613)) (node (lf 16711622825) (lf 8855274923874838855732) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962077846) (lf 1022425976594284558) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 7986798679) (lf 6789122476433113088020) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128791) (lf 1080981565829988357) (lf 4228128791) (lf 4228128791)) (node (lf 4765294659) (lf 1135009369000935482) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 15235219512) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178789) (lf 7969714098252183502870) (lf 3178789) (lf 3178789))) (node (node (lf 12416524453) (lf 139649654046764) (lf 12416524453) (lf 12416524453)) (node (lf 12175202411205714526218) (lf 963883575726997582) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835916005) (lf 7969714092754625363980) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227993) (lf 6936714450018637217824) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155655) (lf 3440993) (lf 96767761055776) (lf 155655)) (node (lf 1400875) (lf 1008905279020367916) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 1135020364117213262) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915945) (lf 7969732107153134878732) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155085) (lf 117656804573228) (lf 114361021104176) (lf 1155085)) (node (lf 3959840787) (lf 837765193840148526) (lf 3959840787) (lf 3959840787)) (node (lf 101553310987325458780586000) (lf 1144052858179518550) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718415) (lf 7674566188674247294990) (lf 17114718415) (lf 17114718415))) (node (node (lf 810731505810817156) (lf 1080966174076698682) (lf 122060556402776) (lf 810731505810817156)) (node (lf 34638710399027) (lf 918833285667848244) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526963769431) (lf 1022401787740766228) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466033208) (lf 999887088138846228) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228046863) (lf 1135024762768031830) (lf 4228046863) (lf 4228046863)) (node (lf 14161600707) (lf 8855401027962940342330) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 1044959920737026108) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440941) (lf 96767089967126) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3457387) (lf 999907979665391648) (lf 1597587)) (node (lf 33538124849165) (lf 112155823800364) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 1144040763014561870) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 990896381021896716) (lf 909387) (lf 909387))) (node (node (lf 113811198713999) (lf 837765197262700590) (lf 107764756545596) (lf 113811198713999)) (node (lf 93091568025198314593337380) (lf 9150503890549486485550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579089) (lf 9150621013826612281444) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 96766553096206) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893719) (lf 1035940073407561804) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 139650057011252) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570696) (lf 1022407285433204758) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020088513050675347516) (lf 999895884231999508) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11208532131) (lf 1035953265466703877) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 9298194943326812946490) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1044959922616074328) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 122060555862038) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1237127) (lf 3375481) (lf 7969786163542802956324) (lf 1237127)) (node (lf 97318524510375) (lf 131948912214060) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 139653009899604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 14765096972) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 927840488210939956) (lf 14765506622) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 8855401021365870575662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728707) (lf 1144050660901060720) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 107761669537806) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 1080977167783411717) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 9150666023434607001652) (lf 1564735) (lf 1564735)) (node (lf 120960373571738) (lf 1022407286104293408) (lf 120960373571738) (lf 120960373571738)) (node (lf 3162371) (lf 7969876226739257507860) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 1135033558256893959) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093574) (lf 1144027568740614220) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 6789068428839538032652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 96767358402586) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646737) (lf 98965106622469) (lf 103365233573926) (lf 1646737)) (node (lf 62125695688749) (lf 139653278367788) (lf 62125695688749) (lf 62125695688749)) (node (lf 131406606491791) (lf 8486511197877514797142) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484301) (lf 7305586271203111387150) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403094675) (lf 1135006071204577332) (lf 127556503011396) (lf 10403094675)) (node (lf 104465551376534) (lf 9150666020136072118318) (lf 104465551376534) (lf 104465551376534)) (node (lf 122610110882003) (lf 1022435872064864268) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852564533) (lf 7674521155976508391444) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093911061) (lf 136347495596037) (lf 4093911061) (lf 4093911061)) (node (lf 12819243169) (lf 8265069188806141919290) (lf 12819243169) (lf 12819243169)) (node (lf 140202699579599) (lf 1022413883576811558) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277079) (lf 5903651740395191353366) (lf 3277079) (lf 3277079))) (node (node (lf 7046766631) (lf 139654620708871) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 9150611993433217990732) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 7674539165976971395084) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 999907979262738458) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 7010609512704666730528) (lf 1138821)) (node (lf 11745452195) (lf 1135006070465789996) (lf 11745452195) (lf 11745452195)) (node (lf 1663115) (lf 9150548944137946316878) (lf 1663115) (lf 1663115)) (node (lf 136904835899593) (lf 7969786150348663422988) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5167521805) (lf 126450682658823) (lf 103366441533496) (lf 5167521805)) (node (lf 12148170899) (lf 8486340039101441851438) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573325) (lf 1144039664710877280) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 6936714440123032567822) (lf 1974385) (lf 1974385))) (node (node (lf 98966248267908) (lf 1135009369000722437) (lf 1818844) (lf 98966248267908)) (node (lf 94905178115550791936065562) (lf 1144026467618357300) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287332377) (lf 1022418280415428628) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905641238713) (lf 7010501419716539875348) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1288063580033433614) (lf 139652338728967) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 55530505150531) (lf 8486511182484352008250) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013431976714764496) (lf 124809469476926) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359023) (lf 103364159832086) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3375473) (lf 999913477223612448) (lf 172037)) (node (lf 90673421238057828838834188) (lf 1117004865827602476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 9298276019115222040654) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133264657432618) (lf 7969876222341210996748) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842263877932630150) (lf 1035923578652311557) (lf 14765490236) (lf 7600842263877932630150)) (node (lf 103915996995749) (lf 8412643134799017001006) (lf 103915996995749) (lf 103915996995749)) (node (lf 8265082710607389065360) (lf 9298240002412830916708) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8892402629997261095088) (lf 7231970431693979353102) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825475609) (lf 1135019265209892940) (lf 3825475609) (lf 3825475609)) (node (lf 4094124077) (lf 1144031965176578100) (lf 4094124077) (lf 4094124077)) (node (lf 9150593986187843141784) (lf 1044959918186889238) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 139104664395965) (lf 990893083023835156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351717) (lf 1117018059967332357) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1144046259230605370) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598382910851810972958756) (lf 1859806) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3359035) (lf 6936696432321592819738) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014184452) (lf 3473785) (lf 7969840206738331500580) (lf 79791760605869320014184452)) (node (lf 131403519221927) (lf 1026938369496236076) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364581849158054887438) (lf 1135032458745249876) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194605) (lf 5903624714399380570126) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 963869285229969460) (lf 7969885260326791331908) (lf 11879456911)) (node (lf 12416606359) (lf 8855446057362144362542) (lf 12416606359) (lf 12416606359)) (node (lf 12544308436063486623812) (lf 1022398488668962828) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859763) (lf 990906276760911886) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 1135020364117164037) (lf 221195) (lf 221195)) (node (lf 17114325179) (lf 1144050656874528820) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 1022435873407041568) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 107762072190996) (lf 3449251) (lf 3449251))) (node (node (lf 10846892702916925472774) (lf 139653412872294) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416071) (lf 1135019264605585484) (lf 5436416071) (lf 5436416071)) (node (lf 108203214755541699262988326) (lf 7674512144379207122956) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391821) (lf 101165404979226) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7379454317793767374980) (lf 95666437472300) (lf 127554489745446) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 1135039055815114796) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092566125297806) (lf 1144037465016500310) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 82472901722126) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 918836583665713157) (lf 990910678565584966) (lf 12013723795)) (node (lf 1405189058262794264) (lf 1144050656471875630) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 119311441649815) (lf 15234859020) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 6789095454835348815892) (lf 16712114357) (lf 16712114357))) (node (node (lf 1279055281669750796) (lf 17046339589) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 12416589985) (lf 1144027567532654650) (lf 12416589985) (lf 12416589985)) (node (lf 193520556769360) (lf 124809469280294) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440925) (lf 990876590483390486) (lf 3440925) (lf 3440925))) (node (node (lf 3825606697) (lf 139654889267324) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 9298194953222417596492) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 84671790792716) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490133) (lf 999917874867535898) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 7969849211738563002400) (lf 1138823)) (node (lf 12550758539) (lf 1008908577555300396) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386436) (lf 9150593980134220103758) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052579048063176) (lf 990893082486964236) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 918813498284261508) (lf 138547525812268) (lf 118759604551736) (lf 918813498284261508)) (node (lf 12550824099) (lf 1144016571610906670) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595529) (lf 1144040764222521440) (lf 132505178595529) (lf 132505178595529)) (node (lf 111225344864161882050265136) (lf 7305658328797149446158) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 118207768879251) (lf 139650460065850) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916399583387) (lf 8855364995867386429492) (lf 103916399583387) (lf 103916399583387)) (node (lf 103972048137830297584074776) (lf 1022435872601735188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905574121656) (lf 990882087907393556) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 794657) (lf 1117015861816655968) (lf 794657) (lf 794657)) (node (lf 55531042054213) (lf 1144037463137452090) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976446263456) (lf 13154345028) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522863) (lf 104463671476246) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3482023) (lf 122060555943968) (lf 1220741)) (node (lf 26941189316623) (lf 1026933971449659436) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 1080981565829988436) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941675) (lf 107761535320076) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 1135002772669693998) (lf 7969885257028256448574) (lf 1140973581)) (node (lf 134702859493557) (lf 1008901980485746734) (lf 134702859493557) (lf 134702859493557)) (node (lf 8855446076609772716176) (lf 1144052859119042660) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 103363622961166) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 139651668041804) (lf 10805780631) (lf 10805780631)) (node (lf 68723570810925) (lf 9150593965840568942644) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967087259) (lf 1022420479841370138) (lf 14967087259) (lf 14967087259)) (node (lf 139104597278908) (lf 7969840197942238478356) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 55528894308389) (lf 139653278367749) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 927853679062138956) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 7010402336126691033100) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 999887088541499418) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384583) (lf 3375485) (lf 990899681167441956) (lf 1384583)) (node (lf 131404458745999) (lf 1080987063388209196) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 139653412601940) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501005) (lf 7969660050658608447502) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 1026919680013271092) (lf 999913479639531588) (lf 14026940557)) (node (lf 12819259559) (lf 8486529190285791756334) (lf 12819259559) (lf 12819259559)) (node (lf 12544308434414017740820) (lf 1022407284762116108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389599349) (lf 999917874062229518) (lf 8389599349) (lf 8389599349))) (node (node (lf 102264984453258) (lf 139651801792519) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819325103) (lf 7896125300132025040954) (lf 12819325103) (lf 12819325103)) (node (lf 15101321423) (lf 1022408385884373028) (lf 15101321423) (lf 15101321423)) (node (lf 3178761) (lf 114359142055956) (lf 3178761) (lf 3178761))) (node (node (lf 11745419427) (lf 1135039056419192944) (lf 11745419427) (lf 11745419427)) (node (lf 5973286981) (lf 9150548943038434689100) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 81373255860236) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539277) (lf 990895282449776666) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11476770955) (lf 102258474057733) (lf 103365904662576) (lf 11476770955)) (node (lf 16174686377) (lf 6862999539014284247086) (lf 16174686377) (lf 16174686377)) (node (lf 44535523156041) (lf 1144039664039788630) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449731119) (lf 6936669404126758780942) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 102263507550266) (lf 14765572166) (lf 7748434236364146507923)) (node (lf 1515689) (lf 837768492375031860) (lf 1515689) (lf 1515689)) (node (lf 999917878962176198) (lf 1022405085873045518) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1135043461982748852) (lf 990876590349172756) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 2214813711) (lf 1008923973335646294) (lf 2214813711) (lf 2214813711)) (node (lf 104466222547104) (lf 1035930175722389562) (lf 104466222547104) (lf 104466222547104)) (node (lf 1585320401054597152) (lf 15235153968) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359007) (lf 6936696430122569564182) (lf 3359007) (lf 3359007))) (node (node (lf 11879653543) (lf 95663149137964) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 9298276018015710412876) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738601) (lf 7010483400919983849484) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424599) (lf 14765211674) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 7674728328156437577760) (lf 1204363)) (node (lf 24741897609229) (lf 1116994970222805036) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124496039062568972) (lf 9150611994532729618510) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150666052579047833768) (lf 990895281510252556) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5301985295) (lf 17046757420) (lf 999903583497863228) (lf 5301985295)) (node (lf 33538930286629) (lf 8265060175009817395246) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556937) (lf 9298276029010826690656) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 7674638246268285353998) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 963882479503720524) (lf 1253401) (lf 1253401)) (node (lf 855787295844221082) (lf 1008905279020630068) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136903762043081) (lf 1044959918052671508) (lf 136903762043081) (lf 136903762043081)) (node (lf 1024123) (lf 7010510426915794632724) (lf 1024123) (lf 1024123))) (node (node (lf 123156108083344) (lf 139653009899525) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907840311491) (lf 9298185936127558189114) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 1022435876628267088) (lf 1876195) (lf 1876195)) (node (lf 3391797) (lf 999913476552523798) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3391859) (lf 127554087092256) (lf 188423)) (node (lf 91277957943850287122169894) (lf 117653516222508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 1035951066443415636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859787) (lf 999913475881435148) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 837768490630152197) (lf 990910678028714046) (lf 2214731789)) (node (lf 134702859460773) (lf 1135002771931168814) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704933395) (lf 9298276032309361573990) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 999903580410855438) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 1026933971449659397) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 9150611980239078457396) (lf 16980091067) (lf 16980091067)) (node (lf 14966939803) (lf 124809334964250) (lf 14966939803) (lf 14966939803)) (node (lf 17114710206) (lf 7969849205141493235732) (lf 17114710206) (lf 17114710206))) (node (node (lf 125906229436579) (lf 1080990361923141637) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 8486430127586663841868) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229092) (lf 78074720927756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195205) (lf 7010510430214329516058) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384581) (lf 3473789) (lf 96768163708966) (lf 1384581)) (node (lf 8781505959783715651726) (lf 1035953265466703916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606508239) (lf 1135043453861691476) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980517101) (lf 81373390077966) (lf 16980517101) (lf 16980517101))) (node (node (lf 7674638256168252850316) (lf 1116991671687872517) (lf 122060556238916) (lf 7674638256168252850316)) (node (lf 104465954128038) (lf 1144039661355434030) (lf 104465954128038) (lf 104465954128038)) (node (lf 12618104419557713788998) (lf 1022421578413490188) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566565) (lf 14899331086) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812111373) (lf 123151745449991) (lf 1812111373) (lf 1812111373)) (node (lf 12819341497) (lf 8855355991966666555450) (lf 12819341497) (lf 12819341497)) (node (lf 140202833862863) (lf 1022424878559035428) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293449) (lf 1044956069761974292) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 139654083960944) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 9150593979034708475980) (lf 7047159881) (lf 7047159881)) (node (lf 1071983720075411622) (lf 5903651734897633214476) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490127) (lf 104463939911706) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624270987) (lf 113254932512775) (lf 7674728336952530599984) (lf 13624270987)) (node (lf 3959857203) (lf 9297969756748374245422) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 9298239994716249522262) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 999883789201260558) (lf 16175194287) (lf 16175194287))) (node (node (lf 5704458261) (lf 1008908580172857402) (lf 118761215164496) (lf 5704458261)) (node (lf 16711622837) (lf 9150422829054728552500) (lf 16711622837) (lf 16711622837)) (node (lf 999917328870719638) (lf 1022431474152505358) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 6936696429023057936404) (lf 2039929) (lf 2039929))) (node (node (lf 4228128783) (lf 1080981567239487574) (lf 4228128783) (lf 4228128783)) (node (lf 13356277955) (lf 139650459664442) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 1022425979681292348) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195173) (lf 990879889018322966) (lf 3195173) (lf 3195173))) (node (node (lf 15637749925) (lf 837768490630152236) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 1008919572671791182) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 990879888347234316) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277145) (lf 7969732118148251156512) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286739) (lf 3473761) (lf 7969822190140798730272) (lf 286739)) (node (lf 3154485291) (lf 1026919677798285356) (lf 3154485291) (lf 3154485291)) (node (lf 1695947) (lf 139651801841742) (lf 1695947) (lf 1695947)) (node (lf 136905372803301) (lf 90169349013516) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3020005387) (lf 125351036813317) (lf 990910677089189936) (lf 3020005387)) (node (lf 1482931) (lf 7896044228741662457902) (lf 1482931) (lf 1482931)) (node (lf 101553901350691461298454544) (lf 8486529217773582450784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718383) (lf 990879888481452046) (lf 17114718383) (lf 17114718383))) (node (node (lf 83572884127876) (lf 1080966174210916410) (lf 14765719640) (lf 83572884127876)) (node (lf 94905178124558541550665770) (lf 7896125296833490157620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 1022405086275698708) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643491687329514818043960) (lf 87970862596116) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1288047087359016974) (lf 1135024762163740679) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 8338874188302428700867) (lf 9150548933142830039098) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961569) (lf 15235252284) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457325) (lf 101165136543766) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3506539) (lf 108862389141536) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 963882476215304236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849541) (lf 9150666037728258162766) (lf 121509793849541) (lf 121509793849541)) (node (lf 909355) (lf 999903580276637708) (lf 909355) (lf 909355))) (node (node (lf 113811198697611) (lf 918829990421299246) (lf 114361826410556) (lf 113811198697611)) (node (lf 93091568025198314593337364) (lf 1144026467215704110) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353737) (lf 9298194966416557129828) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 8560117990604973473806) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797333) (lf 1080976068271767557) (lf 2214797333) (lf 2214797333)) (node (lf 33539064504365) (lf 8265105214304626065460) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008925627905540248) (lf 1022408384944848918) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436586065756220) (lf 96766955749396) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11476967587) (lf 1035953267547095140) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 1144040761672384570) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 15235481688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227961) (lf 14765178902) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1368199) (lf 3408249) (lf 990888686051000356) (lf 1368199)) (node (lf 97318524510351) (lf 136347495596076) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 1035953265466703956) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 14899314700) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 98961684070405) (lf 1044957172092174398) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 9150548926545760272430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728659) (lf 1144052859924349040) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 990900779202691086) (lf 2007251) (lf 2007251))) (node (node (lf 7969822190145161576596) (lf 1080977169192976462) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 9298239976024551850036) (lf 4228341807) (lf 4228341807)) (node (lf 122059885199514) (lf 1022413883174158368) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195139) (lf 990899680093700116) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682161262724) (lf 139653412601861) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 963882476215369804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 6936642381429482881036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 6936804518712649908250) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384601) (lf 138547525812229) (lf 990896382766727206) (lf 1384601)) (node (lf 62125695688745) (lf 1117019159478976556) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125297862) (lf 8855446079352376918102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399366860) (lf 7969669057857863204878) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12013707411) (lf 139650056749061) (lf 7969930297422576746566) (lf 12013707411)) (node (lf 1515577) (lf 9298239972726016966702) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 124809334849548) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 999881590580625428) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093911053) (lf 136347495596039) (lf 4093911053) (lf 4093911053)) (node (lf 12685090993) (lf 8486430117691059191866) (lf 12685090993) (lf 12685090993)) (node (lf 1144037465621446862) (lf 1022420480646676518) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293463) (lf 6936669408524805292054) (lf 3293463) (lf 3293463))) (node (node (lf 3288670245) (lf 139654620831864) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1144039663368699980) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 7969687071156861091852) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391829) (lf 7969930273233320935450) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 990895282852429856) (lf 1204357)) (node (lf 12550791339) (lf 139650056749100) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 9298122896727891165262) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 999895883695128588) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5167751181) (lf 136347495268357) (lf 104465953177656) (lf 5167751181)) (node (lf 1532083) (lf 8855274920576303972398) (lf 1532083) (lf 1532083)) (node (lf 132505178595533) (lf 8855473106447699329120) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 7674584203072756809742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 1135009369605242938) (lf 15571058792) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 927840484922605620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426865689) (lf 1022420479438716948) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905641107641) (lf 7231862348601457147924) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1318945) (lf 139652339130454) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 8855446063959214129210) (lf 55531042021443) (lf 55531042021443)) (node (lf 8302034753247350751392) (lf 1044959920871243838) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440943) (lf 7969849206241004863510) (lf 3440943) (lf 3440943)))) (node (node (node (lf 303109) (lf 3408241) (lf 114359947362336) (lf 303109)) (node (lf 90673421238059478307602444) (lf 139651667558444) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960662733) (lf 1144050658619359310) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958125) (lf 990899679556829196) (lf 1958125) (lf 1958125))) (node (node (lf 927837190414786694) (lf 1080959575597105157) (lf 14899707964) (lf 927837190414786694)) (node (lf 103915996995733) (lf 8855364992568851546158) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855378520966094717072) (lf 1144046262049177700) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919390896) (lf 990895281644470286) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972959257) (lf 1135019265344110668) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860077) (lf 8412724202890844700724) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867454455960) (lf 1022405086678351898) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 139104127525053) (lf 101165002326036) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 29140078338083) (lf 1117018059967332359) (lf 29140078338083) (lf 29140078338083)) (node (lf 98530627489893313900199942) (lf 9298276008120105762874) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 15571116136) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 7010483408616565243930) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1106053) (lf 3506553) (lf 103365099356196) (lf 1106053)) (node (lf 105015240155279) (lf 1080981565829988396) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920481182758551566) (lf 139653278367828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389501029) (lf 6051198666989325418510) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 1008905279020367877) (lf 999907982081310788) (lf 14026940559)) (node (lf 12819308711) (lf 9150593962542034059310) (lf 12819308711) (lf 12819308711)) (node (lf 12544182333624451366932) (lf 1022399588180606988) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1728691) (lf 999913476015652878) (lf 1728691) (lf 1728691))) (node (node (lf 483355) (lf 1135020364855738446) (lf 483355) (lf 483355)) (node (lf 1564847) (lf 1144052855897817140) (lf 1564847) (lf 1564847)) (node (lf 139103322218701) (lf 124809335013408) (lf 139103322218701) (lf 139103322218701)) (node (lf 3514795) (lf 990900779605344276) (lf 3514795) (lf 3514795))) (node (node (lf 11342766243) (lf 1117024657909678192) (lf 11342766243) (lf 11342766243)) (node (lf 5973286983) (lf 139651667624012) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 990873291277369356) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440973) (lf 7010609509406131847194) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1006739467) (lf 95666571690028) (lf 990893084902883376) (lf 1006739467)) (node (lf 11879702697) (lf 139654083772460) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 8486529212276024311894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 5903651735997144842254) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 918836587625283642) (lf 999917877820325958) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 1144052855495163950) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631447) (lf 1022398488803180558) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 6936669407425293664276) (lf 16980549861) (lf 16980549861))) (node (node (lf 1279055281267048460) (lf 17046741076) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 855787295642878112) (lf 963872580610719802) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1585320401054597152) (lf 1044959919260631078) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473693) (lf 999883789738131478) (lf 3473693) (lf 3473693))) (node (node (lf 7046832169) (lf 810743593928343596) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 1144040762880344140) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 6051252709085342334988) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539285) (lf 118757591285786) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 990896382364074016) (lf 1204359)) (node (lf 837765199679471754) (lf 1026922976333217836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12248998395249496195084) (lf 9298167932724164952142) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9150666052579048063144) (lf 101164465455116) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112159649513604) (lf 17046011909) (lf 14765457464) (lf 112159649513604)) (node (lf 12550824083) (lf 7600977388355065577518) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353743) (lf 9150666047623862812768) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 990883187016384526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429659287) (lf 139650460082234) (lf 14429659287) (lf 14429659287)) (node (lf 105015911276699) (lf 9150512901047276126260) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509769) (lf 120956211978260) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905573990584) (lf 999889287162134548) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6509830161) (lf 1117015861950873696) (lf 6509830161) (lf 6509830161)) (node (lf 55531042086981) (lf 8486529196882861523002) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013430876934635680) (lf 1022435875957178438) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244337) (lf 990900779739562006) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3506545) (lf 1044956070567280672) (lf 1351813)) (node (lf 34637904994319) (lf 1117005965339246636) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793800333) (lf 1117010363385823316) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 990900779068473356) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 139649654046725) (lf 999907981678657598) (lf 2214731791)) (node (lf 101716973625493) (lf 1026916379263664174) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 7231979438893234110478) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 113255335444485) (lf 12416393367) (lf 12416393367)) (node (lf 8389107765) (lf 9298167918430513791028) (lf 8389107765) (lf 8389107765)) (node (lf 14832787611) (lf 1022425977399590938) (lf 14832787611) (lf 14832787611)) (node (lf 139104060407996) (lf 990895282047123476) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 55528894341157) (lf 139653278638180) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 7896134317226884448332) (lf 118211393151171) (lf 118211393151171)) (node (lf 134706081079461) (lf 7969633027961332547596) (lf 134706081079461) (lf 134706081079461)) (node (lf 3522875) (lf 87971265249306) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646727) (lf 3391869) (lf 114360215797796) (lf 1646727)) (node (lf 7010555477762724118670) (lf 1117015860944044076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945543) (lf 1117024657037197396) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389500973) (lf 990873291411587086) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 1026919677798285319) (lf 114362363281476) (lf 11879587985)) (node (lf 12819259543) (lf 8855464071760653877294) (lf 12819259543) (lf 12819259543)) (node (lf 12544308436063486509076) (lf 1022408384273760268) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121131109) (lf 118756785979406) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214813717) (lf 139651802259534) (lf 2214813717) (lf 2214813717)) (node (lf 17114325179) (lf 8265060181606887161914) (lf 17114325179) (lf 17114325179)) (node (lf 17114603743) (lf 1022418281489170468) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 990910675210141716) (lf 3211529) (lf 3211529))) (node (node (lf 15503515811) (lf 139654083772421) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 9298122895628379537484) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 5682272791614206427148) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359055) (lf 103364428267546) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624254603) (lf 102263507337260) (lf 990896383437815856) (lf 13624254603)) (node (lf 16174686353) (lf 7600869301964008489006) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412365) (lf 9150621006130030886998) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 7010456380421731205134) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 963872583899070522) (lf 14899789894) (lf 1220629)) (node (lf 1515673) (lf 8264979113515059462196) (lf 1515673) (lf 1515673)) (node (lf 999917878962176150) (lf 1022408384407977998) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8121147495) (lf 8559982885914686996500) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128795) (lf 1026938369496236037) (lf 4228128795) (lf 4228128795)) (node (lf 104465954111648) (lf 1080966172667183162) (lf 104465954111648) (lf 104465954111648)) (node (lf 1585320401054597152) (lf 1022420481854636088) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408159) (lf 7010483406417541988374) (lf 3408159) (lf 3408159))) (node (node (lf 15637749927) (lf 1026916379263352876) (lf 15637749927) (lf 15637749927)) (node (lf 5302214723) (lf 1144050658485141580) (lf 5302214723) (lf 5302214723)) (node (lf 66528037642313) (lf 7231844329804901122060) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473751) (lf 14899429402) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335435) (lf 3457383) (lf 7969876233336327274528) (lf 1335435)) (node (lf 33538393350181) (lf 1135009369000722476) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531337228) (lf 1144039663502917710) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9150666052578913616040) (lf 999902480764993548) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81605370723237347941498886) (lf 810743599364210734) (lf 104466221613116) (lf 81605370723237347941498886)) (node (lf 33538930286613) (lf 8412634127599762243630) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579145) (lf 1144050659827318880) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 990888684574605326) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 1026932871938015237) (lf 1677910037) (lf 1677910037)) (node (lf 855787295844155546) (lf 1035926877187506228) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136903762043033) (lf 15234924564) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007675) (lf 6936768486617095995412) (lf 1007675) (lf 1007675))) (node (node (lf 2617548835) (lf 139653010202720) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 1144039662160740410) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 1044959922079203408) (lf 1892579) (lf 1892579)) (node (lf 3424565) (lf 114359276273686) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3424627) (lf 6936723459416915230756) (lf 319495)) (node (lf 91277957880799342247591950) (lf 123151745450028) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707800064226900869260) (lf 1080987063388209236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 114358605185036) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 837768495663366196) (lf 999917877283455038) (lf 3288473613)) (node (lf 134702322458773) (lf 139649654358062) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761491) (lf 1144050660229972070) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 8560145012202737745934) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 1026933973664432206) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 1144039661758087220) (lf 139100906021045) (lf 139100906021045)) (node (lf 122060556353738) (lf 124809469181978) (lf 122060556353738) (lf 122060556353738)) (node (lf 17114579134) (lf 990896381558767636) (lf 17114579134) (lf 17114579134))) (node (node (lf 125906229469349) (lf 1117019159478976517) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 8855365009061525962828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 5682263784414951669772) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3342661) (lf 7969786158045244817434) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3506557) (lf 7969822193439333613606) (lf 1646725)) (node (lf 8781505959783715618958) (lf 1080989262411497516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609573945487) (lf 139654620708948) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177933) (lf 5682272792713718054926) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 1116991672560844852) (lf 14765555780) (lf 1543675923)) (node (lf 104465954128022) (lf 8855473078959908634670) (lf 104465954128022) (lf 104465954128022)) (node (lf 12618104419557713788950) (lf 1022425976460066828) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566549) (lf 127552879132686) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093861909) (lf 125351037140997) (lf 4093861909) (lf 4093861909)) (node (lf 12819341489) (lf 9150503897146556252218) (lf 12819341489) (lf 12819341489)) (node (lf 14967038159) (lf 124809469263908) (lf 14967038159) (lf 14967038159)) (node (lf 3326217) (lf 14765162516) (lf 3326217) (lf 3326217))) (node (node (lf 2751782949) (lf 1135043453861691397) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 1144037464345411660) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 6125012663782550487052) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 990899680496353306) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11476885643) (lf 5637505029) (lf 7969876242132420296752) (lf 11476885643)) (node (lf 3557187619) (lf 1144013273075974190) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192781) (lf 1144046261109653590) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 84671925010446) (lf 17114718439) (lf 17114718439))) (node (node (lf 5704687637) (lf 1026922976333217797) (lf 14765654096) (lf 5704687637)) (node (lf 16711622825) (lf 9297996781644673400884) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 124809469083662) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 7010483405318030360596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812127759) (lf 1080981567373705302) (lf 1812127759) (lf 1812127759)) (node (lf 13624713411) (lf 8265105217603160948794) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 1022431477239513148) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309861) (lf 999887088273063958) (lf 3309861) (lf 3309861))) (node (node (lf 12416589993) (lf 918833285130780716) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1035941170838667342) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404873) (lf 999887087601975308) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293529) (lf 7674638256163890004000) (lf 3293529) (lf 3293529)))))))
set_option maxRecDepth 524288 in
private def p32171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x496a933c035006e0d84160925a92d725ac932c273069e0be41bb5263902620d43d0496b916625ac47180390b7626cc49685df05f2498c1bb835113d5498e372859904c6224c32982070b5620444258785044e0c9419383730692243a930c81110961e124b5c96b11c7238c929c6ed24a5497e31d86aea2c345843615253806a00dc14392528f1b218c3c64985836e3562496c92d006e26146b1525983be35ba784c03921c9270e33d84970d51266e17c834905b9261678886ed11c625ae01c85bb24b226ca496c99b130a270c78886ed11c625ac01c85bb136600d40278013006e017c07f925b1e1e3c241cb83c1125a19ec92ec48f0d51496e4719259836e224a86cc6790e79266e4c2804f0022017478c81da930b25ac01c85bb1366016c02f86770bb21aa492c8457091e125c1de892d1336261429383970a02436292cd2570cee1764027801300be0efc4f591eb242e13a4167871aa4af19dc2ed4f198cfa09cc3554f1185f21c52784c035006e3c6478885c51e1116ee2ce86eb0c0e16ea92ac8351025494e17c82c68eb3210c3ac804ca4a3121c915d22b0099493e36e864f0b320b1c16281ad064a16ac392924d9022212c42d42498492076a925c52300d920f642c883d0d85492626d89388ec7214c3b1524786562852922ca0f24870cac5105241825a465a91fc3c308e148f6254806ca477011402382e4907f212c41f86c28f3b21643ce476190a21d8291cc2f90e2d468e37d84dd2346171a91bc14301ae01b291ac045008e0b82919c32f065621ca918c0d900d948be0c78378a45b1f94268475b809a1d6c3fe522ba4561d623fdc7fb2457210c3ef5229936e26ec0365227819e01b2912c14500d9488e13b827500d94886104832f0615487e33e825ca43b12fc1c283bea4370b9416e80eb026e046a90cc1950ae50d663438358a42f19fc39e47f590961fd23eec80b0fb9485606d806c8f6f1eec3db481f906a207a909cb4d242318bc907c3510e7948362588854a417216440147d790c61f5a8d2c59b2349482606680aaa40f18f43658544a40b083c8dd5203875a171a900c20f06960cf489651ff8cba1cca8fec659011e454a8fdc08f072e10728d0c28f234147e6247846aa3ef0ff421d51c788e6177c3545119a22a0c8488c8295052e471a8a7c7350e6e1b248a751f58eb6013288ac6410426085488a47a790861e9a8f9c33d0e6d208e41188590fb147c63ff87ab90021eaa8f7c5d50c351d4e3a98782a3db19f43574825904a18b28f5c6790e75474620391d0a3d3152c39a91e78d8e14fa394c71d0e51470e3678295052e470c2a351e58a821b3c191474b8e96215a8f1c4790d2d47861078642a3bf4704321515182a610348a891dd842a054c19051db80ca01a40ce51d9877a185a8ebc67b0d511d0633c87409013027475e474f8e9e2022294c50109bd149629280690a5147561ab873ea3a70d5c3a151d18cf6190a8e7c409080a00a22e7c59b0b9d47362cf8681077a17721acc3590e79472e0fb81f30b7947262cf85a303b520863a988210c591cae395862d10aa218c41051c7881a470a8e2c08102a2470e2058028a2730a3c89c51c188060ffc01451bf8bc217228dec5a10b4600a28ddc349051e0c8a3e8c8350fa146e62a786650e6d46de326847907ea023c20d51b58d2646ce42b8859105d46c62ce86ef0cc216f28d7d01b1e86058c71451ad841e09728d5c2650d2d1e5604e82428ea31d443ca481d909620728d4c20704ca08f28d3c09d047d46961d685cea347207c41a87f6a34318ec89c519f897213728cec6490e471c743914791906a1e428cdc0b1015e0074030811aa333038c084519785da01343d4875b90561d6a8cac2930da203bc16f42cb806e07cc0d281c485830b0436482caa32712fc2a0519181d2039c368518f85120c6a8c6c28705bd462e01a86ed0219462636784f4a30f13943685185806a04f403645d78b3e175c3215183834a070c0e086f3058946060d281c2870701241c183fd077d04160728104a2ff07b4174431982aa0c648bec53d0c8545ee072813d020945e62008642a2ef0f8422b84b2a2eb01241f2806ca2e740f4347902ea2e30c440aa40938066024a3bec8530ef91f0642887c08f5f0c3c0c687778f5e21643bb516f8ea645b642a872aa2d71a1c1a9873c83130d1c04e8188a2d306dc199874ca2cf1984377873285ff0bfc180806ca2cb0fbc03651638d860c1c8b0c83f10961ec28afc0e3021544d62aa91348e9b0e5c371808f0b3216bc408874d22bb1e143e7912922b718ac20e515980c2149a8abc7d30c5a1d3c41351558d1211c2258c8630f5912ae25580650961454e23b83f5083545463678546a227444c2a351298cb244a2890c5990dca194c890514f8c6a0c6a8a6c2890591452e280856ca29316742dd5147880215128a2c66508021ce48a1c6c70a89450619981b701fe3c2a89fc2fd058944f61f48712a2770a3c368513986920c6a89bc4bf0abe44d6203853ea26712fc2af9131880e151a897c6e10cae0cd4392512d851e0c6a895c8590f5d44a6047822ca24f09f41835125851e448e107831aa24306dc2d7511f832a15c288ec6d50caa1c9288dc37d07be1bac1d251198a8a1b3c1905117811e05b288ac5452227131426380288c2f167c34181d90bb9185630a806b0c2d) (ReplayFast.packedGroup 6 0x4aae06780aea553199439952a78a0a4422952c0d903394a8e274852ca543142c07f81b71e254a7e3a7856ca53b152429f52958d0a157439d52939d1605ec736527583da465a938c6e90e29493e1008618a47f1b642858700a4431d5c3cc826ca437154c25f853ea4070e5c2d451a98a0a1c028d1c1792075466e342873aa30703340575171840e2042234c63908d141ae83585c521e5426684c86ff2211449e1be83c293371d143a448b38a061c02431c6e524e12166020929490a71c7492747af8e3e1eba428c0432525212e00a923e90930a4c93a48438b36468a420d23b243520ee01b9182906b1bec901474d8cb21d32419c165116520ae38f91268493011c1244829851e266a413c71f2441209633791a8903301148cd480f80e645c22e6c59b0b99172e2cd85ca86171c7c18545a98b3216a22e3c59b0b8d06e601781b8873700c41cd439980620e62088c03d022104060168100813f00ec04f41cd807e07321d8c04107610ebe02083ae8b93166c2e4476b90b21daa3e6c8590f991f9e42c87e690172164407475f90c61d7a3f8c86310311f8643187f08eeb218c3ba47c590561f823ddc82b0f89002e421800a8f171eec3c547738f761dca3fcc80b0ff11fb640587ec8fa7202c3e9477990161de23b8c80b0ee1204641a8824900320d441947e9909621223cfc84b0f3d1f8e42587e88f7f212c40847b98f721efa3e4c7b90fc51f1e3dc87c68f3320043cc478190021e023bfc8010efd1d1e42987468f7b214c3de474590a21d12361c8410d851d7e41d86c28c5b20a4316475d904e18b21fdc7c907f501363af804c8eaf1d7402647558eae01323a4c7550099002e3a4800a8e8f1d1c00551bf8cd6166c8df43078e3e0c1a187c71f061d0c2638f8308861b1c7c186511d8e3a44722d5c5990b5516b62cc85ac8b5f16642d751698cb245a2945c043251549fe2d0927ea413010c90452578b3e495a905c65f241549a632f9268a43b012490e529b81a6024a8e5c59d2395466601a9198a30307cc8c0517b806a45ea082c03502094a66039809283b7011c0ed43c380920f0a1e3c049078d0f0602483c0877f01241df43c580920f120e1c037038545162a69144812f00cc04b41ab8b4606aa1c3c5a1070d042e01a810a820f00d408340ad808602b2058c043016117762cf85dca2bf00d48af411b808a046a057c043015d02a602180a88157010c05540958066025204cc0330131042601a8108821b00d408645bd8b3a16f22edc59f0bb517662cf85d8838300dc0e041c9806e07220e2c0370389071e01b81c6874700e41d143a180720e821d3c039074d0e9601c83a4875300e41d4512f8e3a44ba2dfc59d0b7d17062ce85c0a51b010c94645bb8cb616ea8e4c0472391446e01c911a9047208c3165297813a0eb476547458e8a002a94ac3cd24a14a4e054807b00fa190a948c3c30b420e1436840838da203d4041528f8c7e085410986d1098713042618028810718fc31e808323794a360678455251701f40555289841e0d5412e52878ca606dc113528587ea11dc22750699d8208d48345277822e49da941cf2f02ae3f3291fc021081248fa940ce251e7e058c80b527f87c60fa41c3524b8a42492a93ec15702c637a293dc139026e1c5a93cc51f09f149de28f84faa4eb48ec01180eb03b60b92936cf5b02c6390a17dc61305f61c52935cebd2172112485b4e2f872e38ba919ce7d1cb205746dd4fdf9f663df40bf8e869c5f3d1c7ef815d1c5d482e33d848f0d5d410633d849b0d5d224e33d8611092a1aa2409c2fd0581013e929804e8f5b1c74449404f809e003402c805b0f5a09cc33e86af10260be41a79232902709cc33e820f0696097417c8377033a125c05547ada4a61eb486c881311d11cae1fa872a9027204c9369041241548ce1a18370a4170be41a1926a90af482c42b47ad902649b43d69041a46622fc19a88768f5b49b493a87ad06a223a2451c129232d1eb61a2871d007216ec45188ab1202449c3d6886310aa44ba451c3450e3a4104451827d04120c1c8b6c7ad10c645b2820c1b7001a016402780a905f2004401b805d2082413c0ed835f12d5410601b8e9324d60d7c820823520911d4e3a987aca4eb0d14936871d007216ec93a889f11aa22fc32786dd0416053c449830aa4eb0d1493686e10e3a00e42dd886d10ee2224893864f112549ce36384e70e2d49b6027805d0022017c009805b24d949c62cc880d0f3616ac15285df05ce1c528b6c6dd0c9e1c748b6526f8dba193c392c71d0e4949b617c828f0692266c16f91c903b617f433b86a90e3617642768527092e0efa3d0c7a10f0f20d43c3526b806a00dc8278f3b05424232934c03300721284222526782ba34ba92dc67b092e11ba393c71d0e4d449e1059126a2df3c1c821ce01207f05747db4e8d836e413a4d9c67b092e1aba4b5c5fd125b19dc35547db906a1f6a471c8b31be605747d648b382ae058c6f14893a2de1eb2409c81322d627aa409c96b11c60be4459805d009e24b42fe801103b6496c2ef80390b7626cc2cc86e51d1a0b7413d828f121e1c7c10588930ca60c9c2d5880d1022204c431884b106a1eb43c287a1061a08b40ae82a89d1b22cc02c800d009e00dc1b2834906c2243c0548893064e40fc82182351d19496e01c85bb13660be493382dd050e)) (q (ReplayFast.packedGroup 6 0x12d406784709b230f242ce8d99074a0f2c6c8542581da03bc9e7c70b0da10456011801d022a4f3aa11c2a1037150861e183bf07064f0aa0fc0ef01da1b42a0ec0710192024aa0dc68304b150660aa93550151505e09c84ed023511163178639087d10f62228633087910a621c84290c85505609d8106a827008c00f8154a8230fbc25a940f8d421a6c321540d8cb6186a237c5850d5d11a6234846ea81719fc3a154098ad64422a03c0db09695016030852ca80710c425a54018c5e18e422053ff8d1e44429fec06b00c612ca1cdc5e107354fee388861ca36b19248da53f9850e0b729fbc68303b2176a39cc6f10e714fd621284330c854fce07886d0a7e30a1c36853ef81ca041a9f6c2cd0da14fae16c86d08b6b16d41d253e980e602529f3c5250c0e12d204fc293005101be037809ea7cb16c41d253e380e2032405553e18d9a0b829efc0d5012946d68da8722a7bb07ec0e14009a3ea01343b287c7022200241d753db87b215ac0629250a7b312fc27b47f98ff2213a9ebc75f10894f5692685a8a7a702e405b8ffe9d03031405d8e809b3f0f646cf53d1993e178c64653cf898613da989c6e12625449e1ef9126a79b0e9421f53b39a3a0a8c6b04a4f874a10ea4eec347041606243bb830a829714d49d6814a8e8f04fc086439198e245a4527438b8286149c032819c84ff316c5f98b49195e45a4537414b8a6a4ecc4ee85490aaa154c0a5422f82ee05ba0a6c08f02e1052e66389d713b6316c5f98c2b18fe1b7c25c865507ea4ea4192833b0e4a2d24537885d10b6217c07f9313011e1f443c387e30f3e1dc40b7838b0722106c2688171029a052c062812f035e1d1c3aa81b3045e07b415541af84fe06bc15453cb852e0c824eec5352766331c64d89dd18fe4ea419d8b4914de1b84897885b0fc6316c9e4c50101fe4e4e25c84d0a333034404c49dda766326c0ca89dd13b2331c29a855f18564ea419d8b4914de44bc42f874f18b603fc14791bb042a083c94780b115d202748cc9393198946661a4828f14de2d244ec82f910521bac16f9181195e045c8cc81b71c9d4f1e06580aea78b1a040eb85dca7871a0432153c18b8206b489453bf819202629dec1d910813a0e0bf8e82a7771e7c15353b98de20cfc14487330c6a0c829dbc0ff054d4ed623b8bd2a76714d49cb53b18e9e15c29d7c6fb23494eb619e93a8a7571b5439353a9851e0d2418e53a786724b4e36f92d2a72f0a3c1ab939727314e96147835706394e8e2808570a6d719449b553a18a0a140462b539f83b20b929cec0eb02354b3e17992cea7372da423b8b5ca7330d5c39e53978c760c8a9cac1ad071217029c9c50b0ae14e460308106a71f0cf49c6c63522714e2e34083bd0bb14e260db86e50b554e1e195882aa59f0a1c967538586920bc419d8372a7070be41b953818dd617029bfc6f10e654d0e1a6833d26864d14399537d85f21ba438b483f8dee20fa9bdc19503114de606b819ca6ef1bc41a08732a6eb0a440ed53738c460c329b8c28705e60b0a9b7c6f30da14db6327865714bd4dae1cb85aea6d30c4c3684751a39e190a316c09d07ea090c3a8862ca6cf12341fe931f8d024c7a9b2c6f322914d8e3f387f2a6c301c4014535f8cae1c8a9aac34b26a94bee37092faa6bb140c26f535b8a0613329acc6ed05fa1c5a8b8c67522e14d5e2ef85da886b10d43215355841e4c72120c09d0cea09029a9c17302ee3e3a9a8c6d50dbe315a9a7c75f10a94d3603580670a5d4d2e04e8675250948be13182e7245d14a625c8528a6931b5495b513f8dda44fa5a3d349168e0ca45d55349866e0cc457d534780c6019c0ce53458c5e1cf29a1c6c90e7a18ec18d4a6da6860cdc1998a6ca6872d1c19c8a08a6831d3c427533f80c212d299ec14f06114cee14482c4a67311cc2b952f589724bd299bc7630ea94cd633183a4a667082418553318d12190a997c4b909994cb642b8570a657193c36e8722a65301ec058532780ea024a992c3a721c54a76200929ca647217c990c77102d94c7e1de8466a63b0cec8c7531b8da20e061c083a0a63319fc39d51238696448a98bc3970ca21b8c25c84cd0fd61f9492a87e10b52137498ac5df075617620d4c1a903814c4e07f833709aa4c46392930f8fda217a986c6670c854c2e1be83bea6134adc23b929fa53e217a983c6510a021b8c25c8397099a1054982c7d10fd54c0e0a792aea603153c96552ff8bba17640fb861ea5fb05cc7ca43b3897e0ecc28b84f4a5f70cdc39252f98dbe4ada97bc19520751ee61cc87b900994bd628184dca5e719843778730a5e311dc1cb90d6a5df20d438092ed8fe22112879c3f121e54bae331839f22914b3633092cca5d301e405452e78dd249c41f88716a5cb1d2c42352e38dae178c38152e18f321d5a96fc13d02114b760db8862a5b701e405852d9a07a40cc37f900aa5af1d5c3cc826aa5ab178c901c6512405426684c9110a5a7195c39252d1872e140425c86e309994b3e37682c4a59b1bbc8a452cb8cca1cc2964c07924114b1e03c80aaa58b18cc39852c38bc6431a960c48d07fa119a95fc27104de01b295ec3530d0e1d0a187c27d061d445e0ca9116a57716a495cc4cd0fda205295bc6550e454ad6332854d0e614abe10592aea567140c88452b1880e152c29f52af86621c94956d20d0615) (ReplayFast.packedGroup 6 0x187aaa3c5872a8b050c297554385320ba2aa0c5d303b619f430e553f803a024aa9ec3eb074954ee1f283c2aa7310dc04a5537828a1c44a9ac3f10a5554ce0688094aa630344049536f850e4dbaa97c37d07be0e82a96c56528f50ebe1e683aeaa57080c0365529a83e046a16bc2d70da1549e071811aaa4b0394a785523801e005c0365521801a0054036518ba316041aa8fd191020d547603080650a5d546ea0f94fcaa330fb406c84ac88a7160c22991eeaa2f0dfc1d1518ba3164642a8ac2030c35544e24c924aaa2301d403b8642aa1f13aca85550d87da04e427585268b6b0fac2da54b183e652c2a85c13927391f0e22a84610c850e661e5837b075e0e643de87c2aa1315948cd49c38cb6270a123c24704a2190aa83c0d5084a541603b8094aa07018403484b30cbe12b2a80c06700d2175430e54ff8afa0672a7ec13909d6046aa7dc03f29f31d5ca7bc7ab05d153d627780ef023553ce1e283c700ca008405654f1827e041a8acc06522b153be0ed801f01511eee10181fb0b79118e23192c680071eec8fa8003075d53b632f8442a2cb036c8b24833906636fc0ad8dc699b7336c0b3815b19a135de03c91bc9aaf34ec2b58d389a1f343c6ab8d770546343267ec0b719f93536683812b1a99311e2f38c46a4b317845f54d559aaa49646b054eb825e049c68a4d35819201c40544cdb9a6a056466d54e9803a041aa73c13f0a5d539608382c4a9c70fa41d254dfa9be0b12a70c6cd29bf0b7ca6ec13301c6041a687d4dd1a1e0a7468454dd853e0a846ac4d5583d607946aa4d5d806200bc6ae54dba9b605940ad8d04a9b7343c0ab8d34a9b302f40628ce0a9af10dc1d354d5802a014404a4d6f856e35226b2cd651ae607846b74d6583de07946b254b787c652daa69cd150ad6344aa68c5890e61533e09d810ca99b0c24a65c16b29931dc43da54c79896178462954c581ca042a4f2c10500a627926a4c59d0b463522a61d4c3190e17bc64754c38bc6179c64454c189621e6a694c041007a34a2a5fc6cb0b3e168427c84f708ae0f026d3cdaf1b4e1bfc6bd54bd87e2186a0e2c59d0b4607f40e252bb8ca20e5c95d54bb9b26132c6d354b98b3a16841d254b78b3e168427483c2a96b369c6d1856b1aa552ce21583e7074548d6366923493cb00d44f25403827a0432970c59d0b3e015c02a861899cf339c0b18d18a5230354a014269a5c209a28f8d24f24e147be06a84ac9a9307ec0e242819a9235141508d0681f303e414082a693cb039403991bc935f16742cf896780d2019c30c48e181b612ca3adc3e511c10afe01e82bf1cd9144e3ad851085db0bb48f8851291af1d5c3d5917e919718bc31a825c85b70a840848e5c85970a8472e42bf807e3a6c0208ecb05b60b4c75482cb0dda1bcc2dc8ed711960f941ef8edf057e3b12465c6f30dda00fc74d80411d961c4c76288e11dbe0afe37f88d712ce3a4c26582bf1cb916e609c84ed09e30f8c29542cb807e3a6c1698ea905b60104765915f1cba16e476b813909da0f8c295911b0dd61c2c76282cb09e23b7a2dcd15f1cba00fc74d82d31d520b6c0208ecb1196132c76283df0b71232e01f8e9b11960a8474982cb0b661bac76f86ff12cd16e68af8e5d05b60104765911b06fa1c4c2d885b91dbd23860fb91ee91af1bfc2d389ae8e270df41d245b985b600fc74d82d31d521bfc4b388e109960a847628e930b720e92278ce930542169c46b42db807e3a6c0208ecb05b604e427683e30a56011416c82d30e2a17549484385880e11b216dc03f1d3601047658d0305b613c49f542db9dae00fc74d80411d960e142ea87131dbe0b6c16992171d521bfc4f24385807e3a6c0208ecb1a060e1416d82d3232a046a1c2c06907860e149f547138baa1c4aa58c1a5038152be14782de86370a54109831aa95b17040fe9148a95711fc23e8a969f733ee4701815d1e1552a609f8104a8731b5ca1c54a78cbe12940688440a94b5054083813329473a247bf81852031528606592e8a93f10042a48542a3871b3c8e1549d8c82084c10a9112a9370d241bb54998d620db438d549785fe01b4309871aa92b100429f5493a53e50aa9bfc33f26fd1ace91186b18d6618bc35854918cbe128435448358b3620d2a47c6792731523609a811aa9171b3c298853b222a0c8aa44c6f90a0a521e3919485a5ca1c02a41c5610e8552068de913aa8ff1ba495a52ef8cda166c2f392eea8fb155c39f547b8d0a1d0aa3cc7f110a951de42e88010d21470e2a3840d238551d625f84f4a8e70ef427a54718bde1c02a37c073063d51b619e9138a8d7075c014546986a2485aa33c553232551960ed82dca8c7101c2335437a86e16aaa30c5532539517ea1b8700a8bb1c0497685c6a71b4e3439b545b8fd220c2a2cc5f90cee1aa2a2bd31b0b8151562d4841528a71f4c40a513d87520fac89e54518aae1ceaa27c1fd039151361f583a8a8971a14907544985ce13fc38b544784120c1aa22c66526ed510e24691f6a883154c27a543d851250f2a1fc40123ba110c21d80d5012550f68a682c3027a041aa1dc80b105d50e62f785a8a86f202c42348398f1620e2a1ac3310e5150ce2f085a8a863043c8c6542f85e64632a16c6e106561c92a15c6df0e4550a6a1281390236139c16b93ce9b2316846c854278c26013c0364d998956))) (q (q (ReplayFast.packedGroup 6 0x562ab3bd511012d59d6031861aac431104b1084428c5312c431456738c7a1b42314c6290d7e0c1a9ecc51927b159c608781cb05c959be08d82deabd31bacaf4548182a214eca40566d872e5602b35c0ff11d159a6344846ca293177c1c49148accf04a4268566587ea2042b31c701075613fca3a56618bbe4fdab2fc04700921772b2ec1492409596e0d281daacb319ac2f386f70b91595e312841aacab00c4015841eaca7198c8a45651805a00c426a564f8bce1bdc381564d8cc616fa8e9c28f23a5553e1ec81312a9d46468c8810aabbb0a44aee564b88f25602b24c76502a94dc63769370ac8f194c2d456458dee171a361c4cd0fda1b0ab21c59b0ce2204241dc83b0581590625f86d0ac7f154ca3a563d8ce22082b1dc149061922ce36c88b2a0031b64800535b89724d6ab1cc689080e190ab1bc397287158d60ec82dcabcf4fdcaf38616ac671a2423348b38df222ca41cc8390d2d58c6034962f80ce187a115c78704553c7e78f960d1b8d58b623c8690a87719b42f78647072e11e4a1c943b0d2158aea018f36889b0eac226535783964d5ab14c1cb05ce0b72b13c50309a158962ae947aac270ff4b095623804200940aa535d8df24d72b10c49d0749587e24683fd088145e632f9178ac3b023c32c822aac373cdc70e8163201d58662818c84ac2f05a48075615827a4fba8f1c66d23c5584e246846ca38752748e18320a3a70d5c191863b23a55846a888094ac1f1d7c406560d81a60262b05c62f0c7210ea1bfc37f074d3e2e757900f02f23e2a892c35522495826af495ef0741581ea88929aa0031be428187049f83400479181571f813f2e7968fcb02ba38521ddc049077600a2b02c0d5253120b63f8882cac07096412b8689258d580609c811aa8370764a0d4f578a063d5aaffc5e7195157f6a97914907ca52b28f2d1e50c82150aafdc0ff169157e636783130a8957de12c920904c157d630e85bca95b52b430e9148abe714ac09c814505c557beaf4806b07d657ba8e5d1cb03b557c60ed82e2abdf07042de55ed8c9a08aa977c6d925dd57aea4e91c3064557a62e094ad038153961479205097e054c262884103aa00a2840d0871e46132c840543d9c423f5c9eec073012d4536144943d01ca45349ee82c4a87b0a24a1e81c300ce07eca7255e784060f9430f55cf83b2573c17282dd004a579609b811aabc707649fb82dd0bbe0b9c38155e1841e463aaefd2db016201ec19055dd841a07540d555db84c61ac2aecc64f0dba16aaaebc40d005157560eb81aaaba71314205853eaba319ec2aa846cab9f185c9fb83e5077d518625f9460ab9b19bc62d51e98e6e18cc8f44e03811e0ccc701546f812e01d4a3755cb866a081c132912f2b934a1cae3c78b10c148f6253923cab8b50b49069386a67b09f4194933ca88f09f41939446988f17bc623462d8cea18b2ad5c2012b550bb609882eca84f1844a1353e787e24f9a000c3cf00014f6e09793daaac701849f7532f8dbe4cba08ac05b022920ee0f9883aa46301149184433886210ca9b7c59d26dd55060fb954088a7102cab14425884a114aa11c1e928454fee10193faa5c71bdc97143b38aaa0ecaad2c45f2555549e1f295a4826704cca93550d8afe5432a8cc58b2a3150e63239438a7f30bcc9fc48358ce220d2a2cc65b28b14f961f593e480df02d403755c383f2070a9e9c0bb27a53a060638e80a6db19249b652b18aaa4ac2124c1f5049156a606495a8ab8304ec9f742bf80760afa389c3df0e2556fe1f494b8a6170f7c9855181806e4602adec3572259563e146958e8f6f1edc4308726a5d7182497555bb8dde4ad2adcc6072b6f1bac78855b588621abaad9c3f10a5d48960ff9224ab63080430f55af87b2031c3a455ad81aa0262ad5d2230c3956a603893e3039b1a240544009a58e000e34492e88003010426d8009000600040e6536583824d940e155a78dd616f2a35c04728d556962ea83c0ab47033c22f92c6ab4319ec356959f8c6611b2acec68908d5566ea9f8106ab33034c94c5597819a4ba2acac63b0c8211c28b2c0d508624fa2040c20122c901fe040807f0c85564e06d82010d4e09e2ac8c0d90969563e1458028ab1b117c06784acab1719ec1fe95898cbe190aac3d11302a200a2918c135246156161239583819a2142ac0c3f5082955fe35c84cca36746cc34b557d8dd24c02abdc6c70e2d55e627d927309e950161f083c084bf0194a02425784be18ec12b52138e6a1cdc37486f1242555de2a18545097e159a89fc289067644fa219c43300e6481ca8855758bfa1c6aab5c1352ad6046c263853eaae70d4439f533586a2436288dd33508810df68de911b06fa1b4414a8028aae3217492a85aeaadf0a3c87cc34921f150ce3239432aadb032c963556b826a53d49ce8544aad312fc2b0853eaacf0bc48c655658276041c9f780e90a89558e0108025098a05542a2556188fa556aaafc6c905bd55760689298aab7027476852ef8df6140c97750f985f20b7a877ced521f211248775559812610f2aabc6770bb155561d685e11085554e1d685e310855546a7a86d0aa9f47d43fe8514870711a4893952f07061a0423653f3874254bc1bf84668ecb03cc9f943af86f60eba0e6c7650221067e0cf81ccaa9b00c41e991f4aa970f8c036554987c2116c1df46a18d42) (ReplayFast.packedGroup 6 0x6f42928c671826323c1a38503075a027485a94f31d7106f656990d91599002e0de800b19410aae13982568017002c1a486d9037a002c1a28b95069e0cc4b6b8ad310aa082c0a784b1061508be07f822e85371b3c04f840b0a8d08be42d87e309a108761ce8386835f574caeb853e810f053c185400b837a1b645688b9514b64e9c42d87e3001631b425c850309a203fc5998b38801706f45688b9514b64e9c42f877110b61e7c19c828f0db22ccc59c80ff06ae002c173940306ce0da41558f431e4e08bc783400b837a2b445ca828f14b60ce49d3885f0ee22ccc59c80ff06ae216c3cf86d9035e12fc3f4885d103e1e4492a88550cae26744d0871d05be0b74a6e8119039652c414d82a9036e32342ce8f5f0aa2103c20086630bae052418a853502de190c0438221043a19a434d86b90d7a12ec25e8b111042002c56991a707f51a6e07f87e30e3a1b642689313107e13fc1c48c9509ea17542df45d7880204648dd8c17042a084c1ce96be845f0884117429b96660a3c16e94b105be046452d8339274e217c3b88b3901fe0d5c25f885b0fc6215432b899f13461c7436c86fd0d821aec2689313053613fc1c485510802305c0a48153062a14d40b791bd09ea021489d86f50cc616fc2eb8643087e07dc1f2869b0c39305e08c84bf2376151c10a821309e60e1cb5f4b1188020a3c4cf89a3240a578c0a98c95237a137cb2c8c8d1936198c8f04357863a0d5c29a94c51e712b460de86d915a231b4198872710b6217c3b886d90972140c3f184d101fa26844ce87e9200222cc0f884cd07ae03fc17487a923ea053c0c9816d0116296a568c6d9037a0cc439388550962216c3f4885d103e053c52d84bf0dfa0824413830d068e09ec35d827d15a6578c59c8c9505e24dbc16e93d1039617242e687010ce20eac27f8c190abe13d2560c59b2c79137e2f1938885370b7c16e94dd2962345c7968f1505361d7a1abc31d298a3cda0dec1bd051e0d5c58890d914b2326432696b3182e19b45608c6b2bea19fcae7931515a21e3c4188265040e027426f8692962306f41ab873f037a0d5c90b8b10966309948d34b1186ae5acc86c8ac116661bf4292828f0db24e5c0a88535108253143fc81cb18ca0c94393885d10b6207c3f187f516622c44b2c80ff1eae319a632d1250636076a599c28f06760bc441dd56705ba537441d4ac186ae5a8a3fcc06705ea59ba26fd357047d06f61a886d90dfa5acc0de8b93182e436464c84df0a4a31acafa85030ff2053c5688347013a3f6496d8eb889bf5acc60b866d172615848559483279a502c5688639166e324c10593a5065209f437b85e702920c343d987b1103e1fa4b3185c6837b1b640de84df15ee0cdc07f90d90e4e2e3c42e885b103e1f8c3f48ac12c4e2dfa560d6b316ca19b42b0940b171a1bdcb2c85e72c9e072c2e3870105ce0b741d584ff2311137e0de86d92d464364198872710b6137c33f931518ce19248b58ac089bf5acc0de96a321b245ac26f4b318db22cc463280ff2c4d137e36c83310e4e216c3fa87e316222ccc07f86492c4e2b020dec6d9279a06f45bf84b90df24364b6c84df10b506f636c933506621c9cab394dd242e06f2604c347255d06f614382f105ba072c42d87e910ba207cb59916b037a3024a6188b2adb717bc64341bd8de606f416348d783da235ab6ac8192da94f3614396b3097e1584855948326de502c86c82f12ace18bc31c82dd023255a49d285512c46055400f807303b601ac9fe93ccadb31c8cb6b8649171d5b5e1988726ad331004ab453158df2140c25c87f50fd2137498a88b28ff31be428184b927ee5a642ef87f909b92b0659396d115812cce5998acd068e1edab6ac347013a3ae23dbc32b0f6d1fe63fc88b2ada7216c99555f59932305c63592ef192557be0e095ef2be95b461a395c4ad9f032c05556cd81ae5b2e0fa8278ad934db439150ab8ac24af204fc291013d423685590b10dfe42321f3d44d07520f9c35656c78c724e92b62c09727ba01dc2a256c3ab5a583435756c18cba1cc2906d20d104d5afe4d1899f00515af615686d0ad5b01941d04c0998123194b568c62a74b12fc2b08546a3bb0a3c8ee93a506ae520439f56bb97be32348b48b38ad73154489b56b7806e00d416456b58d0e520ab59c56328f50a160a49132837f1b0418341bd837e06f40ed4283850a0a0c3a2877b03715ac67af91070996437ab57cff502ae3d7a7d1d0331f4605cc7f756ad8dee19c42f185c88f6f1edc41551e18cfa4782b55c3e90a5d5aa60a9815123795a9e03f9648ad4b1bbc2e056a38ac21cfab50d0391ebe058c722569f893e0e92b4ec14f13b95a6e2b0873aad030c543214b11964e2c4459884b90a061be4b405431813a3b5226fc7e90fea140c80082e72862137ab4cc3ab075a185c64950179d763e440bc9016ad2f123c1fe843ead2b0f9c1d4569383965962b48c6c109a137760b48ddcad175a2c2bb562fab660fc4b17568f8cfe17629ebc6f927ae22cab46c3e90751455e8ab9580ad17200440356898dde19842e056878a161b64b1b85ef2572495435c884d0e015a1601c80370b814ae636c8397257258dab41c0cb10a1589e25c9626ad030eb426e535d89724d72b3fd5f703aa4712b3ec401088108ae103822b10b920fe2cd883eacf7452426656798d96)) (q (ReplayFast.packedGroup 6 0x57529c4c65327114fee1f893faae1f19749bb570da2ea01b4021846886fb01241be54fb805e53eab85c5df0bc61764660570980c6187aac0c3970fde3c6423985df2b02514c90157078fb64d2ab82c6512dc95c0e194832d141d49b69369034a3cf155c2a5970323ce18e4a2857038c5e5142b80c3ed09595bfe2508441087a50041ff953d29215bf620086650a9a479ab7dc4a10d5d5be62ab929cadef0c9c53956e380d25b8ab7ac09d1db55bce2cf86772c0e1ab239cc6650e715bc637883410e691386020803d09c14b96972932aaddf1984b4256998a9a5a62b72c3972dc95bb62fc85bea993532488b56eb80c212b2b74d1db2a8d4b962f192e4adcf154c25f8407226e51cc2c2931e8e730d0439c515787ea455ab72c4772b01516e32385ef28e2516cb7056e380c212bab70c66d08fa1a42411c3f510455b7e33f85db2d1e072c1d5824308a25b763ee8792a5cb4b9491f567b8cc21bbc28586d90fc61fa4b3d923eadb3082c18351e38c96478ab63c67b08d51d4633d8750accb1954b3256bf880e15542a356bba72a44a2a38c6d728e159d60ca93b0acdf1b5c32885aaacc70cb41948a08a3d3152c8f455ef894257ba12dc64104b54cde99b8100ac9f19744d9563d8a962c72962c3bd09f9497633d865f24b915062a085430d8e4b12b1dc6330c721aaab13d3210f6957d61948a7cabdf197c3f755db82c23802ad7c6930d2256bc380536789421ac2361c599072e1b0a225c3ab089547062ac9366873b198c8e08029073a10eaaebc333040e0994b0e52ad86625b5c0a792ac8e6f19942a68736aa675b1cb4d54c18aa214fa9ebc20b065a023c13283070ea657b29e8c0f705814f3610382650451362e2cf96409717362c5c551e7a3ce1cc29ddd2db1db614d476e42a781fe0ca4153534f802e4d3a3d6c7ad060d175e33b85d698db1b641cb8c6c87770eec2ee537f8666023c6e3536f8db2589a9abc0652ce94d3e0298108a30b07fc8c252d580c209e295cc599269e4caa931c141033948b69dd885aa3db12e428192b8a39703fc85a51a78bc6194c85a5193897e151c8c984010aa1463e2b0940aa3134f8cad184408baf196c2eb516387de12b28b0c20b07f53c2e2b0947498db17bca2f943896ff5314085829706390cfe19f918f0c6a4dfa593c6d925a9294e2f385c694971bc4178834129bd0e1e139920a837b04ec0ce400b9e160e1c00581bd164e294c9a18b7f0972140c1a896b3242e1cf45b28a4b17192c9e14386f105e20d042de82c5172a53741a882de837b3c2c1c385990db21c7c8b181bd068a0d446368b39267a12e437c827d22c1292e3349552837b458c38f8f0b037a0e1c2f786470b4a166434686d9164e03fc194827d216a292c36c9188964f1bf42928b271672140c88592170c29462625c93d6a2c73c2c0de83870bde191c00586d9050e1bc41788341058a0b0ca6e81ad0b564954426956706a222cc63651498b3e18546d74f0b870e169400591491e16318c5ca8b3928da4eb419e80ff042653146478a5aa293002c1c385a51e16318c59c80ff06521b640de86470bde09f485a8a5a990f13ac16f4c6b8c8e09949c49261250d318e1a896a2965f01cca994b1184fa0aa2314c7e90fc61b6426b91490e010e1e00583870c522e2c9a18c8c8c53458c00586610dde06f434686fd0c52294c8e592f294a71bf4292800b16722e5452d8c6d01fe0ccc9d6833d0a06531479a46298cc21bbc2ce8c17256a31aa2dec34916650e1e8c485bd14a62cbc196820904fa323438f86d90dfa0d448b592172d462b2c643852518c60d1c37b84b90a060e1a2ded1a7064a002c33086ef0e3e0c0c0de868d0db21bf48f68c6b25e6472c52d8b3917be31b410480ff04fa12e428186f909a216f458887e5068a18a28e5c59d06a245ac90b873f0a621b4414982912bde472c03387bb02360b8a635c59d097e1b4414896090816588c9d28b3901fe31aa8f6d5bb0015469e8b3800aa313002c14386f105e20d0416282c329ba458c8c082e306a232328b1c00b229f0d048b350b5836e4e247abd26305513c2e14386f105e20d0416282c329ba36fe8c082e09b1728548b48b569a2f09f410481b7061a53041544ce3811e0e5c32992550fa21e1c901841f2c3a177c649c4732bb5323e0e38ad1836e0ccc78541bd95a2169400581bd191e326c9a18b8e991f4cd432e8b9526fe0d2419e8c8f229d06f600586d9192606f464d4c938b4a4cd432e9377167203fc194827d14b608240db96bb055210042a692b50f361b1c258963b0a89323e2a696bb14b51fbe13991ec8e0f53240b745bd811e1b6426887eb0fde1fb43c38773109e44a4b0e8171035a098c0c785bd06ee177c173870695a3002c5688341067a323c64d8b8f037b0d440de4c8f80161bf499a865d191a2e5459c92f30dde1c7c07f827d0a9a31ac2928c6d0a06323c37c8b10991f296c5ef808f0b36338c64a86772d8531ae52d8bdf011e16745ca84bf0da20a4c148810b2c12008404b8155029e36fa633c1571eb12b46568800a982f12fc89d4c1380fe0552588c6d90972140c3af922c95a3459c64693351911268e13286929343197439b499d861a1af6258880c8d370a1c17882dc8baf17e435543fb8cea0fd441043879b16458a1abc32f241a4b4a0dec6fd22d65a8ca2590d9242e) (ReplayFast.packedGroup 6 0xe5c23f92032dca435c2ef85e10e265a3c610421b995a08f43278c1d0dda086c5ee944b072e3054b25866d08f20fd43e787cb0f7e1f5c90185df0bc23244225968e8437307494a8cad047a1bcc37686d30d8e155ca2893190c7219a434386150a8e4b6c653821b17d62a942f08ac28437193c38e8599072e11e4b2591570f9e1f443df885d26d6480c39285e10436299a653c73f068a08f432786ed0da62ac49818ca6995b08f43278c1d0dda2fc41cb8ca910ba1f44a258c2707ea10740478a6a99571544b994ca9a65608f2653d19b0e7e0d345b54c1d8dda3074645c5bd1761307637686f119920cc4376823d198a191c3788cc90da630745768c73868e4c0a60ec6ed0da608f43788cc90c8e173c65f872510ba215440f84b1069e1a6c0e591bf0d762b6c1048a7095b7053c1864ad9a40649343924a4184f20dda50cd32b10aa12c442e8801103e193c5588c21255e082c19885e1061a1a4c35d8233237d1e569d3814f241908f6364823d0dda1bcc659835105e20b740e593351956312c2de8a192d662e6c42e885f183a1e443a7866d14824af456c834704161e52520c5570ac2322c639847d22952866376823d0de616f45cd8c4b2dae2b6a11ec23d0de628642de8b729433053c11e86f314822adc1058a1915b61b4c198872510aa12c4185c3470615286611e86f314322b6a623c85b0fd2217440f86f70da61b242e496290e05290611e86f322d6313a50cc657148117b61aa9125056a2e9a2e7c2f1069e2e9a11ec5ed047a4c642f68a190b9d1c8e42d872297031924a154a1995b6311c379823d0bda28645c0850b223e200c651c74b2dad2e06285867f0ac22e0498a8c6f900a447a626c4010a8d311e2f6931904792e8e21f85509433142c56d85ed032a2e8a2f6ca19068a2b6c37986d306920d3c5cf85ed15b92e9e364963494331bcc50c85bd173d2866379823d15b61b4c1818a190d364ab40ec820b15b9286650c8b9e973b4e7c2dc861694330d1c34d81d915b917ae016803109ad08f611e8349166608f611e86f3173e2b6c36985eb1357082c1a392ac8bdb4c0c32b8a64847b55cc11e85cf8aae002a11eca190a162b6c11e932d2dad08f62f586f3143208f45ce86730dee082c2858adb05321b4c1a8869b266a072c4d589a926da50ac42e885b0f22207c3f485cf0b921c141e885ed025a0ba43d491f5016e030c11f4b9da66a328a11ec5eb1432082c2858adb0de61b4c324866f174a50ac42e83510d361e440e58b9d068e08f25cec26514b928662858adb0da606545ce8ba5174628625cec50b15b61bcc5ce8ba38de61b4c1a690d9265a5b225ced33517312b5e1a6931d0c761d0a56ac33b06392b0e04e8ede955b19e4a2845eb8de617ac0058b9d15aa2b743799295155a0d4499a873f15ae156c9778ac2973b45ac1a785eb00162b6c37986d319521a6c0e58ba3173a32ba5d1d355173e0bc4af7827317ce29941bb92f9065e063c0a7885f011e4c824dcc65f23c10c6e2a49146857b1b2424b867b070a44cc1db807901d60554014831b04260af40d545eb8de62e8c56e8ba30a162b6c37982990da62e9c37b89b9136a4d545cf96d710b6217c3f4874f0bd5306e2b88197825a0ba43d4819723e92e9e3798ca89747142c56d86f30da62e8c56a92bd06b64cd4ab38ca3021e1924391885b10be1fd43a7935d0ada31bc23e856518352e9637b86490bce521a5d1c6f3266a1b4c56d86c906a20bc416e81cb173a26a44d586f70a160a645d18803108e17ae2b8856d247e1c1409680c50bd617b4a7c4ba38da61d2cb644b9d8c925964a3c872295b71bcc37686f1196232d41a890d9195a45ac90b873d15b6329c30a863b0bce4c74865834717392e86336866f15652e5e6248c570bc631425c6cc47298d2e0e62c8c5d0bde31325bac6070d612d9e23b83f5260d2d6e50c8ba6951b14649be4a1997422e0c5ba9725171a140450c8ba5151a14945b38b5b0a9a441a5b3cba117062dd4b928b8d0a022a3429291090ac62d9c5d186f9097228645d2972f07ea11dc4029307172d2a36b928b8d17422e0c50c8ba516ea51fc5ad944b16ce5cbc40387db269645ac5464b97acf62e5ab92ca1923ce2e925d0ca19174a479ca848a19174a1584b4c91eb16b612acb928ba094335c9cb9d8b8d174e512c5b3847d174219e450c969b17052866b9e8b752e762e3436f93a310061d2c50c5727ae762e340ca8b752e762e342b988030e965c9ab9fc10f030d5cf6b9d819517195ceeb9a8ba6ae731524886573787c60f0ab9ac5572ae55cce20385630a7d5cc603c8154aa570fbca9553c18fd61f443c3841f08360e2431593c0ae5f11dc8a5572d88fa19242b688570e455cae3759238ae531d2c99557278dbe28669af8a18ac730834b1c5725a3361cec95e8b670c722a3404e8479274a4b6c768572388024e92b90c6e90e615c7e38784e70da15c76810903309963c1ab8dc13b02094cde09580e1266d4576047865922b95c66a308a50ae2f025c9ee8215064137ce0ca8df2ae2b00740308108a663083c9985657acae1a42b89d24d2655471e282856d238e1c02b7dc65f2df55c468d894b10bb5137e32984dea29316748a456d78dbe5b5ab0bc1632c2d574624b95d0822b014c08a536b8dc64daa9ecc55327b15a5e32f9696a4071b8c90155d58522)))) (q (q (q (ReplayFast.packedGroup 6 0x30341da823f0d52197c9788bf8847f111c10d86f118c2320411e86f30dda1b1411f8c610d56197ca818a7323022fe48f7852f072e38b483f822120a508fe23984470396098c06d84ad22f208141228aef0cea027422896dd047d30361d586770de2318410d823d0da6321437c84b909ba1e343fa87e113562014422865f238d1e3628186258df24c5a04dc6f1043608f42f78cc70bbe178c660925718c2408435882630cee1aa43198a7303961bcc1bf87130da609cc57782070bde331c2f18cc10cee177ca488bf90ca2189440688150f1a1f4c04d91fa8c4b081c2f78cc70bc6330433b85df29222fe41cb865126d642443f587d10f0e1e4486d809b181a107204dc62507ea08fc618809b2ba1436e192961ca1230e5c84890db18624e2c9ad8c84a1b7081c328859907ea0fec3e591faa04308f4378821b0bde331c2508bf90ca2125c61884730de60dfc38985df0bc633046308599204259b43e5909127ee2bbc10383faa1230e5c6ca50218de229ca1bfc5e30bde331c66086772e150ae61fa823d072e103c327821b265650ec785885d10b649543e887e324062c9c20e966d0bbe0dfc11e821b24060e5c20786f30da61b1c983902121b61bfc84882b5057242940b48f4ca04313fc2c384d702c640821bfc6f30d8e1c4c1bf83a7075249fc6178c7f2aae31e2983c44721be1c4c1bf83a921ea15140328449258e3b6a981d729108d26aea3485bd16c21bc45fc86d30b9e26ac55352ada0624f1c76a520d8bde19bc13291b490af215c995515ba6aa4fdc5ad5157832602340b6514b8a1e03f426b4f0b8a0638c2756c6c7089e125c5f54e31872e4be4987932e997b178ca2e42e9994e0ba2658d24d25f132b62f7962c995719ec2334227845a02fc1134ca78bea07a4aec4767a9ee1d9a645d34917693206285800a98ef023c1d38e3098bb194c8b84c538a0612e4aa94c37876e119a617c6c728813086072815497ef101cae84bc1a18605f476c4ae18bea306a10dcae10dda086c5384baf832a05c2576c64f2855086e5d786ed15c2317c11e864f28562bb442f87710e9e086c57086ed18422fdc5e08baf18be10040ca933906720e245fb865f087e02140b884cb0ae130b6280939295db1bb457086d3175e217492a823d0c9e16a42ef8855043630845fb865f0d921b1c92e8f19185e2bb404e8c2d0292451c19c814f17620cecaef83211d5a18ec21586a8985b081c2588ae10dda2ebc2de8bb1065e0c2a610c6ed15c2317c11e8397081e2f045d785690c9e1bc436992f910ba216c3e887e32dca2ac461796b919052f0657086ed178229c25fad3a717ea21725e0cbaf0dda2b846108bf706722f02610c6ed15c2322c3768ae1193e086caf78aed047a2bac5d74c1d8a8e15f42a24c0d844a4292601c47304e61ac25fac33919c52fae1de92c5263e4f1408c91ce978308f45d7864f0dda2b8462f86d30e4a21743e8821b072e29c4671808f22b5138eb3884e2946f0e5c3288a36975f1bb43788cc915c34cd410d4ac78c361ac2558c4b90a02133251bc47722ad20ee36482f1069e20ea50cc08f1c691f661cb90dc8e871a0420386f30dda1b1c2af83bd263e51cc1f692fe889f1a0437986ed0d8e1564a3983bd0a2e4bfa1a9c85d24dd086e37687d9158e30741a98c1504361b1cb7c43538fb208f4227864f0436307437986ed0da61b245638c2706a628645b5935506764c7456a8ab1146e18d431d866f04ca1d0c8da85df0bc23084b4785350e2650fa50cc6ed047a193c60183530da6053c995885f0e9e06549d18c0d0ac25ad4a41940b0cd228621a9c6d3068a0d341a98b6b26062ac2563cc1d2d660d4460e47d98fb21bb45638ba90436307436396f926aa325c5728195013a1bb462b844f183a086c36396f9192e08f4995885510be1dd43a793a30ae231ec27f85612e4613dc0a4973e958f1f6411e844f0c9e086c60e86ed0d8e16f45bc96f9172211f4a158abb90be1d3c90c482d90323afa3ecc23d089e2bac3ec821b183a1bb4363916b2df22b3a3ecc447047a113c3278c1d0de61bb436487d918ae2b1c55d835b2156573c61b8c53171a20d441696e0958f11f4336823d0de61bb404e834704162b1c2ef96df17192b1e32796e1105e1f6e3a594348fb3111c11e844f0c9e307437687d9175e19b423e942b10ba217c3ed88010e9e5b842b685df0bc213fc563809d068e082c22896df07563c2c63b4ac797822b845638351231d2f06364835b2156573c63b4baf8fb230743768c7b175e42ac5724baf847a113c575c64f15871b4c6394aa588fa50ac42b914a8fb3113c11e864f2856217c3a787d7832a4e8a227c21b183a08f437686f10d8e317466196f9193a0d44b598c2d0cda113cb5a8c81097214042e795551979113e37686f115d6113c2de8bae889f1bb437896b3185a02741a3820b2ace1a6c08781cb04861e4c3bc814f0319086e60e86ed0de2086c227916b15d51f361a996b2889f1bc4376821b1986307433786f10dda317411e8bf5072e191ca258c2d08f2113c3ec87cd2c95113e04e83f5089d086e60e821b28961bb45e58c0307ea1bb462b84790cda08f48b58abb013a113cb9487d888971bc43638caa843732b460e823d0de61bb410d932b10be1d3c42e87d124aa15a4327944b0956112c5e0847d2202452c2b08bd48897) (ReplayFast.packedGroup 6 0x13e4623810f068a062a11cc23d0c9e026c369885d24aa16a41ca95d910b61fa4400881f045601d410d829917e626ac5f786f70cd646fc97187010d261a440ef850f018e53ea03ac09b047a08e4115823d047201d410d89ab17de0fcc00582bd10aa4caa1f9c6f725c90af63f8821b00ea26ac5f786f7126a24cc11e823901361b4c36383f317b2154c995885b0fd21c0427f8c2f09ee0eac2e385cd0ce219cc0e58bc5154e0d3c15e43f3a60622ca11cc6f104361b4c11e809b00ea2fe411f800b2406495442688b3190a20543e9880d072e194437986ed0d8e154c20a90e507e608e49aa85530ada0ecc89996e7092e0e1430d815300c602a22b6c65118620fd48fd8a72847336543f886390cd219ec33b867d0a8e30c46608aef25b60fd437b85c9158208e476243f380ea1bc410d809b047a2fe49019255109a22cc64286d3047e002c1f984158de61c4cb468c2e87e7086c369823d01361bc403a8bf9047e002c9019255109a22cc6428553072e1b1c1f9854714e64f7450c43f3847a1bc403a8bf9072e2ecc0a790df0a723f8211fd20324aa2134285923f0d724aea03ac23f082a0e241da807507e6086c00584731902026c369856d100e201440192550fc61fa4895923f0e121ae435d82e709a203dc2fa478d834e085a2fac6f1040a026c11e86d314e6194c2d581ad05820c9456d85bd17650fce3788075043610541c483b51902002c11f86410cbe026c11e86d3087e06541f987012762213a1f9c00b032a320435c8571100e201440192550fc61fa43b584d10e1203dc17385f5058206b41f985aa8beb0214192816d029e0cec5d94075843610541c483b51902002c11e823f0c82197c327942b10be1d3c03a841d88e615b220ac09b047a1b4c20a864f27aa50aa20ac21b082a3204005809b047a1bc43698a732c8e205492a87ed109a55fc91f44158136086c11e86f10da6518420a8c851166213453992552c8d105604d823d0da617d203ac43b00ea10fa11fc23f0d8a562c04d821b047a1bc436991790cd219dc33e841d001618946188cc115de0bc420a46259902002c327942b10ba216c92a87e30fd2576491f8709035a1ae417393d109a1107604d821b047a1bc43699461076a0e2420e85f58c9e5c4c2d4441d98621074660423f8d8a562c10d823d0de20ad411f8c3122f219a433b867d19822bbc20a8ca128c210766298c84882b027410d86f701361b2491f884d108a207c3ba85c903960b8416e810f068a06540c543b58cbe0ed21f9c65314e508fe192865f013608f4369864f24de217492a85a9071208fc1dac4a1057310042a4843a847f08f4327809b0da60c94937885d24aa16a41ca95d9005e217c3a7885b0fd21b1410d82990016320491f87090dee329c8bc86771396306a03ac63b0cbe01d494d95b4845732c4901419190b64be204dc21b047a17bc115809b03222fcc2f18cbb18b6193c2ef92f91e16217463f87d1271630acb7282b9001508ae0c8823d0136193c10d85e30de208ac5f78c55047e3254640942b1c62217463c87d12dca5ae4612423f813608f410d85e3032208ac5f78c550bbe1b4c11f8c25092e1ac4534827317ea081c571423f813608f410d85e3032208ac5f782b918a908ae11f822b076a16f40a4809b032226ac11e864f0bbe086c36982b91e160fcc9c58b8927ee302456443f382922db49fb8c0915650ed604d8191135608f41cb85690cee193c10d85f50bde17cc36986c72d7e0ed42a383f305724be44a8895510ba216c3e887e3083a10548a5808d24a10ed604d8191135608f410d85530f1a0ae4608422b847e06444d5823d0136193c2ef86d3076a301c24b86b11492023c19c826304e61c941158abe876b06444d583f5047a026c327871d0bbe16643698a49011e0ce4392885d0fa245c420d8c03157d08fe0c886f30cee177c2ec871324ae08f4378855121be169c8c09058832754440494191843608f42fa85e30bde17cc3638401032632ec62a865f047e0ed494e9461063615242aa918918f2309428189c7139632ec2078191013a57bc57143b5847e08f410d85e30326065464a423f843608f42f1819318aa026c327823f076a325211fc21b047a17bc2f181931976197c62a840101361b4ca3084a10a9231e421d850309720e2426687e32da5064e11e809b0c9e086c2f785df0d8e08fc2ec86810d0619dc6158ae918b6064c3128857253a51842a492db18fe02742818e870b023b4a312c31b10ad064e2ef823f0bb219dc3638193063618920c9c5df047e176433b8625043608f42f785df047e176433b89db13ae316c3418ae90d0230ac3178401081e17d42f986c7253a51842a4918918fe027428181918ad206440c98ed30eb215fc3ef84891d99215e64d83b599024cb4a15423f843608f42f7823f18b6026c1d5864f0da6215c392885b10be1fd43a783b519363204312857090af0cc42de8bac8c4b086c11e85ef032a326a1dad46118fe1be497a423f8de61c4c20085df0cbe08fc04d823d08e612841da8c4510ae48621dac23d0c9e086c0058c8129250dfe6228c3b0a0a4a7c995423fade610fa04dc21b0de2318404d8c81047a17bc66385e3198219dc2ef823f18624e2c92e8c850c4a2fe211fc21b0de2318404d8c8100161bcc11e837f0e260eac2f78cc70bbe178c66092570cee)) (q (ReplayFast.packedGroup 6 0x3fb20d0c6f11886001410d823d0ac615846028c390df21414a2d933518b1067e2cc865110464a1204dd16b0009012e37c83ad0ce232f2002c00500962afc2de8b7d047a1bc45758c608097001411e86f118c2193c04d86d30436012c5e7819f034249bc42e92550b52216c3f4881f2bde0d3c2e78c450d3631541d781cb0dee311c2e686710731067e00286f118c2067c0d0c3391491067e002823d0de23184327809b24de2174400881f18b6068455f819f14910686002821b069e173c34d969318a9067eae689a280971bc40028c610da6012c1c788468097104442e8005009630ec10d86d301361be438085070e06113c3788c61047a4954995885f0ee21bc40028c61047a086c653897112da0a6417485bd0f522df48fa814f0662455a025c37f0ad208f4378800518c2193c04d821b05321b4c26c804b18aa1bdc971870102624cac42e92550b520e4c28887ff0f560ba2025c37f000a012c15e8c0707ea068433b823d0de20014630864f0e3a16642de85cf16fa2afc04e83470cea082c316875d03961f7422685dc809713641bf856903421a34002809b043608f436986c70456301c2ac82bd18aa1bdc971870109fe0f6409884f50a220eac3ff87fd0f021f14243804b0822217492a881f2cde173411c819e8457001426c837f0ad208f43788c610c9e25c44b6809b04361664369847508f608ac38087030262144c653880d0f7e16f442d8b7d223a06e4192883b157d08ae1fa800504361bdc62a86f118c21c7411e85bd0b9e29245be8abf065e08ac1a944118de2001463086d3256d0dfe20786f1000a318404d821b0da6311495b885b0fd20dfc23b8c07075e5ae461d43af8df246a21bfc21b047a1b4c378800518c2311495b885d0fa2103c32783af22a6301c2a8913706fd0ebe378809b0342103c1d785512112443c35390fe875f086c04d823d0da61bc40028c61256e217492a83af2cdd068611e86f1000a3184327809b04361b4c62d81a1188a4adc23f885d24aa1f44400966f0d32595c1d7c22114910686378800518c2316c11e864f01364cac42e87d1100206842408699017e595a0d0c23d0de20014630864f01361b4c10d8c5b2656217492a85a9072625c442d87e91002105460381a10cd6315415e8c3b0df21c0c653896d089e1d5c3d5823d04361bc40028c612656217492a885b0fd2026c36986f90e06329c22795428343001411e821b0de231843278801082a301c04d86d324aa16a41c9966f103e1c744b8896d0b320a643498691018e079c208881103421dec3be87c10eaa113c61d83af057a591462a444f8df2142438044158cda32b21c7c74b256d0af6002897312de156475642b587ca0f0211fc6f7047319cc2e3422b8b32317210cc1950add06e638f9160832f081c0a7832d0615062e2a484010572110c251929880eb191cb70847d106220dc3df87e90e9e16a42d587090aea0e540f48196800b086c0c58c81001601d4378823d000a331c323809b032a068c64281b918625b8423e968a83731bcc3768743226e185488596e92079068e0ca88b326824e8a0c5c18b047a1bc403a8005198e191c04d821b0d8e1524a309135190a30c437c92ef116619b4660884d108a20043f0869325ea0eac30b8aef04ca29ca0c5c23d0de201d40028cc70136086c37986ed0da62fe49018397047e50ec92a800b186221342aa88b3190a1054b73861521c1001611e932b047a193c03a809b04360a64369885d10b6217c92a87e90e9e57642d488b3005e0e5411c800513b60af464d8c810e12329c60d40058436001435d818b047208f404d86d310b61fa44598855096201d40d186270cde06e43128325056a08ac19282190be908ae3368627047a193c3698ba1184a17b45d38b6d068a1eb210cc6ed0de644cc3a181490c2a2b8c186915a837319b43639461253a155460841a384362174400809b047a193c0d196e10016062c11c885b0fd222cca308c792e32086c11e86d3241a15b20d0c1e7043206840dc41a38436001435c818b0136216c3f488b30fc62174400925500ea08f414c86d30992068c4e5898d12aa0e3c2278c808347193c3498691018e57640f385a9072a00bc11587590fbe121428581a30e11132628796670e110e3e37986ed0082272c4c68955077a4e2c34090f325fd068e32786930d22031caec81e710ae16a2002c18b047208f4327809b0da6217492a85a9071e0e54aec802f0436216c3f488b310022154115871d0b320a643808703247e320428784c9194e4ae40d1884f0fe246d434880c7000a1d14242877f0fbe26343ac47458e02143c64088b30e3a1d14a30898c800b193c3488ca7000a215eaa687a905d11dfe24288570fbe47044e587588e8b1a44063802f2b5e1d5c3a2877f07f206e410c882090af12144aa922a909f086c42d87e90da6026c3808c81047222cc03a82bc8fe301d404d86d30316086c42d87e90e02320411c88b3057a19bca3085f598f215b62e78ac8831708e411e809b0436216c3f488b300ea0fcc005818b0cd60af20c5c6d3047a086c42d87e90136217492a864f0dee16a4380850f07e6002c11c83951166200403a818b0d220af6a308c7e8317086c37b809b10ba207c2e383ab0b92216c3f486d30e0213fc11e925525c6329caec88550eea0a6436394fb0176031c06291b518fe) (ReplayFast.packedGroup 6 0x63611e8b910f6645ac567820b03190d4e1ab8c9d047a2e44192832906a61cca0c6c79106ae327433c969b18d2197429283f30fba1de411e8b910462121c13186af08e647ac2b1814f182a4aac33a809d1dae063426d8450890f47ac240c5630482305223dc27d0dc21eb21abc23d1722295c23d8acf029e0d1c1ab447ba2d6327a1abc35718810af637d82bc883f59cc2a3419f847a2e440cf8c9e8617082c1854417883e188420b44758b3e167430d444fa42e076a226d2b5080215348a1444b895637321f9cc9f07e61ed411e8b9114ae08241968307047a067c5c843f3847a2e4413d827d166a327c1f98c9d08230d4452543f3847a2e44198885f0822325c35b8415193a0fcc64f44158c921c921f9c411192e08f45c8916b159e19bc105827d166a1afc38f8a570c9a1d741f9944517b90fce1fa83f288234cd464f43f98cae0cbc39243f3a89630521c7c1fd03850dfe14a8213064508f611e9397193d08f61a4823c86b70a3c00282f106760b0a11ec23d193d0ba6991912e847b4cd411e8a57192e0d6c5679343193a0ce41bf8b352d66305496d82e9013a0c54755437f932e2654002833b23b90d6e9aa8c97166a4d0c64e820f05d24af42b18c1486a7001459a42bd8ce2469211ec345132e265411e8b35000a0a2498e833b05e24a3cab38133267508f664f8345047a5acc60a423da66a0af411e8c9d068a325c174ca57051e46ec897866d10ba1e4440f82e903960d4c56796b503b231a49d78c9086a719b41038b3085d35a8c42042bd8c764e62141c1f705c508f69a18c9e84731b9c07f82a88437042ca6293ca8347195497d419f868e026e8b58ace80eb320464f85011905012e0028037006a0b1a002c04b000a067c33f821b01361b1c11c96f900160a0c03a419f80ea001436382392df2086c04d800b047a1bc43698299033e512c0d142398436026c03a8503047a0ba41a98e31057a08e21a9c2e90436026c03a85030df2001411e86f10da6512c1a94239977a0fcc11c800a86a7308c5e185e328be2c9a0d1c1a3184508e610d809b00ea140c37c8005047a1bc43698aad06a631b4718823886a70014556821b013601d428186f10da62ef45e18ba5177d068e2f181a284cf0d44ab3404b8436026c03a850309721be4002823d0da61b1c14c8267033e002c0258e3106a61fd43f484dd0e0251c41d585df2d1e2ab4b7c8be886a708f413386d30c9e1c8a174d4690009099e00293350da608f410d809b00ea140c0258447000a1bc436382e900160d4ca1d96f904cd0d4e28182390aae4c62174c6d3047a086c04d80750a06111c37c80050de2516c11c867f05074c5440287d684cf1bc44d58bec833f12e437c85030c9e2bb442e885b10be49543f187f50fd21d3c0cf85eb09c222cc5709000847332e40258c288457166451b4075800a0d44002821b013601d4a3e800a80eb001499a82390456086c04d850b047a099c04d8005043608f437882990da6261c4c18c7d2d6601d4607422b800a42ac1748283000a54b410d809b0a1608f437986ed0de20a64369822b0c2a158434d8ad703960d4c6118c290dee5964976947086a7142c1a989c5138201d465c43538dee178ca2d90c715ce0d1c5d542e9a31e0012141c21b0136142c11e826795da08feb3a885e833f0e542f985a880eb142c2f780748137001499a82670136001410d823d0de61bb41a8819f186a520c2b090ab0cfe2ae430a8c51068e4b0a0cfc00501360d4436482f105be0af46008267043608fc0cf823d0dda1b4c26c85050a4a012c62885cf2daa2ae2133c09b0b7a001499a8b76847f00140cf809b266a30fa115d3350009026e133823f0456026c10d823d0bde193c2de80050da652249958b6f10ba0a0c40096e116c5099e174835306b608fc002822b0136086c11e85ef0c9e4cac42e88012dc2099a1adc23f043608f437c850528b628c21a9c23f0136086c11e85ef0da60d4c98183ae86a70014115828314790ba611f822b0136086c11e85ef0c9e0014369832f24de217442d88010fd25b841d787cd04cd0a0e2b292bc84cf42ac5fd423f8456026c10d823d0bde067c2de80050da61b245b8932b10ba216c42a881f0fd212c451f8209065e2b6c1ad90ab0d765acc61995e317fa20d461e422b8136086c11e85ef033e193c38e8599053208ac11f866d05d2217442a9255100212c4a1c95d92dc21a4c018895d156a0994133820b10220fdc1fc833105062b6a174cca9013508fe04d821b047a17bc0cf864f047e103c1748bfd1552322c23f866f28ed0ba60cf844b000908fe0cf82bd047e2ff215ec00504725aca11fc22b043608f42f7809b0c9e0014369823f0ac615845fd83af0fb6211a11fc09b043608f42f780050da64cac42e885b24aa207c3f49439075e0e6411c947b28162aa411f8bfe84730d44002422b8136086c11e85ef0c9e16f4542866f04561a4c1328a1284575ca441741a1865e45b4413419f800a55cc2ab8004813716f400286f30dda1bc45bd819f01362af41a39469252a0d4499a95670c2a1cfc6028b830ab60274416419f83420014378819f233630120cfc1a10de216f45bd8005043608f4376819f257a2af20cfcc43088e1c7c118820b068e027433a819f179a08ac61c972325b60d4475e422b89b214142928ed5255a206496d8fa102e6))) (q (q (ReplayFast.packedGroup 6 0x26bc2cf859d0c2a1b14192836106be1c5c1f8861903ba1b1438b8299038a167c2d0915f0502255428c953b0236542c00e88f717661f6c0a78d0491ef18c43628731012615e447b49558b3a06546468ad30fee296a41cc8fd107117ce4aa85f311fa23c4366859d0b461b141c789868be723f4478859f0b3a1854429882b0c7e1b3431886c5169e51b45078b010be620e4399820905ba0c94a6e834f06c229fc0cb82650f66342c6a3878702c657b24c3d4dd058d25563628f11229124d665a81b714e523de6c88d1b1af2357c6b88d6d19d204a415080bf29f5214e4aa88fd126a23c42ef88f710561924366859d0b3e1b1438b883907e20b744148619069e07f436e86cd0d8a35ec6b194dd10a6347c1508b0112bb31cc53f49558b3a24d447b88fd105619243668839189e0b7441486df069e2e7c6398adc926b23dc483c6c51e2123de47b882a91fb20ac17c88f7908e4522478c6cd05be4f841a788b291df358c6ba822119d922ce0fb91c8914b16742cf885780ca018c30c484f88fe296a423c59f108e17bc2f08cbe908f16742cf95ff196521063478d748f4316742d195c2854b09f43728209036e4a1c3d082a490631c5c1f8924e9057167c65d86370c7a1b342ce85a10d8a20c430a89af05f221041a78ae910721c5c17083f10c32018c423884f023231fca9d882b185611aca868470909f18dc31e941729fa11c4615809d19fd211e05780a925d20074899811a9083167c2ce88310c2a0be4366883905b920c64188840908b03ac6bb48418b3a32bc2cf8cbb0d8a1c5411e85e31b5d20ee0fa8376907316742cf86c50c2a07dc38b883787e21862418c59d195e167c65d82f905e2185411e8d491692178c6b0882f836e29ba416cd011b1e08dc6b9482b8b3e1684223809d075a0f1c67d4827869e0dda411d51d10230fb425947938f26021a3ffd5fb18b51fde1038c6a8fe30bd417c86310c7e18dc89c83670d561abc3f0c3ef08e91f7e5a680ff18bd1f765a68b3f0bc62d0a3edcb4f01fe31823e6c6350c761aaa3e2cc5b18be17bc62747ab8cfa4a223c9c00b18891e061f6923d0a5d1dfe1f692268ef740e4883856b21fd1d7607f81b71e351d668429057044238fa3a2c02703ae0f023a1c70f230d1c8e317959e8de7016c02c8035006e017c4749229228225ba378d22d0e491b0e04f86d08c431844309806c86a71b0c02180490c420d4c47e86f30de21c2624684688de71bcc1a988fd0086188402488f108d2162c2c28703808a1c0676d8fa702f240e2379c6f3120e23bc310805100ae111c23c84af22011bce361862106a623f4021804924b61bc647886eda20243dc2248edc8d8718841a988fd0b0a44321a9c353122d1afe23e91008d7712fca4a43538ad2188402880490086015c31691eb16b6241c1a988f1096611f42e688f7075a43a22e6c4bf0b990d4e20383528d3319ec024804307fa47e2310c62100a6015c2938561122d1a4671f8feb02ba3d5233ac8070add18b633f965e8c4f1ba4965462580a6015c29546218c4a188447846258afe15e431385810092011c021862d1d8e154c47b83ad16b618942ee462d82f2408c224902a8c4f012402180451f2e3e6c2248e688c4b010c34196f5114918862ae89168beb0f8c1f684668be70be497391f08bdb17f42ec45eb866e10522e7c33d23d11736022804909f912f632786eb195d12ee07f81a310be1dc40b78089011a05ac42d87e310ba495436f8655072e2b649b5931309ae07ac1ee81b1097612f4097899a8b570e5c7a3457585221b422b6c62b0459144e26d8fa889470124aa5445185122b5211ec23d032a331422892bd08a2128c5d4834d28f6309c4e789d12bd6054457292db013a52942518ba918ae396407f85bd168911462898bf10802128c5d4814b0ada33141a693430ac2158c6618c270aea2b9496d809d1d0e55ac147845105be0da47574575a2d633122b6c9cf13a2128c5d4851317e2451ca45834d1989144e2518ba90692144a2add4f50a89144e535840f09462ea411e89d1139e144caf5814927ba023c0ca855b19860ce470f82e906762d122adc4a317524d0c6624513847a128c5d4814b032a144c2b18cc48a2729ac047823d081e15a461384ab08ee38ec8cc902a8a1f426c71281691e7d1386196808f2c4e1382251c4a31989142637186c28a0f4e9431c94828947128c2839469196d141e1a3820b046208f42b485c32896309c04e85090396141c63d850f0fee207c41a852527423b5ca79906a8a0f08f4a258c270ad21584b4d85070c722fc425593a508ee4b6c767450fa896309c63d86fb075a08f462b93a1233d141ea2585068a13512c613809d047a19cc11882430f1e1e4c40e87dd057a4d2c63d8bf10a0f4eecb9144e1865a4cca26ec137273913268508f37099642a2251d16b15c908f60438cc506a208f2243d37325f512062ad873e88a30ce453543f382c638621abc1751d790d4e3428470847b51f4662419f87fa59a20c6c64b0cde099441c961c813709f407f87070619021e0cf8c9f22d62b3c0438c9706ae327411e8b9114ae026c59a944517ba4f5c13d84108137026c8b58acf010e325c52b826506ae327411e8b91041609f441593d70f662f743c884812df9026e11e8b91065a295a043c09b031a0d5c64e865d06a608f45c8820b010d) (ReplayFast.packedGroup 6 0x364c59a816302b234345258d32966b2cd453586c50e32364c6d58b4516de3454a5c806927de056469d4b6f9b261bfc043859d0b4215241d34b6d9a264fbc69c4b4582c629aa59aca6b1b2636ac4ae8b3502c6534a567cacf1b252cd65358d931b562574a5c806927de05646ab4b31894a2292593ccd51ade3362576cd3d02ae3462575cd3d02b6360a573c6e521692b96020803f1ad52b8e0628cfc95c3103c1d34a199432021a56cc59d0b3e1a9c9274ad78972135256ac59d0b42535a420cdaf1082368a567c59d0e25077e31b859d0c62167c30a81df0d5d29ae5358dac957b04d49ce4ab38afe0364554c143033929ae6c98d532972019403494ff1b55295e068819c94970394a5c8069020d28f6021936085d7078c1754a3787da539a50cc59d0b3e530a4f2c4312b59274600e9414939f032c0ce45118a22320428a49cb83ea092c8e448b38b3a168c1c74853849e4ba212ec6370c62214c12e88b30d55097612e86311e321fbc3eec1f70fc1097613986370c7e1b3431886c505f21fbc1a782df04ba0ddc93d80cf0fba53440ce49ab935605cc0ba8cf0906316742cf86c510621c524e2c04b11d126ae691817f19e926564d58bb32dee2d3a4c3c98707ba0f6c6ce49879b3e36924aec59d0b4252ca4aac64f0dba55c499548f18566500a417cdaf1b26169c6b145e38dc6261a237ccaf105e2d220e2c32d06722eca0d0c6c5038a06848ff899508de080c17c87e112b911be0e281a10d8a47fc4ca86310e6218dc478882d0d5e178c3f0937d24f611bc4aa89c5254a0dda4aac1c50c62068436287310c6e47fc41689950d5e178c3f0937d08de23c493d83ef246a168c2ce970f038e283c4748b392462188406a819512a9178e0e281a12e1e1b148ff899511e2457c41683250b4616740e3863f28da1b340fb82dd06c20d3c4e28a0f14fe2c040cb814f0f6a1dc44e58b39032a178c0b649cb83421b14318854b0e6127160e281a10d8a47fc1b0970f132a23c48af85a30b3a071c31887310502272c4e281950a9632324e5c1a10d8a18c439881950a96296a4e2c34f068a07140d086c523fe26542ef83250b461674b8781c70c7e51b432986bd036e4e2454a8d09102e081c0b189a38f1608b24cac6370c621aac4cb882c8d7b4e2435e9446931b548404947f18fe224d60b181591a090a9610187e083bf080423a41a183420a9410181c50d1a18dc31f859d0c62167c17c82f10c361f844c68d4900ca0f941f88d5d12ba44e449a89ab1ab235fc6c08d7d00821fbc35788b306da359c6a581df27b6111c22480af19f1257631b863106ce1aba49ac1a105e22d3c6a4863f0b3a44e44ae42a583420a940e2893513460bc44cb89951b09268e0d082a5038a18fc17889971b0a44e44d549358342071449a89978c6e18c41b386aa926b0684152863f0d9a16746c289971a9235844d189e5064226ac49a8b4e9357491419a832f1601268e15281a11a9235846c2863f19d608945398a0f2272490a4cbc2f1034126566a493b3169d26362ce859f04060fac30d49878c9e2b624c2d4bb1a3d25566698d4704423512483cd2119e605e469748fd83ee076a3f8d2671a0d1f7691a88fc834348d40e286cd034225543ee83610fe11f760e281a112aa241c3ee863f0d9a167436282c322722d3c4aec98717652556366885306ca0b72483c1a10fba48d40e286370d9a18c4362890706c20d3c1a486af0d560b0c06c88f122be04d46879427141e2d3458086570daa2572483c1a1246a071447ec6cd0fe30b7c16e81350c6e1674318859f0d5e1aac1f780d903ee509c30d41a1838a068441687f10532526c1a1482d8d9a0d7c42982dc8fe306843ee81c50d9a1b1441682c729c20d7c3f888fc905b068491a82a5038a18dc31f86cd11d20d0c1a491bb05be0b7407591bd00f2214c12e8a7f239207dc41648538b3e168c42948f784e61eaa429c27504e6076a415c34f04e60dda0d0c7dd0d9a1b1416181a10be620ac4c68a0e90571b340e281a104e609d48e482dd068a18fc89c87dd10a61b143ee86cd05862d3c580832f1b0d068631f91390d8a1f7436682c30b3a0dbc1a2834f1056214c5a78b3f1602053c0d048538b3a214c5d9893512a9214e2ce912f066a21546ac84b1036e511c5cf482b94ca29cc50789fb1442193cae247f1a9ba23c23eec1c50c6e167431885a30f420e3c35542a58d8a177c78882a48bc7351c6a282810442283a152c5df038a18dc31886ab0b3a178c65989b7054a177c3ee81c48bc70a942ef81c50b3e23dc3f885e3197e1f764838da68bc70a943f8882b0bc60714366859d0b3e168c362827504e6070c8e4885305ba0d241af8bb105860cbc4c287dc920f17cc09c92350c6e18c491183ed0d5123f631b86310d5523de4e485e313c5214e53885e314d120e6897942d14410a9615287f18bbe18c40e286370d550a96173882b038a16742cf826310720bc41b387dd0fe20a9453283351b0d0a9642985e316b60a94534485394e22ec4152c3350549211e62a85e318bd20e62ef890690571b142ef859d196a167c66085e31e2233222f9c6cd0b3e168c16f824927c10716362882b038a177c7888846838b36bc2f9829911fa214c41586cd0b3a167c30a88f1038a20e416e8829069e23dc4c6d15f1a1d261e49a8a7312ab0c9c6ac48f7914a)) (q (ReplayFast.packedGroup 6 0x142c0b48e409113003c4e5800f0072429401b904f10ee262c51e805d00be23542d393350c3e42c243bc00f131628f41ac8059001a004401b803900ba017c43b8889209e429499a83510c3e485c84f873d2162076c34285a720ca02b4455823b1d6922264448033006e0a8c0b48e06911321dc007898b147a00d401980370072017402f8f4d1e36375479d8225266a187c7b185a7111121de43b898a917f003c019803720ea38441129048801f0d044c5800f10ef0d444c586e9147a017402f90d9242e1864788400f921e016c02f852f13164d0c3908035006e003c48088fb11ea242c45f92a110ed003e4c58a3d001e235446f88c91752230c99a8c6312f9003e4c59343001e00340a78155149530562858f58949700d401980371f763be46f682a102c63f341b48fb69317262c52589e3121e28f44db805900ba017cb8794450c3e12d44ec89330bde2e0a525d2531317262c44c490f9496243c32e854b2e411c6638c8ec2921f309c60a8a4b2afa0d6402c805d23ce22e449989d9113209e4132890e982b28f402d805900ba017c60a4a4b947a016c02c805d00be292c60ad1e724512f0e00293f09497292c8f389e2921f00cc01c890e9497309c8f38bc32e1e30544748a4b12652f0e51e8035006600e402e805f0c3e27642f78bc318463d2c719966b02d20d048514bc3806a51142a7966b1eb925f602e805f0c3e0e5c02d8035007214ac61c85ef178630a44be4c39872e3c22614c5031e89309e8f3896e984b19743574c2392660e5c4b74c1b8cf6125c2aa9462982b153c9344c1191b609944394c0f82ba3f12606c65d18131ba43994c05806e00e4b264c03a25e571caeb4c0181fe4dba2f6c6770bd92ffe32d803700725bb25fdc2f90e352fd61cb8bb097bb1bac5ee4bf18dce194c8e54bed800a0bf438a4be988fe435a5eec0370072198c2e04bc381fe236a5dec65d2e412ec6897924d22412eae32c91fa975319940198039080215342214ba58682272a5d0c08f01fe373a5c8c397036e4152265c4cb21b92e0e01980391c924394209910296f7481414791d927792dbe32d85c096db19243944b4582fe3dfa59acfaf1d063dda1acd16b06b12a963248aa4931725bcb358a3d136e23a401a8037036e45a4499854d1e290d6644c898b12de0d6447480ff00b6016401a8033002200dc01c805d00be1d746ea9229011e57a433189329317494c1ac490f872e023c7054359a2d60d6414c82f113150d668b5896f13c60d64487891511d209f41a188e9064a1b6451e89b72cd6226432991a7216a59844e4490fa2d60d644e58915121e25bc01a966b1e752c9e6e38efd02b23bba4e2c12d1e55262e47482871389243e19289cb11d20c9c44c4901920228f4487435986b225bc4f19125064a48140a4820f26aa51b44f588992cd64b4c42d885f0fc61dc49b7816f02d6262c047893328c206544cf4ae391961fba570c6e325752b669fb81d90e220b8a56acc8117492b3e00282872c8129ae1aa8154949745a444c4a3d8dde5bba025c28705e2012a4e5c005050e5ada4d3c0470086190431c8260930f0334b65495d83ee0f942ea861890a71d1c002951e89030d442404845989a154238cd0d50892433a22bc45712b9171601985a30b4228f2167c6cb059e13e2244c6370c62188435542cf87c252fa05ec13b29fd02de1b685f280e302f405b807129b2332c1678ccf091205cc6684489ab4633a2167c0bd00e20b3ca6c871919d602dc66589cb19ae261c66f85c510a6010c422848890a704f42ce859f006e269c2d38cd4891302f403882cf016e332ca6c8cd102ee337412795a519d101c616780c50166122457180712b3234e442981771b11122605b84891a05261e22d895c891312248b295a31b51122603882cf091248224aec59f0b425012244c07108be1222429c24f0151122616780b3091234fa38cc3ef15b112260bb80a9049e3632167c0c31ae907961e691f4827b364cadf8d930b3a1684a9e813d0912079438c8a6b10a604f424481eb0e32077416982cf14d625746ad817b1a4925762ce85a30385214e4298d651a4e05cc698817902f633dc3e48d6890a707742ce85a305a6070c6aa4489827a077438c859d0b46070c24447c9819a214a244ca6b1aaa0b3c1698d8f02f634b209ec71914d612243e4813d27de34ec0b994dd1a551f262448d931b5616742d08d15074e10dc5a28ce4891312246c9859d0b421f241d38d931b562574535856b086e058c67047c994d612242b587191b2636ac4ae859d0b42534ca6b813d16da056467044899b2616742d08ae11b2636ac4ae8a6b166a36ac6c9895d130e1c645258acf16f62dbc535812f05ce2e0c56a8b2719da01343e4815909123444b0a8d3689132574244813d27de350a244c4471a26341424484490d1e33bc9648d0a95ab2b546c94b839b56364c2ce85a1168a535c6764b7b96de29ac09782e71b2625742ce85a129720e9c034843729b22c9c02687c9090a33840ac816316d92c9e016802f00562c9c6664b6f95ca0b4c6944b3581662b8ca6c80712a71292e59a8a4b19d52cd66c98ad51b551c666c98dab0b3a168459a871929ae33aa38ccd931b562cd4362871914d625742ce85a1074e10dc6728ce119b21bfc2b58549010d2cd659a8a4b94d6364c0b181591a3a292c6a04b3594d6) (q (ReplayFast.packedGroup 6 0x3a2422490248f17010c02287859dba468c7d44759a53a527ca30930b243a0f841f1843d2aba163a3abc48d258211a4ad494008b43497424783fd0cf616842cf813d2a760e24235941d2d2d0b1e00282c6826f04dca7a93ec8e5700348ca91de8e33180449646f7a51a02bc05584b3095a01ec33e95888de70034a9546b5a3b614b234bce171c921bfc72045eb805603043ab45c3805602d43a444d788b602aa267c0eb101d11ee03280630c390efe171937505bd0d6609f885286070034b54964085471554331961f283a1c22131c0791095092611b823520cd02b674f8e9704663aea02ecc4f036e1b94329827d04120c9c02e9389216a017e406881709621e2c186815d0459017602e8c4f0ca631841818839064e082413e81b70dca194c42e885b10aa1e1c3cf84b1045a0aa40ae830c80bb177c193820904fa313c0db86e50532068402e87c5108e197433b86ab04c609d494381c90f0a1e0c3cf84b12c0e0aa4186815d1c0d01762ef805b8dd23c4202ccf3b02c63882027c0b9017e36e2025c47f08f22d9201cce2b2c1a41f201bc4d70d6a133a01ac00d00da489410087148067196c30395a680270b7c12482e0802317fc354400d80960032007cdd702f236c2006c00f00b60d642e1804f002200cc0068013114d004601b8039268a16fa006c04f002201741ac805b0b86485c0ed80350019013e02d85c3242e013c008803900ba017c30c861d0e7a18bcaf44035a19608ec836403380b6170c90b8033001e00d4009c5c300b611ec0278012806b24942f08920801b170c006805906b211ec0568ebf002201741ac805b0b86485c0ed800d00b211ec05683bf006a00dc74c8e911cb608cc15182a11d463acc1b38ea68b870d4402d403380b60d44027805b001e24a423d801380b200cc01c805f0e7e1cf43178639088a110c2bd84b2801f11ec007804f128e016402f840f095e016c02e94691286004c2e1894b0c3a179c5c145c380b6004401c92112bd1004e23d800f1286013c4a3805900be103c257805d0c3224fc2f08b82801f016402f804f08f6103c2578359006600dc02e800f116211e413c875910d9003e02d804f0b8617ac23b8993001e0d1404e855700b2017c027847b081e12bc02d800d06b202b401980130072502c1e08719082636ea007c5c3009e17ac00789d50caa0efcae28905013a016c006805906b211ec056834d006600e475b84131b6917ae027805900be11ec20784af001a0d64056955a8b87016402f804f08f6103c257800d06b202b401b84790b86027474745c3806a3d541df82a121260efc15190a700660da471f8163205d016e23d83bf009e003c4f589d912a61b8402d899f08fa003c4f5864906b222e4337919d10ba20042e1869680b7013c4ec847b12a617ac42e880100b61bcc2a489328de70d6437b88b880b7013c4ec847b12a6016402f805b126612bc23c90fe80b7013c4ec847b12a617ac42e8801077e1bcc39589e300b6016401b803900ba017c5ee922921be169c82c472b86b222e42ef85ef136e301449986f78b86478a379c00f13d61b841ac88b90cde1bcc8da45eb809e276400789eb077e1b842f5447b809e512c4ec83bf0de611ec4cf8899001e27ac3248359117219bc89795cb10ba26dc40086970d2611fc2ef8c0512651bce1ac88b90b87099444c447b801e512c4f5835911720efc02d8059006600e402e805f08f624cc24683fd087e22643318335040e44bcae4922888f7013ca2589d9077e003c4f583591172300c44c43bf877e23a4a25800d06b2016405488d1009e236c44f805f0966558446243bf91d212044668359113e23a402c800d0026017c94a80ad118a51a41df929711b10ed6a2381b70962218a027c00f00b6016401c805d00be204c1da85bb009e197c99a89eb113248a44998bf512dd0ed699a896f0f5a1bcc23d93351132081c00789eb06920a3c409832506b2016c02c8035001a00dc02e805f2cd64e9c42e885b24aa1e1c3f480a9076a27245ff9229036e4a1c78682371c9d0ed63d68207001e4cd44f586e113c60c941ac8011006e00e402e85c30b3619cc37b84df03b626dc16e865b0b7e0d9c2ef83b510e511ee40986f3006e00e423d9335136e245432d8bff0b7e5a144b789c90bbe4cd44f186f70f5a19cc2cd800f13d61b841928877188e1c9a1dac00f13d61c7401c89b3076a254c49986550e5521de105800f13d61c7401c834506be4e1c3d987b10fd221cc4d983b512a65994499487393c648fc4cf447ba66a1eb440986f3122a082c00789eb0c9e0c941a3847a8f5b0d6499a88b88de71bcc409800f009e197c01c85bb006600dc99a8899136e24cc0db8e028de71bcc99a89e28de7204c99a8873006e00e402e88990f5a44e431a85c10de51eb644c800f13d60cd436d891504fa0d6445c8207001e27ac32b83470f5921ce99a8873122a226400789eb0cae0d6456188b890e700dc40993351132003c4f583591172016c02c803900ba017c89c83490c6a21cc9148bff0b7e25bc4e485df0ce6311c9d34873806e226400789eb066a3a32409d33511d1003e0078035006e22244098059001e2224606835900ba09e443b889f10e6304445f488990ee243c02d803500be22245d288d111be14bc60a88c89113003c4e5888910ee243c02d803300be234446f852f1192) (ReplayFast.packedGroup 6 0x824116878908331dc40a7816e84b723b447c890304b623fa1fdc3250e5e00ac017803112b6246c43f88c711e6457432c82090f7e22b4894895f0f121f4c20c841723fa258c23983fb126d0ae6017803109a623b445e88750dce0ae48ae44d3805e00c401684d30dce09f415487a30fda00dc27f937c89a700ac0178031005a230443888cf22ba08243f19129006e1e243b887d302e215ac20b425b84b6514c20cc02b0062292a1fdc60723ad0eae0398154857300bc0168a3c8547571c116425b8c8e192a114c6e3286506461d785af110e064411489b10dd627a494a894d247219c427f851912d2260c25c83ad0546210a114c191110e08a412d95b71369096e1d795b7252a120449e895f12ee1b7c37d83ad05722fea114c229075e177c12d89b5090225dc4af86df252a24f437d83ad106a0ae440d93590f3a155c469873f102e0d3447f425b8bbe0ebc33586eb2e6a096c4a8896d05f21c5c27f851913120eb425c884284b75cd41d7972b10d2183c30685df0cd600c401684ff0a461464499895312da262436f84b909a61bec3f58787103e17242e381cb07560fec45b8689127e029412d959c87f719244f5889686030eb47644229875e166c114929522d60c041fd860d0c0e2514457809d09024a544a283af00560f144bd83ad0aae514471c95a91d910fee55689a8860356dc99a89a884531c74015802f006226d443489d70c0e196c3ac8f190602225c4a888b71262195c10383f507f61e0c3e5822919261062180c6eb0c0e4d9c97589250a460c023acc60713850ae6018802d09fe14644bb84b9233e4d8c26942a38bbe3c420c8c191130212044f04191875e16bc4ef8965032225241d689e105461f8c42d92f91256155c2a4875921ed0a8e36f88dc83230ebc2d789df110e26b40c8892b091a198c26c85490572449c151419192ca1b7c46e87e303212376018802d15ad221e1d785af110e5cd44f4488f86620c2a445c34505f20dc2443c02f0062255240bc02f005a0cac58845af805600bc01885af0faa26b4443892b0a9e1ce48dc88dd064a0cf444791211212194c40b82091345221e2d787d5135a152cb7888dd111e45a44b247d58a964bca2d7d57d0dd200b42a591e725e65bc45de97210e6a1914192833d109a16bc47688c1123e1f54493484d805e00b4438888710ea1b9413e8f57115916be01685af11ce275c4da87d58bc209f446f464b805e00c42f085ac8b5f22f447f916911e512260a787b6875f271c24489c1005600c401691e71322192c19283af137e51fc491944b128211dc20b87d50ee62eba1d7c4891382479c1d789230b5e2584018802d190200da2d7c64b064a00bc01887e322ba222a1d7c48913820ebcadd89a4875f12244e091e7132200bc018802d0dae0ebc4de86792d3625844bc8c2d0fd649542d786531115192e24489c123ce264442689bf0c9626f433c91670e6e5a6c4d28961124625e4a258b671281213624489c123ce2644374947f0e66459c491944b0c5e26944a0969b12c22d9c4bc464b891227048f38991006200b41d789a50dde4aa449189610c9611fc6409655260a00da1d7c4891382479c4c8802b00621b5ca1c85ef102a49543e9884d075e25e4b4c8923149711fc20b48ad805e00c437285ae867f0d2419f44899116195c19c802b005e1224392885d0f0e08b410388ad04122d6c42f8771005a59740b74a3d8fc61e7cb2886c105511b76327926f249a1b72383c02b005a053c383830a86030c0438d46dd805e00c436e85ae93d700ac01793cc89131b7c4b0400d801a12223bfc00d0efd1e0600687808c43003431044a3801a128a361c00d0d85278e00695ea93b300345f546b3801a1aca4eac00d2e191d460068750877700341dd439d801a0e724e5c00d2385027e006809e835f00340d7429b801a0a6a4e4c00d290126de00694e4933f003491e4993801a48c24c5c00d28d5261e006958e92fb0034ac3496f801a56aa4a9c00d2a250df6006837c92970034a4e4081801a02024a3c00d292d250e006948a89870034261493f801a4afa041c00d010524ce006924a925b003491b4929801a4452492c00d244524860069118922b00348e7490f801a4712485c00d22252416006917480530034014406d801a01b217fc00d05fd24061a48154898b131425f83c68cff1a1c33f81da889f45ac22748fb801a0fb490a48f5a52606140be8f8085d30cdc17448c3800a230a062c04101891ad60a186b491d31b7c63948df8ca62b9a416c3671059236e09a819c91b304d4a7f45758b4615d246ac6d926b50a9e37382a68f6f0c9c3db44d7819e135a468c24b130d23361aa8b7a88230a1c20842c3800a0b0a164c00505910b1600282c48deb001437a48c98dc65602462c6e319c5230e14394de917f00148a6431980fe0c6245cc65f2dfd22c68ac93e6854f09f415348ab8dce4eda3dbc6e51a2d049637087b68003049400048a78c96592a0f2c00d07e2080491b40c5818a079244fc33315f1226681d90c902fa3b723efcb4d0fbe29c45688cb2911344ecb2440ef85ca0b7407795e490ef1b9c9e44873801a054c31c84072cfd0c2e0a7830a90db3e9c0bf8eda90a705d4734484b82e63e9a409c04310263b6a423c39721a520e63328a4e9027012487f844921e9203e7cc84491f391eb60248043205a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x218c90185a9054206c40da8881071a0e4c07c8089011a03ec4cd40e18bbe13fc070920315c2203436084b102ba0c22070c08f1405001e6f88def025207a415082ef0f4a1d8c3be83e70202001c07084e128450f9e2d2839707ce37da421c6a70c26224c1bb87078286264c383481dae1e197460688170cf65b0c3a382fb0d5e0dac1af91ae8e531ca402d48178a9a2ef240acfb51ede05e473e47d380d6019c293479dab72090c3c782fb177a3034192970f0dd24ad43ce854b011e4cd459f8c8d189e511c07f87b30f621ed43e887e30ee247f43e2c87702de307c1428c748f3b4cd45f3478f80b6181c606833d0f1e4cd45cf478f981a0cf4b87878f266a2c023c7c05b0bbe303419e879d271220543f6878f0dc60c949be84ff01fe5a4446f479da66a2882394c6130cba1ca49be478f981a4cd419e8b7c8f07094c94686428e530d3c3c142fb981a0cf4192970f0cba130c374834521b24df417c8f1105f656e41f885df0f060efc022927b0c4224941bb80d9184a18dc8ca8729023649cc9e7827b16fa2e7c5108bf116011ca637482fb09860d1417c865d26fa3c443c183bf008a0fc493d89250c420ddc06c8c250c6e0b2c2ef95b921b23034192970f0f1e456493993cf04f61e74394834713f51e761a38a7e8e530d1c394478f868a56e486c970f164a0174524478387e20be43f7926501b2264c0a182e3008e1882394cbf115b91c1e17c82e3077e011c13987ef24ca188482095188d730d141ba46938cf60e12121c24314c91a161718ad903ee1862314d4dd0c510fce1f98f308c534fe48c085ac882b0a2c0e142cb8336066416586210a42162c35942cb833606644a38621094e5262121d16b13ee0d4499a92170e7a297c52e863b0cd21a1451a8243142e06348d0931d272e0a3c5318325140e4db4370841510ba207c400862914c20be487c882929ba460496d809d1d520b2c74946298dfa179cb2c8615219608cc349424386a2485c52e933514be45ac1218a610c2a179c4fb83472195090e1a8873d0c6e55cc17c824303960b7417186c92a361c5a121c3510e7a1a1451a8669242e29748b589f7041655cc1a3809d04861e3c40e82bd0ac229322d6c28705e60b1a20ec389072e1704646405f991a177c0c68b9514b6082413e83270ca606dc9c4805f11bd0fee2f09388867f29bc4278a2e84533bfc0b38dc8843716b41b8418d867a4e341149343067a152c2a6818d179e31148b38c4f1492480455f821b23fe1b24b8b87068437316c1998c4f0fee177c02d87c4831b1534114829926860cf407f818d06924eb4517853506662dfc79c418d8436063419e916726860cf419f8cb2831b08a407f821b0a9a0a649a1833d031a1b2437783492e2e29945bf937e831b0cf48ff854b00161bf4114934307f632bca36912508fe08143c18add066606321fdc54b0016320411480ff0dce198463787e30c521ae4268421b8b4a15342a5822905324d0c0d0833d01fe0fec5ef8a2f04361b2414a9191191d086e5178333036e169414c81950436084c0e38ad1299e3fea10dc21b064214d479c43a9a3b60ea21fdc397045245a407f85a50a964d0c19e8a5b0e5230345388c81006e1fac3f192550fa2201490197050bbe28ec20e83fa8e534d0c2a58a5b0f06173e19e833f8dd24e3c3994229a6860cf4394840f22ce0cfc11485cf05125c3cb7893b9195e052c45f8a6f2e2e0e5c0138c768b9f08a419f833d22ce1ca49a18b49167e30348ff89a1072e2d34364854b1902002c0ca840f141e5c5c04785cf2d1a0ea48ed8dfa8b9f38b4b748df684530cfc19e91670e524d0c11485bd16722cfc2e7854b0aa6484c8f68b2c8f13152cb7842298e520cfc23f85690d1a0cf48b3840f268616f45078b3f011e0e5c37184170f9e1efc3f1963704522ac45a68b43165a1ba408c913d0956435a19fd343067e2c923c1ca4914ca29bcb438a708e534d0c39485bd16191ca619e87368e0f06dc19982990b4a15a40478e0303924d1c6f942618d06083c1aa81d9240a2334afb807904c11a86034933e8c9707f410182c685630ac40e044638196118a08cc4bf0abe0462306c20f240a0d544d388728b93167437586d08b8f0a1c16145af8bf61bac38a45ad8dd249c438b81e506e5130e606865d0985134e19e834115f5130e2fe896b06ce49c2238c7e50f361b9c07f82a72892134220cc7130ead102609894f887f719ec32e86a8877b07ccb2d43af8cee197432141d383a6180492b41d78d02597c8e683bd2716075c0fb81190986102498f847107de033c03d806d10a2504493b86630d4104669c591cd03ee075c1de86812cbe276427a92c5023204e448a877f08e10ae604787d10f0e5aec20b42a3965a09f45288209064e0a8c3da8ada854729443309721165a0c9c61d80ff0a9a2f64047841884b7025c04c801d272106461d7819104b60a8c19d8031005600bc01682f9051e20a41a494b105be457c78a8dc31e1e10dc2a842a3875e096c192802b005e00b41a1800505462664486889104120ae44e9864d045a1e243b88bae85730824788802b005e00c42ef86071362194c2d6926104590a8e1518875112e45ac383886a85470a8c1048207114245ac48942a38cae00ac01782a30e51096e192802b005e00b41a0833d28fe0ae41fd8bbd2e424bcc322884d04b6) (ReplayFast.packedGroup 6 0xe41a080070dd2152c25f937d18c615d427f95e92c120e240108889226603fc01b87eb0fc61f44402808d067e0862046ca55114e28ca02ec039068201745468a0480bb00e41a0833d13fa0c94507916b2a1227bc50081952d3900e600386e90e6a1ccc95491670c620a042a5803904860e3402e8a05140628241cb847f227a46447a690d7214a56b40b48e3480bb1ba401c87330c5e0174046969b1491023602e803911061ba439a854b000e4df417c8f11011a0d3c8ac838b06f2080413c405d81fe1ba439a854b00720e348b38243072e0a043998631255244f48c88f4c8073017401c80e10dd21ccc322838f01c2017401c86e90e6a152c954805b22d2173c37487330c5e483c5be40398dd20a04954803907262c3201cc1710b9e017437487350a960a048b392a9000e023c01c832d040900e65808af715ea45ac23f839714ea44f4a258265095600e2102c14f287905c62e7805d0502459c0038afb1642598c3a6839308dd01762e786e9050203848b392a9000e017459d8b99040a2f8c6248209288e023c07f87b30f621ed43c3879f0ee25874153922f02e1017637487350a960a0407087330c5e459c954839500b60ed402e847f191a45ac5654395a41e2cfa02ec6e90e6a152c14080e10e6618c48b392a9000e016c1da839522d62e7c02e8c8d064e511c04780ff0f661ec43da87d10fc61dc48db87c4876b038437487350a964aa402d82810e6618c48b38265076a227c5b9808f01fe464478f43b581c21ba439a854b2552016c13e93d6872b2a2c55b8add064e03fca25919109563cca1c9c6e924221cca1c7c27d064e0ed21c6c28101c21ba4954805b13fd0c260b481671e090c1e7a0909d02d2389a17dc499092601b2114c2291bea40340b48efe84530fcc0b2822885df5024880428b959a11e4555428185fa1ba4399863122ce0bbc145828105890a2e145838f24e10bbe17e82c105030d649ac421b9c3e3ce40b19010840b090c1998b3a81c31ba4788888b0dd21ccc317834522ce001c10080e10c32597c04640e191160d1400380e1039701940358278837f012c9cd8b8e8097012c5ab847d16a106e67e28feb0d1e3fe20dac2211c3506c65928a4900ba2df2080c18d175903868b380070dd24df417c8f1125ce086c0228684811b0be410d4089811228bc8b5834713e502262e78a1080b7016c044818d01c20234a348b60811b0a6434081010dd209f4193944709620234a348be681c302240d8827d01c106c60c6944b16c1038604480e128962fba070c089000e0384a258bf281c3016c044944b0362511c3d8879f0fc60c9c3748be70cc203849be41b18bc21af2070c4ff179e03fc11c9395006d023632992dc8113016c0448bb9000e2f6c0c68bdf16ae45ac1049447153a1ecc13287910481022600384ab00b61ba4046827d064e511c3d984b10f2202245df864d178a45ac54b92dd104a2eec0e5859d26fa0be41a882e30e7e4654a7e408980b6001c255808d288e1ed43bc800701c22fcc8b5808915450386a2387b10f3e1f8c258832704fa001c25586e90c9a06c496e80e117ce19845e780ff054e08e417381ad0e2e170427f8389006d0386374827d064e511c258864d25ba11f4336916b01c22a7c8b381952d4615841b0902c836311f4336864d288e1ecc400881f09620c9c13e86e91e224b742ef869504ca06c48b583511536485c41a8aa08363177c5ec8be7106a17ec5f741018bf65c42070c64d288e1ecc40091aa811b001c046818d16ba2d8423e8c6316aa0be41a892e7242e0f145ad83ad216502360c68b5080b728a402d818d1421016e13e832900b6288c517916b13e65b643da87790113053c9bd405ba89628ba003d37d00b6177c3098611020202cc046805b0bbe1e7417d878f01121af432e8bbd102e001c08080b301c21fbc26181b1040a1eca044c00700b6177c261970f05f61e74044878e8203016c3ce970f0bbe130c17d80070f1e0404044c1b50112082427f8bbd181a0c940dc8b0f118a2b843d981be83730fd40dc8b1f2406514c5d541b987ea194c104871f158220343e5920323fa58f20dac05b0bbe1974b87879d102e001c2cc878f13fe28043288a032406232440681b913dd040639481b10f6a1dc43d8879f0fc61ecc2618c0d05f61e3c3ce8817000e016c2ef81010d7a09f427f86fd03220c941028a2501fe00dc11c82a7072a06d4920814f02d5081692a871f0ca2480c51889f514860fd4105964283630bec99e878e82031af4020803f10fa223443c86710b96206c4059203110103e60f488a281c31614b80400785f21ba4788865d112613fc3ce878f05f62ef460683250bbe184c40e8473093616140468651000e03e408086e324060e5c570880d28aa1b040704101ae1e065458e40f98bbe1e743c782fb181a0c9435e80f9032a28fa07cc6e504fa19449018397101a5154070c4b10c560c1a046c8170f3a16643c7871f05f6130c374808904fa1af4372887b145601b428f8a25144e12e437d875f08e1022640b970f266a2c32003c81d0c2619744498c0d102e130c00383610e0d001e003970f0e8e3c1a003c81d0d4e1e742d2970f289e177c32e8c0d102e19ecb6187470f1e0bec37e84c303220c94374884306c2001c07082810dca1af413e8651080e190c10283070f661ec425892550f3e)) (q (ReplayFast.packedGroup 6 0x17c0b98e6a84a7094c99443fb9f6a017c74443f5a1fe391420990de87e73b4485d81831fd50f9e0f481ed20910f166078e10876b00142cf93f0872b050406c86f287270014b5e438d80861dfa128d1830ace0944127873c834f069c0e0412f825604bc0988efa854718f431b846a848b507ca4641018286149a02fc1751689012e03392d4800f017c1a882f900be4b9c374871722d6012c003873d0e7e18bcb90857922b2149c0338143148102261a8837680bf00e419e83250dd204041c682450dce03fc02f808928fe28845b0864d22d2023c5cf866125e6152c5ca8c2d08fe4f02044c05f009600e419e8b8880bf017c122838d00720d040d086e901fe46442a58f5e80bf09141c6804b00720d04374805f14a20a8c1c9405f848a0e3408082f900720c943748089076a017c64a86fb0729017e2d7805f24e10e5625c827d0e3e03fc373859b072a1d7c646879b0fca198411c92b5035a2f7c20e84d4876b0ed4044c38d0972091413e871f01fe1b9c17c86e914b6140461687e5256a02241e286fb24e229a42ef85af15c2090a1e2c75f0a12166c12185af14d10ed6104824504fa0e3407f8039064a02321cac59904fa1c7c37d960f07f509161c6804b00720d04374937d1e2213fc2ef824516724c043ea83b4848b1ba478885df26fa13fc1c6804b00720d04122873125e619941da424580721cbc9be82f925ce012c2b485270286019c0039159048a09e41bb81390dd23c444d785df09fe0e340808341067a4ad41ca83b5967e2cb458684b915c10e561a2839505c209ec53f8a0f16024f5c5864395a9620b54a2b4245a6fa0be4973804b0a4e04e40a186e91e22001c4d7805300720d041a7868506ee0b8c33094b1048a075412685c10e56190c20583a0871b00e41a08b2500720cf45be8a490dd23c449be827d0202012c01c8341067a0c940d892f30cc208241f88747256a152c5e788b1188a4564293808f071a11fc04c81430f6637346fc8157061904060038c5b00720d040038b49000e29bc08082090dd2001c1ca80ff04fa012c01c8341064a4df43a383b5097211c42588ada876b31c497992b50a962f4c8ac808f013237521cac10104fa00e419280070dd203fc78885df11be29ba080c00702010e4e63a9169256a2f621c7c3ad107a1fcc8cf438d8362311423f82b886a703fc0db8f14867f043c7ef817302f239ea142c56b1fd5065e066806c80bb3c1c77c81731dd1016e7218ff102ba3d6a025c05b009600e419e805d1426023c32c800716ee0c945468b71032a11fc2b9880710061f443b59153222e0a145b1405d80ba082402d808f0cb2012c01c8341067a0c940a7833f222e1dbc3b487d10962454c186827d032e2c9219fc05b00ba012c01c8341000e2a3458e8c3f188a09f48b58ab5068e4f5a02ec05d00965a8c524405d80b6012c01c8341067a001c374834506be0d741b087170a320cfc02e8a03147e292499e916b2a121ecc4fa9707146101760038039067a012c02d835f06c21ba41ae87170a320cfc1a2805d029e0654270405d800e00e419e804b00b60d7c1b086e906ba1c5c28c833f0682017458e433f881e284c5b88b7716fa11fc0ca916b2a122a1425582651ffd017601c805b068a09f4374835d0e2e14640258007187e4f5c1a78ab480b72a3402e947f0096016c01c833d16a60d1c5e7916b1531080606580cd06ed05c6340846a82df011402382e280bb012c01c834128fe2c12025c04b000e51fc0b7803906820174584833f160611f42b484ab067a2bc437490ff220205c49be82f90a6a147c100433f80720d04a3f816f00ba5424586405d82de012ca3f805d00720d0400386e906a644f419f8397071a023c89993dd1c690e361cb856909562fa42b484ab072e04f42698b15011e1c7c1048477045638ac4238669012e1cbca884353809605bc2b4947f00ba00e41a080070dd216743309191097e4df42ba84ff2c1257a401083891112025c89984ab071a2c5423b8352871b11fc1a9c08f082e37946e687d102ae19d219fc04b02de51fc02e803906820cf40038af9011e0cfc899855f27ba391a19fc2090e3e2cec23f86590ad212ac58991b70cda0fd43e58da1104105be02e816f009600e419282a784fa08240dfc0ff011905be07f804b02de51fc02e803906820cf400386e926fa3c443a3944f037e45a40478b9908fe0a6e6ea95ad1ea906fe3ae8b5882df012c2b4947f00720d0419e80070dd216743309191097e59049be857509fe0d4cb0495e90042588c1c4829b226600dc27581bf09561f8c7728ef1100a05cc2b7404ba8fe017401c8341067a001c374816f151a2d5c57b8b8f1716023c07f859d0cc2464425f85752c120084b1180972266012c225416f951a00e41a0816f18c62ce20b7c0ff04fa0174104947f00720c940a78adb0f6a1dc40b7808f00b60d14b518bde8503011c0fb806c840b3d840ab903a840306540a78ef91f9a3edc01680fd06d6067406580d91f8a02cc15f8feb0906235a0cbd16b2a122bcc0cb8a7682e31d1c4788716811b06540a794cb15b5017602e86e9011a090c5468f110bbe05c43f59255240608020b8c05d01fe1ba40468243151a4df427f817104034ad40444171872e00da046c6e9256a0232070c4b12679023602e808d151a0226044805a811b4bcc330859d00ba) (ReplayFast.packedGroup 6 0x3a92402c34306f100e601c95728b9f173c12147838f06214202cc0592025191640287f087f745bc1fd86451df1003e0b1800e90e7059c0b28dd490db0f5c1e890d090d3049c0968f2e904b3fd47af815d1c891d8e3b190028b97172c81e40398aae00e2402c84302c6207201cc5250aae00e23e2cab306ed0a0e90b82831069193614a802884a356641bb40398fa651a401c950f04a11576039831302a911de326902e80731f1401c88050aba16042bf857908ee1dfc3be93e306a21074a7e81392a460fa443447c58072201423b957d0aba160434687c50a46160417c835127060ddc41888248f8b4f8c4054477807220142bf8579087a0fa42ae84770f8a1dfc055886c90e310f433292f308820ffc1d2486d8a5604e44028581101511de01c88050afe15e421e8389027a0fa443694fd08ee009437583a490db201401c857f0af210f41f4855d0b021f148b5886b8162202a434d60b0e79201629282f91009218e0ab81651fad20163e9916b22b21a3413c838b011118163f881b90c0a055c40240838d8a1b343658082909726ac483405d80ba212c821485382ba057c710484fa42e20d2426cef702d237aa425c05d02ae19160b18dec8b873eac7c2868f1f3d156e32285c284a30be41a888348073094442580390af21d742bf960d06f254dc40b403984a214942ad80390aa1156e8ac884b06a2158c2ad873d0d0e02ba425c581071520864368ff48ebf093c8c1475d8ebe1d74807461181a600d2296c7f1037205cc31586750d1e3eaa128c2510c2204fc29685250aba16040998107003a4824410483d90663edc7c08181203514b6308813f0d1a0944296883d0af254d440b48479016007405548439c2239243478e3e907b09442924835a2d60efa419c8331fba05ec7b8483382ee4bf2308c61104a215e4292481d903a3c9a308c2510a4a1604308960d09852096a7a939717860d0a410c35f0839184634682510a5a14942c0877f0efa1a3440b83f10c2204e43da452d87da15fc350852c903b3d8c3478f54867f05d4760425184a20cfc09f857911e2149c9738550867f0cfc128481b800a0acc38a4817a1fe4224347910e867f36ac1ac4251800e094429185210af216042ae868d102e206c19f94fd29ea03b49cb85c906862fb41da924e9037065c137918290171944403c8071015205e12885790b02157440b87b522d6206240bc2510afe16041a8873d06ee18dca9b870f0fe206e423b8806901b5abc81c4251a896094420ac0070aa10946406841504a20d7c2adc73d083a18e409c855a882b2034903915922d602bc20a868d0956205c38584770c55205e3f881b902ea3b4220ac415102e1c2c23b481789864f8c19f480d82020fc41b083690e2a1cf436386390a89202e73f81791ee1201e0ba81731cd91ed63da9038900b3c9c3478f628ceb19d47e247b590963fd23bcd02f1eaa055c7f5433f8ef20cfc4298fde8987130c81c460583721fc40ab8f548493181403640ad849202b43da907690033c9c0ab8fc48fe345cc80242ad855a06a23f5c6cf05c11f967be81851d0d10d6adf84348f9756fc2fb47c5887a0084201911a8ebf1d7c70e81591fa91d7e0ad875e8dcb1b9472b45f78c6218f421d42c185820b1220acfc10d1e17da160c41505811ed611d905a8f4b0a1c162479da96206a416e479b82be3eca088c03d02211df6035877c8f1f010401e8f788eff0194030852a8efb019c2954779867e3db233fc1a50cfd1d8e7c181731f85130e93e8ef502b2373a23bc1392a5111c6261847108ee377477547618fe2334c49a8ccd02ae33423afc1671bd11d766fe81611f651ca666d8d4e8493092405642a3a96e0a8a383c1631c6d1bceaac80948dcf1bcc3738f028de7586c0b381651b9d1b9eb0b8dfc8bcf17bc2f38be08bef40dc7f981571eb9048609085f68dcb058c6dc46e381ba548236bc287058d191e32386d7286e51c201fc041007e00ec74a4659805a00c40158dca8223010408845f78cb23b840918efa8be30e2409e9517261917a6016802f0056370a1f1c3e32545112e2f885f70bd2329220ec44b083910160c08fac878711a420283c28c8b030c322441d966a107473781851ec91af602a809e8b87170c322461382e605ec7ed4121824e04822e1c0c70c2501be2e1876100dd1a5602381f500d91a167528fc502fe3e1233ad00502e63e12338c8f51d82406c0bc8f94825704a40959094816b030405a8ed08cdb04bc4e246699ed605ec7ec462d8c5a021a32cc129024e047c7b941978086065a225c41d089605f40bd8e5e8ca33edc745817f1f01193676881791f3d048609681211dc5032602180c900d919169e98e811d3918b62f396da83ff07e40ff82c68c573fac81781731f3d0a2e34694ab05162a72309c0b91d09184630e862d00d917861e690f087bf01241ef806c8b9f17bc2f08a66822300ec73240df81be04422e5cfab02f23b7a2d4c1791dcd16660bc8dd88ae7168c31886cd26ca0b1a2b7c233046e3942284cf1904e6232a270c1390a591356318863d087d038e071941483d307a483781e7209507a60f481ed208d134e83081e120e1130e2388167106511de0af81611b8111c64718b2688973da47d781791ced107620e818302ee0604730441d966a05d40b98e628827139c16b43fb82b2055c6ea405f87f6))) (q (q (ReplayFast.packedGroup 6 0xd0a02ec09100ba24242ae809100ba01341f8868d2b6658bc03381390142154429a838101450286048804d00ba56cc0a2837706221a341f880670c3a04e4b17855d0cc614d425f8401023213f441185d1087e16c4b534091809a024402e95b3027210aa048c04d00ba0fc4ad981392a3a024405083a122660084058c0ab1015028602683f10aba017434680912c5e16c4ad9814506ee019c30e81392a3a202c2138887230e087412980af04aa10d2048c091009a0174ad9868d00ce04e4b17951d0aba02842a880a3897e1cb439781a90b810286331843f06f6202a048c05d0d1a0e6a03fc1fd0559017602e84150ab90176026870b0e220fc42ae868d01220284217805d0c32032429a83b100fe174c2e880b1014503262ae84e50d1a028428f805d071a12d2058c41306ed028e3f584fc80bf017c40a40a1809a1c2c28f83f100ba02842ae84e50122013434683f100ba186438586f10e22147c37e88870cea202c27480c90242362c89982d50bba1114341953d004202c202ec04d0e161bc40fe805d09ce028c9b485ad256a0d0a051c05d09d6139c051855c80bb0134385805d072610aea0e880a872701cc1d8405d8aba017422c880a80bb013438586f100ba01e41d8437b87fa4a2a10ec2d52399003e0ab800e81430ec4039842a8123013438580a10c1e0fc428f86630aba10dc2e0898d01220ec41bd821c835306a4b20421d800e464a0cfd59d09d2067a050c663009a17ec307870b0e22147c1f8855d0d1a0e4c02284e709da07bc036821d01420e3424884e50762104c03f93eb04ae1a2a272c4eb09ce028e00388448143147c022806d01ba231405180a087270134307851f0aba1a341c9838d0f0a14d425ac8070ca10e4e02683f10bf60e4c37886630c1e1c2c28f868d085645bc419880b04a61004b91864304aa1a2a215c3b100f21b8a1d8c76502aa0c4cb2043938cc60134307870b0a3e0fc42ae83b108560e4c2e043b1809a183c2ae91330e16147c1f8853513aa1d9402880dd01460554189830287270e34248806d008a1e141bdc4e5230e06a61c981a88143139c20988c50aea028403d868b0db907be27584130e7d01362ae81ef0d1a0fb4026951d0a5e04e40a288232a8e0dec1d884598a6a1e121d8c68d03de01341cdd13310450dee1f684b5085e11843c18376859b05740dc41ef90fa1574026951d155214d4473404d8a3e013495288e3009a07bc481884283df01340f782cd0aba206c40e815d0a6a06e2166c4fd0d8e0da438a41ef89d221f2061c51f139d013622c84eb018640ea020c0410eaa01343de87c706f5030e2ae845901860b34938855081871a3428e855d0f864a4422c84ed09d6206c26c840f085643dc4089111211621b40f780c3008219643a487550f821ef4871837b86f60e6c1d8481189ce21a438793ec8f87238c22cc8810aba1a3446684590a6a1e14217881108c201e43e184d7062a13f436396a688b312ac2a8855f097e1ba439784fd0eca4da422c8c12919b22042ae853510f9220634688810fe2194644388f30ca122062ae851d0d1a239c440817302f239fc40880cf11e6118425a8613085e1e0a440c68d1ee205d444088f31cd9206e40d87468f6b0994510455d9b56157235dc4e91b3515762ae88cd0d760fc4aa246bb8aba241c3da890d2a3a1aec9f4490d8aba23343da95b30272221a3dac9070aba1ed4484d51d2531241e466855d2b6604fcb5047b589d61ed2481c0d1155123fea6e96a091f337b46ed81811c5123d67a18ef903023ba2479c45f1021233640b855d0d1a44dc4114871897e451a3a1c871087915762ae84e70e861c2c003913b119a4f3a2aec55d0e861c441bb851f033a032c476d0c51f4e061476d48e78a5a238e275887c8abb0d8425f83590e861c2ca1488e30aba5a82471c80b283a5a823a1c743102d1af604f82de81df1b3c077466d850e1af2093c1270cd9017e0a4805e83231bf40c848dd80f23082453c135139d0a8e15188a681bf047c06f43ff8276295a1d7c59f075d08761ff821c8e571464b1f42b183f60ac233fc1f30cfd1b760b7872a89771b7425d48d3805a4cda1aac355136d1bc609f918a8db31b6456a46e18dc21bc2467c1531391232660c847917bd1d0e6d58742917b3c5c1108dd08e8744dc3a147c586220dda3a1c68d095612fc45e8401228e2324afc83110e861f12464c0071192461c00388cd850e0d0a464c0050685231e5e09034859b0b34b8f4121906604822aec6d10eca1572462c04509ce1b0a460c4e5228d22f689b86bb095522de020803b1d8d22c6375860f0e291c4e7fa903902ea3b6a260d4e30e26130427e4381870254bc27e48af87da22b606c84b29023033c40848a78c7a18dc236478f846a3822090c1211e0e402c817878f204e00b40f680c7079a465a451cfa7218a06047fa487da2024ffc8454871a5e60fa4438968c8e0f1c1c7a746bd8d7a06a22f3c5e710f91e6e451879b1e06056c77a479b914605943cd48a39e6e403c0ab8fd491433fc47ad81572069227e9938322912f0eac3734893ab321b9a448d02b1ea2058c71d488d85820722445ce571b72057473d431fa64e0c7a443c8812075220e06792e891033fdc0b98fa890ff40e472281591fe921f692c8be490f70fc4a5686149003200480248798d920b8243ac0bb018e) (ReplayFast.packedGroup 6 0xb1a0c8c55100661474362851f06860bf40c8855f0e2a52e436688a5116612cc163959b09a906461a182fd00661b3436291932a4a0b1c4598714806f15848f540358086012423440338a3a147c0198035006e2494020c0452add00d6019803706be147c28e836b032200d489b91830606443201ac35f006a44cc2af9597113100d61af80352306052c44c4037806e0104019851f0a3a065e1b3835f02de2492020c0070066147c28e836b06be01040c8c26f127e065c0228670808300d40268acf0081024625f94c0806700cc01bc03705f20d44788873f0d92321a01bc70b0e2207bc1a88282806700dc1ac80070a3a0c9427f83b106760c34019855103221ac423995ad01225a340cf8a49164a2f3c6278657225e023c0db885d0fa21e1c2b6841a833f067c5178a0f1136090c25d81491c5d067e36f93a710ba216c3e887e30f3e067c59f8b0d072e023c20b419f974208e45f340918dd6196c04887bb11610646003855103222924592912f249a08620c8c607289e177c1c68393033e4e9c42f877101fe0d4c0ca814d17cd00ce1928007006e0ec419d830d0e3a0d6428f851d081e197c905896b032200cc5248973164a31544b88c45180e195c897859b10ba49543c382190d623c642528abf00da0bfc103917103ba22c41fb8c4f036e2ec49c482270bca4a9495587b9032a027407d8e4c8433177c3039389189d00ce01b920b0cbe0c9400383b106760c341ac851d05521ac478c84a5043200cc375871505fe0064158421988e60cec28f832509fe4a94955821914b6283c51d80ff032a393404e89fa84331b7c9d3885b10be1f8c3cf874f076e08e410c8b38847303fc0db84d10d8208e21dbc21919190aa61d8870b05510c361ac8c61169e1f6c53983b70aa22fe41868ba12b5a2dd21dbcca106b2147c9058c31097e10044dc8aef032a02741db86b1254a4aac72643b78bbe181c9e78cb504f6237a1d8cacf01c10e6e327824287272c342f18b3e871b2f7c2f18c8c861b2fe4630968d0b5632d2154d56f09ce44ea123d1991c8900de01b80070aa200d41928cc718b62fcc36f86550e4a21743e88bf3193644dc61591fd14dd087645e8f2481c3001c1a14037800e00d419284ff198e316c36f80e106761ffc5a48a6f225e216c3f1879f006e13441c486c1055206b42378663270103860038035198e316c1928bad029e03840028a6f04124b4c42a84b1061a09ecb2040e198b6001c66383250ffe2d24070818f03d709f40b587690ee612c4430848681c309f40038cc7064a13fc0f580e106ee0b9c38788ab0dc21e8c32787ed195e00dc1c4965281c3001c663835d01c212f438a41eb84fa001c6638c9b0e220ddc0708623011903861a292fb01c221520cfca2f0bc6090a048c0330dd616ec156931a809b2eb41a38ae880832ba45a48cc7175a29bc32b95c4806b013401a87a10b3a167c346836706d620c48a4844b012204f4018859d0b3e1a3426c8d631af6354c8a48da303d604b4038862d08fe010435d8dac81231a3441883ed0a5e04e42f940358122067c01a804d0d1a001c1c691370e5e157c3448407048e0e12048c19f01220134346800722d60e32048c19f043a0d641c98035009a0dac048959911825832048c743012222421c9c19f043a1cbc026836b09d61a34003838d0a6a14cc123880a85ab538cb05421da21a067c003951d0d1a01341c6872f043a4a2c1234253876e00a2048c091119211f45e2419f809a0d7c1b5819f0aa240e4862825309d605ec7d342538aa244320cfc04d05aa00d40cf836706be08041fe855f2266565c03c826f0d12091c233866309460ec428f86f4833f0b5401a83fd033e013434684bf0abe44cc1c284692b32111427684c104a60c4c2e4838c84a701341af868d04a60e360e5804b0a5d0b56026835f06d60d9c16a8201072613ac963920927c60074a78838c872701349649192871b20cc47a903f11f10e06a6e880c86f705dc864430389d619c216ac21d09d601341af836b0ce1095629a96a084a750bc1a1421d809a0d7c1b58898835340d47d281791db1020e32491b316d900d601a804d01061a341f6835f06d606a488688f30ce106a6346940711c20ff4217845908c2561201ac04d02720fb406d852f02721a54022835f06ce00d407ac6c905b9030e123841c81071a3402683ed22662382026c04d01861a34041884107da1574948859d0b3e168c0038341038e36bc47785ce8187157402680c30a6a36b2061c0c30d1a01340418841232623cc89988af1095030e02686cb0d9a1b14275841e81071a3402695bf0d8a18c42cf887b135e0fc445292e100da1b3400380832a4a192c181834281071a342ae804d2b7e1b14318859f10f6001c2a8868d009a56fc1f889af114a4b8403680832b36135489993fc8107157402695bf0d1a1b14318859f10f6001c4528aa90186464c36586cd01ea020c26a85c51095020e1f892e1252223cc04140c38d1a157402695bf0d8a18c42cf84e510f5024623f88c880bb41a411982371d35013602e804d028656cc061870b0de2001c25f9369268e06a404840c3809a01740a195b3000e030a090cf431c5205747ee40c9878a3c9a061c04d00ba050cad99193018613ac051c361014302840518181030639b2051ce7f030a3dc2050cec11f2a05fc7ee40918b5a)) (q (ReplayFast.packedGroup 6 0x3fba3c1c6b10d5619ec2564773ad5610fa11dc05d20f6417411d8ea48ed30f14116475580ba03223a4c63524bd1d0e33d87230d5d1cfe1c991632c751ce61e783d521a11cde7f781591c811c6638c816102d23bb238ccdc502be3782387c84d02be05846e94707821a042c030953e83c307840f6905e87a70f4c1e690cc8dc308dc96b4253806a094c2344683887a582ca0e96128c0738743708fd489973d6c26591048be7002c61f450187b20f34876412f8a02175423d412d825a40a41ea901c825b0f641e9901e824f049c097812c878b17cc34183c48a2b1f7c64081b0825b401c094812d1e0112161ec84850ff614520ebc59f03ad092630182488def3f4c70d815d1e691b9666d8d4a8d17174434546e3a0c6426c11d8eae822b04340858747022914561ec85148327034c0c946e182ba3cda329cf2f1f9a057470b422d9fae214c79d41b7836e194c11646dda066533c35e439196522f4c1c88c348d831b045db847f18151b0623e93b48d7b441c8848f591c8214d435dc15d1fdd1aa6a62810b098e451a041c26501050ba604782e8878b0cc41e2469588fe023c87e95ad1c810ede1db8337066229d22f9c6830be62bfa341c33306520cdc50f46138c260ce419b8a0e8cd3533c4124659924a0dc2328c097013256b4b0696c30042007c03280630d6219dcb04861a8c9f582421a464782160fea316c0972e2a0262314cf2d2012058c70a4623a98a1b9a15ec3ad10ba0af442d4613969e0ccc539460f96320ccc51c460bad4252a443f45ef8bde191a303d0131c4205647eb45fb9c8a42b40b48f5e8be70ca41968a0c85730ae43d945e580da249438c45e3a6b20d649674227835a089a2efc34306e5138e314942e857b207c3fa84e30579173e33f82c68b8b17bc9c445c18bbe1fda2ddc707204516ae36a9485275508e611c86ae87c704fc1f145a995da353a2ccd4db1a9515d679d901302ae3f5a2b7c13f29d1112e6a88d1b02c633a210dc69929a908161028ff682cb059410d4309889642b214ac40129d905961848dff02ca3742109c1b90fe2056442141ab84260a540d5456d9f86383c0ae8f248abb18cc31c86a88873384c794815d1f8d064e21c8192859b20741668842894b18cc31c84012c21036e06d84a5203105be0b786bc8a87078c0f6905c8a030f94a80828089d3250c2a244bb897613a227ec06900c212ca274cbc70a162f5224fc49f1f6240540c08f7a87870f0c2748f8f02fe3ae2274c1810306399a142c2851f6d0bbe177903a89cb182c304806c86f70dec81d43c39cf23f640c28f6a82eb0f0c0ba95a0878719ec23695a10bfa0f0a06dc4a501b5135e2fe88fc8007119c001846889ab21e438b44d187d60a0225ec4d7004255221abc4bd02ee0d5a25ecfdb02fa39f2252c4a5097913061399596897b184c7b744bb8a0a14045e544b59f6e3a2c0c1901a894b05dc0b98f92893f4d4c334449ba19205ec7d444878b52396203acdab00e90dbe6ff85991b7505d61f2846880eb443403a817503f3001c3c9417580ea07e49d48175283a1d720bac49f02e907e624381f902a2507489283492b2e0dbc17892df0dcd121e03a8487093613741a48372893701d424d84868923124419b83391409126e1a48178890f126c243449f893e0ce41988a14893f29641968b92893703ac0998896890f14ec7c58bc3090d05e60bc87e5202d125638d87170dd65132248ca5906662cda243c491090e0cd49234491966e2bdc1978a04890f29641938b92843f035424395ac836b087c82681b520e5121e99393f488e7441c7d384db21e9036e7da81811efd01d63bd80db00ea11142a285430d8e1e6ca8f806900c21a84259845d08661d720bacfd51d5e05d480744338866024a06dc0db0ef65814b0a86e688df42b4230d03902ce3912225d03902ca3d7a20fc6652cf9072eb318a1b06662bea06dc77b0396036c1b7807511264fbca6287390d41072e06d8075069e0de439b81ca81b7036c3bd41f9a83a01e461086e681b70dcc1a7834900ea0de406d827903f2171c20f44458802101c255444381aa4fa221ac0652e11109e0ec82e287a30f44873441f932a42b2111c665074a110a10fc21f1c1a0894822421f8446087c70241cb8396501a20dc2f11185104e178836e80eb1dec886856700ea126c24a84128737195c1cd44158c8654443c6407580ea441a209c2ff0e361a9c1bc43f785ee0bd403643c5867227f21dbd5f515250bce14382f31b7e4dc203ac075187614142808c5e8763129424f806c873301a4b7543938c6618e4357438d9ec2391c0b1903a86a73fdc723815d1ec10c363728e8686070d4490b883510760b8a158cbdf011e296a154c67b18490a0e71e8f5302ba3fa2119c283055208cc11b8db285531e3c6da4283850605741548233046e39ca154ce77046a3ef2141c56f1e3a08d472942398cee081a10cc2a1044227fa103c191158d07be31b863103be1aa20cfc0cf0ded065e1f883ed0d5905e60cb817b02f23aea0cbcf9102fa39a20c8c3f107da1ac2092d0df073243d2048c347024900ce0e882e2801b001c0c880330d8a067c38a825d0c6e18f436686310a3e14740cb86af246a0b8400684eb166202420cfc711132d064601981910c6e4e640d04191806618f43658191240e14fca9284eb0d9a16741a182fd1b7e) (ReplayFast.packedGroup 6 0x1072116d1430e61088e04481e1007e0bd417b8223045a50740f78375068608cc302823d0be620342a6872d01325474a5a87f0846720342a6872f0e5a025c04c8021003e193a111c0d52b5a088c245898c845b02240f781e106ea0d0c32e87eb0ace12fc111839304fe1512111c9e52a0e55da109d41d04ad055e80d8f4302ae3f720f7c1e1007e0b44418808883c302241d580eb01e2504c01f81e106a20b920f0c535061200fc044853b0756005c07581ef03c214d429e96230861078606a917708860fdc1f6848b03c107be04483ab002e14ec29a853d2c4600fc03982f505ee084c358929927ba019432f843b03de4f9436142138762110a0efc17b02ee3d9a094d00d1f1205cc7e74089807e04a410981df268e476c931836901b2500c3b4916701110866a0183fa842704a401f81df23b6498c1b480d907261d24358821328061da2109d167075e54520efc03f28060fec094c03f22f614d409483690bf504a601f917b04a904862a691432569022630f8806807f00fc0448561268e0d4490b873d0d0e20d408ec13501d9039e358940d0d5d0226044803e81470f2c1ea8d96807f084c073803f023a028c0948120837346c496681c1004e0e820b8d41f048a4fac1dd4129a3b64514ac88719268e063c8b3861f233210e410c86dc8243028c08e803f0426476c9a380e70f3e14cc29881210ed2034446d8aa9283a04a40ef861d02e217449938429233104a6094881d0372057c3ef41218f3e4a444ca822c8147047401f821301ce0d840518343024211348cc41218e32476c9a382230a6614c42a6872f0e5a1a4432981210d7a08640ef861d04661b4412288db05b2157c06582570eaa0a2c02642338466032c17184270ba62142119c171025e0b8a0b8c4f902e2159a111cfcb25e6187c8838219859a08f437f8e491ff205747b140a3a3b64d1c4c988ad08be028a08ec2132aba0472094c23d168e423208ec53501ce17ec10993472826039c08e81c10a6a588c8ed834325e6107c1d1909707ea39147af90890432416208ec5350a7a588c01f821323b6039cac885fb06864bcc111403f8426097c01f80d111b62aa408e81290a624664a9880210cbe482c3de81e189f2159a094d207094a55dc2a28099264e59e208ec0d123b610944f29577091e026201fc25f0426476c9a380e708ba00fc4d0914522ce551c08e8391184904769a3888d08721a348ed92a52b1a047428a86f70fee06d41cc81ed017209b43cb87a722fe0a7c14e8f12807f117432e825f0d1a084c8ed934701ce0d8414a82a9184a0e4c0f787ef0ace19dcabb93c7097e1cb4aa383bf026a236c27993eb2aa202cc01f82ad0bd204a432980c90a861a443aa813107b24b5a094c03f0fee0e64267823303c2060c1358ef31fc6379c7f38fc90f3204a41e685ea877f1fbc1df429588ba097c10991db268e264c95282950a9a563405044cf9fb2388c0ae8f3c873339e46db815d1ca90a5622996c125e61b1c14a8545080e0e6222ec34304be039c3b4425f84be5574109425f84be14d407385fa84bf14d410991db268e0d841a192f30cba5b04364825f088b1abc1c8c6b10cee186a12fd1db268e264c16f421384260e4429a80e72d41084e1c885352c46084c2af83ab002e4a64b0293dd00ca097c03a83430cca47dca5c83a50dde1d92219c77b0f250f4e29280748723039c1fd82130722117406a84332b590e461c880e706f20d0c1e9880c8723084c1c8848f2b590e46109867b184a2012109c0e7042614d41c896a0852b5a7c14a4391842614d41c84431a5320d0c9ee806525e620e21c8c37706f2133c9f187008427039c1fd83910ace12fc1098445095610c42a2421387220de42b384bf01ce201410983d38e5e153439680970132008400f806500c65474b04861f0c0a08f42f987790f1a4b621c8c0e707f6159c1c880d501322794438439186f2159c25f83930a8a0d0c32e827f8a9a1cb432842178ef21ce41e9421390e25b12074c3db07b21782073d4c5299e2184411837910c6042c0868747004a008c00e80e900d2019c1d081c1042e1a84073855f080e1514396872f2c1258c4109823d072217cc96c93a10e6d039e4308863021a457c41187470216008c00e802500d20e8403381c1042e018407380e906ee0d3c2b387fb1b160b84377884d04fd085e030806700d20ddc32e87832d4a186c33b86af0732085c41d486390c2208c2a8887e90c3533c35483790a9a0d0a426c567096613e42ea8212908b15343544217869e085a41dc59f080e4f0a411c82307fe457c1bb8831869e20c2419c4d90acd20c669a880a904703941d5481b81ae06f240ace49207a05647fc444f86ca0d7c23842e585ea113c172481182ce181a403c2cd039608b23fdc1db05c11fde7908fbf02ba38323fac333065228723f8c13708391fb606892628fd70aa490595ac81db046c01180ed28c91c66a8e8aa888731c6421c47e58d9e0b7a3efd0a70fbe41d2242c44909091f7e34790b08f8f00b40188f4c8dd31ba4604800d0e2d059e0b395db1f6d059e0ad81671bd91f0e8058fcd02b2385a3e0c20f243d1ef635886af07ca19dc1e047bbae3617ea3dcd28320151ed6abc89050e351e8e431815f1f6d016602c88731c0205a478347a182b63be23cfcf5f1fea057c856478f8f6a2a523c6c56b18ce)))) (q (q (q (ReplayFast.packedGroup 6 0x9ae12e821b027a0e2431b859d0c62167c3e988370d5e09ac2fb93dd0b5109ae31b960d0b42159c29a873d06be096212fcaeb1a9d086e10d8dac84bb1b1491c42598b32536c697815f1a0d086e3628dab0af248e210cccdb0dca334c0b08d2e825b1b14a9296150e2d022607583aa80eb4cd403a4077802e014c083407580ea01dc03393a880ef01dc033803f000a47fc09685510432034c9938088843300fc567812d00ee019c01f800523fe154432f85330ace104c33d834f082a0912096c07704ba04b403ac07704b200fc0028c1704be14f429a941d007e0a2403380050ace086cb02821900e9097e29a806706110976033856704360f4a12cc07700e6019c01f853502aa005c56783d280ef019c03b8810848b0bc42e34219a30e0f8cb63856680ef14d4237806780ee168c2cf859d0c6e019c10c88db026a476c9a392a501a2035c07381c304b108660338361007e091410c42598b3a167c30a813d07120dac12ac82f11de090a10cc0770b3a167c10c861500ce00fc9a3813d07120da42b942458566463210fc6370c62087a0ffc6370c6207fc355406780ee019c109cd532292065450c406780ee019c41682128433019cab3803e842718dc31886ab06ee07fe15286ae80cf00fc03b86cd0c6218dc1af86ab0d5e1f8432583ef00ce07fca6e852f059d07fe03b825d06ba1b34318863706be1aac01f86af0fc2192c09993e0816b390435d8f5880ef01dc01f836106d202d40f6cbc309de463205ac07706c202d490b8369007e4d1c8b5811d04cd077e7149051044241ea0c9c4010e7d02d603b803f06c202d40ef82870325077e2b384072ad6228a05ac07706d20dac01f833b2aba14d455e85670d6a111c0ef95a308c6237484b86bd211207b405a41df80ee0d8455e853511d904b625f91472d890226096803e80ef00fc03b82af0112064e01f80050a621b42096c65f04310226096808900ee5374215412d90fe022601f833b00ee2374a6e85350e0101de044803f00ee04b4109960d01a6064c0ef868704f20a1c0ff4213807e04b429a8089283a001410987f106ed084e1a88076825b203403b8089007e0cec1d580eb04cd01de044941d00ee0d7cacc821280ef00fc1788089283a00fc1a0812d13ca14d42ad8551086e20043dc81ed0112507401f82bf159e00fc14c852500ee1e4a096c80d25325814a8e843280ef1de403b878d1e0e5c7409688d32065088ea6e8266843f13ac1114219959e08ca060c13d07124f74b0285f680df150c269403f807e01bc0ac80c101a24c9c8dd40c180de1c1c060806f283a0564109c15702ef12d40be81771cfd077e33c865f043e581c35741718e0e20320acc06f2aba0564037803f283a0d2494c806302e2485c8b593990c72212429a956903be19c20b8c03f069201bcacc82512c0a5074338950f05a614d410990890ef60174569415980de00fc9ee95992532581432f806500c601441c986af0d6219dc30d8535119e16c421d406f82e21b34037803f0c7e0c84191836119da354c0ac8d4282e305c48af806f007e08640de80cb0692028210cc17122be01bc060883c82e301bc01f93a900de00fc122836106fe0da41b5833d268e476c10c91bb295e18d431d8641042a264c46d813529ea20940a582cd086a18740b885b11745091603783fa843300fc0378219275108ce8e885668447065c270421980de00fc060821923b64d1c1b58369237652bc4c98748843301bc10c803f018201bc1fd915f295d01be03785351b5504c66738d4e80df14d403741298c1e0cdc19c8a0081830d2401f406f80de1eec311806f8a6a04a41b5803f062201bcab6846529420c5412c94b1088e032c55488a708c6568c1b49097220e0f9c05ace451f4e43fc87a80c1000101be111812906d20dac9a391db007e0c4403792170c3a02d40988817047a425c88386ff221d04c601f8311048902d601f831106260952037c12906d20dac9a391db2e3600fc1888313218a425c12a9107046604c415f8f5f1c8a422476d90ff005a02d40f6823707b247d403786e10ffa111c23e88330a210956a8782de844714d499a812906d64d1c8ed82232b46118ca50956d08ca185c0734223807e23dc346812906d20dac9a391db2e360c4419e853b0e32097c33d825504661ac411185b326d1088e0f485e90ace431484b9107057e23b49dd908921fe04c427980bb0445095629d825484bf14f429d803f2d02196c12ac6f526d109169a391db0467264c47642238a021b820f0c42f08465a020efc4dd02360ddc8b5804a8253531412a40c38252077c2028f7480ef0a147f7403f80ee07840618707007e206c40840c380ee457c01f836706be0dac38381e106860434085874700d2019c0308025004607041118279108a0e84350887f0f863e8c299872f2d4a58c440a86ff010e52d40614223803a01841b5835f04e602a420e41e1a98a01de01f822300ee035c46d81e1283a0d94050422383c201dc01f80d71552236c1b5836d06ca4d1c42793470ed2459c0e485150d79078601f95990a6a00fc03b836b0bf501de03b81e103df15d43d187a11e0d078603b81218a6a0c2203bc03f06860224acc929b2c1a01dc090408984aa0fea01fc03f01121fb4a0180890446158c9f1856103de00fc17b81e106ea1cf41a1862f0c7218dc116872d2a52) (ReplayFast.packedGroup 6 0x5612151c0712c810a7e0388750852b01c48f0428b80e2560a12fc07122f10976038951084b701c4a8f425980e2508212ac0711785087e0389424843301c4a14421780e24f3a100c07110a107fe038919483a701c418c41a180e2190a0abc0710da104de0e9899e8027152410f8012813301c40ab401380261652012c021004e102c4854013804a004c29a81a10aaa04dc1fd809701320084b5641a184e61fbc358865b289904dea6e82550d620fac1d0802110d502c608982e2804b165401285550aa604dc29a80b1198e2ecc5fc81a11862053c23c8fe6804b00942ca416781d651d408d410b880e58ca012c13700260e2429a85530a6202c4012810b02cd00962a98389004a059e11e935118b62fcc5d68c7f0caa0cc498888d4804b53742aa8535004a085a085c10b04bd02c600982f9092900961f583a1004200940838061016104de00981370b29055e6178c16826f14d42988555029609740ff810ba89a16c410c40c3835a1d32009c013026e165429a85310aaa030c192810b078a059c12d821a82170c949c2834904b1030e0858295000a0864a6e825b0186202c12a86070d620aec5b7834f015e0ed49ab40c3a9ba030c20e88f104020ddc13980ae82174e14145834902ae5374478810b083a0ddc00e9208852b0d0c145c1ef0c5a181a009c13705164d641a185950a6a0a542fe82f92706065c1bc960d089e5374085802300250a5638d86b128065834238428b8b2a14d4144c82905f20d24902871b06fe135a12ccb7f28de11c20bbc4871e0904de0bb8259026e08f4a6e85950a6a155c2a98c5b198e2fcc63f814b0caa140c5d6849f069e23a457440aba9ba043408594c500c2007426391310156017a09bc177026e085c2ca42858cd6294a13fc0792831085ea6e85350aaa0954296417782ee165429a853100e20fec9df800505e2583410b837682ef05dc2ca426d8c7210344c585da84d7101cb34425f8b2a14d40ff4259826e2fea12ac80b0ebe20f20ffc6052c1a0fea09bc13704b216542aa85310a6a0954a6e883d10160d3c0ff80ae84bb14d412e833b04b6204212cc259026d097629a825484b3165429a855526b20956a6e810d02160184423421f8aae1652109c21306ae3ed40c18e8884270d5c80c4137826e165429a8531042605da10dc2f10f49086603883fb02ae4efc10bc2d71015084e1fd809903ff0ed423d41778a6a07bc0bb834283433324b0c8c6082af0fec0ab93bf02b505de29a91bb0c6a18ec0bb83fa826f04dc0d0859483f701c460b41dd80e244ea0d0c53507f5065e3648716826f065c2ca93bf2c1a14d40d08379026e202a0d0c6670dd606849ac8342834301c4298913a832f16542ab855502ee14d4b0682f90dfa4efc15f812706ee156c40087b90f8e0d3c93a868b042d04de038870d026d05de038967682b70d140bb413d891a1a0a096c4e923c903e609182ea8183153420f402f805e03e205bc4c706a9028e449879a80e336ac6d680710146035c46c80b6814704f429a815a80e301c40d086310d8a04b4399407180e2028c09d81a1254a065c03880a3034203040ee91db29cd077631886370d560304420823d1b4e35bc1ff8218832f01c405181a10182167c2ce8615027618dc31892a50d5d028e09e80710342030431b8631014628dc35782128147028c1bc8d6f032e279410c41978c6218dc355859d108252d46448c9914aa0ce412a40a3818216742cf861503fe0de2038c0710146050c0d086370c6207740cb81fb254a1ab20fdc0c1268e11d20eec13d034203042ce859f0c2a086c366859d0b4607ec0e340a3814606840ee421b81821b34164803e83bb030431b86310d56084a09ec1a1025b030403340a3818201c41f8847503ee06842cf859d0c2a087ca8a93e080e318c431b80a3034218c406086370b3a167c30a86af0fc2115c4f2934700e1028e355825880e301c4060859f0b3a185409686370c621abc3f081fd03ba1f74346813d0062028c5728d7511de48820d0c1a10af636b20d0c21b03410966060813d071226148a480c10b3a167c5c6825c83f707ec16241a184b218dc2be873b0341056e6a98d8702b6350a12ec0c10b3a167c5cb42598b2a155c0d04255827a35642d38d84801b1464006421b8af236b210cc13d0712167412a407180e2351c05f8cd283f704f41c486310b4607ec9b240a3814604f2096d4eb1a99030610d825d0182050c952825d0182050c10d93790c6e18c435780c104ba086c2ce859f0d8a4d1c41b8f1081830974060825904320964060812d04ba2794a92825e84b30974060813f025a0fb410d8131801a149a060c259026203042d4425984b2112c136825993ca04b210cd525043104b612c812d17da0a1212ccdad04ba086c135800d02420962135c27f0d8a04b438a825d043604f41c4826b00e614d48ac86f284d70964a0e82a30c6e159c1ae873c825b36b4135825d0e22086c09e83890c7a18c4144843f05161ba40068551025a1ca2145c25d04d604fc1f8821b0a4d0a2612e813f07e21c4410d86370d9a1674318859f0d8a0a1403b85270c22003435782c303fa20da142c74704b909ae135827f826209b629a876084d70974a5b821b0d9609ac275800d24f2096413685350f9509b612e83f10c6e18c436294d5277e184435788a527d2025400e94fd1095)) (q (ReplayFast.packedGroup 6 0x3cfc79182371cad0a762289563227d05d606580d901ae0a740ba8cc701a20894577956f29ba2af453982650ad90a7689980cb01b211a439180d1226e101c25f815302a20df45d142258d124a220f1d01b067e3f720ebc31905c903e632e829e81bf5374ab740c584a20bca03fc5ad055a4d6202ed1d903ad00c6029805700aa01444c6805d1d1636f40298017006204240b18e5c806300c41788ea880bb36f40188ea9008e005c03f8e5d25be0adc1598e931d6a08941b683630192095c02e886e80ff00c4754836902d23ad2018c0471d360114736812303c600c403f80771cba1d9c06f407f8032015414c807f03823a4a03fc29905b500c60228e6d00923b2c26d8ed709b21894210807f05320114173804700361bf4170934f0d92397438a82a100623a4c2da8ec480ff10840228e6d00923b2c26d8ed709b23b4431280491d960f34022804705ce0b8c7368e9b03c6048c15f86fd01f20b843d4828710ca03148fa40319da2011402382e705c639b40248ecb1d36078c09182bf006201fc07c87a92a9a0316062887506ca3a2a03fc04505ce011c1708287002a006c03f829d0cda3a4a03fceb505b601fc74942db80a6005c16d442180923b2c0228e6d09b63b5c02b805309b23b742bf852681c7547400691588193108c80280e3084a1a140658421037a5074064415f89461762098c1310a5d0406006810081c704d4210819d01c60d8483d84251f8a032c0c18ea481c710947e2907501c6057c793440987b21022214c3ef0501108621090050847063c2118675084b422c29a90888847422c0c794dd211214d44004421a11615f4844440985421022101c2031209107e4078e6a883b066c0cc806c882b011440540138026165a209c2f9008a011c26a44118d0e1cf2187d3a119310c0e28c8038850b0d642c8400b810e002c0ac4251a4f60b62058c57d0af202c20acc15918890626006935882b30d44b5183511866483c1f19217289618ec61e8bfd0df60eb40ac81492376053c5b8415997fa45ac55a809d06a2485c61e8b1d266a30fc0c4815916e2082c1a3827d0f5e0c3c08787b30606207c17c8285010d05665fe916b156a0274ab98351272e056496d8535298a0be4128830c83132ff48b58ab5013a483c31d9573266a30fc0c793c703122dc4ade9397147e0dac29a82651d3d0626105834703121ddc1874405a2ce090a1eacbd901070f545eb91e701050f565ec83d507c7099c1a8920f0d360a1c17881330b9d0f561f18bd30c920f545aa8b0717b25b448b58a9a87c72f64556808287ab020c5ec834d28f90a5647b87ef251a0a521c4c3590b1d020e1ea8bd707c62c1c19b8a270712215425883ff16aa2f641ea8bd7160e0cdc1a68bd107aa2f5c8b5948f2d662a6c5e986c101050ffe13e820915b5088e111821a87c700145e8819507aa2f6499a835105e2099c0ff96b3291a1b04255855120550f565ec83d3800e10441e5c03f2ae509160d6824487834c042a784a12df61bbc45c960b0d6219dca9e83eb0042186c0318092877f267c49286ae87771474006851f0cb10ec68c683428747001417e93590e2a147c31041a1885a10840d0437b8a2e146c49242ff827216e42958cab07e2157217bc57906b10b5e1bd8ff6839b1c240e692c0813f0d642c2857901aa0b5c17f950b0a7214dc3c282ff06921dfc974809f24fe0fdcaf9824b06ad0b5e06a83590b0a15e401282d72a161e1404fc77f00f24ba4963809f069e2e74b9b810a85af03541ac85490efe15e444381390266046c00e809507f508161028886834712c444740d581aa0d642bc95730a42148c17c83a30e4214641d883bb0c9213fc2a482d7068a068c5be8bcf157e053c95786b727ae29220d1c64905f20e8cab981a309722e244748ac883471c8416b834505f20e8cab983bf16c2068c580800504aa0bdc16c85370f1e0d7c3b143bf8c921e5447489fa87772eb462d8ae911d219542a48bf287630d24ab7939d13c50b5e17c82d70bbd0e8e49f8826845f085c32241a38dbe08bc0d14219a83a46ba06ac3590a4608642fe80d50a421aca06ac5850952129c06a42d7800a0b64a17421986b216142908523124a1acc388837706f20b5c932834904320e8c14385ad075f0ef417043a38e420d0a1ccc915186e00a21c8c65b138617e44d9860912dd0e26513912f160d020e337808286bb459c45f93b886b3152c0584205a5d21e12012d623004904de25f8497094e51d427b83c1022e04da058c0130162125c25384a90af60fdc41583592556081402f4359802615ec8b2849704fe0d743c242ff929646ea058c5490161035617f871a816302c4009857b097e0abc08a80d522ca04541c640d587f6151c06a950481631524009835900261264249857b01620dd64438205a9ba0812058d16501620d76a6e838c8163101c3c284bd25d202c41ae4359adc615ec1ac435d81560e321acc359110e537408d83fb003a4f7a1acc27f273a1e1213fc0cf258d02c61fb834f22aa0ddc125827f016224fa1abc7c506f101c6038917c83c301c40f041ed80e207b21aac071281d08ce0388232864301c4b41407580e201d218cc0712d010bde03885e285d701c4b1c42e580e2304a16cc0712a510b5e03886f0859f01c4998419f80e2067a164c07111110abe0388ace855b01c41ac42a580e2) (ReplayFast.packedGroup 6 0x4c04a895d11a255bc9c2837322be52c400380b310ae034c2e983fb051e55ec2e4831522be049cabd86fd273a136427a853500e21dec333840f0c524a0418688910b76044c01d817d079a3ff40178f0082270c3444884850b75025613b8094802720a417c834906ee0dccab7800700d2018409c811724f6044c38d80130dd60b1499a828910561a7435183152b2e075c1198539118d0b160fa827903b2186215dc1390171010e5fd82f907da010c1b942b7ac02542c26396be827b106409e428382c64d62000c00105050876000821c820b0004082428580020a12159c001083903e600080f8855700041c440b1800202c2150c00107750a7e00083a2849300041cc424180020e4211ac00106f500960008024826f000409b40d580020352110c001077d027e000809e841700041ac41e580020e520e6c0010491070600085e483670004272412d800204b20d7c001230906a600083f682f3000417d40fb80020b2a05cc00111f502de00081e4815b00043c0409580021882045c00113c5020600086b280ef00041ce406f8002272a036c001035d015e00080b680ab00044cf4053800225f2028c00112a501260008080808f000449f4045800224ca021c001125901060008928806b0004492403180022482014c001121d006e000890a803300040144017800201b200ad0bf0ad642e2000c05300a2015402b898d00360064028800100a6067400b85350029006e0298051003206741504015820e005c00a84c30062055200cc01b003100c6021804509861b9c1888178803700042c1857d0b02154c2aa82db102624e2000c051009200540188001006a01040e680470f161624024804509f6006c02b80770742132c4ac4041800200d40298051008601140ce805f00ee01048b2808a8003014402b800100de12cc029819d0092011401884fb01f606544ba8095127501be023806e812b00c40248017002a010c02290ef083e136c764817f030a3f9448082e680df015c00080512e7212bc0248045006213ec00b80150086247449c897f083e11e4767809d02fe06144548fe914d649aa023c03105ed01060228043035100c6018805300ae173429340318062015c02994610a56005c00a949f00820552018c78b00a601440ce858b0b0e00c400a80950036015c1d083f480630114021878500a601440248043033a162c23486ed123100060d980190002003e2c085872219000620981b3003201240238043008a02b41b18365001e16042be85830062032403780b921fe441c87a8fa708920002007c0190366003c2c580490086496c99a86ed12ad003e056801906c206cc0078049008a13ec0e08589215e0ce416d8884838301240d9804324b6012402284fb00861bb417b8938815b070415581b3266a012402188bb131e02b492d8957013a0adc14f89cc815b4cd400c82ab117606cc0078047008615f4056836b0dc60ce444e41c18366154c00c80490086011402b84fb2a8e23b20d9c01900a601440ce4163855a0b1207dc049008a40947bf90310f5a492200cc0190f15022e00b801502aa010c022836f02ee05940b183112945006615982a0801f003c00c833d23fe1b241a4923a801f003c0038019a66a27b2007c31b112a0c6c3468301116a0064028801501262444196820b002e010c0228155029e0d1c18587b30f0e1e44045892f0d32253c04e82411cea36c473b822106c239c473782bb001e392a045c051002a024c0238043011e58746d882351bbd0066028801501262444196886700a6012400b801900860154084834311ca070413e815508e23ee40a78347031e06747ea94cd0366378c73a8fd11f9e15a42c4857d01f6022c110809d10b2113c841431b8602005c00a970f02aa4cd414f889d122e22ec47589e7065a014c0288043008a0c2c18d819d00ea017a18dc7b324aa1ec436d827d0e3e197400c801b139a20fc26f84b713760c6c377960886030d3c15542f780920114179d1090a2643da173c049008a42dc7c984db217d0b6e024804508e50ade024804306010aae023804305550ace29a80430e050a860218414853f012402386770bb90a0e078864d02a908ae36782f1055a0b1a10ec005130e055a0d1c1a31696087404391e71699087610e822b08a6068c5a58b2305062cf42b4803f2dfa2c2c1d387d88457087457e822b065a282a115c1a3169615342a5803f16462c2c0438b4d05062cf410e8afd0e3e4c645a0916b14f6082c339830b04561ec458b87e32a124b44595428383462d2c979854b0505068e0d197351699068e0d18a7b007e4af45a641a3853e08f4324821d15fa50d40d18854853f4cd45a6421d843a0a0e01f9573169908765a6821d22d629ea10ec34d2c4a2c5c04e82310aae4eec8e94175880e2fdc33d82a5136504162be82f681bf034406b8063020a05d461880df05060a7c17c879d14e61f6c10e429f81a2032c1a5836115de02747588dbb02d23962141d13f01bf570406f810502ea30c406880cb01ae036465092330506027423e8aef0f56331a082c3490196035c06c806119420a7c10791ad0f821a24663828f18620c8c23e9355020a14d43ed8f50853f0a745a7829f0c2629cc1bf806315de0184147956f05f220a49d494f503b6038c2e4957517f632d42e08cc6853f0a745778061020a032c06b87db0a6a))) (q (q (ReplayFast.packedGroup 6 0xdb405b836506d606f43d294af030d02de09a801126f101261b59167000e56c2022c0b700921632008c113008a0db41b2828f02e60dac89c863506ca0a3c0cc836d04ea004463282dc822705b40894167a3d2061a089c16702260dac4d08187878a02f20b3c113008a0dac1b6836502ce05b439a86c902e75b3416e416d86d6044c2a58167ae6a057e4ca80bc82bb38a40b48f4282270dac1b68365118501161b580450179041e08d8fd503063aba022c11306d6041c1b295e1008a0714510833114e5041e089826f03320dac1b69167020d044e089854b03320dac089810d237246642fd41598fea068a089c36b022644941e2411386d602f2083c2c1020e008cae18112824f0d0c05e411ba83a046a090c24b2305046e43f811b104a032c1a789d10151046e41294dd114500ce01982b2817b046c85790ad0a6a3f5ca0e8e21017a057479d411b823642bc75a8f8d02fe42b429a8fd6817b048408d8f8d024e3f5c05e80cb02fe3ad205ed0ad024202f4857412b8b124a92093d5c10243049c09090ae824f3f5c809811b02e63e3208dd0af0236048629a90ac8237046ca6e8f3b1fae1e7c42980d111b1046ea6e812103dd044e14682c28203143c4458603030637a40b48ef481db019c111803e81bf0a4c0ab405b8cc6016a06ac4c7003102d62c4820a812b4fdcaf3842723b258c45d381ff0235016e1fe82ce807300fc8864037952a00dc05a8a8900b60354549970f151e02545438505007251144f886951501035606a80b5151200dc04a8a870a0a15c405a81951511035601b86d510061d2c9af89f080b702d45448095150e00dc37e805a816b2a5404a83e3016a155c54a40b5816a2a4c04a8a87006e443404f858725662a1205aca750a961504b7e8a85298a4f745408ba113e1025604a8a93152a02d48f38a88816b15a454a809507a62a4a04aca95006e02545478a85016a2a2436c8b5b0a161b5406a972d150503562b2805c816b120454a4095a66a2a5201bca91152a0d4404a85631506155c54490d9151e00dc543800715262a945424095a3d62a3c01b8a8723362a0c54280951512001c5528a92812b00dc543919b150647ac547945123ce4c6431c8a9316b60eb404a84c521ed02565438a8316b60eb494e853f1502035423c80250b120f1c8744037806e54245414037806e2a3c2b084472d46025454483030e564f6498c82d10e36009415a4095950a00dc547847d000e2a4c55d8b8080a7054c029408b8972166c37d838e8107022c3468bcf016a2a6404a80832a122ed404e80df02b212ac23e8ed1230642141328a2481bf2f3c04a848101050256045809502b22f3c26c80b51532037ca258bb481bf1a34223809d08fa12ac0694095812a4a545e74095979e02545e6808b09b200e405a8a99176a027406f80ed278e3b740588eda81db027c2cb40df976a02d454c809d25563b742bd8eda81a73b449e3881925b618aa04ac4d9179e0d440c68b53016a2a641a38007179e022c01c80952c4a056425d90c0812b022c01c868d176a479c04a8158816b45ac5e74095895611f425d90fc81172f2499a8bce8023004433b81c100c60882008c677094e004202dc525007e4a9a022c48107c5010e3a481e50f9900ee1ec83dd21d500be31d8635019e0802009d56f10520be41a4828f002600bc01d837703ea0aec38d957b2b26012435385c903b2259a01dc0d9026a10a45fd83ed0b160402017c01310520be41a4912506e2564c0fa804280270be41a48013008a066c06b837101c60be41a48013008a035c414819b053a52c4ab794dd01a2032c059802f026a1bf4147871b2af6172442b895d242e174c027803b06460104320846b0ace136402d814b057e03442f480d701661bf404584830192194c05a83e724ea1434176408b8bd2194c1f3954f0169016e06583f2807753742f4803b03d222dc87f85010129013e0b3808a808b00bcab78013026a20a417c86fd051e16f4a6e94b100b6448c90281d106d6557446d8abd002e17a402284d924e60f2438d87b50b92257426881050ab24b1c0f488b701a6013c04a40d3a10241bc1769086812b425c7af812b232d016e41482f92ade53740178013026a0d2414796cd06e2025403581f717f6003455e8527113e161c2c0805a812b00bcab78013026a20a417c8349051e0254191837f0c76076c0e6815f17f5025646d8abd008a49cc38d87170b922574617402f85f20d24ab78013051e00bc55e82a1029220a4adc918106b603ec99a8135000e236c8ed8277019602041b88ae3064a135c04a853502ce1a4c3a2409581962b8c1c987170da649cc08794a7092a14fc2af8071031e037c1cd872510ba215442f87d10eea1dc40c3816d013a0ac455391fd13f501c660f8bc51636301c5c88a3a805f0c8c18e836b0e91004eab7882905f20d241b9837703ea004c0178bfb001a01c44158277094617b40764071805e0d2417c837317f60034009956f270a457c414837703ea01c402280d3273a0fea038c34905f20dcc0178bfb001a20a41bb81f52ade456413c950b240900be00982f906920dccab7802f001a087c08d402f85f20d241bb882900260254ab7837303ea001c147957b0b92257401784d104f2481412681d5253200ec21e866700520c6201dc53502cd00be14782f92af61724414834906ee) (ReplayFast.packedGroup 6 0x1cc079839f04b201dc1c1820d1a690156aaf80de806b0154aae803500fe01ec02a971b06d201c203dc0350022010c1b1836905f244b40c3836922ce19748f4812724c500d617c80552e360da401a8071807e04142fd4035806a0da4038816680eb03fc507407180ea01c402a971b06d2063489c9595017a04a42fd812b0dd900d603a807100aa5c6c1b4801124c64a942348035017a01f40494035806a025203ac07501b20154b8d8369002201ec05180e1006b02f401a83c4814701ec1b48095839602f203dc36900f602f4049c18d14d901ee1b4807b00ea03640cd807100aa5c6c00882f9234244e4320846d017a01f603e8035a2ce10d401a407d89221afc094407b80ea066c17c803e80eb0bd402a971b02920da4008819d002e128c1ef890507c201d4a7f881700f603040c681cb099101d6b8d836900ea00d48f48a6c80f70da40c7843d102e29b42648c5916422914174808280e301541b494a1019655b40ce912500be14dc958818680ab0154a0e836300e20b4c050407180aa034403d836906c60c7c0af801106c6095c02a80d100f60da418f807106c601543f6807b06d255cc0588107213501ee02a87ed06d201548dc919880e308ec1db405586d202f41b493a905f2004402a83c522ce268432e91ff0256049c3638393183a067202ad40306d201541b1807102560402038c36927520f148b381cb05f20d8c02a8011059a10d40ce854b020101561b493a905f20bd41b180110196067403a807b078a459c8dc810d00fa5b3c108941b00e2015433e8c2480e30f14008818f03961854166870f025601c42f3407d878a05e415481cb012a1854166407b86c6032c0ce807b00ea0da49d4801101524f1c00e807d0212024cb2783c481270bd40bc93a905f226548b381cb059a080c30a86810aaa119a03dd16b2c4a4f1a03ac3690179017eab68079226a03cc0aa4049a13221f411e4035908605a440e4021a9ba202a00fc0f9055a007c02f80112d41007e13b805f01f20124acc8011114209dcb0680930806197c01a835f00be004413a80f9003a007c010836704e602dc03a857f29fa10eca7194592be1012609f959a806b03e402f82750022028c09f803501720fa41f8855d00f60124b06407b81f2004402f807b014503e602f827504ee02dc00880f900ea165c35284a1094e56b434f8055028e06bc0bb8103031609d400880b701f201d402f859700aa1a9425095ad0d3e051c0bb810306760b9443f41478022028c2618367028e03ac29e81d683170dcc0e9875c82ef004405b80f900ea017c2cb84a12b5a531443f40f980be443203dd5250eb9017e00880b7031609cc13b805f29ba081202fc05f002209cc05b818b2b32565c03d835f00b101ee008889880bf004405b818b00f6017ca6e8011016e062c03d821306be07ba03dc17704e609dc0549183003e007403d867b01f2097c2a84177802202dc0c5827304ee082c11a817706be07340ea805f1a6a02a42b7847083ab09dca6e96012a7e113a0e6c17706be004410580b703165664a92816482ef00441058235013e161405b818b04e61d040e695992a16565ca92816506ce152c1d8833b0fb605da0e6c21301b60bfc8c1418b820a01d20b8c0b706ed005600a901880734c0436381710cca4bcc8a3818b08a6062401c83a4838f0fd404141c58416165a0e0c0b50a7d02fe06380bf1c7d06de0cc819b002206cc358401b8a62006a01cc66500ca12740498021007209720c4d6230802588201cd6f125e60b5401c41718cca47ca060c1632de2020c35480c12d42058c04186650e621b1c8a3960502c6020c33287310d8e451c03980c12de2189cb7e803f0aa600e43bf809281835bc40b180830c4e5bf433287310d8e451c0c4955d018105be383887e8073165c01c4163881e5bc4038818f02c601c40c796a100e2063c43f96f12989058e9ee8170810b08240de8753036d01c60b1903900e202140b741898b0600fa0b7d6f10cd101c681c96f12e36058c0428071067a17ea038d6f120725c6c0b180850bf640e400892f32de2504c2079623074e058c0478085064a0da41b0818923ce05bc398863324362af403887e50a7d01c6a0981c70292103c2aa956d119601c451089dd13f505be1b083690d8e05bc2c183f482df14fc036840d01d605ba0c4c36125e65bc42079623074e504c003803f23b60624363853f00da101c075956d11d9062620796c12b220fd20b1c40f048e40e2093c06500c6036406b844482275134b4a86b080ff01fcadc801305f2001c1a7815d09c60d0a03fc007002601fc0e08343022501fe99a8013000e01fc2fe8bed02c62bbc01b832b024d01fe009807f000e061e1a1818682c7004c01b800714fa27bc197812680ff0be49ac828702c6062403f41138226070617e81c1000a3c440c482310bfa01fe17e8005050e01fc12883ae83830a1c14140538052014a0dec32707fd05ce3ac824080770f3c01d416d86a21a6a05ac585016905761b8801106e5056637d82bc818b0ca40f540b784ee02dc1af80c50227004c070c007030d0316adc8005053e031205bd5b909c60be4008837300260382024c65f0875004606b8011037a2aa48ed80b706d602f41b683652abe0b8c3d294af2472044c95491ff0092583446881590d2e05740b48e5d030a3ba2089c01101ae)) (q (ReplayFast.packedGroup 6 0x484b518411242e02b2090d47d001202c2066c015001501de358871b0091002603b8009011f004c03340778012019c1af808f0175012e338950f00ed00261af800900220b5c260889880130334090804b06be0044093950b273a443417780610d4213f444c83fd085e0024152412786be004416b404b809603341af801100ea4e7416b404b86be0044025813900e9012e00583670e3600441af817124721bac4b38ba7009504861af801100e903361b3835f024212fc008889900f2033407a82c8824312fc1af80110a8e44cc20692090425047e08d800f001a1c6208ec1811f51046e007838a8233432476e81851f5103660fe81aa81172b1456f8aaf01162ae206bc0d901ae032c3a1410d85ae20f40828380821312fc5fb8175226601e432d8041059103b613880a5044902b61a882f9015a0dda013c0ed0e75008e3208023004e57542d9826c812b082c04a40cd8242033412581f500ba53ba083c87f070210aa012c0252a76042a081c34f011d0406002825a81d316f401f4047808e0dda056c2f917f648e40cb82df01ea07dc08e403b81d202b401d90fa81ff423c75481851f0d03e6033910881cf039c96d832281a72d8499a8b5d01a65cd45ab40d3a8962d44346856908fa12ac8b58037013a3b4406992db2a6503ce7fb8fa902fe3b7204dc133013503c64129199101903bea6e882481cf083c994405dadce017206ac0d50439001e003818681c3001c18740df800e17c206dc007232503460038a7c8187001c63e40c1800e331a05dc007068502e60038550816f001c4fc4041800e1bd200cc04106fe04b4191840b081a0a5c00c40ad87b60f741e840ab9d8202ec85d40a7ad62071a041c81925b6036a022c0072436574c04180452c761bd409b84a90a3606ca04dc11b1041025615595d3026d023e00282af04a250ba046c03f219101162c9858d072615740a1804480c701ac03184ae8107519c2a980830545015e02b860d0a7d021e35883e50baa07dca9380e7004e5502042c2f1050e0d3cb1a40838d9e0a44078806c80eb126c81d406f9d9e15ac76a40558a6e095201cd0791d4205f4801402d805a047c134401b89ce0952003c007010e00e2003c007017207e2003c039081e001c2b480832e1e007c01f816300362794154805523320bba02ad51d0a4a4fa425f8094803700e40418163010a1cb400385692e1e00fc00f865d0172103c0c6806f00ea1c641b491db06c24d1c04681b1024e32040ce8135088a12b433d801b0a6e0154172401b880e0f0c2a38321014e0bac00d408d8072103c0c6802523b60e849a3865d2e1e58240dc9689282652c40d3808d0726151c25f80ee811b03641aa840722c501d62b4803f004a103c03a96090046504c32340758ad200fc20781b1190201d4a8e934d032208e429284ad023219eca5e86aa80eb06540558dfb1e02023c03a408581065c3c00f865d0ad202e40c6806f000e459c04280bd011a4d1c17a8378811b07240d89703190206d45104085a69a08e438c80ad028a0de2041c0b9010629bc041803901720634037847f010a15a45108a49141e5c0c64080ff032a053c0b580b70aed021605c803900de0d0420296871491020e041803908fe01bc04781630ad202e4207818d000e021419283410e5e1cb4033809b0412023459281b1057206f2046c47f0ad232040ca814f0aee023405bc76b1005026e5be8b0101fe0a6ca6780aa810b459c05e832d173e5a1c5be40838072023c05c818d175a0cb41048c5b01060d048a782f10b8e030c65740839692053c04d4039817202140608bdf010600e45f38661016e4ddc8b38b0d064a0a9c51740c1810a00e43ea8be6816f00e40c68b9f2b762d8201cc18d016e02e401c8b60816f02dc05cd1e707a502de00380b72e1e02e4060803f2df90306003801f078102e605b970f029e2c3404180ff0f6e28ba05bc06f00722fcc05c8b0d029e02dc51740b980722fcc03783410f12020c17885c7055e32040d683d50df217ba01cc5a5031a10042a694450cca001cb7e8039045902de13e85c504120c9c4ce408d865a445a037c06f010b063400394450cca5bf495a854d0d8e1bbc8a38039807e0624aae803880df06340378085000e2d7c043c54b02c501be0378007011a068c199803f010e021405b8b7916be009407f9169032a05345cd876f0eda198437796090fa21f8ca0991fd10ee2dac8998b86816f0cf405e408d800e021c04283412e1e453c11e85bd16f22d7c5cd808f08fe0e5c20b87cf0f7e09149b5406f800e28b45238085143a0cf48b38243072e02dc037835d2772009c29a932480df068c01f80ff22a201bc04b94c502ca0ea47a44085800e021405b854b011a021a05bc00702c628b2046c569010a001c1e98a70810b0234003832d02c602148a781a30a96053c0de94c9010d02160468163011e0cb41048007016e068c13e854b010e06fc1968085189502de19680b6811b08240038083065a02345f280b9016e068a05cc0ff09110236003914f25e6068c2a5827d01fe023404340b7868202f2042c085034502c617c815c8153095c284842915c5028e0d281f3077a175c0e1401d803a54c204ac1930a8d024e00880c880fb1464142407b8416486a03bc15b03c500d60a0803480e351842aa84070a92198ca4f929d28861d5c24684412ba6) (q (ReplayFast.packedGroup 6 0x1dfa013c0bd0002000c02b92da8007000c3c24025855a49b2001c0bd2a160a12000c027004a014402a80d12b8203ac0188001004a009c02880d10336015455e8011294215540388407070a1c8c00186810066036c041887c8067001401a955e80630094013805101a206642aa8407016a00c40bc91350d9e1fe2013c689004a000402a84070aaa009c032806900d6124c2fa8003120a0aac008887c804f1a2402a8555004e44d402b84c7000e05540428262804f01542aa80b504d602941a781a9004e2af401940278416542c03a402580a201542038555055e44dc1d98007016a054c0a881fb0082009434482cf049216dcaee4025800e0d2405a8025294200d41598253039e03d2012c20b00ea003444c400181a603e4037805500a215540a280270c6a024400082ab2942035c03d8011009a1d6c04f96030696009203dc55500de00040cc82aa8003014401380f900de155400084f10286164a000c0d300aa0144013877f25d201bc07c80790a6e0514048877d0082000412785550b0e16e403a4001824e0ee4000815680ab155405e40518aaa02f4029800500a23c42029c013000d014608e85210a461554028800700aa02d406c95d300a5015620380ad00f60474385852300a2001c16c85550b2614dc10b831700e901462aa811d2a4a02b402880550b25014608e80b500a244d4367864a823b02b410585550b21036624c817905020362056c013000e0abc2aa80bd157a155405e95c1285e0d84967409f815a027c00b40f788b60f840cf40f3864618d431d820f064103ae07b80ea817b03cc1a480f3017a53741ba80f7000d03ce05e94dd01e650741a940f382963fda05ecff7023a43241ba8361017a03cc7fb8161283a391a07bc361043503ae1a48006803704e4002801b05b1038e090802106ad03160f080c480bb004c9ac8006805f048401788a7024100be0a58abd1fed003669a813925d24e7496d80eb11065284acb84ed005e5cc409c939d0036139c896915f01c644b400681dd00ba010409b80f70c8900be31d8641265200bc233414da2f65c6c1ab40d18aaa0a1415b877f040902de0688337066602da068c9ef067203420a5d0c903063b720a4c013007d042605c8056804f042401340d781ae009a04ac095004d0116022802680c71a340314087810e009a021c043004d012634680488147028c01340a98152009a089c113004d01fe03f8026828f06dc013414582ea009a0a0c295004d04f634696e2826f05cc013401f803e009a099c221004d04be34688ac825b1a34097412b8366009a094c393004d049e1038026821f064401341038d1a564206fc68d01bd03f61c3802681f703ec01340f99836009a07bc68d08f5038634688d08103020401340db8d1a57f2069cbf7004d03163468d9881871a349fd40c18d1a1872056c601004d027e2ff8026813b197c01340918cb6009a045c68d0c3d020e346861480df125c013404d8d62009a01bc015046e01bc7444031898e0702013c0270062318c62d40278062009cb9a8c5a804f00c462d8027015a0f2a013c28705e200dc056816d04ce04cc01382c6806f316c018c083006200dc060804d0dbe29bc1fc885f0e9e0abc3eb8c7e810700c401b80c1009a2d243ff8195029e0312018c0370182020c2de8b4914de0cd4897885b10be1f8c3b88b49009a1ffc0ca887702d631fc0a48030810700dc5d64031809a06542b480db029600c40708361003100de01b80ad047900de041803706a254b4060804d0ad2320436f8561055e42ac28392db011629e4195823f0e4d022e0608091068e202458a40378106027c060804d0ad2320437e86df0ac200dc8cd8b68806f158495e80370ad2111c984809d01a65c8c96d8ed5032a1c6474440838dfa01342b48525013e32041a880c3257a502ca3d90bf011600dc5b480832861022e060804d0ad2320436f871d068e2b145578adf011612e413d830502b21c9a061c04d0ad2320406180f71006447a07bcca30181030e04f86fd009a15a429280c10dbe2e1406187e70e9630b49d580f7064a086c0e540c38df215a464087f3100614a42b8810f031e05ec24f85352179027e02685690dfa16f401f91d4804f19fc013404d813e0132038c54900e204f204fd7350185013602685bd169203e463f80c1066e027c11e8c010fc6216c9698a6e813f004c026cbad009a2d243ff80c101f2030c0a780c5031e027c19880bb2c560392026c0c1175a03f411e810314de01343ca40fd81f231fc0608bad05e20a1c14c83310972275c4ed86df0a061be4b6b85ab10ba216c3c387e30fd24dbc266870501ee03f41eb81f114de0b1ca7c86570412089a07cc0f90186154c15781150ffe3d82072c0e506f103e624080c281c33c0ca62816e8187030c566916b1935030e0608a550cae23a45c78013001502b61a880ac8183030463180c106a251f406180ad01c204a4013867f024e106c07c822b04a9049e1a8947d024d04a6060835128fa05b4093c0ad0795020e9e3808282374044758817d21390396010815c80f7146403d405985de002a010c35f002201640f788110236008202cc7c906be00440728059061214d409383490111049e008878481cb0d24a6e80e50f920d7c05e801107561164230411b849e34d2056c0ad2d4651f408d82f9024305740048376815b) (ReplayFast.packedGroup 6 0x1e000c000821b02760402001c00105e20392000c003000a000400392f70015001e0068007017a504cb11935904aa035429b80730049000e0008002800b0004001800506d20d8400082af005e4632002c00d01750006002811f000201740334001800200141b081050aa6228ca46801d01dd00060028369023e0d84008955d001a001c29a962328260a649ac81ed0a76019c55e83b50332066c2c1805f00020b8c1e38009009a02a447e4009822203fc00484d1087a005a004c0c9017e170c421803b024600ac46b4005800a0414006800705e2002400f8107004e00641714009800a041400485970052041a004c005020a0024002834f0042004c006800705e20a1c2a98015021e14ac09c813f0dae028c17040158afe001c2a981050192041c01383b5004611dc34785cb07e21df40604013800a0034003810500ba0954004c53b055a2032002c00900ce004c17c800706ee0014143935900360d3c0ab82e104560ef42d79180801f001c006c5bd001a02f40a4800d237608541a4828f021a02f408280f32a6200c2006c00f2ade16f41a4800d011a003c2de8349002a00d48bd800d043219c200ac00f06920b8c00a801f003319c40708376802b0d2400680150b12431200ac5bd2e365574008800f06920b8ca58800d002a528411881d101260acc7ca905103be3d0c85d80c7079200f40f3802c802b17a40ae80ab0031003e2de8349051e003caae971b157a00d416e94b10bd2005401985bd296200d409a8349001a229c0ce92a50166006608f809320a2430415f8f43211e42ec0f38408802b16f41a4800f00262af4b8d955d001a00cc01f8306801f003c00a929900c200cc9ce4015a9ba0d2400691ae801f003c1a4800d29ba58148d7400f801e004c2de803f006e0d24006801509ba048200ac539022e07ec00c800b0172010400a86630ee5006694c806502620332007c0130b7a00fca6e800f069200341148d352b324a6408d80392a3a006201bc0130b7a0d24006803f2185003e00991250692003403390c8801b004c00683450086003c44c4019801600dc05b400f8b7a006401f400d801a44e431a91a1001e0a2c02186b8801b010c00c83450026019c03a80190026019c02183451132010c00c80450026019c00783451106003402c404580320cec021814906e9010e00c8345008601141b480b101d101160218019068a023c0ae40438022011c0228369008501160228135068a011c008801902ba047c05e819d254a0c4c06b801305ba021c0274045868a0112023c345166600d40078345017a528408c8011068a057405e83130032476c9a3811f026a264c00982dd008e013a00cc0190005011600780bd2942046200cc019001e0d140829385020e00a42cb80451a6a182a00cc5530afa066c1a2828f0b7a00d400c889f01e600c607780a080332af4a57400f8026003c9aa8345007e00640188898803344940289355001e00fc0048261268e476c01a811f0182006409780488033449408f9355006a4814007800900a2053401f834501da089446d804b00310146007935500fe050404e803f0211003e1a28003020a003c902802900024d540828597008a4f8c305404ba6aa00d48ed9347041e0d1401f8119017a55b4344804b00a2016c08193f280a3022c06f81a100ed012e0a080fd0122044a00cd56d0d12083c0659603009655b422391db08aa03dc08180c505e6103cb588124801f000400c956d001d012e0858047825a01da018d41d000602f49aa80e322f60e32007c105003200a40cd8031001d010e0219138808b012c0e240338aa6000a018d299280200448d640298b06041401496052d4100a6ad1810529ba160c3804027811223fa00fc01f06ed008e001855300021dfc05740178006041400785530002165c09e806307de005c0678701273a1c4a007c0030aa600042be80232ada570455e8b2f001e23b418885fa801f008c59795c1001e000c2be85810b06029c008962307420fac40b40238006154c2be809b01e1003e00780030b0615f40789565002204a2007c0030b02160c2be95c1165e007c0a38113014d000e00785bd000602f400782af157a0bc4013918c801f003c00f800301f6001c011804503f602d40a380408047000c05e8abd000e0004ab683490231003e011800f004f001c05e800305e20d84ae087a4801f008c0038003001e02f455e9566804716f4001800f017a2af41a48035295d003e00182af097e518400381fb051e008c02080110692003c01a809905ba54bca58812d0b7e18cc29f80b500ed008e15780528007000c03e8003055e001c05e815103f612fc0008041004e0aac04c820b2ba6486c03680232809009e00182af000e009c05e815328c2025c08a800124da145c28d8007017a0a3c08a80b506922264073804725922e740618644804f000c157800703f6010405e815328c2025c25f8001012a024428d851702824b6c013853f016a0204020812b003e0372013c003055e001c0fd80410122025428b851b017a18e40148027035606ec0994027839e04ca001c0270006000405e92c704fe0aac03f877e804f000c00080bd25b6009c89280790061009e00180bd00f2009c018d4132c4603540034027817a0c4c000800304fe0aac96392c927c6009c29b9525045e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32171 : (runProg 6 (evenMask 217) (s32171,get4 s32171 0) p32171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h63 h64 h78 h79 h86 h91 h96 h106 h109 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s32171 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z7430 u46 46),(R u1 Z5 1)⟩,⟨(R u68 Z1015 68),(R Z5077 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5713 u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2699,(R (R Z6792 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4151 u86 86) u106 106),(R Z7663 u46 46),(R u65 Z219 65)⟩,⟨(R u57 Z1245 57),Z5223,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2046,Z5814,Z2046,Z2046⟩,⟨(R u117 Z2844 117),Z6934,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z464,Z4398,(R (R (R Z7841 u47 47) u64 64) u128 128),Z464⟩,⟨(R u96 Z1439 96),(R Z5339 u63 63),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2243,Z6094,Z2243,Z2243⟩,⟨(R Z3073 u64 64),Z7077,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4609,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1694 65),Z5553,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z6550,Z2487,Z2487⟩,⟨Z3505,(R (R Z7201 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R (R Z7467 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1088,(R (R Z5114 u63 63) u86 86),Z1088,Z1088⟩,⟨Z1951,Z5744,Z1951,Z1951⟩,⟨(R u53 Z2724 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z310,Z4197,(R Z7744 u46 46),Z310⟩,⟨Z1302,Z5253,Z1302,Z1302⟩,⟨Z2070,(R Z5852 u63 63),Z2070,Z2070⟩,⟨Z2897,(R Z6979 u47 47),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z551 4),Z4490,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1498 u125 125),(R Z5378 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2285,Z6170,Z2285,Z2285⟩,⟨Z3158,Z7113,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z817 1),(R Z4671 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u106 106),Z5577,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6669 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3568,(R Z7284 u47 47),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3840,(R (R Z7500 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1153,(R (R Z5151 u86 86) u106 106),Z1153,Z1153⟩,⟨Z1974,(R Z5771 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2751 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4265,(R (R Z7790 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1335,Z5278,Z1335,Z1335⟩,⟨(R u121 Z2123 121),(R Z5868 u63 63),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4533,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1539 96),Z5409,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6286,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7142 u47 47),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z911 u86 86),Z4701,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1814,Z5660,Z1814,Z1814⟩,⟨Z2611,Z6733,Z2611,Z2611⟩,⟨Z3642,(R Z7339 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3879,(R (R Z7587 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1181,(R Z5180 u86 86),Z1181,Z1181⟩,⟨Z2013,(R (R Z5788 u63 63) u106 106),Z2013,Z2013⟩,⟨(R u117 Z2784 117),Z6902,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4303,(R Z7815 u47 47),(R u1 Z392 1)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5304,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2213,Z6006,Z2213,Z2213⟩,⟨(R u57 Z2953 57),Z7038,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4569 u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1635 96),(R Z5531 u63 63),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u109 Z2439 109),Z6394,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3382,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z976 4),(R Z4725 u63 63),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z5693,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z6768,Z2667,Z2667⟩,⟨Z3692,(R (R Z7376 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R Z7440 u46 46),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R Z5084 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),Z5718,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2704,Z6809,Z2704,Z2704⟩⟩,⟨⟨(R u14 Z237 14),(R Z4166 u86 86),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u14 Z237 14)⟩,⟨(R u121 Z1268 121),Z5228,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2056,Z5839,Z2056,Z2056⟩,⟨(R u117 Z2848 117),(R Z6943 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4409,(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1470,Z5359,Z1470,Z1470⟩,⟨Z2252,Z6114,Z2252,Z2252⟩,⟨(R Z3078 u64 64),Z7082,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4617 u63 63),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1712,(R Z5558 u63 63),Z1712,Z1712⟩,⟨Z2495,Z6578,Z2495,Z2495⟩,⟨Z3533,Z7248,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,Z7474,(R u65 Z34 65)⟩,⟨Z1099,(R Z5131 u86 86),Z1099,Z1099⟩,⟨Z1959,Z5748,Z1959,Z1959⟩,⟨(R u53 Z2732 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4220,(R Z7759 u46 46),(R Z328 u79 79)⟩,⟨Z1313,(R Z5258 u106 106),Z1313,Z1313⟩,⟨Z2076,(R Z5856 u63 63),Z2076,Z2076⟩,⟨(R Z2906 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4498,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u14 Z1506 14),Z5386,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2291 u106 106),Z6206,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7118,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4677,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u106 106),Z5581,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2581,(R (R Z6690 u46 46) u47 47),Z2581,Z2581⟩,⟨Z3585,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R (R Z7511 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1160,(R (R (R Z5156 u63 63) u86 86) u106 106),Z1160,Z1160⟩,⟨Z1984,(R Z5775 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2755 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4274 u106 106),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1339,(R Z5284 u63 63),Z1339,Z1339⟩,⟨Z2138,(R Z5872 u63 63),Z2138,Z2138⟩,⟨(R u121 Z2934 121),(R Z7019 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,Z4541,Z599,Z599⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5414 u63 63),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u109 Z2376 109),Z6306,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3321,(R Z7149 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R Z916 u86 86),(R Z4706 u63 63),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1818,(R Z5668 u106 106),Z1818,Z1818⟩,⟨Z2635,Z6739,Z2635,Z2635⟩,⟨Z3665,Z7348,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3970 u63 63),(R (R Z7604 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R (R Z5186 u63 63) u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2025,Z5799,Z2025,Z2025⟩,⟨Z2806,(R Z6913 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),(R Z4310 u63 63),(R Z7820 u47 47),(R u65 Z422 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5309 u63 63),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2220,(R Z6018 u47 47),Z2220,Z2220⟩,⟨(R u121 Z2973 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4581 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1644 96),Z5538,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,Z6414,Z2454,Z2454⟩,⟨Z3451,Z7179,Z3451,Z3451⟩⟩,⟨⟨(R u4 Z984 4),(R Z4729 u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z5698,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2672,(R Z6775 u46 46),Z2672,Z2672⟩,⟨Z3710,(R Z7385 u47 47),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z7450 u47 47),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),(R Z5103 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1925,(R Z5724 u63 63),Z1925,Z1925⟩,⟨Z2709,(R (R Z6828 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z258,(R Z4181 u86 86),(R (R Z7711 u64 64) u128 128),Z258⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5232,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2060,Z5844,Z2060,Z2060⟩,⟨(R Z2880 u64 64),Z6957,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z4416,(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z517 u27 27)⟩,⟨Z1476,Z5366,Z1476,Z1476⟩,⟨Z2264,Z6142,Z2264,Z2264⟩,⟨Z3098,Z7088,Z3098,Z3098⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4653,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1723,Z5569,Z1723,Z1723⟩,⟨(R Z2503 u128 128),(R Z6618 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3540,(R Z7261 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,(R Z7480 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,(R (R Z5138 u86 86) u106 106),Z1129,Z1129⟩,⟨Z1965,(R Z5752 u63 63),Z1965,Z1965⟩,⟨(R u117 Z2738 117),(R Z6860 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4238,(R (R Z7768 u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1325,Z5265,Z1325,Z1325⟩,⟨Z2080,Z5860,Z2080,Z2080⟩,⟨(R Z2910 u128 128),(R Z6998 u47 47),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4509 u63 63),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u14 Z1510 14),Z5398,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u109 Z2322 109),Z6242,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7128,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z873,Z4685,Z873,Z873⟩,⟨Z1789,(R Z5585 u63 63),Z1789,Z1789⟩,⟨Z2600,Z6715,Z2600,Z2600⟩,⟨Z3593,Z7302,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3866,(R (R Z7538 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1165,(R (R Z5164 u63 63) u86 86),Z1165,Z1165⟩,⟨(R Z2002 u47 47),(R Z5779 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2759 53),Z6888,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4286,(R (R Z7802 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u91 Z1373 91),Z5296,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2159 u46 46),Z5966,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R Z7026 u64 64) u128 128),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4549 u63 63),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5521,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6338 u47 47),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3339,(R Z7159 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z948 91),Z4712,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1828 4),Z5673,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,(R Z6745 u47 47),Z2645,Z2645⟩,⟨Z3675,Z7355,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4125 u86 86),(R (R Z7642 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u96 Z1216 96),(R (R Z5191 u63 63) u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2029,Z5803,Z2029,Z2029⟩,⟨(R u53 Z2818 53),Z6918,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4380,Z7825,(R u65 Z430 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5328,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2230,Z6034,Z2230,Z2230⟩,⟨(R u121 Z2979 121),Z7062,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R (R Z4587 u63 63) u106 106),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5544 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6482 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3456,(R (R Z7187 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z990 4),(R Z5059 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z5702,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,Z6782,Z2678,Z2678⟩,⟨Z3716,(R (R Z7392 u46 46) u47 47),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,(R Z7458 u47 47),(R u65 Z26 65)⟩,⟨Z1077,(R Z5110 u86 86),Z1077,Z1077⟩,⟨Z1947,(R Z5737 u63 63),Z1947,Z1947⟩,⟨Z2715,Z6839,Z2715,Z2715⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4186 u63 63) u86 86),(R (R (R Z7731 u47 47) u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1288,(R Z5248 u106 106),Z1288,Z1288⟩,⟨Z2065,Z5848,Z2065,Z2065⟩,⟨(R Z2885 u64 64),Z6969,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),Z4472,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1487,Z5371,Z1487,Z1487⟩,⟨Z2274,(R Z6154 u46 46),Z2274,Z2274⟩,⟨(R Z3102 u123 123),Z7093,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u96 Z803 96),Z4665,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1734,Z5573,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6642 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3550,(R Z7275 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3832,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1141,(R Z5146 u86 86),Z1141,Z1141⟩,⟨Z1970,(R Z5759 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2744 117),(R Z6866 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4250 u63 63),(R Z7784 u47 47),(R u4 Z340 4)⟩,⟨Z1330,(R Z5273 u106 106),Z1330,Z1330⟩,⟨(R u57 Z2086 57),Z5864,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),Z7004,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4520,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1520 14),(R Z5402 u63 63),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u109 Z2330 109),Z6270,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3209 u125 125),(R Z7134 u47 47),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z885,(R Z4691 u63 63),Z885,Z885⟩,⟨Z1803,Z5656,Z1803,Z1803⟩,⟨Z2606,(R Z6727 u46 46),Z2606,Z2606⟩,⟨Z3613,Z7310,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3875,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1177,(R Z5176 u86 86),Z1177,Z1177⟩,⟨Z2009,(R Z5784 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2763 53),(R Z6898 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4294,(R Z7809 u47 47),(R u68 Z378 68)⟩,⟨(R u91 Z1381 91),Z5300,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨(R u57 Z2949 57),(R (R Z7031 u46 46) u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4556 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1594,Z5526,Z1594,Z1594⟩,⟨Z2432,Z6362,Z2432,Z2432⟩,⟨Z3353,(R (R Z7166 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u91 Z961 91),(R Z4718 u63 63),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1836 4),(R Z5679 u63 63),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2660 u123 123),(R Z6761 u47 47),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3682,Z7365,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4143 u86 86),(R Z7657 u47 47),(R u65 Z212 65)⟩,⟨(R Z1231 u86 86),Z5204,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2033,(R Z5810 u63 63),Z2033,Z2033⟩,⟨(R u117 Z2834 117),Z6927,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u14 Z446 14),Z4393,(R Z7834 u47 47),(R u14 Z446 14)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5334,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R Z2239 u123 123),Z6062,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3002 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4601,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5548 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2481,(R Z6522 u47 47),Z2481,Z2481⟩,⟨Z3465,Z7195,Z3465,Z3465⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5071 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1887 53),(R Z5707 u63 63),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2693,Z6787,Z2693,Z2693⟩,⟨Z3722,(R (R Z7397 u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R Z7431 u47 47),(R u1 Z7 1)⟩,⟨(R u68 Z1016 68),(R (R Z5078 u86 86) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R Z5714 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2700,Z6796,Z2700,Z2700⟩⟩,⟨⟨Z225,(R (R Z4152 u86 86) u106 106),(R Z7675 u47 47),Z225⟩,⟨(R u57 Z1253 57),Z5224,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2047,(R Z5815 u63 63),Z2047,Z2047⟩,⟨(R u117 Z2845 117),Z6937,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z469,Z4405,(R (R Z7842 u64 64) u128 128),Z469⟩,⟨Z1447,Z5352,Z1447,Z1447⟩,⟨Z2245,(R (R Z6098 u64 64) u128 128),Z2245,Z2245⟩,⟨(R Z3074 u64 64),(R Z7078 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4613,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1698 65),Z5554,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,(R Z6554 u46 46),Z2489,Z2489⟩,⟨Z3527,(R Z7235 u47 47),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R Z7470 u46 46),(R u65 Z31 65)⟩,⟨Z1090,(R Z5127 u86 86),Z1090,Z1090⟩,⟨Z1952,Z5745,Z1952,Z1952⟩,⟨(R u53 Z2725 53),Z6851,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z311,Z4198,Z7746,Z311⟩,⟨Z1305,Z5254,Z1305,Z1305⟩,⟨Z2071,Z5853,Z2071,Z2071⟩,⟨Z2898,Z6980,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z554 4),Z4493,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1499 u125 125),(R Z5379 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2287,Z6174,Z2287,Z2287⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7114 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4672 u63 63),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1761,Z5578,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3569,(R (R Z7286 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,Z7502,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,(R (R Z5152 u86 86) u106 106),Z1155,Z1155⟩,⟨Z1975,(R Z5772 u106 106),Z1975,Z1975⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z6878 u46 46) u47 47),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z351 4),Z4266,(R (R Z7791 u46 46) u47 47),(R u4 Z351 4)⟩,⟨Z1336,Z5279,Z1336,Z1336⟩,⟨(R u121 Z2125 121),Z5869,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R Z7013 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4534,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5411 u63 63),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z6290 u64 64) u128 128),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R (R Z3263 u123 123) u125 125),(R (R Z7144 u64 64) u128 128),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R Z913 u86 86),Z4702,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1815,Z5661,Z1815,Z1815⟩,⟨Z2613,Z6734,Z2613,Z2613⟩,⟨Z3644,(R Z7340 u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3881,(R Z7593 u46 46),(R u68 Z169 68)⟩,⟨Z1182,(R Z5181 u86 86),Z1182,Z1182⟩,⟨Z2021,Z5796,Z2021,Z2021⟩,⟨(R u117 Z2785 117),Z6908,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5306 u63 63),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2215 u47 47),Z6009,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2954 57),Z7042,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4573 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1638 96),(R Z5532 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u109 Z2441 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3413,(R (R Z7172 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z978 4),(R Z4726 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z5694,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z6769,Z2668,Z2668⟩,⟨Z3696,Z7378,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R Z7443 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R Z5085 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5721,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2705,Z6821,Z2705,Z2705⟩⟩,⟨⟨(R u14 Z242 14),(R Z4169 u86 86),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u14 Z242 14)⟩,⟨(R u121 Z1270 121),Z5229,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2057,Z5840,Z2057,Z2057⟩,⟨Z2857,(R (R Z6945 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4410,(R (R Z7848 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1471,Z5360,Z1471,Z1471⟩,⟨Z2254,Z6122,Z2254,Z2254⟩,⟨Z3092,Z7085,Z3092,Z3092⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4618 u63 63),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1717,Z5566,Z1717,Z1717⟩,⟨Z2498,Z6581,Z2498,Z2498⟩,⟨Z3534,(R Z7253 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,(R Z7475 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,(R Z5133 u86 86),Z1100,Z1100⟩,⟨Z1961,(R Z5749 u63 63),Z1961,Z1961⟩,⟨(R u53 Z2735 53),Z6857,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4230,(R (R Z7762 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1314,Z5261,Z1314,Z1314⟩,⟨Z2077,Z5857,Z2077,Z2077⟩,⟨(R Z2907 u128 128),Z6992,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4501,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1507,Z5387,Z1507,Z1507⟩,⟨(R Z2292 u106 106),Z6214,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3183 u46 46),Z7123,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z859,Z4679,Z859,Z859⟩,⟨Z1765,Z5582,Z1765,Z1765⟩,⟨Z2582,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2582,Z2582⟩,⟨Z3586,(R (R Z7292 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R Z7518 u46 46),(R u4 Z153 4)⟩,⟨Z1161,(R Z5158 u86 86),Z1161,Z1161⟩,⟨(R Z1998 u47 47),(R Z5776 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2756 53),Z6885,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4275 u106 106),(R (R Z7796 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1340,Z5292,Z1340,Z1340⟩,⟨Z2151,Z5954,Z2151,Z2151⟩,⟨(R u121 Z2942 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z4542,(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨(R u96 Z1581 96),Z5415,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u109 Z2377 109),Z6310,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3331,Z7150,Z3331,Z3331⟩⟩,⟨⟨Z917,(R Z4707 u63 63),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5669 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2636,Z6740,Z2636,Z2636⟩,⟨Z3671,(R Z7349 u46 46),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4121 u86 86),(R (R Z7626 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),(R Z5187 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2026,Z5800,Z2026,Z2026⟩,⟨(R u53 Z2807 53),(R Z6914 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4312 u63 63),Z7821,(R u65 Z424 65)⟩,⟨(R Z1418 u27 27),Z5310,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2222,Z6022,Z2222,Z2222⟩,⟨(R u121 Z2974 121),Z7053,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4582 u106 106),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u96 Z1646 96),Z5539,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2472,Z6422,Z2472,Z2472⟩,⟨Z3452,Z7183,Z3452,Z3452⟩⟩,⟨⟨(R u4 Z986 4),(R Z4730 u63 63),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z5699,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2674,Z6777,Z2674,Z2674⟩,⟨Z3712,(R (R Z7387 u64 64) u128 128),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R (R Z7452 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R (R Z5105 u86 86) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z5734,Z1937,Z1937⟩,⟨Z2710,Z6829,Z2710,Z2710⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4182 u86 86),(R (R Z7722 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5233,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2061,Z5845,Z2061,Z2061⟩,⟨(R Z2881 u64 64),(R (R Z6958 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4417 u63 63),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1479,Z5367,Z1479,Z1479⟩,⟨Z2266,Z6146,Z2266,Z2266⟩,⟨(R (R Z3099 u123 123) u128 128),Z7090,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4658,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1724,Z5570,Z1724,Z1724⟩,⟨(R Z2504 u128 128),(R (R Z6626 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3542,(R Z7262 u47 47),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,(R (R Z7482 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R Z5141 u86 86),Z1134,Z1134⟩,⟨Z1966,(R Z5754 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2740 117),Z6861,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z4246,Z7776,Z334⟩,⟨Z1326,(R Z5267 u63 63),Z1326,Z1326⟩,⟨Z2081,(R Z5861 u63 63),Z2081,Z2081⟩,⟨(R Z2911 u128 128),Z6999,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4510 u63 63),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u14 Z1517 14),Z5399,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u109 Z2323 109),Z6250,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7131,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z875,Z4686,Z875,Z875⟩,⟨Z1796,(R Z5586 u63 63),Z1796,Z1796⟩,⟨Z2601,Z6718,Z2601,Z2601⟩,⟨Z3594,(R Z7303 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3868,Z7541,(R u68 Z161 68)⟩,⟨Z1169,(R Z5172 u86 86),Z1169,Z1169⟩,⟨Z2005,(R Z5780 u106 106),Z2005,Z2005⟩,⟨(R u53 Z2760 53),Z6892,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4289,(R Z7804 u46 46),(R u68 Z372 68)⟩,⟨(R u91 Z1375 91),(R Z5297 u63 63),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2160,Z5970,Z2160,Z2160⟩,⟨Z2946,(R Z7027 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z645 109),(R Z4550 u63 63),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1588 96),(R Z5522 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u109 Z2428 109),(R (R Z6346 u64 64) u128 128),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3341,(R Z7160 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z952 91),Z4713,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1831 4),Z5676,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2646,Z6746,Z2646,Z2646⟩,⟨Z3677,Z7357,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4126 u86 86),Z7647,(R u65 Z206 65)⟩,⟨(R u96 Z1217 96),(R (R Z5192 u63 63) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2030,Z5804,Z2030,Z2030⟩,⟨(R u53 Z2819 53),Z6919,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4381 u106 106),(R (R Z7826 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u91 Z1424 91),Z5329,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2233,Z6038,Z2233,Z2233⟩,⟨(R u121 Z2981 121),Z7063,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4588 u63 63) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5545 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6486,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3458,Z7191,Z3458,Z3458⟩⟩,⟨⟨(R u68 Z999 68),(R Z5061 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z5704 u63 63),Z1871,Z1871⟩,⟨Z2680,Z6783,Z2680,Z2680⟩,⟨Z3718,(R Z7393 u46 46),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3786,(R (R Z7460 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1081,(R Z5111 u86 86),Z1081,Z1081⟩,⟨(R Z1948 u46 46),Z5738,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2716,Z6843,Z2716,Z2716⟩⟩,⟨⟨Z281,(R (R Z4187 u63 63) u86 86),(R Z7737 u46 46),Z281⟩,⟨Z1290,Z5249,Z1290,Z1290⟩,⟨Z2066,(R Z5849 u63 63),Z2066,Z2066⟩,⟨Z2891,(R (R Z6970 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R Z541 u79 79),(R Z4473 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1495 u125 125),(R Z5372 u63 63),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2275,(R Z6158 u47 47),Z2275,Z2275⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7094 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4666,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1735,Z5574,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6650 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3563,(R Z7279 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1146,(R (R Z5147 u63 63) u86 86),Z1146,Z1146⟩,⟨Z1971,(R (R Z5760 u63 63) u106 106),Z1971,Z1971⟩,⟨(R u117 Z2745 117),(R Z6870 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4252 u63 63),(R (R Z7786 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1331,(R Z5274 u106 106),Z1331,Z1331⟩,⟨(R u57 Z2091 57),(R Z5865 u63 63),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2922 57),(R Z7005 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4528,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1527 96),Z5404,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u109 Z2334 109),Z6274,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z7136 u64 64) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z894,(R Z4692 u63 63),Z894,Z894⟩,⟨Z1805,Z5657,Z1805,Z1805⟩,⟨Z2607,(R Z6728 u47 47),Z2607,Z2607⟩,⟨Z3620,(R (R Z7319 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3876,(R Z7574 u46 46),(R u68 Z165 68)⟩,⟨Z1178,(R (R Z5177 u63 63) u86 86),Z1178,Z1178⟩,⟨Z2010,(R (R Z5785 u63 63) u106 106),Z2010,Z2010⟩,⟨(R u117 Z2780 117),Z6899,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4298,(R (R Z7811 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u91 Z1384 91),Z5301,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2198,Z5990,Z2198,Z2198⟩,⟨(R u57 Z2950 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4561 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u91 Z1597 91),Z5527,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2433,Z6366,Z2433,Z2433⟩,⟨Z3355,(R (R Z7167 u46 46) u47 47),Z3355,Z3355⟩⟩,⟨⟨Z966,(R Z4719 u63 63),Z966,Z966⟩,⟨(R u4 Z1837 4),Z5689,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2661 u123 123),(R (R Z6763 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3684,(R Z7367 u47 47),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4144 u86 86),(R (R Z7659 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1235,Z5205,Z1235,Z1235⟩,⟨Z2034,Z5811,Z2034,Z2034⟩,⟨(R u117 Z2835 117),(R Z6928 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u14 Z452 14),Z4394,Z7835,(R u14 Z452 14)⟩,⟨(R u91 Z1429 91),Z5336,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2240 u123 123),Z6074,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z3013 57),Z7071,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4605,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u1 Z1663 1),(R Z5549 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R (R Z6530 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3488,Z7197,Z3488,Z3488⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5072 u63 63) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1893 u45 45),(R Z5708 u106 106),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2694,Z6788,Z2694,Z2694⟩,⟨Z3727,Z7401,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R (R Z7433 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1023,(R Z5081 u86 86),Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R Z5715 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2701,Z6801,Z2701,Z2701⟩⟩,⟨⟨Z228,(R Z4156 u86 86),(R (R Z7677 u64 64) u128 128),Z228⟩,⟨(R u57 Z1254 57),(R Z5225 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2052,(R Z5816 u63 63),Z2052,Z2052⟩,⟨(R u117 Z2846 117),Z6940,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4406,(R (R Z7843 u46 46) u47 47),(R Z487 u78 78)⟩,⟨Z1448,(R Z5353 u106 106),Z1448,Z1448⟩,⟨Z2248,Z6106,Z2248,Z2248⟩,⟨(R Z3075 u64 64),(R Z7079 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4614,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1700 65),Z5555,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,Z6562,Z2491,Z2491⟩,⟨Z3530,(R (R Z7237 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R Z7471 u47 47),(R u65 Z32 65)⟩,⟨Z1093,(R (R Z5128 u86 86) u106 106),Z1093,Z1093⟩,⟨Z1954,(R Z5746 u63 63),Z1954,Z1954⟩,⟨(R u53 Z2728 53),(R Z6852 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z317,Z4200,(R (R Z7747 u64 64) u128 128),Z317⟩,⟨Z1310,Z5255,Z1310,Z1310⟩,⟨Z2072,Z5854,Z2072,Z2072⟩,⟨Z2901,(R (R Z6981 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z555 4),Z4494,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,(R (R Z5381 u63 63) u106 106),Z1500,Z1500⟩,⟨(R Z2289 u106 106),Z6178,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3180 u64 64),(R Z7115 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4673,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z5579,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,Z6682,Z2560,Z2560⟩,⟨Z3582,(R (R Z7287 u46 46) u47 47),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,Z7507,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1156,(R (R Z5153 u86 86) u106 106),Z1156,Z1156⟩,⟨Z1976,(R (R Z5773 u63 63) u106 106),Z1976,Z1976⟩,⟨Z2753,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),Z4270,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1337,Z5281,Z1337,Z1337⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5870 u63 63),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2932 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4537,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1553,Z5412,Z1553,Z1553⟩,⟨(R (R u109 Z2346 109) u125 125),Z6294,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3317,Z7147,Z3317,Z3317⟩⟩,⟨⟨Z914,Z4703,Z914,Z914⟩,⟨Z1816,(R Z5662 u63 63),Z1816,Z1816⟩,⟨Z2623,Z6737,Z2623,Z2623⟩,⟨Z3647,(R (R Z7342 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3910,(R (R Z7596 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1186,(R (R Z5182 u63 63) u86 86),Z1186,Z1186⟩,⟨Z2023,Z5797,Z2023,Z2023⟩,⟨(R u117 Z2787 117),Z6910,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4308,(R (R Z7817 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5307,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2216,Z6010,Z2216,Z2216⟩,⟨(R u57 Z2955 57),Z7047,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4577 u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1640 96),Z5535,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2444,Z6402,Z2444,Z2444⟩,⟨Z3427,Z7173,Z3427,Z3427⟩⟩,⟨⟨(R u4 Z980 4),(R Z4727 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z5695,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,Z6773,Z2669,Z2669⟩,⟨Z3707,(R Z7380 u47 47),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,Z7444,(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R Z5086 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5722,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2706,Z6824,Z2706,Z2706⟩⟩,⟨⟨(R u14 Z243 14),(R Z4171 u86 86),(R (R Z7696 u64 64) u128 128),(R u14 Z243 14)⟩,⟨(R u121 Z1271 121),Z5230,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2058,(R Z5842 u63 63),Z2058,Z2058⟩,⟨Z2859,Z6949,Z2859,Z2859⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4413,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1472,(R Z5362 u63 63),Z1472,Z1472⟩,⟨Z2255,Z6126,Z2255,Z2255⟩,⟨Z3093,Z7086,Z3093,Z3093⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4619 u63 63),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1718,Z5567,Z1718,Z1718⟩,⟨(R Z2501 u128 128),(R Z6590 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3536,(R (R Z7256 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,(R Z7476 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,(R Z5135 u86 86),Z1101,Z1101⟩,⟨Z1962,Z5750,Z1962,Z1962⟩,⟨(R u53 Z2736 53),Z6858,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z330,Z4233,(R (R (R Z7765 u46 46) u64 64) u128 128),Z330⟩,⟨Z1319,Z5262,Z1319,Z1319⟩,⟨Z2078,Z5858,Z2078,Z2078⟩,⟨Z2908,Z6993,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z563 4),Z4506,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u14 Z1508 14),(R Z5389 u63 63),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2293,Z6226,Z2293,Z2293⟩,⟨Z3203,(R Z7124 u46 46),Z3203,Z3203⟩⟩,⟨⟨Z864,Z4681,Z864,Z864⟩,⟨Z1782,(R Z5583 u63 63),Z1782,Z1782⟩,⟨Z2583,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2583,Z2583⟩,⟨Z3589,Z7297,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3862,Z7526,(R u4 Z158 4)⟩,⟨Z1162,(R Z5159 u86 86),Z1162,Z1162⟩,⟨Z2000,(R Z5777 u106 106),Z2000,Z2000⟩,⟨(R u53 Z2757 53),Z6886,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4278,Z7798,(R u68 Z366 68)⟩,⟨(R u91 Z1370 91),Z5294,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2157 u46 46),Z5958,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2943 121),(R Z7023 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4545,(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨(R u96 Z1583 96),(R Z5416 u63 63),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u109 Z2382 109),Z6330,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3333,(R (R Z7151 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R Z938 u27 27),(R Z4708 u63 63),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1825 4),(R Z5670 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2637,Z6742,Z2637,Z2637⟩,⟨Z3672,(R (R Z7352 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4122 u86 86),(R (R Z7632 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R Z1208 u32 32),(R Z5188 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2027,(R Z5801 u63 63),Z2027,Z2027⟩,⟨(R u53 Z2809 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4373,(R Z7823 u46 46),(R u65 Z427 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5311 u63 63),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2224,(R (R Z6026 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z2976 121),Z7057,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z4585 u63 63) u106 106),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u96 Z1649 96),(R Z5541 u63 63),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6438 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3454,(R Z7184 u46 46),Z3454,Z3454⟩⟩,⟨⟨(R u4 Z987 4),(R Z4732 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z5700,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,(R (R Z6778 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3713,(R Z7389 u47 47),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,Z7456,(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R Z5108 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1945 u46 46),Z5735,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2713,(R Z6835 u46 46),Z2713,Z2713⟩⟩,⟨⟨(R Z277 u86 86),(R Z4184 u86 86),(R (R Z7726 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u121 Z1279 121),(R Z5234 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2062,(R Z5846 u63 63),Z2062,Z2062⟩,⟨Z2882,Z6964,Z2882,Z2882⟩⟩,⟨⟨Z523,(R Z4418 u63 63),Z523,Z523⟩,⟨Z1481,Z5369,Z1481,Z1481⟩,⟨Z2267,Z6150,Z2267,Z2267⟩,⟨(R (R Z3100 u123 123) u128 128),(R Z7091 u46 46),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4662,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1726,(R Z5571 u63 63),Z1726,Z1726⟩,⟨(R Z2505 u128 128),(R (R Z6627 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3543,(R (R Z7264 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R (R Z7483 u46 46) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z5142 u86 86),Z1135,Z1135⟩,⟨Z1967,(R Z5757 u106 106),Z1967,Z1967⟩,⟨(R u117 Z2741 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4248,Z7777,(R u4 Z335 4)⟩,⟨Z1327,(R Z5270 u106 106),Z1327,Z1327⟩,⟨Z2082,(R Z5862 u63 63),Z2082,Z2082⟩,⟨(R u57 Z2917 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4512 u63 63),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1518,Z5400,Z1518,Z1518⟩,⟨(R u109 Z2325 109),Z6254,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7132,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z879,(R Z4689 u63 63),Z879,Z879⟩,⟨Z1799,(R Z5653 u106 106),Z1799,Z1799⟩,⟨Z2602,Z6722,Z2602,Z2602⟩,⟨Z3595,(R Z7304 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3873,(R Z7542 u46 46),(R u68 Z162 68)⟩,⟨Z1175,(R Z5174 u86 86),Z1175,Z1175⟩,⟨Z2007,(R (R Z5782 u63 63) u106 106),Z2007,Z2007⟩,⟨(R u53 Z2761 53),Z6896,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4290,(R Z7805 u47 47),(R u68 Z373 68)⟩,⟨(R u91 Z1378 91),Z5298,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2161 u46 46),Z5974,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2947 57),(R Z7028 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4551 u63 63),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1590 91),Z5523,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u109 Z2429 109),Z6350,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3351,(R (R Z7162 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z954 91),Z4714,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1833 4),Z5677,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R (R Z6747 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3679,(R Z7358 u46 46),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4133 u86 86),(R (R Z7651 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u96 Z1226 96),Z5194,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2031,(R Z5806 u63 63),Z2031,Z2031⟩,⟨(R u53 Z2822 53),Z6922,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z436,(R Z4382 u106 106),(R (R (R Z7829 u46 46) u64 64) u128 128),Z436⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5330 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2236 u123 123),Z6042,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z2998 u106 106),(R Z7064 u46 46),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 Z707 15),Z4596,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5546 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6490 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3460,Z7192,Z3460,Z3460⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5063 u86 86) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z5705,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2681,Z6784,Z2681,Z2681⟩,⟨Z3719,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,Z7462,(R u65 Z28 65)⟩,⟨Z1082,(R Z5112 u86 86),Z1082,Z1082⟩,⟨(R Z1949 u46 46),Z5740,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2717,(R Z6844 u46 46),Z2717,Z2717⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4188 u63 63) u86 86),(R Z7738 u47 47),(R u15 Z301 15)⟩,⟨Z1299,Z5251,Z1299,Z1299⟩,⟨Z2067,Z5850,Z2067,Z2067⟩,⟨Z2892,Z6976,Z2892,Z2892⟩⟩,⟨⟨Z546,Z4480,Z546,Z546⟩,⟨(R Z1496 u125 125),(R Z5375 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2276,Z6162,Z2276,Z2276⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7098,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4669 u63 63),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1744,Z5575,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6654,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3564,(R Z7280 u47 47),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,(R (R Z7488 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,(R (R Z5148 u86 86) u106 106),Z1151,Z1151⟩,⟨Z1972,(R Z5769 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2747 117),(R Z6871 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4257,(R Z7787 u46 46),(R u4 Z345 4)⟩,⟨Z1332,(R Z5275 u106 106),Z1332,Z1332⟩,⟨(R u57 Z2093 57),Z5866,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2926 57),(R Z7006 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4529,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1530 96),Z5405,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u109 Z2336 109),(R Z6278 u46 46),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7140,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z899,Z4693,Z899,Z899⟩,⟨Z1808,Z5658,Z1808,Z1808⟩,⟨Z2608,(R (R Z6730 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3633,Z7323,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3877,(R (R Z7577 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1179,(R Z5178 u86 86),Z1179,Z1179⟩,⟨Z2011,(R Z5786 u106 106),Z2011,Z2011⟩,⟨(R u117 Z2781 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z384,Z4301,(R (R Z7812 u46 46) u47 47),Z384⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5302 u63 63),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2210 u47 47),Z5994,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2951 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4563 u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 Z1633 96),Z5528,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2435,Z6370,Z2435,Z2435⟩,⟨Z3357,(R Z7168 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z970,(R Z4720 u63 63),Z970,Z970⟩,⟨(R u4 Z1838 4),Z5690,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2665 u123 123),Z6764,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3686,(R (R Z7369 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4147 u86 86),Z7661,(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),Z5206,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,Z5812,Z2038,Z2038⟩,⟨(R u117 Z2836 117),(R Z6929 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z453 14),Z4396,(R (R Z7836 u64 64) u128 128),(R u14 Z453 14)⟩,⟨(R u96 Z1433 96),Z5337,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2241 u123 123),Z6078,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3052,Z7072,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z713 15),Z4606,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1689 65),(R (R Z5550 u63 63) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z6542,Z2484,Z2484⟩,⟨Z3489,(R Z7198 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5074 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),(R Z5710 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2697,(R Z6789 u46 46),Z2697,Z2697⟩,⟨Z3729,Z7406,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3761,Z7439,(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R Z5082 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5716 u63 63) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2703,(R (R Z6805 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u14 Z236 14),(R Z4165 u86 86),(R Z7678 u46 46),(R u14 Z236 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5226,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2055,Z5838,Z2055,Z2055⟩,⟨(R u117 Z2847 117),(R Z6942 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4408,(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1469,Z5354,Z1469,Z1469⟩,⟨Z2250,Z6110,Z2250,Z2250⟩,⟨Z3076,(R (R Z7081 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z4615,(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨Z1706,Z5556,Z1706,Z1706⟩,⟨Z2493,(R (R Z6566 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3531,(R (R Z7247 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R (R Z7473 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1098,(R Z5129 u86 86),Z1098,Z1098⟩,⟨Z1955,Z5747,Z1955,Z1955⟩,⟨(R u53 Z2729 53),(R Z6853 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z323,Z4206,(R (R Z7758 u64 64) u128 128),Z323⟩,⟨Z1311,(R Z5257 u63 63),Z1311,Z1311⟩,⟨Z2073,Z5855,Z2073,Z2073⟩,⟨Z2904,Z6990,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z557 4),Z4497,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1505,Z5383,Z1505,Z1505⟩,⟨(R Z2290 u106 106),Z6182,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7117 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4674,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),(R Z5580 u63 63),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,(R (R Z6686 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3583,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R Z7508 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1158,(R (R Z5154 u86 86) u106 106),Z1158,Z1158⟩,⟨Z1977,(R Z5774 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2754 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4273 u106 106),(R Z7794 u47 47),(R u4 Z353 4)⟩,⟨Z1338,Z5282,Z1338,Z1338⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5871 u63 63),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2933 121),(R Z7018 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z595,Z4538,Z595,Z595⟩,⟨(R u15 Z1567 15),Z5413,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6302,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3319,(R Z7148 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R Z915 u86 86),(R Z4705 u63 63),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1817,(R Z5663 u106 106),Z1817,Z1817⟩,⟨Z2634,Z6738,Z2634,Z2634⟩,⟨Z3651,Z7343,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3966,(R Z7601 u46 46),(R u68 Z171 68)⟩,⟨Z1189,(R Z5184 u86 86),Z1189,Z1189⟩,⟨Z2024,Z5798,Z2024,Z2024⟩,⟨(R Z2805 u86 86),Z6912,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4309 u63 63),Z7818,(R u65 Z421 65)⟩,⟨Z1394,Z5308,Z1394,Z1394⟩,⟨Z2219,(R Z6014 u46 46),Z2219,Z2219⟩,⟨(R u57 Z2956 57),(R Z7050 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4579 u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1643 96),Z5537,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2452 u79 79),Z6410,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3428,Z7178,Z3428,Z3428⟩⟩,⟨⟨(R u4 Z982 4),(R Z4728 u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R Z5697 u63 63),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,Z6774,Z2671,Z2671⟩,⟨Z3708,Z7383,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z7449 u46 46),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R (R Z5087 u63 63) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨Z2707,(R Z6826 u47 47),Z2707,Z2707⟩⟩,⟨⟨(R u14 Z248 14),(R Z4177 u86 86),(R (R Z7704 u64 64) u128 128),(R u14 Z248 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5231,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2059,Z5843,Z2059,Z2059⟩,⟨Z2878,Z6953,Z2878,Z2878⟩⟩,⟨⟨Z493,Z4414,(R (R (R Z7851 u46 46) u64 64) u128 128),Z493⟩,⟨Z1473,(R Z5363 u106 106),Z1473,Z1473⟩,⟨Z2258,Z6130,Z2258,Z2258⟩,⟨Z3094,Z7087,Z3094,Z3094⟩⟩,⟨⟨Z758,(R Z4620 u63 63),Z758,Z758⟩,⟨Z1720,Z5568,Z1720,Z1720⟩,⟨Z2502,Z6594,Z2502,Z2502⟩,⟨Z3539,Z7260,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,(R (R Z7478 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1102,(R (R Z5137 u63 63) u86 86),Z1102,Z1102⟩,⟨Z1964,(R Z5751 u63 63),Z1964,Z1964⟩,⟨(R u117 Z2737 117),(R Z6859 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4237,(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z332 u79 79)⟩,⟨Z1320,Z5264,Z1320,Z1320⟩,⟨Z2079,(R Z5859 u63 63),Z2079,Z2079⟩,⟨(R Z2909 u128 128),(R Z6997 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4508,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1509,Z5397,Z1509,Z1509⟩,⟨(R Z2294 u106 106),Z6234,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3204,(R (R Z7127 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z869,Z4683,Z869,Z869⟩,⟨Z1787,Z5584,Z1787,Z1787⟩,⟨Z2585,(R (R Z6710 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3591,Z7298,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3863,(R (R Z7530 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1163,(R Z5161 u86 86),Z1163,Z1163⟩,⟨(R Z2001 u47 47),(R (R Z5778 u63 63) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2758 53),Z6887,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4285,(R Z7800 u47 47),(R u68 Z367 68)⟩,⟨(R u91 Z1372 91),Z5295,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2158 u46 46),Z5962,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2944 121),(R Z7024 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4548,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5417 u63 63),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2388,(R Z6334 u46 46),Z2388,Z2388⟩,⟨Z3337,(R Z7154 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z945 91),Z4710,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1827 4),(R (R Z5671 u63 63) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,(R Z6744 u46 46),Z2639,Z2639⟩,⟨Z3674,Z7353,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4124 u86 86),(R Z7639 u46 46),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R (R Z5189 u63 63) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2028,Z5802,Z2028,Z2028⟩,⟨(R u53 Z2810 53),Z6917,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4376,(R Z7824 u47 47),(R u65 Z428 65)⟩,⟨(R Z1420 u32 32),(R Z5312 u63 63),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2228,Z6030,Z2228,Z2228⟩,⟨(R u121 Z2977 121),Z7058,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z4586 u63 63) u106 106),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u96 Z1653 96),(R Z5542 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6442,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3455,(R Z7185 u47 47),Z3455,Z3455⟩⟩,⟨⟨(R u4 Z989 4),(R Z5057 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R Z5701 u63 63),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z6779,Z2677,Z2677⟩,⟨Z3715,(R (R Z7391 u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R Z7457 u46 46),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),(R Z5109 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1946 u46 46),Z5736,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2714,(R (R Z6838 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4185 u63 63) u86 86),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1280 121),Z5247,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2064,Z5847,Z2064,Z2064⟩,⟨(R Z2883 u64 64),(R Z6967 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4420 u63 63),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1485,Z5370,Z1485,Z1485⟩,⟨Z2273,(R Z6153 u46 46),Z2273,Z2273⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z7092 u47 47),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z773 14),Z4664,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1729,Z5572,Z1729,Z1729⟩,⟨(R Z2506 u128 128),Z6634,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3547,(R Z7274 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3831,(R Z7484 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R Z5145 u86 86),Z1137,Z1137⟩,⟨Z1968,(R Z5758 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R Z6865 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4249 u63 63),(R Z7779 u47 47),(R u4 Z339 4)⟩,⟨Z1328,(R Z5271 u106 106),Z1328,Z1328⟩,⟨Z2083,Z5863,Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z7001,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4513 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u14 Z1519 14),Z5401,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u109 Z2328 109),Z6266,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7133 u46 46),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z882,(R Z4690 u63 63),Z882,Z882⟩,⟨Z1802,Z5654,Z1802,Z1802⟩,⟨Z2604,Z6726,Z2604,Z2604⟩,⟨Z3596,(R (R Z7306 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3874,(R (R Z7556 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1176,(R Z5175 u86 86),Z1176,Z1176⟩,⟨Z2008,(R Z5783 u106 106),Z2008,Z2008⟩,⟨(R u53 Z2762 53),(R Z6897 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4291,(R (R Z7807 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u91 Z1379 91),Z5299,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2162 u46 46),Z5978,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2948 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4552 u63 63),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u91 Z1592 91),Z5525,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u109 Z2430 109),Z6358,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3352,(R Z7163 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z958 91),(R Z4717 u63 63),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1834 4),Z5678,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z6748,Z2658,Z2658⟩,⟨Z3680,(R (R Z7361 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4134 u86 86),(R Z7656 u46 46),(R u65 Z208 65)⟩,⟨(R u96 Z1228 96),Z5197,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2032,Z5808,Z2032,Z2032⟩,⟨(R u117 Z2833 117),Z6923,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,Z4388,(R (R (R Z7831 u47 47) u64 64) u128 128),Z440⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5333,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2238 u123 123),Z6050,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z3001 57),Z7066,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4597,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5547 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6494,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3462,Z7193,Z3462,Z3462⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5067 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1883 53),(R Z5706 u63 63),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2683,Z6785,Z2683,Z2683⟩,⟨Z3721,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3789,Z7463,(R u65 Z29 65)⟩,⟨Z1087,(R Z5113 u86 86),Z1087,Z1087⟩,⟨(R Z1950 u46 46),(R Z5742 u63 63),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2718,(R Z6845 u47 47),Z2718,Z2718⟩⟩,⟨⟨Z304,Z4190,(R (R Z7740 u64 64) u128 128),Z304⟩,⟨Z1300,Z5252,Z1300,Z1300⟩,⟨Z2068,(R Z5851 u63 63),Z2068,Z2068⟩,⟨Z2895,(R Z6978 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z548 4),Z4489,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1497 u125 125),(R Z5377 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2278,(R (R Z6166 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7108,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4670 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,(R Z5576 u63 63),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6666,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3566,(R (R Z7282 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,Z7491,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1152,(R (R Z5150 u86 86) u106 106),Z1152,Z1152⟩,⟨Z1973,(R Z5770 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2748 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4258,(R Z7788 u47 47),(R u4 Z346 4)⟩,⟨Z1334,(R (R Z5276 u63 63) u106 106),Z1334,Z1334⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5867 u63 63),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2927 57),Z7007,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4530,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,(R Z5407 u63 63),Z1533,Z1533⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6282 u47 47),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z7141 u46 46),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z905,Z4697,Z905,Z905⟩,⟨Z1813,Z5659,Z1813,Z1813⟩,⟨Z2609,Z6732,Z2609,Z2609⟩,⟨Z3641,Z7338,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3878,Z7583,(R u68 Z167 68)⟩,⟨Z1180,(R Z5179 u86 86),Z1180,Z1180⟩,⟨Z2012,(R (R Z5787 u63 63) u106 106),Z2012,Z2012⟩,⟨(R u117 Z2782 117),Z6901,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4302,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5303,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2212 u47 47),Z6002,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2952 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4565 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1634 96),Z5529,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u109 Z2438 109),(R Z6390 u47 47),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3359,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z973 4),Z4721,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R Z5692 u63 63),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z6766,Z2666,Z2666⟩,⟨Z3691,(R Z7373 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4149 u86 86) u106 106),Z7662,(R u65 Z218 65)⟩,⟨(R u57 Z1244 57),(R Z5207 u63 63),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2044,(R Z5813 u63 63),Z2044,Z2044⟩,⟨(R u117 Z2843 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z459 14),Z4397,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u14 Z459 14)⟩,⟨(R u96 Z1438 96),Z5338,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,(R Z6090 u47 47),Z2242,Z2242⟩,⟨Z3072,Z7073,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z716 15),Z4608,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1692 65),Z5552,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z6546,Z2485,Z2485⟩,⟨Z3495,(R Z7199 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5076 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R Z5712 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2698,(R Z6790 u47 47),Z2698,Z2698⟩,⟨Z3730,Z7428,Z3730,Z3730⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32171 ok32171)
