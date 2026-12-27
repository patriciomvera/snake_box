import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s29995 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 131948911968261) (lf 155659) (lf 155659)) (node (lf 3288686631) (lf 9150666042126304673878) (lf 3288686631) (lf 3288686631)) (node (lf 14564384969) (lf 11007016996) (lf 14564384969) (lf 14564384969)) (lf 136905775456473)) (node (node (lf 3020038157) (lf 1080990363466727526) (lf 3020038157) (lf 3020038157)) (node (lf 1515577) (lf 1022399588717477908) (lf 1515577) (lf 1515577)) (node (lf 1859779) (lf 999881586956828694) (lf 1859779) (lf 1859779)) (lf 3227925)) (node (node (lf 10268893333) (lf 9298185928430976794668) (lf 10268893333) (lf 10268893333)) (node (lf 109964384813188) (lf 1022431476434206768) (lf 109964384813188) (lf 109964384813188)) (node (lf 9150666052578913616040) (lf 101166076067876) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457359)) (node (node (lf 8412526040113556504708) (lf 1080981565829988406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16174948497) (lf 81373255860236) (lf 16174948497) (lf 16174948497)) (node (lf 974931) (lf 122059750096976) (lf 974931) (lf 974931)) (lf 3187075))) (node (node (node (lf 1597603) (lf 1035930177937129530) (lf 1597603) (lf 1597603)) (node (lf 16174686377) (lf 9298239996915272777818) (lf 16174686377) (lf 16174686377)) (node (lf 122610245066907) (lf 936856484162699332) (lf 122610245066907) (lf 122610245066907)) (lf 1007675)) (node (node (lf 5436219409) (lf 1135043454465704056) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550600218) (lf 1022425977131155478) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074085041039229092) (lf 108861718052886) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173)) (node (node (lf 981886983751221386) (lf 1135006070465806388) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1035945575395639430) (lf 124809065988156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1663147) (lf 7231979452087373643814) (lf 1663147) (lf 1663147)) (lf 3359067)) (node (node (lf 7046766631) (lf 1135033558256894006) (lf 7046766631) (lf 7046766631)) (node (lf 5973368853) (lf 107761535320076) (lf 5973368853) (lf 5973368853)) (lf 2056371) (lf 9060139013))) (node (node (node (lf 1368199) (lf 1080981567373705302) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 9372063008604333998182) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 675621310113693716) (lf 1826911) (lf 1826911)) (lf 1139548161054703836)) (node (node (lf 12013723795) (lf 9371756731943835041836) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656064114732) (lf 124805710135328) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9076843046387410583718) (lf 8191210137324945391642) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375413)) (node (node (lf 6375858209) (lf 9371909858729212428340) (lf 6375858209) (lf 6375858209)) (node (lf 14027399365) (lf 1022438074980466758) (lf 14027399365) (lf 14027399365)) (node (lf 16980484325) (lf 108863999754296) (lf 16980484325) (lf 16980484325)) (lf 3424615)) (node (node (lf 15637881001) (lf 8486484160886587736122) (lf 15637881001) (lf 15637881001)) (node (lf 48934106488855) (lf 882787999866716182) (lf 48934106488855) (lf 48934106488855)) (lf 16980582645) (lf 1135001673023848492))) (node (node (node (lf 1646745) (lf 1144034161180262490) (lf 1646745) (lf 1646745)) (node (lf 134702591025317) (lf 82472902352918) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967087321) (lf 990873288056471572) (lf 14967087321) (lf 14967087321)) (lf 3293443)) (node (node (lf 84023517546404981246148614) (lf 9371783753541599313964) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12752191664) (lf 1044959919126413348) (lf 12752191664) (lf 12752191664)) (node (lf 136905372803303) (lf 13153894432) (lf 136905372803303) (lf 136905372803303)) (lf 3440955)) (node (node (lf 12013854883) (lf 9150666023434607001652) (lf 12013854883) (lf 12013854883)) (node (lf 1495254455284170764) (lf 14764761180) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 132507191877809) (lf 122058542137406) (lf 132507191877809) (lf 132507191877809)) (lf 3482023)) (node (node (lf 26941055082509) (lf 9372026955618059157562) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211661586583) (lf 990876589947060250) (lf 118211661586583) (lf 118211661586583)) (lf 7986798647) (lf 1080962875541815348)))) (node (node (node (node (lf 1204357) (lf 136348368306230) (lf 1204357) (lf 1204357)) (node (lf 166030416937002) (lf 9372062999808240975958) (lf 166030416937002) (lf 166030416937002)) (node (lf 16711885001) (lf 12349194296) (lf 16711885001) (lf 16711885001)) (lf 136905641107641)) (node (node (lf 774698310208405636) (lf 1135033558995271782) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11511025036863824265240) (lf 124804502355988) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 57731139018789) (lf 90170020102166) (lf 57731139018789) (lf 57731139018789)) (lf 3162391)) (node (node (lf 14563877013) (lf 9150666019036560490540) (lf 14563877013) (lf 14563877013)) (node (lf 1630279) (lf 15235153968) (lf 1630279) (lf 1630279)) (node (lf 1630370142565974058) (lf 8117450188125295378468) (lf 1630370142565974058) (lf 1630370142565974058)) (lf 3424597)) (node (node (lf 56628540153895) (lf 1026940568519524406) (lf 56628540153895) (lf 56628540153895)) (node (lf 745555) (lf 738667308729532428) (lf 745555) (lf 745555)) (node (lf 679987) (lf 122060555403356) (lf 679987) (lf 679987)) (lf 3416479))) (node (node (node (lf 172037) (lf 1116994971095728186) (lf 172037) (lf 172037)) (node (lf 3691421747) (lf 9372081016405773746266) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029609626) (lf 972886380693356614) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056379)) (node (node (lf 11879456909) (lf 1144050653250650119) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 1022439171270885398) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 120956346138646) (lf 1892455) (lf 1892455)) (lf 3375405)) (node (node (lf 14832279693) (lf 8412553066105004310580) (lf 14832279693) (lf 14832279693)) (node (lf 5973286983) (lf 2056252) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 122056931524646) (lf 8389533805) (lf 8389533805)) (lf 3490139)) (node (node (lf 3825606697) (lf 1144046255204073526) (lf 3825606697) (lf 3825606697)) (node (lf 6241853461) (lf 127552744914956) (lf 6241853461) (lf 6241853461)) (lf 9224480056518695862450) (lf 94566925910060))) (node (node (node (lf 1187975) (lf 1144031962157006934) (lf 1187975) (lf 1187975)) (node (lf 29140480991253) (lf 9372081028500401651824) (lf 29140480991253) (lf 29140480991253)) (node (lf 8523604059) (lf 828743699054985236) (lf 8523604059) (lf 8523604059)) (lf 14093884496544902398014)) (node (node (lf 7748434236364146507923) (lf 1026915279751790636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 124808529051680) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755045) (lf 120956614574106) (lf 66527500755045) (lf 66527500755045)) (lf 3359031)) (node (node (lf 6375858199) (lf 9150566944242804670516) (lf 6375858199) (lf 6375858199)) (node (lf 15638077641) (lf 16845946950) (lf 15638077641) (lf 15638077641)) (node (lf 16175194343) (lf 999903577189630012) (lf 16175194343) (lf 16175194343)) (lf 3309929)) (node (node (lf 352291) (lf 9371927876426256826426) (lf 352291) (lf 352291)) (node (lf 103367511405016791359471638) (lf 990874390923804694) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16980549813) (lf 1144008872412823596))) (node (node (node (lf 1812045835) (lf 1080989262411497479) (lf 1812045835) (lf 1812045835)) (node (lf 1098979476296319140) (lf 15234875424) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122060556402896) (lf 107762072190996) (lf 122060556402896) (lf 122060556402896)) (lf 3547567)) (node (node (lf 117657945956486) (lf 9150548925446248644652) (lf 117657945956486) (lf 117657945956486)) (node (lf 1507504) (lf 1022418281623388198) (lf 1507504) (lf 1507504)) (node (lf 136905372803301) (lf 14764703776) (lf 136905372803301) (lf 136905372803301)) (lf 3195197)) (node (node (lf 55528894341157) (lf 9372062981116543303732) (lf 55528894341157) (lf 55528894341157)) (node (lf 183624750727238) (lf 15570108515) (lf 183624750727238) (lf 183624750727238)) (node (lf 132506789224625) (lf 114362363281476) (lf 132506789224625) (lf 132506789224625)) (lf 3391859)) (node (node (lf 90673421238057828838834188) (lf 8412697199984778100822) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 135804116066455) (lf 101164599672864) (lf 135804116066455) (lf 135804116066455)) (lf 16712130775) (lf 1135006071070359604)))) (node (node (node (node (lf 1204359) (lf 139646432886789) (lf 1204359) (lf 1204359)) (node (lf 3288702993) (lf 9150612001129799385178) (lf 3288702993) (lf 3288702993)) (node (lf 12765696389844770185298) (lf 120955809267772) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 1121531563521802424)) (node (node (lf 9664848006) (lf 1117024658043895920) (lf 9664848006) (lf 9664848006)) (node (lf 12416622745) (lf 1022435872601735188) (lf 12416622745) (lf 12416622745)) (node (lf 134706081112293) (lf 101165136543766) (lf 134706081112293) (lf 134706081112293)) (lf 3490079)) (node (node (lf 6107127827) (lf 9372080991117006307372) (lf 6107127827) (lf 6107127827)) (node (lf 6912925767) (lf 1044959920468590648) (lf 6912925767) (lf 6912925767)) (node (lf 1941707) (lf 6789194543922755797030) (lf 1941707) (lf 1941707)) (lf 3408215)) (node (node (lf 1035920284480454790) (lf 1135026961187029046) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698602707) (lf 747674507984289804) (lf 14698602707) (lf 14698602707)) (lf 2007267) (lf 3539325))) (node (node (node (lf 1220741) (lf 981902375437156438) (lf 1220741) (lf 1220741)) (node (lf 3691405331) (lf 9372026978707803340900) (lf 3691405331) (lf 3691405331)) (node (lf 761947) (lf 990910674807521368) (lf 761947) (lf 761947)) (lf 14020088513050675216444)) (node (node (lf 1543675923) (lf 1144052852877934716) (lf 1543675923) (lf 1543675923)) (node (lf 1126002723126591642) (lf 16845553686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13208400238163494748198) (lf 855768595756744730) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359023)) (node (node (lf 14765211788) (lf 9297996781644673400884) (lf 14765211788) (lf 14765211788)) (node (lf 7047028805) (lf 16845881406) (lf 7047028805) (lf 7047028805)) (node (lf 893029) (lf 11811651632) (lf 893029) (lf 893029)) (lf 3375461)) (node (node (lf 11879653543) (lf 8043744288718243676218) (lf 11879653543) (lf 11879653543)) (node (lf 12544308438262711205908) (lf 936830095883632660) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 991349) (lf 837764092583575559))) (node (node (node (lf 1187973) (lf 1080983766262743130) (lf 1187973) (lf 1187973)) (node (lf 33538661720085) (lf 1022407284762116108) (lf 33538661720085) (lf 33538661720085)) (node (lf 778327) (lf 90169885884436) (lf 778327) (lf 778327)) (lf 140203773386943)) (node (node (lf 12147957909) (lf 1135001672419295276) (lf 12147957909) (lf 12147957909)) (node (lf 516151) (lf 1859616) (lf 516151) (lf 516151)) (node (lf 62129454227497) (lf 11006148640) (lf 62129454227497) (lf 62129454227497)) (lf 3506487)) (node (node (lf 1335331) (lf 8855464075059188760628) (lf 1335331) (lf 1335331)) (node (lf 14698504331) (lf 15235416144) (lf 14698504331) (lf 14698504331)) (node (lf 1974385) (lf 13288128572) (lf 1974385) (lf 1974385)) (lf 3457387)) (node (node (lf 12550774955) (lf 9298185936127558189114) (lf 12550774955) (lf 12550774955)) (node (lf 122610110881991) (lf 84671925059610) (lf 122610110881991) (lf 122610110881991)) (lf 8523817079) (lf 963869285229969460))) (node (node (node (lf 11476770955) (lf 1117018060974129252) (lf 11476770955) (lf 11476770955)) (node (lf 1098979476296204436) (lf 104463134908478) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14899937488) (lf 693636808134836246) (lf 14899937488) (lf 14899937488)) (lf 3227913)) (node (node (lf 3825410071) (lf 8486484153190006341676) (lf 3825410071) (lf 3825410071)) (node (lf 14161584323) (lf 891803993939427366) (lf 14161584323) (lf 14161584323)) (node (lf 136904835899561) (lf 747687702123823140) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)) (node (node (lf 125905692565667) (lf 1026922976333217846) (lf 125905692565667) (lf 125905692565667)) (node (lf 22415130694) (lf 747675612864626700) (lf 22415130694) (lf 22415130694)) (node (lf 1085498367919390896) (lf 127556503011396) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3539315)) (node (node (lf 130304007577765) (lf 9298140915524447191126) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076770979996205891734) (lf 118756785979424) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1144050661371723990) (lf 1144013270459334708)))) (node (node (node (node (lf 1335435) (lf 981886982274367546) (lf 1335435) (lf 1335435)) (node (lf 11879686313) (lf 9150621008329054142554) (lf 11879686313) (lf 11879686313)) (node (lf 12765696389844703002650) (lf 990896381156360254) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 2056315)) (node (node (lf 3288473613) (lf 1144046255673950320) (lf 3288473613) (lf 3288473613)) (node (lf 1116994424494424216) (lf 124804636344342) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 134705812644005) (lf 104463671476246) (lf 134705812644005) (lf 134705812644005)) (lf 3244321)) (node (node (lf 14698111123) (lf 1026919677798301748) (lf 14698111123) (lf 14698111123)) (node (lf 963880284776317062) (lf 124807320944700) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958091) (lf 101166210285606) (lf 1958091) (lf 1958091)) (lf 3539287)) (node (node (lf 1384489) (lf 1117018059967332406) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 96766418878476) (lf 14698569875) (lf 14698569875)) (lf 2023651) (lf 3441023))) (node (node (node (lf 319495) (lf 1035945570965700694) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 9150666050922397696102) (lf 12148170915) (lf 12148170915)) (node (lf 16980353243) (lf 14765113436) (lf 16980353243) (lf 16980353243)) (lf 1139548161054703836)) (node (node (lf 10403094675) (lf 8043591158634331406380) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860077) (lf 1044959918455324698) (lf 68723570860077) (lf 68723570860077)) (node (lf 135805189808295) (lf 91269800181786) (lf 135805189808295) (lf 135805189808295)) (lf 3506479)) (node (node (lf 4228128795) (lf 8486466143189543338036) (lf 4228128795) (lf 4228128795)) (node (lf 13490512069) (lf 13154345028) (lf 13490512069) (lf 13490512069)) (node (lf 892973) (lf 120958090969136) (lf 892973) (lf 892973)) (lf 3506533)) (node (node (lf 12416524453) (lf 9150548933142830039098) (lf 12416524453) (lf 12416524453)) (node (lf 48934106587207) (lf 747680011045355542) (lf 48934106587207) (lf 48934106587207)) (lf 8389566517) (lf 1035922481221517356))) (node (node (node (lf 1253521) (lf 1135026961925505114) (lf 1253521) (lf 1253521)) (node (lf 101716973740197) (lf 1130511268005314572) (lf 101716973740197) (lf 101716973740197)) (node (lf 17114587355) (lf 96766955749396) (lf 17114587355) (lf 17114587355)) (lf 1148555359906676926)) (node (node (lf 5838675991) (lf 8412553061706957799468) (lf 5838675991) (lf 5838675991)) (node (lf 17114325179) (lf 124805576097828) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642281) (lf 104457765879840) (lf 66528037642281) (lf 66528037642281)) (lf 3277113)) (node (node (lf 11208532131) (lf 8855473082258443518004) (lf 11208532131) (lf 11208532131)) (node (lf 7315628113) (lf 14496325720) (lf 7315628113) (lf 7315628113)) (node (lf 13577312604388730732592) (lf 14764703804) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3375473)) (node (node (lf 1417261) (lf 9298194943326812946490) (lf 1417261) (lf 1417261)) (node (lf 119311441649815) (lf 882790198889971738) (lf 119311441649815) (lf 119311441649815)) (lf 8523800679) (lf 1026919677798285319))) (node (node (node (lf 13624270987) (lf 1144039658604183652) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 138003608617054) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 811075) (lf 84672461881366) (lf 811075) (lf 811075)) (lf 3244301)) (node (node (lf 5972893717) (lf 9371927868729675431980) (lf 5972893717) (lf 5972893717)) (node (lf 8338874188302428700867) (lf 1044959919260631078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150666052579048063144) (lf 8560081973902582349860) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457357)) (node (node (lf 125906229502117) (lf 1135009369000722486) (lf 125906229502117) (lf 125906229502117)) (node (lf 663569) (lf 999877191997833228) (lf 663569) (lf 663569)) (node (lf 958563) (lf 127556637229126) (lf 958563) (lf 958563)) (lf 3424633)) (node (node (lf 8707655931444491223180) (lf 9298185951520720978006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8120901719) (lf 1163296) (lf 8120901719) (lf 8120901719)) (lf 13872496543863466164312) (lf 119855827861558))))) (node (node (node (node (node (lf 286731) (lf 131950321729590) (lf 286731) (lf 286731)) (node (lf 4228259879) (lf 9298239994716249522262) (lf 4228259879) (lf 4228259879)) (node (lf 16711885015) (lf 11141234726) (lf 16711885015) (lf 16711885015)) (lf 136905775325369)) (node (node (lf 9887652990688889487364) (lf 1117019160351539302) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524279136309) (lf 124804502126612) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859747) (lf 1044917583901622294) (lf 1859747) (lf 1859747)) (lf 3277077)) (node (node (lf 12416393367) (lf 9371972904725949218860) (lf 12416393367) (lf 12416393367)) (node (lf 1026930679425286276) (lf 990888681689284656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893027) (lf 855774093315112996) (lf 893027) (lf 893027)) (lf 3490127)) (node (node (lf 8412526040113757855876) (lf 1117010363385823286) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 131955422724240) (lf 82472767504396) (lf 131955422724240) (lf 131955422724240)) (node (lf 974899) (lf 120960775323736) (lf 974899) (lf 974899)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 1080966172666970117) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174686353) (lf 9372026973210245202010) (lf 16174686353) (lf 16174686353)) (node (lf 122610245001371) (lf 990899679691243588) (lf 122610245001371) (lf 122610245001371)) (lf 2072827)) (node (node (lf 9731956877) (lf 1135043453861691399) (lf 9731956877) (lf 9731956877)) (node (lf 94905178115550791936065562) (lf 1022435872735952918) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8707908163813707907236) (lf 114359276273686) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227941)) (node (node (lf 10403094669) (lf 1144013269854765108) (lf 10403094669) (lf 10403094669)) (node (lf 1646665) (lf 127558583386172) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 104464745218086) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391835)) (node (node (lf 3288670245) (lf 1144040757645852726) (lf 3288670245) (lf 3288670245)) (node (lf 6241804357) (lf 114358605185036) (lf 6241804357) (lf 6241804357)) (lf 1859795) (lf 8925921287))) (node (node (node (lf 1630343) (lf 1135024762768031830) (lf 1630343) (lf 1630343)) (node (lf 31339638579237) (lf 9372081023002843512934) (lf 31339638579237) (lf 31339638579237)) (node (lf 6376087639) (lf 6789077440436839301140) (lf 6376087639) (lf 6376087639)) (lf 2089087)) (node (node (lf 14161207443) (lf 837764092583657516) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 124806381305888) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 104463939911706) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565)) (node (node (lf 4228079639) (lf 8412697181293080428596) (lf 4228079639) (lf 4228079639)) (node (lf 14564270277) (lf 1022439174492110918) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 120958627840056) (lf 15906676909) (lf 15906676909)) (lf 3457383)) (node (node (lf 1400875) (lf 8855419042361449857082) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 891795199121473558) (lf 52232641372183) (lf 52232641372183)) (lf 16712114405) (lf 1144008871808172037))) (node (node (node (lf 1646761) (lf 1035953267547095140) (lf 1646761) (lf 1646761)) (node (lf 134702591025301) (lf 124804637245462) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967087313) (lf 9932603412) (lf 14967087313) (lf 14967087313)) (lf 3416479)) (node (node (lf 83573018345606) (lf 8043744281021662281772) (lf 83573018345606) (lf 83573018345606)) (node (lf 1556664) (lf 15235055652) (lf 1556664) (lf 1556664)) (node (lf 132506789404873) (lf 13288128544) (lf 132506789404873) (lf 132506789404873)) (lf 3473723)) (node (node (lf 8338730055520019054755) (lf 9298239976024551850036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495254456089575436) (lf 15235514460) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 132507057856721) (lf 8117459212916736180292) (lf 132507057856721) (lf 132507057856721)) (lf 3506545)) (node (node (lf 33538393350157) (lf 9298276008120105762874) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804653068487) (lf 999883789201817626) (lf 135804653068487) (lf 135804653068487)) (lf 7986667575) (lf 1116991672560844852)))) (node (node (node (node (lf 1335429) (lf 136348502523958) (lf 1335429) (lf 1335429)) (node (lf 166030416936998) (lf 9372081014206750490710) (lf 166030416936998) (lf 166030416936998)) (node (lf 16711884953) (lf 104463134605372) (lf 16711884953) (lf 16711884953)) (lf 136904835801273)) (node (node (lf 79174434898054) (lf 1144040758115811430) (lf 79174434898054) (lf 79174434898054)) (node (lf 11511308765289750265880) (lf 1130511268542185492) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 107598678076773038304280644) (lf 7010510428015306260502) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211543)) (node (node (lf 14564139161) (lf 9372026947921477763116) (lf 14564139161) (lf 14564139161)) (node (lf 5839069255) (lf 124806918275128) (lf 5839069255) (lf 5839069255)) (node (lf 1958125) (lf 107763145932836) (lf 1958125) (lf 1958125)) (lf 3473749)) (node (node (lf 6912663591) (lf 1035947767908483126) (lf 6912663591) (lf 6912663591)) (node (lf 680003) (lf 7231862344203410636812) (lf 680003) (lf 680003)) (node (lf 111830139851395718072385586) (lf 127558113624156) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3441021))) (node (node (node (lf 303109) (lf 1135009369605242938) (lf 303109) (lf 303109)) (node (lf 3959857203) (lf 9298194966416557129828) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 999907978457628742) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2072701)) (node (node (lf 14026940557) (lf 1144050653854679160) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998078634) (lf 1044959918186889238) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57731273252903) (lf 8560289131788860375062) (lf 57731273252903) (lf 57731273252903)) (lf 3440941)) (node (node (lf 10335977612) (lf 8486340042399976734772) (lf 10335977612) (lf 10335977612)) (node (lf 7047028807) (lf 936853182742134846) (lf 7047028807) (lf 7047028807)) (node (lf 925805) (lf 127554489745446) (lf 925805) (lf 925805)) (lf 3539291)) (node (node (lf 7046832169) (lf 1135043453861691446) (lf 7046832169) (lf 7046832169)) (node (lf 5973254165) (lf 81373390176276) (lf 5973254165) (lf 5973254165)) (lf 2007157) (lf 94561624227847))) (node (node (node (lf 1253511) (lf 1026940570868416602) (lf 1253511) (lf 1253511)) (node (lf 33538930286629) (lf 9372081032898448162936) (lf 33538930286629) (lf 33538930286629)) (node (lf 778331) (lf 972858889278324756) (lf 778331) (lf 778331)) (lf 1720444884831944766)) (node (node (lf 1220629) (lf 1035922479140749356) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 124809065988128) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 8560289133987883630618) (lf 66528037642343) (lf 66528037642343)) (lf 3408183)) (node (node (lf 1288081174635479066) (lf 9298140896832749518900) (lf 1288081174635479066) (lf 1288081174635479066)) (node (lf 15638143177) (lf 1022435876628267088) (lf 15638143177) (lf 15638143177)) (node (lf 17114734831) (lf 972885277557686332) (lf 17114734831) (lf 17114734831)) (lf 3359083)) (node (node (lf 483371) (lf 8486529196882861523002) (lf 483371) (lf 483371)) (node (lf 103367511432038389123694614) (lf 999881590178562070) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16443547829) (lf 98964972421172))) (node (node (node (lf 2885787659) (lf 1080989263955099748) (lf 2885787659) (lf 2885787659)) (node (lf 1098979476296319124) (lf 91268995375142) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122060556402896) (lf 114359142055956) (lf 122060556402896) (lf 122060556402896)) (lf 3383707)) (node (node (lf 117657878806662) (lf 9298122878036193493036) (lf 117657878806662) (lf 117657878806662)) (node (lf 1597507) (lf 124805710315558) (lf 1597507) (lf 1597507)) (node (lf 132506789388489) (lf 1044957166320730144) (lf 132506789388489) (lf 132506789388489)) (lf 3244349)) (node (node (lf 88253503491431971867082756) (lf 9372080995515052818484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 22415016006) (lf 15571116136) (lf 22415016006) (lf 22415016006)) (node (lf 1085498367919587536) (lf 8560262135479863541828) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3424627)) (node (node (lf 97318390292645) (lf 8486484176279750525014) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571270) (lf 104463134605344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114783975) (lf 1144013269854748677)))) (node (node (node (node (lf 1335431) (lf 139646903238710) (lf 1335431) (lf 1335431)) (node (lf 7583703085) (lf 9298185953719744233562) (lf 7583703085) (lf 7583703085)) (node (lf 104576584825608357357961242) (lf 1163324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9187586568371679461560)) (node (node (lf 9597698182) (lf 1135039056419192944) (lf 9597698182) (lf 9597698182)) (node (lf 16711622837) (lf 1022439171136667668) (lf 16711622837) (lf 16711622837)) (node (lf 130307766132933) (lf 10066821142) (lf 130307766132933) (lf 130307766132933)) (lf 3522847)) (node (node (lf 6107127819) (lf 837768490630168628) (lf 6107127819) (lf 6107127819)) (node (lf 98531217821732469624815622) (lf 12348842040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 8560081975002093977638) (lf 1941675) (lf 1941675)) (lf 3424599)) (node (node (lf 1035920284480454790) (lf 1144034160575987766) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430134467) (lf 7010510422517748121612) (lf 14430134467) (lf 14430134467)) (lf 2007251) (lf 3359103))) (node (node (node (lf 1351813) (lf 981902375571374166) (lf 1351813) (lf 1351813)) (node (lf 3959840803) (lf 9298276031209849946212) (lf 3959840803) (lf 3959840803)) (node (lf 8389369947) (lf 999917874062278744) (lf 8389369947) (lf 8389369947)) (lf 14020088513050138345532)) (node (node (lf 1812111379) (lf 810742494550982700) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 124804904779802) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407277777095) (lf 999883785980084250) (lf 131407277777095) (lf 131407277777095)) (lf 3408175)) (node (node (lf 120956615032972) (lf 9371783757939645825076) (lf 120956615032972) (lf 120956615032972)) (node (lf 5973352521) (lf 1022431477776384068) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 107763951239216) (lf 7315693613) (lf 7315693613)) (lf 3391845)) (node (node (lf 12416524455) (lf 8412679170193105797178) (lf 12416524455) (lf 12416524455)) (node (lf 12544308438262308438036) (lf 990873291412176916) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 8121131061) (lf 963864884028997639))) (node (node (node (lf 1253509) (lf 1117012562409111557) (lf 1253509) (lf 1253509)) (node (lf 93091568025198314593337380) (lf 1022408384273760268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8523604055) (lf 747678906030800916) (lf 8523604055) (lf 8523604055)) (lf 1148555360443678942)) (node (node (lf 810731505810817156) (lf 1144008871808253996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341879) (lf 1022408385884373028) (lf 8523341879) (lf 8523341879)) (node (lf 66527500738633) (lf 11140382752) (lf 66527500738633) (lf 66527500738633)) (lf 3522871)) (node (node (lf 2617548835) (lf 9150611980239078457396) (lf 2617548835) (lf 2617548835)) (node (lf 119860392116362) (lf 16846028880) (lf 119860392116362) (lf 119860392116362)) (node (lf 62129454063665) (lf 13959299132) (lf 62129454063665) (lf 62129454063665)) (lf 3506539)) (node (node (lf 12550758563) (lf 9371972912422530613306) (lf 12550758563) (lf 12550758563)) (node (lf 135804653084887) (lf 747682210068611098) (lf 135804653084887) (lf 135804653084887)) (lf 8121147495) (lf 963869285364187188))) (node (node (node (lf 13624254603) (lf 1135032459349426276) (lf 13624254603) (lf 13624254603)) (node (lf 34638441930791) (lf 138001998004294) (lf 34638441930791) (lf 34638441930791)) (node (lf 14765719760) (lf 7010456384819777716246) (lf 14765719760) (lf 14765719760)) (lf 3260681)) (node (node (lf 5972893719) (lf 8855419034664868462636) (lf 5972893719) (lf 5972893719)) (node (lf 13624729795) (lf 1022431475763118118) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803273) (lf 7010510435711887654948) (lf 136905372803273) (lf 136905372803273)) (lf 3162439)) (node (node (lf 125906229436579) (lf 1035930175722176566) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712209) (lf 855762003921715212) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 118760544075846) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3252619)) (node (node (lf 130304007577741) (lf 9371927891819419615318) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061472918) (lf 120955809267744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2039929) (lf 102263507337270)))) (node (node (node (node (lf 1597579) (lf 1026922978548154426) (lf 1597579) (lf 1597579)) (node (lf 132503030833321) (lf 9298194960918998990938) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610379350227) (lf 999903580411117630) (lf 122610379350227) (lf 122610379350227)) (lf 1024123)) (node (node (lf 5435957261) (lf 1144046255204073479) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 1022407285433204758) (lf 1531963) (lf 1531963)) (node (lf 128108474179749) (lf 8117450180428713984022) (lf 128108474179749) (lf 128108474179749)) (lf 3277089)) (node (node (lf 12550627467) (lf 1035926877187260468) (lf 12550627467) (lf 12550627467)) (node (lf 1035937878814244998) (lf 124807723647036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958059) (lf 855775192826740774) (lf 1958059) (lf 1958059)) (lf 3211609)) (node (node (lf 2751782949) (lf 1135032458745249846) (lf 2751782949) (lf 2751782949)) (node (lf 981902380672499858) (lf 101164465455116) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023635) (lf 3473791))) (node (node (node (lf 581639) (lf 1035945568885194759) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 9298240003512342544486) (lf 12148170899) (lf 12148170899)) (node (lf 1810651) (lf 1044957168870948958) (lf 1810651) (lf 1810651)) (lf 139105000128748)) (node (node (lf 12013707411) (lf 8412526040109193527340) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810925) (lf 15234973722) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394310) (lf 96767358402586) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522863)) (node (node (lf 6375612443) (lf 8855401024664405458996) (lf 6375612443) (lf 6375612443)) (node (lf 14027399367) (lf 16845930564) (lf 14027399367) (lf 14027399367)) (node (lf 16175177957) (lf 122057602613296) (lf 16175177957) (lf 16175177957)) (lf 3539301)) (node (node (lf 15637749925) (lf 9298122885732774887482) (lf 15637749925) (lf 15637749925)) (node (lf 52232775721031) (lf 828744804338171926) (lf 52232775721031) (lf 52232775721031)) (lf 958565) (lf 1035922481355735084))) (node (node (node (lf 1384593) (lf 1144034160575987717) (lf 1384593) (lf 1384593)) (node (lf 101716973740181) (lf 1022431474018287628) (lf 101716973740181) (lf 101716973740181)) (node (lf 17114587351) (lf 101165002326036) (lf 17114587351) (lf 17114587351)) (lf 9408965512754617893054)) (node (node (lf 3691175955) (lf 8855274919476792344620) (lf 3691175955) (lf 3691175955)) (node (lf 17047216314) (lf 1022424878559035428) (lf 17047216314) (lf 17047216314)) (node (lf 108807456308923179341512744) (lf 491552) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309881)) (node (node (lf 11476967587) (lf 9150620987438333214772) (lf 11476967587) (lf 11476967587)) (node (lf 6241787917) (lf 15235481688) (lf 6241787917) (lf 6241787917)) (node (lf 1657386792527724592) (lf 14898937916) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 3408241)) (node (node (lf 33538124898341) (lf 9371981919621785370682) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804250415255) (lf 891797398144729114) (lf 135804250415255) (lf 135804250415255)) (lf 8523800663) (lf 1026919680147488820))) (node (node (node (lf 11476885643) (lf 1144039658134208519) (lf 11476885643) (lf 11476885643)) (node (lf 93696104703966975552176150) (lf 1163363) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 811043) (lf 828744798566613014) (lf 811043) (lf 811043)) (lf 3260685)) (node (node (lf 3825475609) (lf 8486529189186280128556) (lf 3825475609) (lf 3825475609)) (node (lf 1613893) (lf 15235072038) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 96768029491236) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490125)) (node (node (lf 6641602578041397330052) (lf 1144016568389681206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7583965257) (lf 9530605580) (lf 7583965257) (lf 7583965257)) (node (lf 958547) (lf 8560262142076933308496) (lf 958547) (lf 958547)) (lf 3449251)) (node (node (lf 1062946280693907596) (lf 9371972927815693402198) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8120901705) (lf 747687707626749988) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466164280) (lf 125353251864630))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131948911968263) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1360121175547920422) (lf 9372026971011221946454) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 14564384921) (lf 11812323376) (lf 14564384921) (lf 14564384921)) (lf 136905641238745)) (node (node (lf 11610988683) (lf 1117019160485757030) (lf 11610988683) (lf 11610988683)) (node (lf 66524279136297) (lf 1022407285298987028) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 10066591766) (lf 1876069) (lf 1876069)) (lf 3293461)) (node (node (lf 14563877015) (lf 9150620983040286703660) (lf 14563877015) (lf 14563877015)) (node (lf 125357547602052) (lf 1044959919931719728) (lf 125357547602052) (lf 125357547602052)) (node (lf 892971) (lf 11006345252) (lf 892971) (lf 892971)) (lf 3375445)) (node (node (lf 1368103) (lf 1135024762163740726) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 84671790792716) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 122060286967896) (lf 811091) (lf 811091)) (lf 3375485))) (node (node (node (lf 1089541) (lf 1080966174076698682) (lf 1089541) (lf 1089541)) (node (lf 1080961228892078224) (lf 9298276025712291807322) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9224371956933029675210) (lf 999906878946000964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2089211)) (node (node (lf 11879456911) (lf 1135043454599921784) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124557991190806554) (lf 990874388038123542) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003056068993060733092) (lf 8117540252421261557782) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260709)) (node (node (lf 14832328853) (lf 7896044232040197341236) (lf 14832328853) (lf 14832328853)) (node (lf 4899528773) (lf 811068) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 8117540261217354580006) (lf 1941613) (lf 1941613)) (lf 3440987)) (node (node (lf 3825541157) (lf 1117024657037197366) (lf 3825541157) (lf 3825541157)) (node (lf 5570600981) (lf 118756651761676) (lf 5570600981) (lf 5570600981)) (lf 1859763) (lf 810742499852582956))) (node (node (node (lf 79791760605869320014184452) (lf 1144031961552699397) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339638579221) (lf 9298276037806919712880) (lf 31339638579221) (lf 31339638579221)) (node (lf 69825364451415) (lf 7969669061156398088212) (lf 69825364451415) (lf 69825364451415)) (lf 1720444884832141406)) (node (node (lf 12013756563) (lf 963864884029079596) (lf 12013756563) (lf 12013756563)) (node (lf 4228341815) (lf 124806918242336) (lf 4228341815) (lf 4228341815)) (node (lf 1908841) (lf 108861986488346) (lf 1908841) (lf 1908841)) (lf 3473717)) (node (node (lf 6375563287) (lf 8486484157588052852788) (lf 6375563287) (lf 6375563287)) (node (lf 15638012101) (lf 1044959921408114758) (lf 15638012101) (lf 15638012101)) (node (lf 16980484269) (lf 122058139484216) (lf 16980484269) (lf 16980484269)) (lf 3506535)) (node (node (lf 368683) (lf 9150566947541339553850) (lf 368683) (lf 368683)) (node (lf 103367511432038939215151174) (lf 936831195395260438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712114357) (lf 1144008872278605868))) (node (node (node (lf 7379454317793767374980) (lf 1035953267681312868) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702322458773) (lf 137998776778774) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967054545) (lf 7305793440084505690132) (lf 14967054545) (lf 14967054545)) (lf 3482023)) (node (node (lf 963853893275631750) (lf 8412679162496524402732) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1556656) (lf 16845668388) (lf 1556656) (lf 1556656)) (node (lf 132506789404841) (lf 13959299104) (lf 132506789404841) (lf 132506789404841)) (lf 3506491)) (node (node (lf 1351717) (lf 9372026952319524274228) (lf 1351717) (lf 1351717)) (node (lf 1495254456089477132) (lf 14898978910) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 132507057856689) (lf 7969930296323065118788) (lf 132507057856689) (lf 132507057856689)) (lf 3539313)) (node (node (lf 33538124849165) (lf 9372062984415078187066) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609976533143) (lf 10335928346) (lf 122609976533143) (lf 122609976533143)) (lf 17114800375) (lf 1116991671687872519)))) (node (node (node (node (lf 1597573) (lf 138547391594550) (lf 1597573) (lf 1597573)) (node (lf 166030416887846) (lf 8486529214475047567450) (lf 166030416887846) (lf 166030416887846)) (node (lf 1117012018962432152) (lf 114358739402812) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1121531563521933528)) (node (node (lf 79174434898054) (lf 1144040758250029158) (lf 79174434898054) (lf 79174434898054)) (node (lf 11511308765289616048152) (lf 1022425976996937748) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 107598678076773038304280612) (lf 91269531746326) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408159)) (node (node (lf 972878684850667668) (lf 9298276000423524368428) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 5839052867) (lf 1022435875017654328) (lf 5839052867) (lf 5839052867)) (node (lf 1941731) (lf 8117540260117842952228) (lf 1941731) (lf 1941731)) (lf 3490133)) (node (node (lf 88859811120682653817520134) (lf 1080983764853276726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 679955) (lf 7674584201973245181964) (lf 679955) (lf 679955)) (node (lf 2023669) (lf 127558247841886) (lf 2023669) (lf 2023669)) (lf 3473789))) (node (node (node (lf 565253) (lf 1144016568860000314) (lf 565253) (lf 565253)) (node (lf 3959873587) (lf 9371981942711529554020) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 13288718406) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14020088513050675347548)) (node (node (lf 14027202705) (lf 1144052852743716988) (lf 14027202705) (lf 14027202705)) (node (lf 1126004372998078618) (lf 10067140630) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13208400238713586335814) (lf 122055857782806) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3457325)) (node (node (lf 120956615032972) (lf 8855274923874838855732) (lf 120956615032972) (lf 120956615032972)) (node (lf 5436416069) (lf 990896378270679102) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 8560118009296671146032) (lf 7584194605) (lf 7584194605)) (lf 3318163)) (node (node (lf 7046897705) (lf 1144050653250650166) (lf 7046897705) (lf 7046897705)) (node (lf 6241689621) (lf 747678911533727764) (lf 6241689621) (lf 6241689621)) (lf 8389599349) (lf 94567060127788))) (node (node (node (lf 1384583) (lf 1035947769988956250) (lf 1384583) (lf 1384583)) (node (lf 33538930286613) (lf 124804100358156) (lf 33538930286613) (lf 33538930286613)) (node (lf 8523604059) (lf 9932374036) (lf 8523604059) (lf 8523604059)) (lf 14093884496544902398014)) (node (node (lf 10182836929063844724740) (lf 1080958476085542956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8523341883) (lf 127558583386144) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755017) (lf 122056126218266) (lf 66527500755017) (lf 66527500755017)) (lf 3424567)) (node (node (lf 1288081174635429910) (lf 9371927873127721943092) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 8560262142083443769540) (lf 1044959922079203408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114718439) (lf 990899676335603772) (lf 17114718439) (lf 17114718439)) (lf 3391851)) (node (node (lf 352267) (lf 8855464078357723643962) (lf 352267) (lf 352267)) (node (lf 122610110882003) (lf 1044917586452348950) (lf 122610110882003) (lf 122610110882003)) (lf 1135043461982748852) (lf 98965106638900))) (node (node (node (lf 9597722763) (lf 1117018060839911524) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 124805710987302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14899970264) (lf 8117540251321749930004) (lf 14899970264) (lf 14899970264)) (lf 3178761)) (node (node (lf 1677910037) (lf 9371909854331165917228) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 1022421580158320678) (lf 13356277955) (lf 13356277955)) (node (lf 132506789388457) (lf 14898937888) (lf 132506789388457) (lf 132506789388457)) (lf 3277117)) (node (node (lf 88255274414891845003001860) (lf 963872580610506806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 22415130704) (lf 16846225512) (lf 22415130704) (lf 22415130704)) (node (lf 1085498367919587504) (lf 120959433146436) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3473779)) (node (node (lf 97318390292621) (lf 8855419057754612645974) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191327264458147414166) (lf 107761669537824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783959) (lf 1144013270325116980)))) (node (node (node (node (lf 1597575) (lf 139646432886791) (lf 1597575) (lf 1597575)) (node (lf 7583703057) (lf 9371972930014716657754) (lf 7583703057) (lf 7583703057)) (node (lf 12765696389844770185242) (lf 882809990099271742) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 1121531562716496056)) (node (node (lf 1187857) (lf 1135039056553410672) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 15234924564) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132901) (lf 7969849206241004863510) (lf 130307766132901) (lf 130307766132901)) (lf 3178785)) (node (node (lf 6107389979) (lf 963869282075590708) (lf 6107389979) (lf 6107389979)) (node (lf 127008023060679) (lf 15235219512) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958115) (lf 828753594928267302) (lf 1958115) (lf 1958115)) (lf 3473751)) (node (node (lf 126455112851590) (lf 1035953265466703926) (lf 126455112851590) (lf 126455112851590)) (node (lf 14430134419) (lf 7231871351402665394188) (lf 14430134419) (lf 14430134419)) (lf 2007219) (lf 3383707))) (node (node (node (lf 1613957) (lf 1026938369496236039) (lf 1613957) (lf 1613957)) (node (lf 3959840787) (lf 9372063007504822370404) (lf 3959840787) (lf 3959840787)) (node (lf 8389369947) (lf 14496677976) (lf 8389369947) (lf 8389369947)) (lf 114852565098911132447113276)) (node (node (lf 3422773267) (lf 6862999537914772619308) (lf 3422773267) (lf 3422773267)) (node (lf 33539064504365) (lf 1022408385213284378) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108608413863) (lf 1044919782924877850) (lf 128108608413863) (lf 128108608413863)) (lf 3440943)) (node (node (lf 14765162636) (lf 8043744285419708792884) (lf 14765162636) (lf 14765162636)) (node (lf 7047094345) (lf 1044959921273897028) (lf 7047094345) (lf 7047094345)) (node (lf 1024109) (lf 108863462883376) (lf 1024109) (lf 1024109)) (lf 3424613)) (node (node (lf 15637749927) (lf 8486466146488078221370) (lf 15637749927) (lf 15637749927)) (node (lf 12544308438262711091220) (lf 9933275156) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 8389566565) (lf 1026915281966759980))) (node (node (node (lf 1384581) (lf 1117012562409111559) (lf 1384581) (lf 1384581)) (node (lf 93091568025198314593337364) (lf 1022413881831981068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1040479) (lf 7010510426915794632724) (lf 1040479) (lf 1040479)) (lf 1148555360443678910)) (node (node (lf 1237015) (lf 7896044227642150830124) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 1022413883442593828) (lf 8523341879) (lf 8523341879)) (node (lf 66527500738601) (lf 11811553312) (lf 66527500738601) (lf 66527500738601)) (lf 3211577)) (node (node (lf 2885984291) (lf 9298185932829023305780) (lf 2885984291) (lf 2885984291)) (node (lf 6241787973) (lf 1022439175700070488) (lf 6241787973) (lf 6241787973)) (node (lf 1657386792527921232) (lf 990910671452045372) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3539307)) (node (node (lf 12550758539) (lf 8855473085556978401338) (lf 12550758539) (lf 12550758539)) (node (lf 122610110881943) (lf 828747003361427482) (lf 122610110881943) (lf 122610110881943)) (lf 8121147479) (lf 981883683739484212))) (node (node (node (lf 10403045515) (lf 1135032459483644004) (lf 10403045515) (lf 10403045515)) (node (lf 31339772698647) (lf 120955809325148) (lf 31339772698647) (lf 31339772698647)) (node (lf 827491) (lf 8191048005539336503318) (lf 827491) (lf 827491)) (lf 3293449)) (node (node (lf 2214797333) (lf 9150566939844758159404) (lf 2214797333) (lf 2214797333)) (node (lf 14161600707) (lf 1022435873809694758) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803241) (lf 91270471270436) (lf 136905372803241) (lf 136905372803241)) (lf 3375437)) (node (node (lf 99517413531813) (lf 1080966172666970166) (lf 99517413531813) (lf 99517413531813)) (node (lf 663625) (lf 891790800940744716) (lf 663625) (lf 663625)) (node (lf 1085497268139327664) (lf 8191345269503022563398) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3375481)) (node (node (lf 792728653582860428) (lf 8855464093750886432854) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798001593970114710) (lf 122055320911904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528440295513) (lf 102263641554998)))) (node (node (node (node (lf 1335443) (lf 1026922978682372154) (lf 1335443) (lf 1335443)) (node (lf 11879686289) (lf 9371981937213971415130) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350219) (lf 12751847486) (lf 122610379350219) (lf 122610379350219)) (lf 1040507)) (node (node (lf 3288604689) (lf 1144046255808168048) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665770) (lf 1022408384944848918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705543946405) (lf 107762206408726) (lf 134705543946405) (lf 134705543946405)) (lf 3424547)) (node (node (lf 14698111115) (lf 1080962874132054068) (lf 14698111115) (lf 14698111115)) (node (lf 8486466154191170060422) (lf 124807857881148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 882796790993616934) (lf 1859755) (lf 1859755)) (lf 3277145)) (node (node (lf 3288670247) (lf 1144039658134208566) (lf 3288670247) (lf 3288670247)) (node (lf 6241853523) (lf 9395732492) (lf 6241853523) (lf 6241853523)) (lf 2023603) (lf 3506559))) (node (node (node (lf 1171591) (lf 1035945571099918422) (lf 1171591) (lf 1171591)) (node (lf 12550824099) (lf 9372026979807314968678) (lf 12550824099) (lf 12550824099)) (node (lf 16980353243) (lf 14899331166) (lf 16980353243) (lf 16980353243)) (lf 139105000128732)) (node (node (lf 14161191059) (lf 9150395803058917769260) (lf 14161191059) (lf 14161191059)) (node (lf 1423171021246464044) (lf 16845586458) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9076870068535266394278) (lf 101165404979226) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211569)) (node (node (lf 4228128791) (lf 9150548929844295155764) (lf 4228128791) (lf 4228128791)) (node (lf 14564270279) (lf 1022431477910601798) (lf 14564270279) (lf 14564270279)) (node (lf 16980517101) (lf 12348522552) (lf 16980517101) (lf 16980517101)) (lf 3359079)) (node (node (lf 12416589993) (lf 9371909862027747311674) (lf 12416589993) (lf 12416589993)) (node (lf 65427317923927) (lf 82472902033430) (lf 65427317923927) (lf 65427317923927)) (lf 7852564533) (lf 1080958477495304236))) (node (node (node (lf 1646737) (lf 1144034161046044762) (lf 1646737) (lf 1646737)) (node (lf 99517816152213) (lf 15234859020) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202699612375) (lf 882786895388966932) (lf 140202699612375) (lf 140202699612375)) (lf 3162371)) (node (node (lf 5838659603) (lf 9150422824656682041388) (lf 5838659603) (lf 5838659603)) (node (lf 12819308721) (lf 1130511269615927332) (lf 12819308721) (lf 12819308721)) (node (lf 132506789404901) (lf 999903577189629984) (lf 132506789404901) (lf 132506789404901)) (lf 3359035)) (node (node (lf 12013838499) (lf 9298194940028278063156) (lf 12013838499) (lf 12013838499)) (node (lf 6241689613) (lf 1022439175968505948) (lf 6241689613) (lf 6241689613)) (node (lf 132507192074449) (lf 15570108476) (lf 132507192074449) (lf 132507192074449)) (lf 3441009)) (node (node (lf 24741897609229) (lf 9150666026733141884986) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976631495) (lf 936833394418515994) (lf 122609976631495) (lf 122609976631495)) (lf 8523800631) (lf 1035926879268028468))) (node (node (node (lf 13624369291) (lf 1144039658738401380) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 1859726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876195) (lf 855766396733489174) (lf 1876195) (lf 1876195)) (lf 3178773)) (node (node (lf 5972959257) (lf 8855464070661142249516) (lf 5972959257) (lf 5972959257)) (node (lf 827461) (lf 16845684774) (lf 827461) (lf 827461)) (node (lf 9150634525732254580904) (lf 828752495416639524) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359055)) (node (node (lf 8412490009117514285188) (lf 981902372551442486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7583965201) (lf 6493920523659648335884) (lf 7583965201) (lf 7583965201)) (node (lf 958515) (lf 118761215164496) (lf 958515) (lf 958515)) (lf 3473785)) (node (node (lf 1062944631225090188) (lf 8855473100950141190230) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901657) (lf 90169483427876) (lf 8120901657) (lf 8120901657)) (lf 13872496543863466033208) (lf 125353386082358))))) (node (node (node (node (node (lf 1138821) (lf 131950455947318) (lf 1138821) (lf 1138821)) (node (lf 166029477363750) (lf 9298276023513268551766) (lf 166029477363750) (lf 166029477363750)) (node (lf 136903762043033) (lf 999900281876234296) (lf 136903762043033) (lf 136903762043033)) (lf 136905641238713)) (node (node (lf 11611021453) (lf 1135033558861054054) (lf 11611021453) (lf 11611021453)) (node (lf 66524279136281) (lf 1022418280415428628) (lf 66524279136281) (lf 66524279136281)) (node (lf 59930430971941) (lf 738672806287671318) (lf 59930430971941) (lf 59930430971941)) (lf 3326229)) (node (node (lf 12416393365) (lf 9371981911925203976236) (lf 12416393365) (lf 12416393365)) (node (lf 125357748953220) (lf 11811971120) (lf 125357748953220) (lf 125357748953220)) (node (lf 811051) (lf 104464611000356) (lf 811051) (lf 811051)) (lf 3391829)) (node (node (lf 3691323431) (lf 1144031961552699446) (lf 3691323431) (lf 3691323431)) (node (lf 712787) (lf 9395503116) (lf 712787) (lf 712787)) (node (lf 811059) (lf 127557845188696) (lf 811059) (lf 811059)) (lf 3391869))) (node (node (node (lf 106501) (lf 1080966172666970119) (lf 106501) (lf 106501)) (node (lf 1466419) (lf 9372063002007264231514) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 13154500676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056411)) (node (node (lf 14026940559) (lf 1144050653720461432) (lf 14026940559) (lf 14026940559)) (node (lf 105015911276699) (lf 1022438071759241238) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074083391570215076) (lf 118757322850326) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309863)) (node (node (lf 14832328845) (lf 8043618184630142189620) (lf 14832328845) (lf 14832328845)) (node (lf 5436416071) (lf 1859644) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 118758396592166) (lf 7584194661) (lf 7584194661)) (lf 3473755)) (node (node (lf 7046766629) (lf 1135039055815114806) (lf 7046766629) (lf 7046766629)) (node (lf 6241853509) (lf 120955675049996) (lf 6241853509) (lf 6241853509)) (lf 1728691) (lf 94561624227845))) (node (node (node (lf 1106053) (lf 1144031961552699399) (lf 1106053) (lf 1106053)) (node (lf 33538661834773) (lf 9372063014101892137072) (lf 33538661834773) (lf 33538661834773)) (node (lf 6376087639) (lf 82473304375316) (lf 6376087639) (lf 6376087639)) (lf 1720444884832141374)) (node (node (lf 14161240211) (lf 981879282806997036) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 15234203680) (lf 4228341815) (lf 4228341815)) (node (lf 62129454243941) (lf 114359544709146) (lf 62129454243941) (lf 62129454243941)) (lf 3522869)) (node (node (lf 6375858203) (lf 8855419039062914973748) (lf 6375858203) (lf 6375858203)) (node (lf 14564335817) (lf 15235334214) (lf 14564335817) (lf 14564335817)) (node (lf 1135039063399366828) (lf 990896377800671292) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3539303)) (node (node (lf 3959791659) (lf 9298140900131284402234) (lf 3959791659) (lf 3959791659)) (node (lf 103367511432038939215151126) (lf 972859992414289942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980549861) (lf 1144008871808172039))) (node (node (node (lf 1138699) (lf 1080989263820882020) (lf 1138699) (lf 1138699)) (node (lf 828761849185206420) (lf 124804905680922) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832836817) (lf 8560172037099036901396) (lf 14832836817) (lf 14832836817)) (lf 3514795)) (node (node (lf 963853893275631750) (lf 8855401020266358947884) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12752191664) (lf 1022413883576811558) (lf 12752191664) (lf 12752191664)) (node (lf 136904835915977) (lf 14496235552) (lf 136904835915977) (lf 136904835915977)) (lf 3522875)) (node (node (lf 55528894308389) (lf 9298276004821570879540) (lf 55528894308389) (lf 55528894308389)) (node (lf 6376005703) (lf 15235530846) (lf 6376005703) (lf 6376005703)) (node (lf 132507057660081) (lf 8560226106682844512324) (lf 132507057660081) (lf 132507057660081)) (lf 3359091)) (node (node (lf 90673421238059478307651620) (lf 9372080998813587701818) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804653068439) (lf 91268994875424) (lf 135804653068439) (lf 135804653068439)) (lf 16712130791) (lf 1116991672695062580)))) (node (node (node (node (lf 1138823) (lf 138547525812278) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 8855464095949909688410) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 118756785979452) (lf 1794139) (lf 1794139)) (lf 1121531563521933496)) (node (node (lf 79174434898054) (lf 1117024657909678192) (lf 79174434898054) (lf 79174434898054)) (node (lf 12416622761) (lf 1022431474555158548) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076771388835266596) (lf 96767089967126) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473695)) (node (node (lf 1269787) (lf 9372062976718496792620) (lf 1269787) (lf 1269787)) (node (lf 6912794691) (lf 990893079735795768) (lf 6912794691) (lf 6912794691)) (node (lf 2056429) (lf 120957285662756) (lf 2056429) (lf 2056429)) (lf 3359063)) (node (node (lf 92370185240710) (lf 1117012562409111606) (lf 92370185240710) (lf 92370185240710)) (node (lf 6107619411) (lf 90169349013516) (lf 6107619411) (lf 6107619411)) (lf 2056437) (lf 3506557))) (node (node (node (lf 1155205) (lf 1144016568994218042) (lf 1155205) (lf 1155205)) (node (lf 3691405347) (lf 9298240002412830916708) (lf 3691405347) (lf 3691405347)) (node (lf 1810525) (lf 13959807056) (lf 1810525) (lf 1810525)) (lf 14020088513050675347516)) (node (node (lf 936845489248256140) (lf 1144052852273938439) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1126004372998013082) (lf 15234940950) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13208400238713586335782) (lf 127553416003606) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3522861)) (node (node (lf 14765211796) (lf 9150422829054728552500) (lf 14765211796) (lf 14765211796)) (node (lf 5973286981) (lf 12751495230) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 990888681219260464) (lf 8389501029) (lf 8389501029)) (lf 3514795)) (node (node (lf 11342766245) (lf 1144052852273938486) (lf 11342766245) (lf 11342766245)) (node (lf 12544308438262711205956) (lf 891794099609845780) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 8121131109) (lf 837764097616855084))) (node (node (node (lf 1646727) (lf 1035947770123173978) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 124803965255692) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523604055) (lf 7231862348601457147924) (lf 8523604055) (lf 8523604055)) (lf 140204310257855)) (node (node (lf 12147925139) (lf 1116987273641377836) (lf 12147925139) (lf 12147925139)) (node (lf 8523341883) (lf 811040) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642341) (lf 127553684439066) (lf 66528037642341) (lf 66528037642341)) (lf 3473719)) (node (node (lf 158331889188880) (lf 8486529193584326639668) (lf 158331889188880) (lf 158331889188880)) (node (lf 14698504387) (lf 13959454800) (lf 14698504387) (lf 14698504387)) (node (lf 139654084813030) (lf 13153894460) (lf 139654084813030) (lf 139654084813030)) (lf 3441003)) (node (node (lf 11611234467) (lf 9150611983537613340730) (lf 11611234467) (lf 11611234467)) (node (lf 119311441748167) (lf 10067492886) (lf 119311441748167) (lf 119311441748167)) (lf 2023543) (lf 837768495663366196))) (node (node (node (lf 10403029131) (lf 1117018059967332359) (lf 10403029131) (lf 10403029131)) (node (lf 1098977826827436180) (lf 9530269756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14899970256) (lf 122055723565076) (lf 14899970256) (lf 14899970256)) (lf 3211529)) (node (node (lf 2214797335) (lf 8412697176895033917484) (lf 2214797335) (lf 2214797335)) (node (lf 13624713411) (lf 1022425978204897318) (lf 13624713411) (lf 13624713411)) (node (lf 136904835899593) (lf 15570108448) (lf 136904835899593) (lf 136904835899593)) (lf 3350935)) (node (node (lf 99517413499043) (lf 981886979388424246) (lf 99517413499043) (lf 99517413499043)) (node (lf 183624750727238) (lf 78074721075212) (lf 183624750727238) (lf 183624750727238)) (node (lf 8892402629997261095088) (lf 122058944790596) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3506547)) (node (node (lf 97318390243469) (lf 9150566962934502342742) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571222) (lf 114358739402784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577781975) (lf 1144013269854748679)))) (node (node (node (node (lf 1204363) (lf 139647037456438) (lf 1204363) (lf 1204363)) (node (lf 11216124826914660876304) (lf 8855473103149164445786) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12765696388745191374874) (lf 972881982646845502) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1121530463204868280)) (node (node (lf 2214731789) (lf 1144046255204073477) (lf 2214731789) (lf 2214731789)) (node (lf 16711622809) (lf 16845537300) (lf 16711622809) (lf 16711622809)) (node (lf 134705812644037) (lf 8191210135125922136086) (lf 134705812644037) (lf 134705812644037)) (lf 3211553)) (node (node (lf 12550627475) (lf 981883680853508148) (lf 12550627475) (lf 12550627475)) (node (lf 127008023044291) (lf 16845832248) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056431) (lf 8560118003799113007142) (lf 2056431) (lf 2056431)) (lf 3490135)) (node (node (lf 126455045701766) (lf 1080989262411497526) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698569923) (lf 91268860657676) (lf 14698569923) (lf 14698569923)) (lf 2056439) (lf 3408255))) (node (node (node (lf 188423) (lf 1026938371845161046) (lf 188423) (lf 188423)) (node (lf 12550840499) (lf 9372081021903331885156) (lf 12550840499) (lf 12550840499)) (node (lf 1024093) (lf 999920073085534300) (lf 1024093) (lf 1024093)) (lf 14020088509751603462204)) (node (node (lf 10134659219) (lf 7896017206044386557996) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 1022421579353014298) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407143297191) (lf 10335027226) (lf 131407143297191) (lf 131407143297191)) (lf 3457327)) (node (node (lf 2214813719) (lf 8412679166894570913844) (lf 2214813719) (lf 2214813719)) (node (lf 7047159881) (lf 15235317828) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 118759067680816) (lf 8389500973) (lf 8389500973)) (lf 3457381)) (node (node (lf 11879653541) (lf 8855401027962940342330) (lf 11879653541) (lf 11879653541)) (node (lf 1761367) (lf 82472901804054) (lf 1761367) (lf 1761367)) (lf 1024117) (lf 1026915282100977708))) (node (node (node (lf 1646725) (lf 1135026961791287386) (lf 1646725) (lf 1646725)) (node (lf 93091568025196665124454420) (lf 124803965485068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14967070935) (lf 7231871355800711905300) (lf 14967070935) (lf 14967070935)) (lf 1148555360443547838)) (node (node (lf 3691192343) (lf 8043618180232095678508) (lf 3691192343) (lf 3691192343)) (node (lf 1040447) (lf 1022418281489170468) (lf 1040447) (lf 1040447)) (node (lf 66528037642313) (lf 12348489760) (lf 66528037642313) (lf 66528037642313)) (lf 3227961)) (node (node (lf 87650737709102135901454371) (lf 9371972909123995729972) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5436383245) (lf 1044959922616074328) (lf 5436383245) (lf 5436383245)) (node (lf 1657386792527921200) (lf 14496235580) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 3285391)) (node (node (lf 837764100167843978) (lf 9150620990736868098106) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 135804250415303) (lf 855768601125699610) (lf 135804250415303) (lf 135804250415303)) (lf 8121147447) (lf 1026919680013271092))) (node (node (node (lf 11476787339) (lf 1144039658134208517) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 122055320952926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843875) (lf 8559982887014198624278) (lf 843875) (lf 843875)) (lf 3195149)) (node (node (lf 3825410069) (lf 9298140892434703007788) (lf 3825410069) (lf 3825410069)) (node (lf 14161633475) (lf 1022438072832983078) (lf 14161633475) (lf 14161633475)) (node (lf 9150666052579048063176) (lf 6789194542823244169252) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440973)) (node (node (lf 125905692598437) (lf 1116994970222805046) (lf 125905692598437) (lf 125905692598437)) (node (lf 925777) (lf 936826797214531596) (lf 925777) (lf 925777)) (node (lf 974965) (lf 122059079008326) (lf 974965) (lf 974965)) (lf 3408249)) (node (node (lf 1062946280693907620) (lf 9150611998930776129622) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1777753) (lf 127552879132704) (lf 1777753) (lf 1777753)) (lf 66527500640313) (lf 119855693643830)))) (node (node (node (node (lf 1597587) (lf 1035930177802911802) (lf 1597587) (lf 1597587)) (node (lf 16174686381) (lf 9150666044325327929434) (lf 16174686381) (lf 16174686381)) (node (lf 122610379350171) (lf 891820487888912452) (lf 122610379350171) (lf 122610379350171)) (lf 1007707)) (node (node (lf 5436088337) (lf 1135043453861691397) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665754) (lf 82470016352278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003074085041039229124) (lf 8191246163922941165590) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178789)) (node (node (lf 14698373275) (lf 1116991671687888948) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575462789254) (lf 124808529051708) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056363) (lf 11140562982) (lf 2056363) (lf 2056363)) (lf 3342681)) (node (node (lf 3825541159) (lf 1080990361923141686) (lf 3825541159) (lf 3825541159)) (node (lf 5973368901) (lf 104463000387596) (lf 5973368901) (lf 5973368901)) (lf 2056419) (lf 3539327))) (node (node (node (lf 1237127) (lf 1080981567239487574) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 9298276032309361573990) (lf 12550824083) (lf 12550824083)) (node (lf 2072797) (lf 15570419816) (lf 2072797) (lf 2072797)) (lf 139105000063196)) (node (node (lf 10403111059) (lf 9297969755648862617644) (lf 10403111059) (lf 10403111059)) (node (lf 1423205656064114740) (lf 124805575901216) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 8781695141208057757862) (lf 10335256602) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309873)) (node (node (lf 6375612439) (lf 9298122882434240004148) (lf 6375612439) (lf 6375612439)) (node (lf 15638012103) (lf 1022435875957178438) (lf 15638012103) (lf 15638012103)) (node (lf 16175177901) (lf 107764488110136) (lf 16175177901) (lf 16175177901)) (lf 3408231)) (node (node (lf 15637815465) (lf 8412697184591615311930) (lf 15637815465) (lf 15637815465)) (node (lf 52232775720983) (lf 855766402102444054) (lf 52232775720983) (lf 52232775720983)) (lf 958517) (lf 1116987274514333740))) (node (node (node (lf 1384601) (lf 1144034160575987719) (lf 1384601) (lf 1384601)) (node (lf 101716973625493) (lf 16845471756) (lf 101716973625493) (lf 101716973625493)) (node (lf 139652943790294) (lf 972858889278554132) (lf 139652943790294) (lf 139652943790294)) (lf 3227907)) (node (node (lf 5838921751) (lf 9297996777246626889772) (lf 5838921751) (lf 5838921751)) (node (lf 12752191664) (lf 1022431475628900388) (lf 12752191664) (lf 12752191664)) (node (lf 136904835916005) (lf 12751192096) (lf 136904835916005) (lf 136904835916005)) (lf 3391803)) (node (node (lf 11476983971) (lf 9371981916323250487348) (lf 11476983971) (lf 11476983971)) (node (lf 1495254456089575492) (lf 1044959922884509788) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 132507192074417) (lf 120959030493246) (lf 132507192074417) (lf 132507192074417)) (lf 3457393)) (node (node (lf 33538393350181) (lf 9298239979323086733370) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609976631447) (lf 972862191437545498) (lf 122609976631447) (lf 122609976631447)) (lf 7986798679) (lf 1035926879402246196))) (node (node (node (lf 1155085) (lf 1080990363332509798) (lf 1155085) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 2056334) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892579) (lf 972859988789952534) (lf 1892579) (lf 1892579)) (lf 3195157)) (node (node (lf 5973155865) (lf 9150611975841031946284) (lf 5973155865) (lf 5973155865)) (node (lf 125907571876035) (lf 124806381404208) (lf 125907571876035) (lf 125907571876035)) (node (lf 9150666052579047833768) (lf 8560118002699601379364) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408207)) (node (node (lf 8412526037914533249156) (lf 1026938369496236086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16174948553) (lf 7231790286609372577804) (lf 16174948553) (lf 16174948553)) (node (lf 974947) (lf 120960238452816) (lf 974947) (lf 974947)) (lf 3506553)) (node (node (lf 1062946280693858444) (lf 9298194958719975735382) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12691900403601495359512) (lf 936838891976654884) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 113643491687329514818043960) (lf 126452897726518))))))
set_option maxRecDepth 524288 in
private def p29995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10d421289489cfb188429282b91cfa1e543c285b70c5d39f615c86dd1cf938a631082c91c5139f60e3891f1cbb18841168e33858e0a72703c7930dba18743238583053936f66ed87848c671884292862d0c6616d415c89530a8622f26dbc311168d366608f8da68dfb1e5437e4d9588ee38ca6c8c5d90c891ca606f827e8cd70c442564665814a0232325c629023e10f46ca463b8a7a18ea1f9c64b07e6192c087861d1cfa19946de82d70c3a39f46db46659d2219942178629086a18fc4b3464b8c52192c217866b12ce18fc33589670ccb39f42a28541117a1ca44a94663868a0192325ce7d05ae187432587970cc61c8c332894907121042335ce7d05ae187432587970cc61c8c3328d9f1291199616b861d1d1a39f43f387e3056210bc20e8d9112ce192c3c9879b0cd619943c286b71b32141429b85290a5e22f44b089531c0e15244ad891f1ba7062c1064d918fc61f9c21e82b18c5236441588d95047a08fc72e463d8c5218f431f85951ba519ce33980449b2318a429081d303aa364274ec6990daf1dcc36b4e8d9d1a3a7236dc72d0db53a8e1c783c69d2f12d427e42ab8b3a0aaa746c42f1d46259c74b89490c3e39f46cf87210cd616dc29a8e8c9d4710fc74e4ea18ea2142274fc54b0ca53a7674b89491cfa10c46c44e9b887218f42c984249d2f047c3148e9706a210ec2144e998bda194a74bc7e30fce396c3148e97056135de1888d769d2f18a429081d31b1d396e31485a7047a08fc72d842c9d2b18a421d811f0852109c29085a70565364e3148429084e14846c947878cc61e1a749c3770ab5391e30f85351c8d3a3e33587850c5d3a0e30f8e831d1e3a22748c43512cd39de73b87129d1f1c84322866b0aee3a363c2862c9d171e543904e898c3e1052320c6290c813a1e2a586589d0b037c64b46498bba1922741c61b0f2e36f63318dbc9d0302fc07542af8c520aba73fc281041e0b7a645c2d10316322a73ece7d08a224f273ec4410c52112c4a483911cfa146408f842c9cfb11544b485ed088218a416c865a9cf714d473a43f3823e25221f6c3f30b360fb273cc61d0bba0b4c3234e778ef61e6273ac61d0c5a3904739c61d0bb2191a738c477096118de29a85b70c6d39be0da81af094139b623f8483032139ae6d186449cd319ac3a585088e9b1424102874d0f121aca733c5090f0a1e543a547298a6611d430e891f038a368c6f146678cce1ca2732c10f1cc718a41584e618a6a375e21a8dcd889218746eb862d0f0a19ac39087931b99375e224861d0aee15ec3228dd70821397e3c487229cbb0d4472dc34f0045375e6eb87229cb3187416b864a9caf131c2574e558902120c0114e538bb6113c32246f98ec21be2728c5571c9f1e1c3c4875a9c9b366c3ac4e4b8a5a38e42ab86b10f2a1d62724c38908621042723c7970cc61c8c3c9866b0f0a10d4316857b0821391630e86469c0f11f42a18e069c870b2448f4e419c3a1e4a35dc5090d761d3236fc6df0d77198c359820c8cd319a435d4e3f895e38f635a87418ef61d0271dc1cb040938e60e28213040938de28d850b03ed38d628d8517055536866d085089c670c442584e318e861d8438a4e2f8bba247a716c64d1c320812715c5090e4e1d843a84e29845a0a72713c1cb045a0a92712c10501c5388e1c383c48c8b18743224e2188220d8c39087950de9387e3908e1d8f2a1e1270dc7610d6d386635b87610f3503960498091002e01640724e17816e034a70ac041031d384e14580450db219ce3ab867284e300cc0d7815902fd099e133859504e1384602081b1031d02f61c88426817702f405d85a887a708dc15543cd879a0f4c2d44e0f8062041c03243e3896a0cfc1f144b788fe12dc2914e0d82b205f2704c0431c11382e0d881af03ed382617983189c0f18a40e8852287c701041f14e05808206cc0324e038846148a700c7830d790f8e0c9802106390f761f183dd0b5137fe021833f00c937f6677855319c937ee23f86250bd616a2350c7830d4137de0208df69bf306bc0208159032537de0c9800b00c937d602081b103291bce3c086f29be70a940a686df0f121a326f8c61b1bde105414f87210afa19ac3c286349bdf186c37286670e5210526f6c2cb029537ae0e881fd024e0ac26f4c6230a82171c31d4de78c4610fc2e0863c9bcb0a5414b80649bc718742ee82d50c9937861a480649bbf377c31a87850cd61b743b3829d0a0e162a6efc5030a0a162c14e876b0ef61b826eec6fb0a12199c3a94ddb8f2a1b726ecc61d045a17741528db50c8d375e33187969b1f363c2164da78c52369a6eac54503f536b623a85bd0a6636b26e9c5130555374611b826e9b9f11f424f4641855a0abc2ca85130c81373630e86450b0210426e5c29304d537262e08dc78c4610f431e4dc5868618326e1c115054937062e08dbf8c4618f26dec723082936ee2dc8537057618ba6dcc61d0c9536de3cb864a9b6b1e5c6d9c7890dbd36c6115829c9b5f188c31d4dad82d2123a6d5c629055536a630e87230cc61e5c3224da783a20aba6d2c61d038a191c6d1c5090f2e36863c4874c9b3f187c1c484330821367617683390b860c0a150c61f022a0a826cdc7950f2536662db862c9b2f199c3ce4d958856364e2d382b09b2310ac6c7c3970732008a27cc2f3064113de27b806309f1) (ReplayFast.packedGroup 6 0x154005818f00661fb443c88130f8a222c15d8ed182d2062c6784ecb88fe3b2a767c21f03a207e2766c5e50b412f6e67e8c8704ea33c2362c6c50d5b1d8435647d5806200cc2e28dd08fa31f743e78009000e011c006805708b2116c3ea8121063a1f4408a831117b518c630d86309b63072c6d84ecb89c2179c4214ec9841e0812763c1691a09387627085490ad9381e3178e1d1c0d3b0e3b087009d6700c40178009000e04d4095841f02413a3e74786dc879f0f3c2d44619806200cc30c4e338c42072c7194e3f843e07fa716c031006631926fbc0310066374239bc2530b3f1cdc3b086c4811f00c4019859f18ce023c2708887098a00d428f887308ea16f440685e1031612bc39e87950e6214c42464d0b831633d2355c7350ef61aaa2cfc0310066167c633c7e918cb0a4c133459f806a147c43981690b3e1f025b6c4af16da0a7262bc51b0ae12cee70d86e295bb17840c58e3f04151ac63ca86b0811f023c0198ae3011e00d428f8873166e12245b54a8b83362be23edc2fd1a1516862a58654832300c401a8c5718ca12ac633408f901a06442c680470016015404787db110d023e2e287e9006a147c439805100aa014c02b84a91bee001c0238033151615b410f87c1011e1682545c05100aa014c02b84a91bee00bc00380470066146c04785a10f82087c0fc45a182d21682421c5490979064628b8191115a17942a5860f0ada0b7432a41918322113c4218a598bd2100c30641918322167e10f859e8323011c00580550f82064444385e70fb715240c784bc8323001c0238051011e002c02a84a9032220342ec81c50c3a00bc01982d30316168471681df03c22e422d0c18b17f5147e23e851e8b3f00bc01981fe8a3f170c274849e8a2f145c01780330b3e1f6c28f8a590ad207e42d04619852609b22d0c4750c4e189430c86290a62168442b88ad10561f040e385090ea21d8439384491c91168626285a094bf1d8439b4a598a2e00bc01a8a5e8b4316d42978031005e00cc01a84750c3216842c782fd086e122c52c8a8b15ba1cd43bd878b0c6a0794128826f0f49297e5a98b3b06ae297a338c7730ce2011255ec0451d6605aa532c7350ef61e2a2cbc10300c9145e5328ec30a2e15c455e85970b1e088c7538de508161842344c7810d11380620580648ed31e243b4858a94cb167c55e838114c9208641082b70fbd29962cb858f14ca18447618de48cff1e0c33f46778cee380410b4ec591820adc4704a79808a020c572866e94e71a640a74a65870213d4205846508063b046ff803f007a299401e8a7314f20f0c3138625109211244194ec3807a29fa760c40b1d7d3af64bc82cd135d3ae6115822d12413ad63bd86cc9c0b16f43b5c77b0ed6162a681ca971452110c5054b6d9d221b8a5a4c2c5135d2c5e2ef83c51c6212b2572c7830ced2a5e224844f13e1167e3ed8abd0b3e165c28b858f0ada15ac3078eb9037a02b458b8ae500ca381402184bd152e222258bcb1715cb00cc01a8b6d15ca122459d4b2985720adc3d24b17815a163c2cb860f037a3ae4312859f0a2e18a40328e050026010c25e8293043e0b7458b8a97104222343ef87ff0f7605a415b82c91a052a5e5b68afd09562d223edcabd0b3e165c28b858f152e1f6c274856d0ad6127c30784a1037a02b401a806500262c5e0de8293043e05ea3edcabd0a2e3ad43ed81bd09ea15b255ec5970a2e163c279856b103b0d1c30647db9d6a2a5c40e8ebd0c522ca411187da903b3ad454b851f0a2e18a42b88ec116521f6c05581fb0526207455e8928903b0adc58b47db85261f6c6f2881b056e1f5a3edc81d056e1f6a760c87310ea3afe1c080649d6b2a5c2cb858f0c1e13d42798eb49d7b21cc43a8ea69d6b2ca475a8ebd056a0adc75d89009d6b18a475a82e89d7b168428f858f162e09ac0188ebf10ea3af275fc2b900623aec3db8ebd9d4e0ba275dc21f05d12c5e3ed89550fae0ae40328ea71176021c0fd4a978b42165c314858f1d7213a459482970c222c5c084826b152e09344aa892905d20ae410f88ba9d73165c2c7860d0216183a55ec2bb11b12ac655e813715613ade38283b09d6b207440d8ea69d671a8433746a38ee61a8a758c87910fa0192757c0a700c93ab63cd8e910cd53aae08580649d53100c1f74ea7844608840324e8d81e203fc1e34e7d87220bd418c4e578c3e08b408a8dc308261b9e37386f10e551d2e31285eb0a9a1952394c6210592192220ac5e30e510fce20a892f07e625a4289850f0a160b64155c2ab0ca91c4e3bd8712882b10544b38545117a071c2a0895308ea14f44b086210a4a0ddc284874b0f2a1cc437a87590ab616ec17e848f03c20d82717c72f0e051c8608581bd0c8f02b403246338de21b9a20ac6470882188471789691cae18cc3c287950e4211644a481150829395e21a8459129138be32384411cfa22f42a1895308ea18842928e2f0c8a1e6c721c7610ea2072c28446479cae25a421b86330f0a1e543c986470b063a32323c6211c86191a746ce5712d20b3c7178e5712d218843238e7d117a150c4a985b508ea18843c987990f2a1dec3c2876b0c66162c1c28e8c9caf39f445e854312a611d429f89610a1e142c32c86531d320b0c2e785eb127a256c48f822d01be062c13f8e571d4b1b3c748c7610e853a36288850f085e)) (q (ReplayFast.packedGroup 6 0x1d5428446758ea61422337c74f0a11055e34e8156808b19d4022466d8cde0112330c66d0089001633080048cbf197c0024e6d85fa14c42dd836500fe07f40b2848e8e471e243918418853b188414e42a58c420a9214fc621053d0a8e31082a28c5b186c31646358c3618d2326c61d0c99106630f84188823187c20844138c3e104a20bc61f082d123623a848c891f11d42474e25807e389270bc6251d99168631285a08c33171430c4665807a1992421c47f1085145e31185169c1b010c73e4e078c4a3a1a31dc6230c7538063128e9e9b8b189474c4dbb835e38526cec47d1cdd365e0188e169b2b00fc74040bd8c4e02f21e9c62907a534860d78e0c87c706d41f141938082064a0cbc041032d0c76021831c8643010c190431b80860c6a18cc04306310c7e021831e89f3010c27c46578c4a195a32ac6250ca9196631286588ca71894329465b8c4a196a0cac041032905f6019817c8853189c21444278c4e109a159c629056510b6313842c884b189c212442b8c4e10aa0b1c48302c50be624082f8812700f404944c388fe130a073c03f01cd03ae01f80ea81d300fc0744091807a0242046c03d01190226017808881a700c406940e3807e038a250c47d0941129623e84a4898311fc26044bf88fe12fa25ec47f097912ee23f84ba82f700cc0bd41838066060a0bfc03302fd06060198180860300d41804305806a0c12181c03506050c1e01a8306855b18a41564d1b8c3636ea251c47d0945129e23e84a68c7f188c31f46398c4618e241cc03d1071207e30d881e8d9b186c36641918066064228fc53b0a3d342e0208e6c99e700d46ce42a1857204546f782a0990f177c6ca4b8f83c6077c5c747018ec21c041b84c5585ae11dc2ef8ead1ce51d46739879b0ec21d4423b861b0a5e14225fec1c3038a07dc4664bfb9302267c18f8091062230b232ec65d00092e563b08ea08117301461f8553185d01e6045807700f2148a5c9c51d03aa074c2d48b7187260e540114b6d826a04bc03780888e0718741b6864d1b2e1c0a41cc0a700f2023240fc61f0c42271a3eac4551bc6386410647a38b8613a430647438552148a36ec53302d2079a366c61f0c3a28a235bc04307d918be2ec864c8c2f11d423b8a2a893f170c6e2849e8c2b18542c68616842311cc101c4091c010646026801302fd0096018803318ca00920c7c7a9058a1eba047c4770bc21d0a023c7b90f521ebc23b85e10316072c5b640258a2e023c0c880350a3e1adc0128ecd008e1f5c3e787ed0a5e16d40e58202808f145c0128ecd011e064435b80350a3e16e40238537031e206c43c81c504070b34108418f8a2e023c0c886b7004a011c28b8ecd031e0b2c16b882c831f00cc0b48d06808f064410182cb0d990096047851703221adc30d8047001601541618025031e3b2c31787cf0fba072c1168793053918be02380550016145c04781910d6e00940c78ecb0586186c01a851f0c5e1b7440d8863038a36c43c9c18b0dbd1b7628b808f03221adc012862f02d211d400585370b72011c02a818f0586186c0e287931b621b743ca87310d521e1424781e906ba18d23c9c1691d9600cc685881e8e87062c25746cd805e00cc71f87ae8d6f00bc0198e3f16521f3c15d87ae804b064435b80250f95084630d8e06804b14dc161861b006a147c01285f30b721fcc3fd87a3039608ac6d8847502d21b743ca87310d521b04246848f03ce094c12b81ab0662084407b8e128d6f00bc019862f1c7e1e92317c2c30407064401780331c7e16e430d80350a3e1ebc3da8db10a5e3a3a0c8c7d5008e0154005818f1d9600cc0178ecf006a147c0c88ecd040618bc35b82bb0fda1f74169818b19e607945c946b7806200cc3e287a50f720b4c0c58cf304a23152317c04700aa002c0c7802f006600d436687430bba18bc3eb87dd038a0b4c23a818b1a4233cc5c9848903c212bc71e82048c5f011c02a800b031e18bc35b88628c5f05a4169862e8e8700cc3f688791da2222a366c7c50f721ade169818b1a35080e019802f1d9e1fec3e587a90a5e05a40e282bb0d6e079c02380550016063c019862f040633d235bc61b0d5e1bc43c88dba8c5f00cc6834191808e0154005818f1d9600cc0178ecf006a147c028800701162ff40c8862f05761f740c58bfb03ca2dc2317c00700a2011c045803100661e943dc818b19ea09445d64191806a147c02a800b008e00cc0178ecf031e3b2c161861b03221f5c3da8863038a062c6dd878d0ec21adc1064191806a147c02a800b008e014c019802f1d9e063c76582d91da6177400480e30586186c29785b503221b343ee818b19e21d0c3b0878d0c5d1d0e0e28475005e00d435b8743040a12bc0f0848917291b362ee82c3006608a40b48cf103161b342f48c8710711b362da852f08ea186c76b86cd0f2a1d9c3c9858b0c9a0e1422084531d513b5e2da84750c36164c25887950ece1e4c2c5864d070e1104754cea91071321e06f8c868d9b11d439886c1091a094c26282810c1d12c62da852f08ea186c39886c10f0a123c12b83ad0c6906462da852f0bba0b0c765861b00661e943dc818b19e218bc11484750f1a1e2c3b0877b0e861b3425884af04ee0c242628489049e064276ac61b0c5d2ff6019802f1d9e011c003805101161fec3e587a9057605a45fe4ed3808e) (ReplayFast.packedGroup 6 0x183426284df08b626a47308dc7134d37ce09b8c989b8f265c22087330e4e297c06e8dae9a37049c0574bfd836a385206ec5bb01b9267e0608d34880f371c4cf840700c2346c2288455130226a41c884011b8a17b428c8bfc98df0eac6374dc7931a112c68dc99f1a35364672f841088d310fc2344bfd87de36c4216499f880e018477a80e913022ff44d38441133e371c4d28f17131a11644d48d910f361e643cb8e910e6a397c6f94f178622177c23b838f1e0619ac2648997031e1c943898f0587f20f126e3c99f1dea26045fe89a71e0a17046e3845e9e2b15042e386389e030cf419f860c81bb149406e4bfd97fa260478a89a5133e0c442ef844107f20e1c78083c5131a1c4c22c87991ca626a278acbfd0882267c4c08f0513523644789c7971e231e1c787c5b71e1b10dc76c4bfd88b62ff2785c70f0ee93bf631687870e21127e277849e9dcb37a46e489969d531874167822b0c9a1da43cb4e9b8cce1d4a6e4c2fd18a9101e74d840708aa26a2203ce9b080e372274fc7870eed101e74d84071d52371274dc4071a35372622889809ae702fc69ac10301c5346e74f8ca180b23a6a203c4071942267c4d28ee513020c7c1888efd07f235ca650c441080e267c23b8ef51302177c78289a91b221e6c3cb8ec31d221e1c785898d063e0c443358e71034232846e489a69943201c400880510060a4c14b8de5123a03a404a8ce31a36328407788cd1cfa0dbc69a83351cad3c2e207845e9e0b110422c8f0513193c260e084fa9e0f07447314f0588ee177c1888f030cd613141c785e51e02269c2e0860d07ee0f14776ceed0e213c0e3a28e2f06e13c061888d9f1dff1c043934ef9871e0fdc77c4efd8216103277dc38f07f23be66cf8ef7878a3b8e38987249ceb3bcc7444e4980ea024a6bcccef19ce17dc66b4d458992350629880dc998b392462ac4311cea1cca3a8c17904d1101e62a875100be33147718407080a269427f8d451b19331602c8451130210141c1847098ab1d4402c805f133e31544d284ff1dea260418f83111a8235e42fb8d73020a338c650813719893bd64cf8ee58882116c22b89a91dca2632779ce1f0c6931564cf87510816017c30a84fb0b8618442f289a9098a101c62a89809c930bec17e89970a82373a344c0e10d121982203c5e900be101c30a8e490c213bc62178ed89ddf1e5c776ce5f0e6537ce6f9818f8b8e15040c74df3934a267c4cb84f70b5e13246f94ee59b221e5c72f8ee49dd701d43324cc5985a3314774c07501193b9e2f286529dcb11043994ee3933e260418f8d769db7171c2a08eda9dc308ac1524edf875e3b7638687389db710f431c4ed98a6a18b276bc5ad1da714d421a8ead1d9f387c3164ecd814e0242750cea11b3d3b0676187269d5b0e3c21a84109d431c9c5fdcec306d91d465fd87510bda3a8422086531d531464225898d072210ec2124ea197f61d4422d8e9f987a024c00b807519da038c666813719593a6e0488c3c9d332fe409e8bce9d1f06dc0c14e87837e13ea740c389082139f610e821900c939d61d78e6f8e121c926efc01f01c51d464d484550ea136c605f80e28ea326a416b8bfb133e18bc3cd8e1b0ea226941748deb1bbe269c6d88de9132d36c62648db09bbf377c5fecbfd1351377e4d482d70c5e1e6c70d8dde9b6326a416b8db1187d063e0c786389caf011435fc6bf042d2ff622b8e6113190e561f683eb072a038a3a8cbfb13520b5c4cf862f0f36297c73787511cae17a40df8bfd09f539be2f485251cde269c2e08541132e16ec17e860f098a122a737c5250a2216dc73a842f08662634725c457072210923a8ce4b134e1d4472bc4030c29392e2e08dae8ea317a43a88bfd8b86100c308475193520b5c4cf899709f61d440dd8bfc9c93170c27d4e3f8b760372713c52f0c692fee174899f100e389c18f8bfb014a30b2713c311130138860e582a49be7177c25685f9078232ba6f5c1bf09fd377e4d482d71b6230f26ecc0a50121370e0e28b949b63083c4038803014a082403281c504322332693cd27095635ca6a2cd450bee36126c7c2ed06392c5e6d0873e81bb0bf424540d981b2037432e866095bb0fe42fc418f88721ccc4c64047831e011a3eac61f1c411e563148dea8f1318846f947838c36377a150c1c7054101e601e80788f0311dc58b477b86fe3b023bcc2c71cad1dce1098e4a8ee3189c6c7476f85a21f5224fc47d093d1db623b8adc8cd7177c33547678c4e3a6a155c62505551d863108dc28ebf0b246ec462f8c3a18ba3abc6211b611d5629f8e3e81cb00fc072473d858a389a324c61d0c911cce30f8e48891711d424540cd80520332256c477095905b6015816c82d700ac0b54083804e020a070c03701c1063601c818c862700ec18944af88ee12ba383c7890e0d1cbe3c487328d3b1e5434e470f8f2a1cf2378c7950e1d1b263ca86c88d4b1d5c352467b8eae19ea32fc7730cbd1a063b986808da71bc436946c78de21b1a357c6f10d5d1a4e37886928e2f1cbc38b470d8e5e1c3237dc72f0df51a4639786908e931d843af41578ef6055a39ac77b0ef11b0e3bd86c28e131dec384471f8ef61cd2377c6ef0e3d1cb639687488d7f1cb435f46a78e5a1a9a374c7830dd119763c0865c8b171dc42c547538ede162a3a7c76d0b151a763b3858a8a13))) (q (q (ReplayFast.packedGroup 6 0xf2c1848311147617ac3a5854d09860b0c16c818513be08b413f427b885e036430d8f5d13da037c2f1827b13860b1c11685b7070e1e0c15c82b711e6251c3a28a1f07f20f1c38887190e0e1da436983b108ea09e40658a0f050205e413347458bca3e0a13dc5e301be0b643a58a1706223e2473887450e8e1c5c36983cb0b123cac13d4f8985b21d2c0c58a169ebb10bc1c484110e4e1c943958e1b0c661c4c75a83890c3610bc06c8f8f1eba3e242db8f8a9f23037c7bfc3f9078d3d7630d85e51f063dfc7c380df0bc60f2c1848f590e96153426182c31eb93d661168f589f0f26dc08a873c9eff186c7c385b91efd3e3e38980d905b20b943a5820f13fa3e3c7bf83d303863e327c7c61b045216e43b585071f1b0b441044f8b9eaa27744db80df07f23a8a7c4c5e30bae28027c3c9fd1eaa26dc7be89d49f0b14d47794f838b8a0a4c3084f818a360f4a7bfc9fd127625647bec0df06220f2a4fec5e10bc627f27bdc10101c53de611b8e629eef05e42504f758bde12f27b9c5e10316023c752cea504ed3dc615d86349edf11dc2f0876a9edb08dc1564f4b85a23d2a7b5c1c51cd13da60e382b91cb93d5608a822d1ea93d9e375868101993d960758d9501820ab27b1c69d0f093d862c28b949ebf08b420a4f5d830a10527adc18b1a453c8679083c69eb308a44964f5781be3a8a7aac7790826141c74d4f5393be072c1c487789b9717146e54f518a4207ea7a7c0df0bc63a8a7a6c10501d13d2e744814b0d261caa7a4c38f03961de27a3c1b303293d16285851305553d0e2c685951c6a19527a0c1d31b553cfe11b826a9e0b0e1c7824f3d82f23cee2a184a69e730b6406e4f379d9e1cca79ac5fd0e6a1b8278cc3f7050217f278bc387075d3bd60e88daa9de308dc2d442458e121cd43b583b1048a17f26d4c6670f3a19324c6c5d11b51101e3cb87870c59091e29785b50c5903760e883d281b3101c06c8f331352115406e859301b2091c4c68ef5134e171c21c8997084a0bf41a78ef09deb10dc21d8d88848f036406e84071e6626a478c8f1681bb101c06c8f331352115406c8247131a03744d384390c7214442a08425132e0e5c17e8ef1860a35ba06ec0dd134a101c06c85ad1e6626a42e886450f2e1e1c7788e3f886e3622123c0dd134a03642038f331dea26a206ecde7134e17cc21b89a501ba263406c8247133f10ec23642478b6e101c06c8f33135211fc4d285e701ba263412389810bb60fdc4cf87990c89267e1c387090e260ebc79382fd132d063e2f3818e848f189c1c884030b520fbc4cf861081bb101c06c8f33135218741c485b708663a0439387250cce297c384878f1c7e0fdc20189810bb603744cb84750a5e091c3b54e3f8bce183426f8e3f0a62265a178c2f106013cce2f58f318a9a194a797c5bf0ed53cb62198da99b521042794c2930c1d39de73b83c69e4b366c3224f238c5a3be63c28e8b082138fe26284df1c7e265a746c2fd0a6216ec1c383af0e161c1452f86f109160f14402c4c5061212ea0c7c4df0c9503762f384df0c9618341848ef881b3110420380dd1e4626a40c7858d0b5603644d385c1134a174432287990e261cd422b843913020fe41c385f9078a131418484bb0a1618fa06cc44108ae0362400c1d109cf047c73140d98b56260472987970f0e3bc43ce86910f321cd4389879b1c36176c2c9858d100220141c384e7134a0fe42fc85fd078a0f1c26281ad06120c3418584bb098214640c2842b021e0b5c106814b041607240e6809d01b1139e2d585c31e49063e79189a90c3a037422084e7134a1744322879b0f2e397c0c780dd1e4626a422084e7134a174432287970f321cd4389879b1d86101c7468f289e570a041714f298f0e16b4792c9970a5e10dc3164e8d934a115c4c08441090a16b42548801100a0fe41c385f90bfa0f141958e8d035a136c39680451b3b0de41b6464b897613042858d9d1e49139e79189a90c3a037422084571302394c3cd87971cbe139c0c7c9a70872063c31c89970a621444289854508ea2e5446681c70c9625d2706ce411da9358e08f82b099371c343c744e79e4626a406e84571302176c220864501ba115c4c083870b6e101c2f384e71e4626a42ed861d0c4e110423f87990e121c4c793899708ea1dac11385a908360e5c1cc8e0d060603ac17e8437075e326c1e08d62848f089c2db83b10c6a032c1238dcb12393c9e2f384df0c1a183c1fb8295078a0c2425d84c10a163c9670a815909413c8e22c80dc9dcb0bb418c429f9daa36f414f4dc785fa0ebc1af86f90e150376220898d1b8e260406e8f19134a3c8c78c89a50b560e3c1fc8ee49e3316ac2e085c3134e3c6c4cb40dd9b8e26344c0844101ba269478c8f239dae269a790c7170ea53c6606e89a51b8e26044c684411e32265c78fc5af071e0fe46e44f1d8a9a17ac19e834b09753c662a08dae81bb101c6e3845f0bd626344c0838f09ce3c644cb84410b7603744d38f1b8a5e33166cf84331d9d139e20484e70c19037622085bb0e661c9c52f80dd0c1a13146a040dd8b7611041fb84610c7203742628cc49e3315342f584df0c1e12ec25e81b30632008470a4dc7931a110422d89a91b8e3c5e4d28ef58ba2373677786449b8f116c4d4898d1b8e17042e189a7132e10cc2978dcc9b8f100c20385ef131a) (ReplayFast.packedGroup 6 0xd4472d42b188420ac2820c67114e540fe2a181faa07b133c2fc4c6f9ade31bc6c2503b8c661e7c722503988ae02f281bd00b0bf112b62fc8f0b095940d611d80bb04dd095636187350ed609541d085fca06717ec39a875ca0630d7c1b9856aa05f13742a4856aa05b152c6e2474f972a1d3a815cfb51c8940a652f8726a04f0d94812c6fb0e71408e22c8652a04306ec0c1501f868a0c1a80ec3450605406e26f86128af715f42bb857b0b563ad43898279078e0a041fb86108ec71bec3b15019838e0a7280bc4c5041e155a80ac1bb09f54016802879aa027115c1f5501182f2150c0fb500f8e5e1d6a7e3cfc70f314036267848aa0171cbc3bb50099b363912067c23b019e09aa803c0d11cf940163a48556a00716e415b8ed49eef150c7bb4e4d9c9a1552800c5b70c593ffe3a386d304fd3ff627a802500c9180630286010b513fee06180c10b5109ee27d827b0a013fe611e81d31cc53fde06682890db61a127fac54309413fce08181b3053115762b1855d0a453fc629d84fc9fdf119c2b84fed8b96129a6c3c54d0cb5349e6938d869fd70cfc18f4fe98aa63632728c5291ca13f9e19586709fcb144429081f689e30c1c180840d002a13c41014fe39d221d3a7e5c0a31f953f8624d8302818b03142d44fdf82ba05fa24cc49902fd3f7624d85009fb7033400080829fb3182c14c4fd78d463f5633c808280db01b4051808c9fa715fc2c38fd19c8a36d414e4fcf836e05fa728ce510c59198e01a86629f9b126c1834fcb80da02227e4c39107dd3f1e39a85fa8eff1c5c3bf4fc58bae17544c24fc38bfa3f0634e87749f7f08b43c14c4f805200b40158c4e9f7b14dc2db8ed49f773a7c3184fb98b3a169c1f74fb7839608226c7c3391b1d3ed639a87989f67054c0b54fb183de05f2002c43b00093ebe0c5876e9f5b16547314e8586120dba345c0cd0cfe1a2a002c005087e3a145104fab8d8609527d4c5c9046e36bc7d3c5131cc53e961148f6e855f0b641574fa3870e3e42157c2ad055e167428d86549f4314c46944f9f817e039a7cec22904f13e6e0e282089f331e746dc42b38a360aca7cbc5d11bdd001621f80049f03199c3ce8f809f2b15146d74f939bc603627c6c34b0a013e2e0b485bd09193e1e114876a9f030b3c6dc4757856e1d5a002c40f00093d1616c8f431e8a36ba7b8c5d30ed53d762e48dae9eab0b2c0e587609ea7141431a4ecf82d2094a694c2fd091d04460bc826e800b0014510811101b210bc7a94111800a288408880d91a52292471ac5dd05aa37c6777864c9a53036416c82d11be2196c2f68e35140500160028e851a52036451185dd085e270c1638ece9a5304440028d2901b13d2e0c584148b171b4c2c54f378cd21422694cf33142e062c6948f279bea06540d982e89d0b036400281111d0a288c16a85dd085e3b3e2db85351bdd3a1606c82d905a237c432d85ed13da38d67b28e849be3146c1578e4918351d462e587509bdf18b4720864c97270a4c44bc2db05c5209e019803104cd208e5c98e62800b036400282d50bba391c326420b81be03a465641138806044a002c42f01b2001410589e1022a16dc1c4877908261414767420b800a082c52385ad0a6a10bc79b47d58b96373a105c005041625942dc80d90452186c21783890e661c943898f5d0faa281406f85e307961dac18484751462063e2e1818e8fab100c7ca43758b7214dc7b8422f987a3924666420b846e1714149826b0196001421780d90b6e0e2439982930e4e1c94748870907620fdc1ba8615147a13140474005822203643ea80051e661bcc11785ed04160b0c32b420b9e6610bc1054005885e03643308f330586186c2db8005022a37bc39e400593aa178400247d582220b6435fc6570cb2167471a46618bca195a187c5370c5908be30d842f0b6e0e247aa89b713ba0fe4330873284171bcc2db80058712186c7aa8827104627540c58e810e4e1c947508e1b1d863a447b7820d04160dc4047822f046207340e280a1061e06ac35f80048de717842eb8a388d2b0b647c086588cc31c9439587130c663d5c7c3427b8bce130a088c27b0222117a23cc5c31e4d0dd62f38f82822309ec21780d90222288c5108de30f2e1e1c2db8ed8822717a47c1411184f610bc06c811106262922088c27b0d9a118406c8111085e044c189cde30f2e397c740411393c20b1c08a85b7071214d47aa8df10b9e3e2415b8f8312c9044613d86cd08c210bc06c8f950b6e3e241db8e61112e226c5238f4b07123a0429a89650e4e1c94395866704520a0c70d8ec31d6a1a4c3c78f6f0ed618d423a850708f211ec15d8a311216150c0e88f8b05ca07ec161831300fe09dc13c811102261f540c380d70cba0de41ba866086273e4c34a836d0de60dc419383129e9708dc1208e810a6a1c9c39586671c363b0c349878f0c6a3e341618f4b021e398c1b881c30a360c241068185031628f42f784c29e97226c44b829b05863e4c34b86991e960db43748371029a03bc04f8327057a19c40e2818704193e561c485e91f06036420886670f1e1e746f189650b723b627c9c2c31e960db40a680ef013e053a7c7c30906e13e361e982e503863e2e1078f8c9f1317742eb8a469ebb259451e82290b723dba13dc461085e036422d827b1442280c06f85e3071e10443928eb50e26)) (q (ReplayFast.packedGroup 6 0x3c0e2258f029df7175477d4f178bc63e42714c5dd1c51106e2db8f168563106c1584fa38bc63e8a62ac38918a937262dd8dc8a16f153485b50a7837e431283bc341217d41c60de90a68d4f03dc353447b833641c210dc53f04350016220800482af11ec0ab449983761262131c1b904c540ee080907687bf06ec1ef4fd983823f627d9c19b1f654036293900ca05f14ec8174fb1836e3ec23f2c1b103251cf6310873c86730ce43f24d878bd6361a79ec5cb1e79145e28785169b7705646dd4d2180663482714c2c9207638a285bc5eb17f9301e09f8c06880f101c82a423b847642da871ce1904114386225836ca1bf179470050dda10212ea155c2d90555436e37382a29fa314147e850d985ae115432687010f353aae0de8eaa86070c0c00d8088a1af06dc0bd50d5869215a4869c1bf0a0143463b486cb04ed433e1a3840ca19b0cec18f50cb9d4e13fa864c5ef0981431e2e184a0a18b15940f88224a187029c7744fcd868a3f32860c551070542fe01a80ab00ca005418150bd81560222585c1bf161542ee03e807b0a4542e605681bf0ad2089285bc239004542d60558134a16714d421a835ea16317b42d04ef18c523bc2857c11b022e395203cc0a500f13c5e21b8f16a15b120423f85a30b320fac855c33b063542a6228844b13e5429e0dc81f4a14b36fc31f85c10b920fca851c2371b9542862708614a13f05c40b1509b890211f41814f9fa136052a061c0c31f3e10aa84ec39108ba109284dc6910f3942662c6859d04d5425e0e5875e8e3b19cc38e83fea12b027c82050938a761282062c0c701894246016832d0ce5423e19e8064a11b0d242a185630a0107fe1a2830083eb07d428981fe9fb3042c7ec508b867e0c6a844c33b0631421e0bd83e902fd4216085860b06961032841c33f063142061768339060141fe0e08064a0fb13a429d856ca0f70cf418c50798d2e053a83bc0b701cd3f9e01d8fe6a0eb00240088064a0e7001c007806484c3098412c85a895272b94549426384b205fa12dc0d304b6098c2d4407180e201cc2914fe187aa41aa7a0c3451fc106be0d78f40a0d704147cf4fdd8b5a3b5236dc0ab00e60222353c0b3049e03321efc3451fb9011602286db0511063601c832b09560114353818c81870f7c06180e69dcb02fc7124de18336054c0b64b4d838206e42504b3586723b92585c0ad1bc12b5e1a483828e7f0f04555472f8e5e1cfa542ca8515ae2c2c1288a869507154c5644951950603e4565494f88fa11fc4a7895309962542599cb33166a0cb45a64a8ba0d62a2c570507184a23eca548c0fd01ea2a42837c51d08fe120c7058192a0db19cc2fb86d90519417e03480829f9f11f42418fce9513417c4ad4a85a0da2a241258a84a0db09341278ad8a0d7069c0d08ad2a0d300b40158ada96670cd41988b32957b054c55e4a5b812e027c52d4fdb8ce219b433c8a938cfe3f6a546ca8d1525419e12f8ff294db00e45365065a0ca2c140ce8af8a0cb06ac0d08ae6951b2a3c1b38a8ca0c72e5437182a2a0bf131c4b04ff388fa120c5544e57813a395a7bbc5990b4611fc240831b07e13c065b58b5b0bee2c52754c47d090606ec0bf4e97966e0eac5ad421b843607042b64cf388fa11fc027804d09f52d561c38ea8903b16642c8834910392d0e2cc85911e012aa60dc817e91532d0c5aa83c1155121be23e847f00c2017c27d47d9823a0464011449d8ba2391224bc5cb1eed099601b8265179d09c61388f4107d3150c6e743e1867a1032132c3e1007630b41f483d9186a1f641328bb510de309c67982ed0fca172c24b849d187d21be1328bb5007630b41f483d9075630d2132c7d9007630b41f483d9186a0f8401c8c031b2e099413185c50b96300460487e5184e21bc61f81b51d2d21be2fb848910dd1f9617683028fb300ec61683e907b20f9419d847087d30fa403080e887d30fa461a803b185a00e460183e3187e1f640738101176a0eac7728c268fb30f8400f80b7176a1f6424e85cb060612d224ec3e10072300c7f98c090bee1f941d5824f184e300424e83028fb300ec6168cf3096b0eac61343e9807630b401c8c0307c630fc1f08105067a039c20680b70b8a33cc30485c3176a309c60482711802093c24487d887c300e4601803b185a29fc53e83e1020a0f6419e80e7003e3fec25c831c87c300e4601803b185a29fc53e906307c20fa42d48ffb02c212d40c9805f01c512d601d8c2d07ca30f453e8a7f07d23fec61a8039180612d482f8f33187e22a42fb8d35181122a622a88a8a0c700e4601803b185a418c25c8a7d14fe3fec0755063986a00e4601803b185a363c61390631bf20f8c60084a5187e122441a83f910dd418e1f1906302061852831c0e707c6007430a90618366064a82fc4b5097218326cbc1011b2d3d060ac817a847b08f47a04bfd89862ff425d500d8b5e403282ec5e52095416e2b385610a45396e2d38e5a8ee314840e981d50ee1416616c8e069e5b0e242248f2ca0af087c2b650558bba3912829c53d1eb93e1675684351f09414682886150812102c2bacea70ae715d42858572a0a30e04232837f1bca1852335c4770cd5413e2e0863aa09b387c20b504b85b2195274fc62d1d3e17e2824c2290bc61a72823c10301d11c3e3878784a08b1e343a48554a0870b643304e5b885a) (ReplayFast.packedGroup 6 0x17541fc83870e261cd41e2880515b90e7639a85b10ba6132c7b8839d0bf13ef615c8fbc9df70c4477d5223825e04d40378120a4430b2c865521f80da04aa90ec59108fa3484134521b9b861c9a90cc2130411485e3cc8648a42b427428c91ec9abb355c6ae85f71a79484e2989200a4231464905520f88ba40b2778d1351de148363598208a41336fc2c985952411482e1c8845d0859482608f843d1cc6481e290842aa40b00cc018826ea4070954370520185020bf42d8871f0e1234a46a081650bee099c06583b4a1bb167432d42358a9208d2411c5ef10451d3623b818b0e991a7e1c4861f0f161e143b58e8b044e39948a5423589ba43746e74233846a08cc32e869f02d53e0608a844d1f02104a818c53105fa152c29e8e0108821ccc3938a5f0df240c46a051ffa03e0c1c1a0856aa063131481851fd88923a028e5c6211b66472a8fdcd9b093947e6267900d074e17e2804d0090f0947de3cc8e449fa7141c7e951f59f0246828f9c5d11e590e4e1f783ed07260c6a8f8c11f1ed947be2f6845d0cad47b622e8dc4a397472c3b44c3388a230ca8a8d151041147ae1a08306a3d3153425d51e78baa3f0456e51e586860c1a6eecddd06bd45fe08a917ea26b00d401984a682e711f40b94ef1a26a07fa0b9cef1046e0e4c41181ff023605cc5b851e38bda0faa8f0c52b1d25477e0a28278a3bb07d409482669b930e246e451db85fa26fa8bdc38722f53dfe1c38f7ea3b3041c06951d78df20d7a8eac11f02613dc623b8f70a3a71c242db861b08ea350417e876b0bea0eba8e8c4dd092d473e8408dcea39b387c1234783845a16dc3c151cb8a0e161c14e4783870e1e0a7e4c4030bd23f228e4c0610705471e2198e88a38b10cc89151c3866a19c28e0c2fd06bd46fe26282fb1b9d46f648184c7120d467617e919ca33311ac09783f7233146ee1ce85fc8f07178c3c151b98bf20e7c80651b78082010c2614fbf8bae3efa8dac433236518c612a878b0c6146ce2258e8084ab175c1148254a363047c87f4e39831638e28d7d14b02761cca8d6c4cb0ba612ba8d5c543094546a621d811f20710df61be855a9b2710ec08f8d92a34f02cc06651a5805200b41d951a38996174c2fd51a1822a452a8c2c4772309467e1bb835e9dbb3b74247519d8766464c8cdc0cb00fe04aa8ccc0cb076140968129192a23f11d488f4753875e1c343a9519788ee2e528cacfc12259464e21883648ea3172c79e849702f204443a88b4d068a07d40438e0e95bb16c456e512d8b6244b28c8c2fd20192b762ea8adca31f018402f8500a04f0bf4813900ca31b16c417e900d1dba0eca8c5c3770aa9403e267852705fa0ddc806900f0aa904ce03f80cb0265436e86d914aa3130c241b55115897a4454261518787f2280a8c2c5df0ed5460e1028e3d095d46062628496a20308e4880517f8712072c310852b229645b42bf858722e945f62a685eb097945ee1fc83b0a2f302e40695177967608228bac6210e4a1cac3b586330a0e0a9212ac5b104a945ce1a18300a2e3150c0b881f69e070c44781866aa2df188408a916d8862455a880c1cf22010bbe23e85431e7a0bbc8b2516b80da04c288dd11b024145a6019802f03e9459e09080b9026907fe7f681ff09413dfe2ea8f7ea2cb3cf40ff8496a2c7007c0905161818a0482088c5cb0221457e0fa812304cd44fe218913e9f0f175c7c3515da102128a1d0c3a10d39456e2f78842a2b302a404451579c56448a8aac12303f9454e104914b22a3397c359514f8a722e528a6c12304be07d2603cbe9180e2eea8a5c389089610628a4c44b0e653c2e0c58f0a9cb7132c3b647718ee2396c7315147948a28bc2648a3aa28b133c51f50d188ee17840c590d0a27f16ec17e913f2245450e52f86f91cd944e62189138a2831a74398513fa052123a89ecd3501c6034413542ef85de148a89dc2ef060944e62dd8527099e0e2417e848b2052105a89bc13501522db289ac173004544ce1778300a263170c26f818f225f4204252512d8baa0fe42fe512b8212034a18bc043062e008a894c0630819449e2638a4281cf04140735125899628b2891c389082d0bde17b839aa243288c2218a049e17174c26584af1e1617ea88fd1190eed44761888f031ce1446e00d839aa233187c1c48768a22f3a447384d919b221e5a88ac33f0a01444e10f91118a7e15c2887c1cb045a44360c58277040a442e70d86ce973f341c0f28b9ea21313142ab5107a08e2f3a03bce49012601dc7314101a08e03a4080826a873310ec88287d9084e10a41cc8351004544161cb834f0849440e01082f5216d44060b78162a1ff08dc78350fd84ce3f940fa8123085543ee76a8dbd1cb93cde79b8208a1f314fc0e881f6a1ef3f1c24e50638c42418a87ac1c10a014016293849d099e4012752c18b1d4a43ce264808ea1e310ec6b150ef8b7a133c85f4f9f88aa3e7c3264e75886a39d2876c63f1b7e142c2c68654a1d710e422c87678c7e14443b35033a066155a874c4cf21cf0b4c85f8fb50939439635787909c1b38347224ebf86fe3afa862c5e103163a9486250cba00636f43ab50c5898e023a80cc22b056a406285fc2830bae17ea837c1bf21953ff62798ffc89e30d0c27848238c52208a203c529080d06360d0818c84b7041c12d4ff78a1a41ba7c8c0f71fed)))) (q (q (q (ReplayFast.packedGroup 6 0x463447252cb80ca0a64043817903e936468dd84491b21473e2a491cea593037c4f852c78522225a959c2911d7d48ae6d9928a9ebb15147ae476788721d9a7abc93f1eae252a0b1c277030a058a8ddc4490c993836227864c825b042409644e5a22615b42728ebe965f08b41648e0c91d710ec95388968eeb1dd447592b308760b24116861d0bae16c42f9922b258e0a0495382dd08822cbc6af87290f321cd48dd876aa58f190c44b52bf80a6034489b522b8be610ec2d882e9254e11049158728a56716c422b82c90c86175c21d846d112e0fdc140902ba05617f2475c77511d64acc95f52c38532014c0839136a57f4ac421d820f0592175c2d8849d0f321cd495f82830bfa0fdc23684411c33072c70c52bfa42e24fa953d2c5021611b294bc45708764afc95e4f2b80b6016414c48eb8eea4acc958864305b64b1c7959297043e4a9c4754f2b9e564b0a963c20f038e0b2432185d70be610ec44b8291258a110470c52c3859208b430e85d70b62463424e90f725862cbc3cc84c50ed6125c1c389f8a52f0b242eb8a0308a6496c3899296a58b11b4867846ea587485c47552b3a5661dd2960c1eb03e2148a95fc0ad08dd4af622b843b08da11bc2008382a577097c09a52b18c86402616d82e485c30b6c17047758eea49b44e34f8f9c220ba23bac5d705921dd48048f8ea54b02e48954f8f85923e3c24e8fb525493e3e4a58f8f14423f4c47b864323bd1dd6958877524db175c2d8926c8eeb1dd45104fe388ee3f8c04752a7859208b432185d701be496c44b871905024a9a95cc4e30bde152418a84ba8eeb16c442c88570c86225c148828f1d7e1dd4929c8f723bf0b6c916477585020b242eb81c70eea17f42fd83f7098a11c42b9844105ba1ca459792528eeb0b2411687770eea36cc6cd86c9054a477c39452b1a5620b2495bc49d0b6248aa95ac281041e0ba2958c2c9045a463450992b125694a964f892a512954ad690b89f09f1f0b242d8849d0f2e1e1c786822d0b62252c1418f8ea563172c164849d0f361d24761852b231613142658a1b0bde4ac4325475388ea0bf43a952b3887640e40879096a42f0b5490b52b186ee11547424f8f8bae0b5424e90f70f361e6426284cb1d863ad450d8277030a432422a8f8ea49314a4316878b0e6a17ec73f8e50821b03440865199a33204c41b992489f37084c7cd52af9f4627ea805d191201643ba81fc1d1207d4ab6084826aa55710dc4e8516f839645ba7cec2831f39484690891ec9ddb111c77652698b6211d49344ef18b963bc272ec2830c4209542828503240639723b9c4cb03161dca954c1cb25254a9e36982789ba7386c6e952a5850644b2951ce491872107c61e52a18a9217bc26e84baa41310f4904472fa1e61cbc6a2529f8bde1374421529d8bae0fe42238f56a5370b0c93951f98b6247e294cc283181149f609b8cd2a2eb004493e4417822a45d420b40c1818203aa949d29305394a5e3cc864ca52b0ae47b492939b7a18d2918c54924614a462259244a51f111c92251dd82f24772806c5b105fa4032946c5450c7d4a2e087873ca513061413b52199c364862943c5930a2210aa7e9c2b51fa5485e92d84530e26485a87ed1dd21f9095630d85b105060adc80190fb0f16141c12a52858c661cf281bc5290c3616c43168f630f1a1e2c52f8735206d390672092268d871b0c1295283819e03aa940c43d1ac545ee2d8917aa4ff14a4316527d8096034a93dc4771c5549e6220865aa4e314a4938862ca4ef06f4707527580b20892939c44d1be13d8e23a8f63048d49c670f914aa4df175c796526da45649b28e7c53b09ba473a7d5cfab0f153a361fc8e8ca4db0b4c72250f9843e43e2785c2831e1549ae6e790810c9549a68a09190a4cf17448cd524980fe0d8a919c5d10b6249228fbd23309393f4e14182c90ba218848fb8fd304a9492e164822d084a10ac220810f249619328c6d18d0939499621e923a843706e471b821aa4c7071c15a8e28a4c3087c69451cfa39e12fa92fc4cb0bae1d0439a91ad04e617ea92ec3770e05496e2298fa2a4af11dc92b5117a22e1c5292cced91c82394a7a9cdb30f0e3d4c14e52578996479a92ac53b0ad540262d890089f5f07147d752318a7648c2929d24d0f3540268048f0ca4a310dc203524f9db21e146ed873ca373110492250378b62133c8dc4fbd838e0ae47de8dbd0539403626790372019493631081c7229d35162d88d44a49736d41525249889a491271ece3d0419491e0c591aca48b0e2408a841922eb0b1c116811522e9490e2e88644a3cf16c41c391e6a37f11fc27b8b6a876b1cd438485b1076a46fc2fc4eb78b620e1c1fc869d1d6d090e26785270ba216c4121524189b24102246c2132009090e3cd8799231a297c39a848d048617ea8cdc44d1b9939be1d88e6f0821463626784750ba218742d8879b0f32297c39a91b90ed534a62988d291a8205942628e370ad9409e295838922724634813810f233548fe8c8923d9cd21cc291dc53d0c7d48e66ed8730a46f045491ad175083138661048e190c8948ce3cb8db3203148c626e856ca45f1b9433391c4a45b087c172522b8f2e48a63c38f0c885b146c0fd43518a76373a08ec11d06a210b2913c4550c89489629f81fa9fa31e1474591b49ee3397c8e24e0d9fa23832402c725078b) (ReplayFast.packedGroup 6 0xe142a085b10bae17cc11692651416136c7b489411e1a14d43c6878b0f0a1ab439a8ddb0bfa17e41439201098a27ec29d83150b9623b425083b5038e0ae47de8165019a0a8c13981e90cfa01a40ab865c89b70e1c2aa9265141616c41fb839f08763c3429a84730f1a0dcc8eb40b38a8215442d885d7045a18843ea8f63112e3da4778850708ee140c316878b0f0a1c2439a8ddb07620ebc2fe85f906620a1426d872d050e1a1406680b31c793bc62eb87d50b623976310822d165b1dac59648978b62175c310822d0faa02f439483f91e1a1e2c3b58897082e27ca3eac0bd0a823bc41fc85b10e52175c1168621259a1d4c51b87d508ee2d645b08a4308ce40ba3eac541259a1ca42d885d70c4202f477883f9045a1d4c51b853b0faa28a421d8e5c9de31ca49668a0a965b1e2c76c4541965a02f42d887290bae08b414d85411db21e2c7788387140a14a481b929504aa27ec4768941092e0b6c26292489de310ec2d885d7045a18845b0876a879300ec01b83c8912f10ec5b04541965a02f43948541070e282c5028edb201e27ea2a0cb2d087602f439485d7045a188444b83f90a8229248068a3716c239761fc85b10e52175c11686210ed61da434e8eb70dc21ddc38280cb225a0ebc14182fb12d63cf4488812f038e043c71ec2c70549150621d86211db648cc96c85450a82356244bca0b140a3b6c93489fa8d8708b41638137054915561c4838713e5150615a911e853f150489a40bd8aaa02f40ffd1ed0a3210ec84e40bd817a155471e842f053e16c422b846d07ee1004202843703fd0e8e15b8e5c83ff1ca414d88ad11621b0c73e9008817b155471e80bd0e52175c1168621053610bc96385b10be6115c72581ff08da11bc44b913b10720fdc200838105020a3c2fe8eb10eee11d43b483a3184d39b609f8ca883ff14ec2e5839108ae10ec18a846f112e109488286db257607fa71ec5550722115c21d88f188de109441c8c388d871ca42eb896b12220a0c1638f3520310e7629b9294862b459400a853b0b9644d410f91651e7a125c0bc82ff09da477487e42ef89ba128a14fc0bd24ca155205ec2c70aaa189c21d8e4b0a22148428c8457017a043c91982ef023244141c8811d0b621ca411688f1062a14a47de829f056e1fc43f688c1201e3c343ec89570f1a1b0c71e43158aaa115c1c8811d0876392c88280bd021e046428892330c4e148428c82ef11e216c439485d70be608b4310896b0a560ddc1418e6d073a290c2f7831507ee3b942fe83f50efa0c24761836a862b17bc23583eb07de0c540718e9380b20e0a736c43b257a3cac6a14e3d82e23f92478c5110e5223c421b85b1249d23c64588ef1259d0bbe2d88729045a292416385351e1a10dc7de82550f1a242c4b28a5f0df20bbc7368a308d871d2474945558d864b4c47884370d8646e471e439d89960e743ae85549c7b17b422d86571b8a3ccc161850b246638f27b7c2470e1e43ca478c6c3237217b42d885d7045a116c7998dc50cae142c28d82c3246638f47de8f6f0a5240dc316878d1d221d24923852911e2283412a901112893dbe50b81cb0316083491486b29c7b288450d92470396062c71e484d8b62175c11686211f763d8c7de8fbf056e4b6c294862d0f161cd43b58f6f16c223c4426884f128a401c50652db845a188450b8a0f11e6251c8c08fe29f77175c116862114423eec50d52d58866105a8dcd2d5085e116c2378ecd14f60e242d885d7045a18843b586e11ea93eee2658fe29ed3175c14182b71f7617f2361c7290d863da48dc8a290e5208b414d82c71f7a477c47c52d5871216c42eb8416a3970d7c1b984709ed31ca436191b9145210dc596c7292372472c23a8a150d8628a4511852910c221742d885d70c5a1e2c3c287351bb62cb47b4825511f2401c4a64b2d85360b1c16d8b2ca3971ca48dc86c3145210dc310822d0b62175c39486c3237228a451185290c5a1e2c3b587350f1a1be481b8a1523960e7c8cf51cb8e52175c31085fd0bf20a0c262894d092e23e40e3918c9c6708b471947d5871216c439485d7045a188488c869d0eee1c142fc85fd075e131414182fb0faa25aa8dcc5b10bae4a4288fc90b24d2240a7e0c96512ae11d47e0903c8d8710fc91d82c7087e16c42eb822d223e4a34361838923961ddc8dc85b10e52175c116862125b20a0c96a511f887e16c42eb928d0d8646e488f46c39e2a1ca450a88f90d8636fc2e4894ca23f10fc78a85b10e52175c116862107124b6414182b525aa447c48152d9a5ae10fc78a896524d2255a96bc43f1fa54b5621f85fd07ee11b2969c45b20594b460e5829ca59f403c51b52cb91ce403c4725199821e4662919c43f0c7d477614892caa12f045484b5017807200dc13f5011892e405c8084e93841e3a4a8c6c53517291dd65a682988e5348cc394829b0ee9401e24b81791e7a13141a285fb0502099c80391dc9c8718847214fd38b9236fa361c5af045a0a0c0b49019056a1b0c3704729a4663f4c39482c9045a46346f4843f0c7e36fc2a285c911de47dc4a14fd38e5210fc91d863f1b7e15142e488f31fa6251a966c43f247542fe2d990bea49718840e3852d172940f62d7903c8e530b242eb822d0c4210e46f48767247618fc6df844108ae14442a285930b561ca492587990a0e071c3b5838711ce)) (q (ReplayFast.packedGroup 6 0x115c7e446318b7635022fcc5331f15098e0ae8262848b16cc1224541898a132425d8a428a0f14cc7c581690e6d140e2648a3089b70ddc6ee44d985d2087c5b64417886e1e0a1fec2e90ae20a3c95943b58876146421243b1a466142c6df858d0ca50e8e1c492d4854b17ac8f44285942a40bc50e4157839645dc71940bd821e04aa059c621045a175c05e815707460a94141828501650a961fc83870b6217cc1da40b38746055c05980bd0b621ca42f983b1086e0e1c217822d0c4210c44a584591e6611b4962895d00be04148c282c50396062c0ca86e1054a0f2693e8c8c876310dc4b54285874602cc2178f15247648cc6df850b0a8a16341d8865308820a121d8c3a307f20e1c0ab85b10e52175c1168621223e3f0415a8283164a46521d1c729017a02cc0ab83c907461ca405e80b302ae0f24141842f0be60ff420b83b108b23ccc95392c513fe017c0c581951a31105e05e80b302ae1ca41e4828307fa10bc310923b1e2a48cc876854505864b2c15a9019164a480a1fec729017a02cc0ab83c9085e282c91d8f15140a402c4fd43c9928210c421b893521d624fa10dc21f04350ed689687770ed22c4c5ac810b071744a414c4287856a24420abc0b3086e055a142c3f9070e02f42d885d7045a18841c5415782ae02cc21780bd0be60a1c22c8284850f17cc05e80b3085e4b5c2d885d7045a18841d8838707f20a14220924525920a1a1d8c43113e1055e059843702ad0e2e06f828682af4b5c05e85b10e52175c2f9822d0c420a6c505838707f2055c06f88eb08820a1e7d187110ed22d647a68aac82af1ca496b85d7145216c494840b382ae0e1c1c58389017a0a1c49a8385016610ec22c88f0850f02cc05e85f3050e0ec42a584590876408c96292a708da16342ce92ac87630a1c05980bd0be6116421d846f258a0e360308e92850f055c1c48387017a20cc41882870b62175c1d88f0d0a6a1e343c58a5f0e6a0e344f6929511c6401c10f853f1a5227a21c6c28702ae0e1c1c480b3017a16c4116838d11c63ef4161925f0e9627aa1d8c28702ae0e1c1c480b3017a08b46ac82b911c60e344f6854b22263b3461c438d8b62175c29490370c5a27a43c68f3d22ca3a448408021248e42dc4f5438b850e055c2c285b10c420a0c15b863086fb15342f584bd0c9636ec897428782ae0e1c1c480b3017a0a1c2f9837d13e224fc22c843b05064a9c6a1437d887e48cc8758d590a8a24d415a88e2850f02f40598157070e0e242f992d713e2116421d8285a54e11b423792c505d20d1c02c92bf043e0e0a139c54b222509560db82e882cb118c2b541578b62175c0ab816504e6140c316878b0e121c4c39a91a5075e17f42fc8331050e0a141be83c916b22d84233825486fb16c42eb85030c5a1e2c39a85fd050a0a1c2fc833108ee02cc05e8b5916c211842338f33159e2d3c41d909484e716c40ab85d71cb909565679095169d05962d885d70c4208b40ab8f63016602f41fc816508ee140c316878b0e6a09cc5b0843b06fa095429d838b050617dc49c84dd16d10e2e2a585fb162613142b6856b05ba118c7034255817a095449b437d88ee175c310822d1ec62c9415c841713d627a48e888e284e716c40ab822d0bae02f41fc81650a0618b43c58709234a11dc1fe83fb0c423d8c5b0843b04e60df4141841712690df62d8862d0f161cd475a80b30bae08b42fd84c506fa15342f5874b097a0b0c944437d817a095449c4273959e140c316878b0e6a1e343a48e1b164a0ae413985fb05020ba4171820f05863eda139c4c506fa125c47387b304e50df64fa883504e71364820809d06f905963108b2c82af09cc05985b10bae08b4310838b02ae0ec43b4415782ca09cc0ab80bd0b62175c38887770bfa0a0c49f84511e2d059613981650166055c2d885d7045a18841c5838d076311dc5b0846108763ccc20b8a1a871b16c43b4869d0eee1c142fe83b10502032c1748267043e088c0198b6d08c24264700438b82ca055c2d885d7045a18845ac876b0ed21a7437087770e0a17f41d8828101960ba410f873d021e04ac7e58c3484e74b340b241578166059405e85b10bae0fdc1fc92cd02ad059613980b3017a16c42eb822d0c420a6c1c58165076a1da41c687110eee17f4141896324ae25742a685eb1e66408c2208f56876b175c5b08b590876118479984171f750e360b2829b0c4208b42eb80b304e60e2c2d8876b0ed21a748f38eb70dc21b2c3bb87050052032c2fe83af05020a1c142833105d20b8c13382c3202e0e3421d83b508c23ccc20b884c876b06dc6739041012a025c11281ef17490e36945812e82cb0a6c310822d0bae02cc139838b017a16c40b2893f050617f43bb876908ee2d841da8b5882cb02f414d8621045a175c05982730716280c2d88165071a11dc5b083b593fe1184799438d8b621da434e87770e0a17f42fc83b10502131426580cb13fe099c2a685eb1b7612f21c5c5b1246610fc285854516c236fc3b4869d0b1a1ddc38286530bfa0ec47598281019644dc17443158bd62012139c0b3017a16c42eb822d07ee0fe40b281570b621884919843f21d637a42a290ed16c20b0c3b586e12596071c80c82a5022a24d20b2c5d725ae055e0b2843b02ad0596236845902af105c4f840b38e5202f40598387108a211c2aa838b071a) (ReplayFast.packedGroup 6 0x278a58bc1c9162e10bc2e584571c9644ec17e8d6e962f0c3c56781c90b8a172429382fd233e1bd46cd8b138c8a17744d54acf96261e146cd8ace962717142e48f0f14892b3e18785c51cf226924fdc9fb039214bc6eb830e957b17746c849fb861e072423a85c50b921654522852713f6278c30e82d7157a452c08790ff1cc624340e182131e6d2af6333879d146739e44d549fb889247d24fac1c7057243ea4e5ce2b23691e26310822d01be178c79043b581be1e22187c5c90b8a0c3c52289cb0b9217141bb89e9076a28924f4c9f52291275e0568382861f10dc4e589d7061e072429785c513d20ddc17e835f0dee1bd438f86fd0c6213142638a191e660a942208e8493d30ed44e549d7861e272c2e283b5143d0c3e0e4830f2369272e0e485c5148e149c2e48a4b136710dc17e8f0f0f1a1be48cf4779886e18c45328634861f10cc8e641cd871246720e4c1c90b8a172c4cc89d70b8a172c0e481cd142210cc1c4830f139e072c2258778839b172c0e485c5061e273c1da8a350bba275c16481cc861f172c0e485c5061e28444d98b4f146926ce4eb887b9e2639e2187c1c90b9617144eb85ab0b2a1634219887b01ba0f4c15688ff0a36043c1878f710f0a1e5c7458e79238e49e451a487b85b228d434fc5dd1e590f162ee8b2e839307242e88e41159d07260e4869f078a3cca426c33f037614021e2c58d03921a7c2a689d70b96116442683c50866412c4df43c58d3e116422d84410b1a07242a689d70b960f1422089d70b560e2443bc5351e45213634f845908b611040e4854d13ae172c42681150d2921362c683c593d20f14400c78b1e1d1a7e2e589d712721a7c0878695023e285238acdbb02ea445234fc5cb13ae3c3c49c899d10fa21e43c587131fa228543b8844108ae4aba34ad14b0cbf387c78745d38aca148a175d151236908c61b991128393275c0e485d1109a0b0c0e6cf131c89072634a85cb145a1c544ce85d308ee21f443b887b10f2275c12085ab0b2a26cc481880121fe074450a810f0236045c4e5802305d614d421983890536186c34f916d229618d40e481cd0e4a0af43b586eb0462197a4e5d10102de37d47a3915e93671a542e589cb142a3c9c4d949cb8d2a172c38a887d10f243c24d9c9d70d2a172c5168715109a267423b82c313663de4289851b0316172c43e88790b22163c3b98c03146201e41fe49b3838a14dc30d810f22d9213638a86950b9608f44d98197109a26740c582d11a45213638a823d032e26cc42689d70e2a26cc2e985cb23e23cb44c449b38e2a1a544eb85cb0b5628b42e882d701ba23ec72287970f0e0c3c8f8843314191c562e58715157a272a38ac6950b961c544e982d713ae172c2e485ab255639ea426c2d31eb51c562e587150d2a24e238ac9d7059a28ca34ac9d70b96163434a86550ca6408c16c844108b62c5c0598b1304161c5476189b28d2b275c2e5851b0d2a116432883d3109a10cc5b0484d8a361a5432883d308b2116c220854b13ae172c2d589fb162e14a477e8b128d2b172c2a5851913ae16ac2c9869513f62da442685290c5a1e3430d847709961c3c728820117292da62178433084a2d864df80b313112d3e16c91f08cb70b641e9851b0cb526ce4d9831106e12cb62a59022876b164c2c68459076a408a58bc99513123bec4bf4b1381663e8c4d94acf9e1e275a55ec0b3132928ce7898e72909b2654059884c93ff174c29484cb1d3d27ee4e680b3132d1c3e29491ad0e1e18b24facec121c1275616c89d493af172c2e4899b0b92172c2e28a3313ae28dc05989d113b70b647a149d78b9617244eb8a13089a171451985d10b2a1634322879b0f2e3b0c72f89db13a2266c8a5810f06e23c1c7318ff90612240428d8bfd1f5e28aa4edc5c90b96171451985d113ae284c22686450f2e397c8d049d78b9617242e28a3310e621d487889d593a202cc4cd49c1816626ba475c79b0f32297c39a88ea936b0b3c16a897692e717447e392429273267405989d2926f132c2638a3292573c943c242438b86090a390c4e90ae5192e0ee83648487152c2f287208417082c4ec92cd109a276c325820b13b2275421f8de71fa63c544eb892b1396090c92148eb8ba247e2426c84d136a082c4ec90eb138237a447589ca91e31ccc814865c91d7192c10589d91bce3c7c4eb484d84162764418c45b1b8a142c919464b8416276442690eb08962702105cf0f0f0a3a2c10591b51381082e1058f0f0f1a3b0c3c28d9b08ae0e4441889db08aa489c2e785d113ae100c325811307d6365c8408c6e9063115c1c892d3242a275441883772312478a105cf0f0f0a366c4da8e5308a2276c22c8ca10415239e19e831c91c7087c91247218a7613a483e87a3093e15ac390860e912f42ec8b0407580ea0482426c45513b5211e22a8db8908b01b4609420b936a082c4b9483b869241fa41ac43d0c7d20ce11485bf0ed120c6419840313ae10fc96988309067100c4eb846708c22754217843f0a5616c44ec862d0f0a3a2c8da89c1106620c641889da906717b4329851906ee482c7248c2e90632764402cf0f0f0a366c16b849c82bf06c40af8e148fab066c55e47b38b8218e23c1c3f70756472a39bcb17011d1cb62238ed28dc30e3c22184108d5b11f48df46858b4a487233ec5db1c1919762dd8fa08c97))) (q (q (ReplayFast.packedGroup 6 0x132433546938d261062268cf3309a12d867aa858908311a3608a8ded0d1a397c6d984190b123882256c5d5062212b24edc0df179d272e4ed80b48d271cac349814c8f2b186c4e5423381660ae446941dda366112c77f416588ea08ca05ac0b50392077405a8165039217242ca86310e623a2c3ca8b611452452c8d0810f1cc6279a5b0c5c902ca08c405a81c90c62297c3be8add14162d842e5833923ca2e925b0c231039202d40b285c90c62297c3be8add14160d8411881c9016a05942e4863114be1df456e8a0b08ae0bf421d846f1072309a3cac5c902ca08c40e480b50c62297c3be8add141614843ca836114511e560e480b5097718c439882079d1645220eecb610c6102d611881c9099e05940ee85ab0482081c05a8d29144507762d58241039208c410384bb016b10d4297861b08ea0e2417e8f0f0d2a1e343c58a5f0df21c2432e91d32166464c4d983af016a026c03480f9019a1a0c33d808303ba453a25dc207039208c42648165097634a450e44bb8462059465084bb1a7e272225dcca1040e10dc0e482fd0b9616342a484c509760ce442181850a5e186c0b284750b2a264c6dd807705a21aec61181c511f214fc3ca4d3f8166264a650cd29040d2ce629f9056938338541478f8e8a8326a405989e08a13175478243618876392a103c58d0b9208c40e484cf02ca292426284c91486210c1b08573041e15248898911030a172c2a083391672071429884750a1219a41034361839205942e482310a620dcc2e5858d0a820ce423a859306c227048e086f51ed62ce617e8b38938310c45148ca106d727044f3436182ca172411881c9099e292417e853106e6163426284c91486210c2a488ad1162244429f856d03623afc1b591c106c210bc03f80d102690dae2e481650b1a08c40e4854106121bd437e836a8a8313242678a49148615242a04d29886e072417e85cb087635b418283070036017468cc08d187123ae475820a9937271c394899088370bf47878c9b083512b626484ac98df46445b0ca651e1d2cbe1698406962f366c73c416588aa0592475c729134122564d3872913bd0a8652f8630846714cc6e1416582ca3bbc68c416582ca225468c41659a522d840b282a11bc608ca150c1c90b9234a45b082fd0a620a8430e84750b561e6c52f8b170cba2cbc46f41658392165411888eb05fa152415085d10b961634322879b0f32059452f92130a2618c46d584c509760ce46b78d6d1a7e118c4ecc2dd0ae523ae11885d11a521724322879b14be07242c98d451942286a0b2c79b14be07242e5854923fe0bf43188d6f1ada13140b248958f3634a45b082310392172452f919111290a860e4823111d634a45b085d10b921634218889518de25e46f1879b14be351431882a113b131be2e4823116c234a40e488eb086222542178d29046217440e485c90b26163463789911bc61e6c52f8d450c62286c150c4c5054122564ef8893112a43c451048eb91d6490a694cf131a33490c11842a18a920a8425d4ca1887631be08f92071ef12e962c9858d20252da607d814f1d3a0a225b0cb6105364ac25b0c20f04620b3c2e88e1889cb152429f916909c9163e0e28e6a89cf17449218fb520790a8618490d8846717244bc423184621714150823309ce243a119c58f0465139e2d585c5039208cc273823105422d8421b88ab114e43c44f2839d13592d8651382fd0a5e45242258b4f0e4e23c452f86f9162e464c0f2890e969f112c5a742a18392139c150878d086e091a2c7c5cb0b8a164c2c8858f0b1a14fc10f916905d209841478291114a38dc75f837f0ada46dc27e42a185422d840e484e7086e0bf452f865d0392139c29784750c362cba5b0c5ab039208cc52f8b170b8a39e44674b2f8df2192c8a74b178a7e4982099c10f02650a8678984e6846308c42d585c5039208cc273858d1c0211042d082c325a614bc23a8b2f162e0a84567861b11ba486c6cf42a1854223a451988ce962f08c42d585c50466139c2c6854b20462c5a597c2310b56171411984e70b1a152c8118b2f162f23d45678b1713892cbe21a84e6846316ac2e281c90466139c2c6854b2046380422085a105864b4c2e585951e3608c44e2807721fe365459743fd8a7e087c1fe4b4f9b3e10cc7794b2f8a7e27bc4c780df23fe0bf45e04b17886e0e744c74231962e1ce437d852f086e0bf4118835e962f14fc297861b08ea072c6948da1041e4832273cb17046617242e284e71496152c2c69022962f17242e28a25162e278c08a89ab0dcf1cf437391a0962f17242e2823309ce292c2c68acf85b21682519c5e3251d27ee27e857293670e2417e84310765229629f8e370ae11a2e05880ed0d15139e2e285c909ce0724298861d08ea2e543cd8a3289cf17242e284e7038a2432451c2fd204a1972273c5c50b92072c4f190ff021e139c5128389089a1064333879d1cb1139e2e485c50396278c2ca81c309cd227e88b83ca861f10ec2374233861e115411944d189ee3632119c9fb0b8a17241198a251e1e1e146cd89fb061e171432283698bba263a119cacf039208cc186c527136508ce1878acf0392187423a85c50b9216ac58b8a070bb6394c1c3879b0f321dac76186f914be228c44f88a1114a149c23a824105fa0ddc318865d06c20da45ca84d103ba01ac18690f10466) (ReplayFast.packedGroup 6 0x13ee02b83b98a3a169473d4189909233cc27d81c110de198c1a282931d5241a423e847f1e122d0c1a483230c1617cc24181930a3a1694286859105ba36ac6d7818907722bd45798aef15a62bb45608aeb007603f404f889b16362c6416289e696370b144994b19856e274c0b39040913726bc49182b712f50ee62c8850d1b5e169428e8dab08fa11fc01c889b133a268c4d7892312f6149c2da822b056e2b6458e819b0771226e2c8850d1b5e062c2d2851d1b5611fc521895f04160adc1628b18831316442868daf08fa11fc51e889b146226a44b28f59149227842de82b70a5e2bac58e8189077121261a2860b0a1a16446f68849052e088c58d48498b32168c23f803f008622341f88db7109137b61a284f30c1611fc24181c1032639746f6847f007e205c4468f770316212457a8a9d07822bba6f6c345052e145428685710702164458dcdaf1ff91e267388ae28467243c11988e0868b11fc23e84f7038237b427e80610532414c1a583450906064c28a851d0b4a14342c891130ae21e2416e826f1b5611cc21781291d8a2c6c5288ed303ca290c4d7818b14a53b4e23e847f16360ae44bd89d304161cbc4f24ec588fa11fc488890f1206241c7b788d2905f17e491c901884a71fc4129882e9d6f0d2c7424eb3838237b2742c1bf162d2b7e23e847f1d0a240a56dc47d090638ea528cadf14a20d5c56d4e719d5e39c44b54eaf9d8a3a5e15d82b912650d1623e847f03820d1258dca5716360d5c58f4345868a13f2182c47d09020c123bcc52f0ef12ae674b8a9495572aac09b8ab89d3f06c46854e9d88fe120c11081929d2b16642c8861087b315a4174431d88fe12041ec831c9d2717dc7094e85921e13244834e7f911a13244554e7ba15e398a739d127146d39c651b816912212c8623e847f164139ae01581a520812c864ab84c712bd0ee658f8b210c3611cc563842f013e03f431a871d0f160ee48c24b0995c62c240f08a5c836b06d468544fb88fa11fc02e805b09f5397623f84812115390623f8e409c9711f423f91bc9c8b0d0c84d4e419c82133c2638a409c8311f423f9125146938fe2a98b089c7706dc0be4a83959a2a0c56146c582d2242a129c22b0b7a071c0b486dd0d8a094a70fc4c90d593866308834b1d0d38361a584fa9c1708a413b4ded86922c5a6eec45b0cad375e23b91569b7b0d1c7574db59f5618d26a5c5e52045327e29a85ad0996411476c4c6f89e613d403249ff8b5a27fa630c5e709be1302552c4c70415291e025804f081929162a685eb236d25860d98e1487eb00fc02183f483ff07fc52284550882227444c8960948b07fc22a89e086fb170c26f837c83ff291422881ff136d291616c8a4508823a52522c45123de26da51cc2cf0c8a36d47104a1f85ae3e7a500c0b71ef52776021908e934b3cac16f4961823e1dc2484c415221608321dac22d07691e4e6a68c610756355227cc9a50f26177416a84f924e6287a3c9c90913ba291c4d282c709f2287c08a89611402116c79981cb0e7a1e4c51c496189f2287c225890913ba269420cc115071e1064942872a9213291c27c8a1f05b2352c3a589a508b628e43798a0103164472448cfff1ce1223e0de82248c7315140e88fad0c71172621a8ed889f310ec2e48a4509f2291c64f845714022244447928113ba0b3c9468fd3121231bc4b045c9886e13e45238c9f08ae17244ee8891111e43c22e4ca01070e16dc2ed861d059e17243cc87971d6a36f415b8961016a269411680df0ed209e45528281250536f63c38636993f13e452384550ece38fc52244f99b7a146422c9023242a3ccc2cd8a01147213e421389a50622365422880df193d36f622c91051c9610a45008f3314720c841888e491b5311446154d8d858e3d7a6b7c4590731356677f86e09a97361c51c86570b9e17b44d28a010316321c3a386690da6352c35f89dc9a970b141168e3b1cfe09da6a2c2a10f3535062be8ed49a530ad485249f58a6e27d2637d0191b6a19f262fc3891e5d2cee2db839c962f11fc23e84fc94cb2c5c3c249cb9e1e299432e49818a523b5246ac4c3097a0bcc8414205858a38cc0c58b3b0409213605a8dbb1c2a06cc1344789837605f23b9c6671f310aae2a582aa8ea317748cd465b9b523a222e4c2cf1c89106e69082318986213425e41c99b7a4b420cac5430ea102d60e48231016a06542238f1e816b0724118819507f2106c05a44ad98be0eb46a540b5816a12b42d581c9046206541fc838708ea17242c68b2d08a226443c48acf138d12b62d581c90462065405a85c90b1a403c1fc8a21095a116479845cb8e96168451d45c58396136e08a9152895b12b451d419591aa02d411881c90b9617142e4858d25a6116c32d86531e66195c285851b09ee0b0c4c08ca109b6133c059820b0ee6062c46f8d2b1c1606524c0c1c90462235405a92d30b1a116c32d8f3318de0364059872f0415235605a858d13022b3c4c081c91a8214bc05a823108ea16342a888d4930308c44e58d451a5226026a2c231039231bc6a0c5c90462272c61148d591aa02cc0e589810f2a2cb44be48d5936e152c7008b2d088226c4750879506e6071488988d489b7149c23a89790c42072c8b78991242a10bc17e84da9a5302cc4db4c2398462612650c9a70166277a611c0b313751f5601c87d4974b)) (q (ReplayFast.packedGroup 6 0xc401a8e750eb2155c2448c6904a2353a73ac7f71b3639e44064b07894e1fdc12488930c3a014402a81d9038a14b40b4822510e62c1c2e186a91b421d6a253c7f7005e22842538b9922d21f04739c1e51a61129e3fb82491126129c43990051c470b4c40644a780a2092402a82250fee00cc01a85431e7a129c25187e90b561314873880c9a0b16cc3fb90e910192e7610991690f811aa60198035226a1294292910884930924739802f0d5234140f08b9c9a0b39cc1248b8f8d5200cc68246a9805e00cc5c742498492388c354904f20a6014c02a8e75053238a273ac0310066092c1268c509c5300c40198d0104a2316a711c6a920a639cc0e287cb163739e416990e28d531fdc01880330d521fa442bc0b504ce3744406829310561ca445046a98fee39cc12482b510560b5c0e28031005e04ac08f8857089a438c6dc42499ce607142a887f71c5209243548e2310e60bbc44387f7114217443f4880d16360b4c114910c8d531fdc1248e290fd239cc0e2861d0a661aa2124ce29006200cc01a829f209e18ec5928d0518c6353c2d582fd0c3a1f5c436824f049217441d583a51f8538a68298e73038a1fdc6fb880d1c5220aa739c7f7259a00bc01987550f8117062e08f94900b39e43d447f785ae39d46fb84371ce616e473087f71cea201493f87851b3636e42208d928fef201492887f69ceb201473a84370fe616dc5974e75900a14a416690cb1ce620142db8f0f086e1e142038d9b093a38b44044e73900a1f2c2db92509c3f10bc09a487b8b5a16e43f1480590f639cc4028e2d0c56009429f80350a3e1fec70f87a885df14ec1774805900a2022739c87b10053196018803318ca2ca2738c0b51ba10bbe019803505dd397601a851f1d96218a6fbc0b51bed392e017803309f21d543df4e41845237b232fc65f0e6538fe21985b70a6a3bcc3994b5d806200bc21d81348f6714f43d942e1806600d45ae42c985920ae41704e23806a21cc28f88928f731ef476587b89c3f1f2c4e5c1691395386621f8031005e04d2344c0370d11381626588629bdb11d47024daf8a6a39d2685cbf5028a2eda679c4610ca52d762e18f3a96af0c447114b43901a02cc4154b3790360a7c4154b218ff60a7c4064b1d8a5e14dc3da4b1b901a1fa414188a0850f14dc14346a988ea39a435486dc963310fc6df4b0d8a6205a489f45c785fa36b214fc5c7053d2bd621f928c95df17847f14ab9860a0bec55c4a5b95a2293653e8097149a3b3452d4a7d80da29f2576c47f090242aa520c34914812bae193867295c30cac3394adf88fa120c8328fb115152a9e4378a88954b06ac0d181a915c2419c5884aa388fa11fc26784cb10c92a8607e80ef15452a2601d803915dd29a607d8b0c92b306646858a8a8e7f2d5c39f8b44929f11fc4a78a690ef2133c4ac4a6988fe2a244a74a638a2a11f4286847f09ee3a142b84a4188fa11fc2b48e86860b0c1459b48a996d638fc5a843bf96ba2d041e18aa6877722a452083bb077e2a82520cb3f07862a8a18ec33d063926a62cc85a3134700fc02183f093032b9482f493980d2026404148b18072068433640038006020a44dc5a50b2209ac7e7488d86463a14599482f83ca3eca0dac5150a1a3a740da856c8ef3132426384f8831329a409b8a6282ff0624168817e8cc7155c727898082ff198c0bf4189831205fe0bf82e883130624331c813102e05fc2cc85a508fa120c2c886630c1e184428181bf09e6087c111806502fa04241348a851245198e2c8850d1b5e26bc23e817f0b4a120c5938663043e0884469817d057609a4491466388fe268c23e899d1c3e26b2281c59908fa11fc2c88e190c1d0b861168287838e4a4a129ceaf13ce0a1c4b5418988fe120c0cb8afb0312062c23f888b0ef20ee20c4c25308fe120c0cb818915f5094e0bf829b05c216442868daf0b3205fc129860f0c220d2c28181cb053611fc24181970b4a11f41078e87043e2b6c1348663031608147388ad28cc711f423f8a2d120e20bc4af425388fe094c23f8483032e2bea281c47f0906065c57d85990b2205fc262860f08fe094e059889a8313062c105417f83122dac43781890a2a147423e850d08fe05fc129856d0a0628f44d4829303163fcc56981f70d89094e0bf82810a3a169423f820f05ba36ac3318253147a26a44f088498bc20b148874253837a212408582990b4a147416e8dab041e16442868daf03120a0428a847d0ad6087c1118025068e3a9c75888b10f923a5c1294663837a212408581890a2a169423e850d08fe164414992050a0615ac11183471d4e39fc758417f9c820a4c590848308fa0a540bf85910a1a36bc331851d0b4a11fc44682dd1b562c9c15b8aa513a5223628e850d03ee392c44682bb15fd22361098e4a909306242cc85910c1a2124446489b9482062c4d64849890611f40c4850d0a2a15b4110821f02fa169428e82dd1b56164431d856b0b3218345718b6b15be2c9c0f28a5d109239c4148907709f522365b585039c8211f423f84f90a0628f23c4c78916d521be23f848320c1212649c8a348f132bec2558b468ef3205c0c5888c8cc711f423f8e7289f72dac59b848915c50d162dd8778831306241a282931d5211f423f88491e1233cc28e850d0b2236bc0fb84fb0cc62c9a362ca310d8a2592331c47d0f11) (ReplayFast.packedGroup 6 0x1c05a92050b3a00bc019916905ba1954285851b03f90036023800b006a0a040068193004a16d429780bd114e20240e582c525260ae43df8e4b22d2431416e874b1105011e21b81928017002c0c982e108662d7440c400b8016064c123802480170b843f9800d1052175c05e882d006a0a0402a800b1c2a064c01285b50a5e11d430d878d0f16297c74887350ed643cc105917d098a122c1cf85fe806b209c003403185723e12012c2e1000e00940188e2d105100c61708025006a001c40d8f3d0f5e00cc7f6853b104a084c05a84a5098a064c2d684371ca1009600380bd00a60144018802f001600cc01a805500ae009479e8eb122d238543fd82670eaa083c1628281052643d48be820510c500960c98007006600d41b380471fda1ed415c87fb1c661b8c31987490f220c6c436802510ce084c246431b9fba064a023c31b0f6a1ea402380b30f7d011e00387a9045a00cc01a80b5094a131417081930c36319426f804686370d9c0038e2d0635123600386190b3a0a4c05a8557098a183a18dc1930572002c02a8e15091a1d6c24784a3058a38cc31987911daa16b418d886c89471fec29d8802891f001c05a80bd00a6014402a80570aa2084c2ab86a9098a3ac4436917d091d12360c98db30f0e38cc76a85ad10110d9e0c98007006600d42928fed16390c6e0198035000e02d425284c51fda14ec0c9857d0b5a4b4427c86e309be3a44401808f10fd0b866fb80068327001c05a80310066374470c8031000e00cc133829316862282012ce19004900367168006801316e415b92a8800f0b840c980091c32123444985b909461e94161800708b6116441f872d10a1001e028805700120e0c1708007011a00bc00680351b0e0c6c253835716f20d9c5ba47a5891a00242518e19112614d40c990cb104a0b840038051011a0b640178035182a0d5c5b944a38012064c02880570706001c046803109462ec41288c0c8947002402880570706001c046803317fd1236028805700120e0c003808d00660ddc5ff803118d6064c1288d5285c302f470c88ad0fee02f40c9800911321e943c68749091a128c4538e19017a22b48f0830d042621e417087c4894702f40198035098a133c43c84a30a86478410987c4891b386405e88ad0b72123472847a5817a002444c8193006200bc70f8e19017a22b42dc927e891b083c10991690f890e962949220840b17848874193817a1fb4028800700160154046820503261f743e582ef8316300a102c00b001a015c24690b68013386405e8051000e002c02a8009004a142c10287ed21be417470a8ecb011a1f42102ce19004a142c01780330eaa02f410282ef115a1f0482e82b510550bbe05e8c6505761ebc82e87c4840b386401a851f005e00cc3aa8205101a1ea44e587fa840b01540058e151d9600d428f802f00661d5470c82050f8221cc7688886840b08a402a800b1c2a3b2c70c80250a1600d428f802f00661d542a880bd0c3608143e287b90f6a41740c5804719e2122468e420580aa002c70a8e19004a142c01a851f017a014c028802f0066015c1778eb11cba41740c5881b172233c40f0820485df00cc7634009805e00cc3aa8e1900a6002400580550f4a1f8c3df88a1057621ec70a8299101208a4177886d02d2038c5ed42ef9c32228430d8031006600d429d82ef0946220c26285e103163f8c68e83a518a51e9601780330eaa014c02a87db05321f2c3d28e190fd202f43f6802f0066201459487cf05b20b445cf480580aa002c70a8053001234f468f827501c6324a3edc05500a61f6c14c8031005e00240038b5d05c604ac16c81208fb700bc01987550fb51fde2198b5d10b91f8616592928fb702f43e28e19017a22b415d805300a2002c019805500ae38544098299050633f468a816903163ac4177888a840b072c102448f891e38123ebc5bd1d9d1ef60c58c86894f30846128367183d0a8622084610e66183439384c50541123e26784c910fd1236799829f88b60c62124c431206102f62478af5017a123c124829f091a00d417e8d4e891b1f6c24787d7049202f414f87bd0a4e12342538031005e00d41288b8118d2122440283571c991f6e2478249017a0a7c01980350fb51f5e12480bd091a129c247829f02d22e3a253c7e104261e92246c249017a014402a8225005e00cc24687a519f639cc5cc448d80a2092402a8225006200cc67d8c5904a234c214fc05100aa089414f803310ce1ed43eb821319f634c4018802f03ca09445be40bd891e09243fb803100663d746fb8267050202f42e8848d10062c843d485af0a4e133c1099032891b09243fb82d30e5220943d7848d166d02f6018848f1bee3d74716802f0f7e202441481c5017a1d7a247c7f7006200cc42b87f70fd22c1c253824900a200cc02a848f044a33ea247c7f7091e22845838249112600cc01a8d071a0a1274439879b0a861d2425184c50a56155a247c4a7006200cc2478c6718a1123e3fb8051049201545ce822505c221cc2de88930a4e2c1c253802f0066203473c879b14be1d24247855b06ae2e22683c7f71c45319e5ce84a70fee00cc1268e2905ba20341698d06973b2c1c253803319f52c1e3fb8249160e224a253c7f70492224c2538b07841e2e72253c4a70fee00c40198c670fee092444984a7160e1f0417088730a4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a449943c58b8223bc3298903078a23242ee929a8e8f0b0c6f845c18b8223643db882a8b830a6c1e2865305b50f164648653120617043f888d9107624042db87470789227611c817c9077379c2e047f190761fc4480483b9192194c481883b1e26378a41dc65308aa240a2e0c8c90ca6240c47f872911b220ec47792170b8120ee47f88c90ca6240c39488d90fe249bc480476187020dfc0c986150ad20b9a3a3c2b711761b7e14982e28ca71d8447d865311de23240c582d10dbe236416c8d23102e3072329c8c903161784329844108ba239406f8c870622227c3a385890da61f823b0c8c90ca61d2c16c88d9039608b444e83090ec223bc22e883b11ca061406f917d067e0c6400d801f012603ac5e74761919208b40e582d10ca611043b087010dc5227646488d9045a072c2a685eb216e130c00c801d030a20ec4778121022a205c5f2483b91920b44329845d1212239236fc18b05a2072c11686df0ec1205e04980910032016c70a43c98952062c7a38c031c92024c0488cb9002e016407183c88e7b0ddc4f4465391923ccc47d818b102e23fc2f286610ca60b0c16c851911b2072c116820d12121acc4728db30e7a1d84087920b11dd205e79988fb0316205c82c902d1c0e236447282c3039608b448448178be63ccc47d818b11fa13dc26592471a563a447a381971a421df40b090bf00a222ea354c45b1b8918e60d490408b8346a4472425582fa0a3c12a4191a5ae37a431c8f4512ae17040c892cd12c91706087843f0c810646298847503223d1431c894d22721aa44b481c50b8223023f8c43f0c7918e66f486388fc707446ea47c98e62197231ccde715ea18e23aec2fd1dbe197231cc43f1e8a18e448186411e8a243c0878f452476242c0c8913911f118e691d81911e8a18e450a8a31146a1904087863d229610c44ce8725042608a414185d70fc62c3c16e8b028c8336fc31f85951f4d18e63208639021e2c32320d23b03223d145118a27099e17e452f877d21de264a31cc2411ff2060432082c30a6611d491d81911e8a18e451384f9038a084c3d2463982d248ec0c88f450c72288c2188d0e8c7314cc26785f90e3e1d7449c41919e8a1fc4120811f107610f46e08edb24ca18e4027804d00961f240c8887d113a22ac40b8501053205a4267828319fd1fc67a2811f10763ea43f8426d8376070413642c5858a002258ec8b90572249a4a9c5bb0b7e254a585c1cf213d2c1e02882391c29123615b848c95d711f42e185a894cb06dc028483390661e5a4eec5c9086a4132311c6230a9214f429149b380e202224d2d0ff03a208dc088854302f2455249cc2130aad235616c8e16915b17a420187a2914f02ac1c148a386820e0a450c38d08d522661c0847291271794596488b862236a224fc49f05e11e06188844f0f0121ce22980df1cee21ca443c0a90449220e05d912a90ff08a47b9487b8c360e2474d8d9e90f30a0430a48018e122002439c4531bc521b630582e890cf0a4c17447e98fd23ba2431c21f006613a40bb85730ef620a414b861488f711ec12886a50d06033242ec24d1f21001e0038dbc8773001c1dc4857800e31ba428c0071add20fe00389dc8487001c1214575800e15d21fec00707f9136600384d88ee3001c3b8483b800e4a02411c007104505ce00381728733001c1cc4317800e0c5a416c007226d20ae00390f09053001c75f423b800e08ea413c0071d552096003906e9037001c6b147d9800e1f6240cc0071615204e00390508563001c15844f1800e13c2406c00716e120260038b6c900b001c73e4211800e0842101c00704051dee003877a9007001c75347fb800e39523fbc0071bfd008e003802280cb001c03241df83c6077c5c647f380fa0d4a3f6c5b51c4d191e00383470c8d0ed616383b48fd302944d244e5843e1392124c5bb0491128e01d84a28fc7187c62f47e185a23d2a164c5370591002611580088fbb110c6ac468d85961a323eac02b0fa91f6e29891c08fa316dc5a7464b8a0a192a3e7c5b719890e8e2db83a28f97146446a47c58b7626ca3e0c53111451efe2238f4e8e1f16b438743b1887e0ec23dcc531227d033607680cc8f6b08dc02847af8bda37723d4c0b51e7d033e05a80ce84df02d4137426b816a09aa2e6c0b50b99126605a84988f4b187c79b47538b761d4a3c8c2cb246d1d5621890268e5b02d489e46a98c3e45b232ac5e11d49040605a81008c33186c8c645078b7a141a2fec61f172908d629d82348b2f16cc7c3457d8ba243da297c2fd0609129e05a9034894b14ac8cf40cd81620332251c09f15d5123e5fc8c3d02823072246c7871b6608ac80185050539122e5328ed887cf04dc654439f8b1a164c1f84367808600fc1c885e907e10c6e07e80fb0bf90b8639990290c6109b605a826c84d30f547a641038206038c07483e71ff508160f189388327001c6f240bd800e20ea02bc5270a52266a02ac32d005a027c07d866c80a708a414187d680a302d41344047800e019475581bf0c1d00d600380ad16163aac30740338a7613a4863402f800e00fc2cb40258b6e10cc77991c4801b4384760914a801702d416e826704d606dc0ae817c800f001c05a800b044e4812005c193004a16d4297800b008e072c3f080bd001a204c005803503260ae401787a8801b0034059800a805f) (ReplayFast.packedGroup 6 0x9762db8a3282fb02d405c825d037616a40be82f70c0a12543a141ed81ee15440f68cab18f6419c28141ed84f62c8407b80b90212034c2a882930c4a179420484590ca202e408480d3016a183c30088970c0a2f342a185a920f607b40fa8cc109863a1a300c5e5016a183c30089a5202a1ed2590c0f704f602e408486df01a52c360928dc0896f16a4153889683db09740dd8fde81ef33dc036855101ee2fb427f85eb0a9a017c7c6845900ba09ec67b806f0c4a331c25b81ed161a0d4c3e580211c2112de07b908505d103de13d8cf7024e119413d8cf700de03dc8ac808a81ef33dc232808b03da07cc07b84b7067903de67b827b00de3f8422c846517da4a340458b8b0c4a2fbc3288b2123ca313c2e681f304ca017c32782d905ba308444b8e1501ee296c56f8b3d15a12c860f68b0d18a62c825f6c27b08b211942308cf719f218942f28409081601bc0908bed00220ba4402882c97db0044305860917d933e667b806d04f63f8416c8c2499ef118409a4b3d860a41046288325167933c604b8b7a8c0b108488d46018bca181431280c5054e1804647d10307352fbe13d8fe118491c06168870097db031402388a897bb335c642827519a52f6e81d8b5c94cf154c6b441898312299a5dbc0ef01f6324245dccaf191e154c651427b84f61194230812f0262042481d806d07c210345e18f1d06960d0c45d808a964307bc8d548bb96ba2f145e082dd1bea00b46018c3f18122fe40d088ba89e34b5c9468bb701a509ee31285510bca379c23284610812102c097813100da09ec0458b21015201340de821917da011c28186510b862f6a13dc5e50c16181417482e3008e02a4328800f09e209ea590c06d0aa2022c0548225040607bc8ba8b21052601425e2cbef17ba04dc5e24cc3980609d45e74c1f86ee30ba13dc0a905ba31140238c1f0c1e0134021827a97db0b9417180a9104d22ee07d809e8f230e3c3c840478152011a2a3cccb117604dc2a38c150aa632ba5d4cbed196e32140a18cde9747024c6754b9997322ea42a98ba297db2fb4661813d18f12fb609c8df297b335fc69c85531b152f065f68bd9026e2f02675cbf917ca04dc5e74ccf814a011a1f3cce907ce3322481c9031791332e6fe8cd4998f01bc044417d817609740be85a900420e6a65ac4c3216e05846fd489d84d6227413340c98b4a168c0644c83990633ac0a28cb4978700dc5e14c53868644ca02fc06300bd017602e8059081913fe1a584ff00bf017c20641ab98a606ac67b81a71a5933160858298998306c45834cab8a1a14740fe4c8783da07cc2914c7b8a1a14740fd4bbf8a223d42216c50b085912de78e84b681ef2efc07b433d867a0c7a25bc62522fa0a9470484b698ef071c8314a2d88ea11dc5164bffa0ea2ffa637c1151b5d31ae48682b711b924de49b9145145531260858c6a96ff00a4016802716fd2f0e01d8bc281ef03dc62080f11891314e0d58c529507154423f84f7150530ee1a98bcd8036458a582cc3b027e2f3257fcaff026e04ec6554aff98ee04fc6654ad5860a07d452a8aff160a239456a4c6b83720a62634c0630531307e8ac8b8b1e75075e60f81d6819303243fd409f813e0cd48204c51805a027c6284c67826e04f409f8cc0977f03d45df41ab8356068c0d4827119fd319684380210631314e1388c5298bf42ec0114271833209c45c44c53834a06b467c4c51865a4102622c0410362019260acc151975310e6e5859d1f05305666a8137191d27066dd8c151381309674c8c1c973b06b45ce4c218032307e00e8120982b08e41374b5d96ba3a645eb4c0d813e30ba07bc0f701ea03b463d4bffa0e604825f0c357184d23fe01e88fe96ef41cc0444b6f96ee2fbc04d8b6e96ef025c04f8b76977f03ec0778c428cc714a42d686628a8f331c5df8ce48927124c2a34ba181ea2e825edc54713652efe09b8ca291b335cc0954159808205620f0c1e111b12ede00b808881c302c40704ba7813a2fe20acc23b004605641374ba181f203b463f4b9f81de03f46224ae180762b825cec33720d9015633f8054972b0f9407540cf819e038a5c8c543171f170c6e74b8d878220f25c5c1ef22b12e265c48b8b0356067468b4b8b971234440d08d2c9713067c0d681a91a252e060ac8e1096fb148c211889696f303ec7354b75820a20fa5b9c1ad23852dc61c388738bb621ca5b6c283031620ea5aecb5d0272050c5db4b5d97d604dc5df4b4f968604dc09d8bca9687342c5e84b37966e2d0c5d3835517412d0e1ab835b1ad92cde6b48ba306ba35fa594cf3304151c060c5845106221c02387c18b0e1d2c862ce85951e512c3e1c78ef70dc11dee054888e853b0ae40e385371a820a723b0c76106fe0e043bd819304420b9a209c38f088e104a586c47d0a86148a380c4150e021b3a003c03d000d1c7619b81ad0bee1c72581c01701192bbe0148fda95af02b42b48ad69273036414184f88dbb017c93a46ab82d21b74355865c92130e1c2f18f7c92072fcc09b8be0920308ac116892291ff029403248fd8936408247dc22915dd23be2dd85bf12ad167e3eb859f1b5923960f288d989120f12464c05d00c6089245dccbb198e154c66748ab805a00ac0138b8a90f30b4416582d712f520ee2ee82768fe3131443c47b7803600840eb4653924e08a44b745c192f6)) (q (ReplayFast.packedGroup 6 0x4f674a8a9b027a041c1499178827b207409a813d0b3216443068a410a1a2a6c28e8cc903ee0a4c754481d827a166423e847f0b22118c306881d03823c241c08aed215a00bc1dd8193106f0c1423e82fd106d2a6e2cc85910c2204f455c81070b3211f423f85910c1a20740e08f09070220a4017803d03112a4659f8304827b16642c88611157204f40d1c12508e504f65508ab90526419c197847f0906365c52d80f320c220f45608a9103460b7454d813d026e2ada54dca9b03362a72560c305005a410455fcac906ae293a550cab9025211ca548cabf03362b0252acae303362bea0d1c305005a41040d18a5506ae2c02534c305163e0d5c52b40f3954203ca07ec0fd14d22b2a197c305065a0cbc5a5495195222542584c30516a20d5c52e4ad3957e2b1c52788e5159903fe1698ebc81fb03fc07e8ac4953334445b340f3959603cc54c483d807200dc54e41a38346067456944ab895620f227dc4fb16120f12682c5150a1a34142b64b17809e013458b4d059d6615c22e9c55f0ba531fe07880fb19090d462a58d048683088c28d8513100619dc2b5834106a12f5607d8bd497d3189c701413997f204e45f24bd581e203fc63f4bbb97aa2fa409b8bba98d301846344cf78ae63fc42b84b3f864a0cbc59f4c578ba240aa620ccf713912b860d08ae08a030704280806105311ab63568a85129d2cd610988f48c0b144c62b43d7966a18121e7c3d7079d2e863bf89488c0b2e8430280f3188122f645e8d1d1af60cc46b248bd8666347a45ac8b5117a02cc4594d1f865a0cd46b54d1d865e0cdc6b3454f84c6398a259c4b30a9d345e19983fe83d305a429981e896af177c5ab4d15841602cc48d477f924e02cc48b450987f214243bf85fe9a2728740c589929a23112422789ec9a1f043c4ee4d0b8bc63902683c1c50c3e341c2c085851b4646ea683c61f08223644393857f1b85341629d857099ff14dc6e14cfda172185267dc2830452434267cc97d016627ba67bcd3f144d11162ed84451be1308e6118a06926f24dc8a34cf584061832667c9210e52259a666c72911a132ce17987f2996338ac3704cad8fe2434263ec5e70b86406a63ac5e3045a1daa638c19305d1312e92683c48287050c63a8cdc9837159c658814918e125864b08f8e8c0b2cd45d08c4a83c733c45fc40c7818e18120ebc07b03ad06ee0dd817c813302640d481e28cef13b4275806482b7056c71d41e383c619dc102414398ea050a5f1cbe30272306a63accad18ce31d40a08c728acf05140a38c7c8ac315842b34cad827204dc64b4c839ac204f46564c5d83a2238a61bc0d109e6200a3c9c22b18ed12b625687928ca730dc3294bf3859e47da5e4cbc917e512b625683a7075231722a3c1ef0a8d32060d68fe6828732cc0a18c808acf159c10f8c828a83150427c4bf785ae2fda5cec0ff173933260558cc6998302cc4d04cb7810e02ba1b5c36b149517ee2d68f968b5f16bc2fd4c9b88ea188411591411b590a766d987870539320e05589b298f7144428c857098f30c1417d8ae315f62a1427d8de096932d244f349fb8a92316c4fd4a638a2a1434531856a98bf152c8884c1998422f3405f8c5e97932f2409e8c1898cb289464d8a2898b70d2c1a38572968b0c1419883251689314e1c48e6e989f37646124b9189be2e42623c2fd142530de116822b122d307e46b89bf1396249a603ca5f1b592fde16589e095572aac5664bef807a333a5f6c5291d052f0e2f6865684e32fcc1388c36973f084c4704b7f9dd20bde5fc82f718792d3e6c48e6d19d12d0e2d68e50832f3d1c0cb468d821e2d3a2e0c9010b810dc6225837081db112c34640e181da038259ac0f5173d188e23f8622839b14c40e6478387521e0a38ac1790e2900d61a380349643187c6eb45b98b7236d2582cd8919d204ec6644a678416131c4e84271827e2f220d5c271035522766b88a671a6518066c08fe91a75065e6dd819704720142153c2a705b5151e0db817c89ff06dc59a8c648307149c29683c482fb22740c140f781ee32dc642814519d903de0be8137027632b2045c0f70116180408492c5024a40ec582860101160424867855101ee3ccc27f92c5024a40ec2a34883824607b2300c0f71106022c81d86011bb204940f64601910603dc3004b0d824633aa441c0f71dce14542f2808b0c4a0ba443386091105022e7a6808a960b37640f64aff869637aa300c5510c0211ba17bc13f179d022e04582f700da124e0938cea85ef124c1a380f701160bdc860449381ee11ba17bc0ab08dd022e7a680f709263ccc2a8833d011604d421d84ff025615443008dd916de2f0c6178c250e862fe416c82dd05ee053c5e68c070d3245cc5bf8b72811703dc79984930aa2017427f809115fe119c0454affa58a47242374743960a2fda300c34713ad12de57f8c828567195c32c859d056512560d2819f19e9124e09584931dd604d42338c1e892704d4233812b1c920ba4305808a85ef03d40778c4684f703d407d8c5a83db2d0c5a7817d98f204fc66640f784f603dc091827b01ee04240be8465081a0d0c0928b3682fb09ec07b812302fa03dc13d8e45024a119459b417d84f603dc05c810901a60a4c07b827b0c4a1794590846508b207b432880b90212034c05a8b0d024a1544307817d00a2169c25b8493166d) (ReplayFast.packedGroup 6 0x11f625283770dea1bf41b6444385ba18521fac5130a3615aa1ecc5eb0a9a32d21b4c36911ea25244958374877f328427c43bb8b1203221dcc9f1143626444e383a7845a1c020fdc1fb14490d1615b8344869b113432d4285838a05948cb82848663111c514432f9b2a309218ed0f9043e07442a782e8860b14d430d8a2d142a23e43f681c51ccd0b4e4758a4284ab14a430d927f13ba3d843c64205889a2fb20fdc9e3140e3d244d541f99b2a1fa4612415982b244020fbc5b724fd07866ec8cea83bf461c27c41ab828606ac60d8c6718e50736727918a8373050460d4147837207340a3814117a107365f18bf4837306e45f5813b17ad06e65f18cdc836b16f464d4129845204a2060c0c1020106ae09d8566834301fc0f14189845a38f20adc1eb02b5060621a8e470c8a15dc2c0887682ff16ec0e64173887e13c209ec0b502e504a61698b6c81fb16dc43d40f384aa0602064c5df113d01f603e8c3a80ab110c587402d88a22422008c5bb0eb9001e016812901921194003830506ba29f452e40078b4616641fa8007162e010c020803f002211fc5af8af716820efc255402d80aa04a407e80f3027a143428a856d01320d1c401810911363a7c016413d868e0c141ae88a714b9015602a812981e6068418240fd860a04f4079c01116c503264d48007162e010c020803f08fe2d6c5578789171a2d1a008c011008600fc00385990b4603241fa8a4702fd03260038011162e010c01f804f08fa11842318a631352032441b873f154614bc43840c99352001c58b8043007e11f423f884110d622043bc873e805b0c140168ad116d62bec63c8a4d09f60cc435088b080ab001c23e847f00aa13da050c01722b102660568347104d015675983d88023015404c80a11482119c23f84830252032407e87e500222b445768a91151207da064ca410311028600380990142001c23e847f09ee04a40fc82e88133026402a40a19a0a0ba204cc46715710156584812900aa143428a80070b4a11f424180991f623adc137856b0d5a015404c847d09063ec42d2826f000e3adc59380a9060a0bec44681bd021620fc5448ae30a2a14342b5800712b22a541288a87129e2b3204cc0550a1a14542308007060a0bec23e847f09063fbc27b8b3305d2049c04c8fcb20c22b7c53681e081330ba4003847f08fa13dc18282fb166602140648ff7063a2b7c5538a8d150e2b4202ac30500aa2ae404c80f303122afc0798a4d0141062683386a681e7001c742833f151211fc23e851509ee444c56d81b5065e280452d80f3060a0bec5608a510336294c1ab8af2814303f41978a011d3e004441e8ac081332ae41dc812500aa10fc003847d03120d340508a4f158e2acc5418ac301322b12050c0fd0a3a14340fd80a1065e053c34b8ae514d206ac3428b89158200e45298ae7040a2ad20d5c0fd0a1a14542b7851d03f602841978007060a0bec23e847f090616446cb818103562aac0dc8ac1126e253c0ef82b70f610d360c4847d20ce2b54552850d0a2a15bc05088a9140206e6197847d01e62b0429788688313001c28a847d0a1a11fc2b884f680ab04a4093847d08fe120c0c48fb1069a3f2c0dc87e514da01520dccfcb08fa120c7d88951065e21bc5368305005a2b4452a81b8869b11f42418fb101520cbc003851508fe021488987fb09ee256474f8951160629b456881f7860a00b40dcca4d2081062623883b9000e145423e850d08fe15c41d382e509ee06e47e58189208e116c16d41b9860a0bec28e850d010a021c0fb80c9037200bc1a683e5208d0e9e003851508fa143423f857109ee22a478084f8850f0ae414341a186aa2d420bfc3bb106d04f61d38b5a802300440d681a115d10046588819f15f1001e0bf847d0906001c2d2801100a23ec428e850311c62b6a008c8e7027a0044895817f1f9e001c54288e7027a11fc3ef8043080636dc3e948e782fe16642c880070c1e04f41a585030816200a003c13d0c16001c8338591021605fc2cc840308122fbc81d86a702460622353ccab0d4d001e149800691cb00bc240c2dd1849001e240817f105a05fc7e7813d037a042c65580a911ca0d1c003802f08ca0bda472c13d02fe06f47e78cab0152182c4378a8b15a22934085883f154e0c140168409167a00bc54d46a7860a11f45938b6b14ba23945714481827a119c353817f1f9e143409e860b0a2a15ac4378a8b0ef6295c526813d0c160c1417d8b33005a11fc240840311ce2a9c59e8a8701de3d3454046a782fe3f3c65580a9024e04f40bf81bd021616642c8840908c22fbc01781ec83c32b445438a9483bf169423e805115aa365c0f081df0aa62aaa0bfc17f0b32164454e860f027a0c14016847f0902100c4738b45154e21bc8328ad1149a4104077903b155d05fe353813d153a143428a856d02fe0d1c45381348d4f04f4233817f82fe0c145b18355075a2a3a0bfca9d1152166428a850d0ae204f4241840308c233cc3538399153205fa54ec86d02792a6e07a80ef150107e683381f8950f0c140168a4d01ea4102353c30508fa0bf443544fb81ea03ec5434055860a2b445a88ae3152a2aec58a81a500aa1a9a0fcc51d0a1a07e418282fb08fa13ea544ce9f1511295e655830508fa2b4a0f0c30508fa295c56c81e1164520761f280e88143293456480a11585))) (q (q (ReplayFast.packedGroup 6 0x2694634802f19d505960c0842f02ca0b5c8f98389089236442ee851d119d059616b843b0b6e10bc29a81650c5a47ec3c24165931e23d422a8e791f5e07141b4879b14321dbc05a8165030a473c50842c983020b34164922d058610ec21f86cd085e0c141fe838923fa3644393857f07290ff61c485590ba23642182d22d058610ec21785b7060a4adc10f898f0a6a0b145d0878907fa15cc2a484c50d0a2862164c2cd087610bc164848b23e626d2245c3890b6e122c1c491f30ab32af44bb42c98b6e14d416485d10c5a1e146cd84551bde378c167896e891711246c8898d0b06177414388ce859327144c782c911e90c16245896e859b060421d842f060a15645c991df05990d161e2834511710b3632685350ca60b6c3b084710b6e1c0c60f82cd00120a1c45c4703915a117a326c99311f22cec4e44559860a060416d87030ec211c2182c181087610bc35f84710e9e1c0c3b1845f115a17a418e85590586204c2628441060a20dc3cd862f0c9a17744c5483794be3a4441b4305929a0c1415d88f8906f18c44c4808f1419204e4ec88128ec70a4c6218867186e204a3a7d0a109c2179c2b982dd0ab11afe3b0838106fe110c638455985ca0b8c1108223052e215c67a859507ea36aa18ecc5d024e0c7224fc5fd0f1911f624f8aea872b14d4721418183020e542ac843f087628841c9843f087627c44c8842f0b96271c0598a25077211441be8c4708f9172e4c892c905b20b8c7b2874b1e8e322c50d4559872a06042ac80d908760e4c4f6843b0a6a10bc2e584f901661afc4e145cb8e8a251c11482c50e02270c50b854d20b915661ca8181072610ec21785590b950e76059839d11e9172e21d87db0a1a0db6228837706da3c4437f45598a521d142ac86530b6e14a430d85cb0596072c0048917126a1c041c385e3128a1d3c1be84751285172e4b789b10e021144105847d06fa476a2acc5e505b20abc82e82e31e8608f4172874b022e046c28d85190c1a083c3538023098a3fac2d382f905f60ddc25287630ab10e560c086e7087e1cf406c83950726280a1cac44701be1ccc3928713253a13e42f2802d0b9628ec1618f330af6001451989de8727116c2f68f3308e20e341ca833b2156377c1c947e19d860fba3edc2d9055e0b947b28eeb18491dce4fe83a304151afe16c80050d7d1c0e220865e8bf716dc1c4861f04163c0c4b68fa512490fae3188a12830310fc21d818107d628a451089910bba0b542fd847106e61c0a2fdc43f087628a44c882d50bba110492e43eb830210ec3b9853507d610bc3ed89c3059e1f8427c84550bf51f864e182cf0a6a270c16d86df0012251a3edc77307d60014238837301b2177416a870388aa1c0a3b9c3eb085e16dc93f87851b360b5c42343eb830210ec787878b0e6a1c4c3c687491d8616dc29a8a23085e0fac51389930ee611c41b98c9f143a1f842f787da8fc327cc8548fa28ee7118c220885f10b6175c1bb8ce51afa462c6ce831b07f649021f5c18108763c3c3c68ec30b6e288c21f865b08e20fac1b985e70ee61f6e1c6918907291dce4c984710f0625341148f0f0f1616dc36689f30aaa178c3b590a916c9196e787878d1d8611041f7c37706d90fae4c984710f06253411486cd143a178432d85e91a260b443b9838507de0fac06a830911211dce1148cad11f5196e4c986cd13e6155428a4581859e11347c081150b02196a2b7c5d71f39060621d843f085e1f840c0856e8ceb11343b9873283033984366818113be425c06c41818a560b5c2268733030237c439386670afe17742ec86f90cea25e44d081c711a20ddc25287db05f62e444cd4827822a0adc01246e78896197a2b7c7e1087e15bc4f381150dce26ba2b7c42f0a6a0e242db865f088227742b78ed88f070a4c62188670c2a034440c456f821e04ec3c680f719ce1be450087831899060639981810cce1e742b747fb824a27023f0c7e108e21fa61b989e88fc31cf400245158bc614523efc7df0fa6292448587e112c91f9667e82e88fa70e2439987250cce1fa43f287d30fdb0b4449147e98e66199c3c7872714be1c941c487e90fda26bc3f088d28fdb1c4c3f683750b8e282c51b85e308f11fb638988ed0bc6342c23c83c48fd3197c4b547e58e661c9c70d86670e4a0e243f287d38b7e1fa47d287d3038a234a3f4ca430fc2241a3f2c92312be38e446047e1857638fa3efc52b0a72242a3e9c4770ce90ace16c82b288872b5c22147b183f6111c5034789851e3aea3aec2d70e051cfe26f85e70c191cde86182f68d5b2dfc07b46a785ba36aa342c47703961cda003c00717d11576003855c8ba7001c2e943cf800e0f3a2b0c0070ac1177e0038c868b53001c60c45a5800e2df22d1c0071365040e00381028b33001c9604591800e225a03cc00700f101c60038070818b001c0624261800e098212dc00704b5162e003905a8b13001c7fd44a7800e129a05dc00701750f7600383dc879b001c1e64523800e148a2bbc0070b5115be9218b128adb1d6c2ad428f851e0a44414456783963b822a7c44b0f9d14be18483708a3b14dc683451588ee162c3f0450d99f226c2281c1cb076913ee27d89eb14320fe41688c1689f713c44f7893505a20a0c43f44f1805a38c433544ab86220772241cfaf025243cc47b8a13134a252a23fc19d1cad) (ReplayFast.packedGroup 6 0x186c31585b7037227cc4a081f7046a20143ef88ed028a0aec012423585d2182c665813f0c0107de294808b03ee201447682bb06ea071454f849e83ef0ba430588ba837306e406f85e30aaa253411485150ea628740fb8a1483f70a4c11b88672146014409281b711fe07b20fcc1dd087606ac294810d0302100c0458031081610241fb861b0c5610bc4c389930b6e111c62a8dc918a60bec4ce80cb0b86428c3e9880510da0fa20eec10d0302100c7a6843b035611840ee41f78b86137c898818f09fe22ea0d5c43b021a060423080312086100c1fb80d90356281451181b99dda1efa0d5cb7113da344471a4031887604340c0840308c210bc0188f33011603640d589fd07461dcc25589b68357270c4f683a7142d00c621d810d0302102c204840308c20fdc21781ab037207dc326803103f60b1c0fc41fb937a111c7568ee30f7d07e62db822d14660a1c476403192f6261c46985b7088e00c20fbcf4d03bb10bc07b810f040a07dc3c285b71b362cbc729897c837304340c08409081610ec0d58403085e03640dc89e1140a097432641b9821a2fdc06c818108063d3421d84611a220b6c36f8c9701be35244db82b7127506ae402900882ef358466f813f1931052e1788aea8287050c0dc81aa80ab0c4402a410d81e6102c2048467100621b42ba41019322289405989c681e7002c09480b5030200bc2a592d3087610fc2178745029611c407984410bd61d2c11a81f881e706040178471088204a43a2800b25a610ec21f842f01e6168456780c118460ee43d8810d1e3e2752079d2d30b3a193c0808c4f05c9002e0948181005e002c3a58f3308c617ac05a823525a6189421d827305b203040798c8f1bf60f6411c896122fa138c18c801b179a2e8a079c01d01e6129a005c129030200bc005814b88c638042ce837f051e0ba40a5826a801711c4220865f005e0604139812902ee11c422092d3087610bc0ee85a1159e0304286810d03f60ba46ec800b024a090c1fc8bdf178e04dc5f842438b6e263c1ce89c483f716dc14082dd0ae613140fd898f13161754188850883f716dc1ce84f1041504362a5853b06a215ac16e84eb021a20920eec273016a152c312843b0b3a193c17182e50522040c1118dd916ba049413781dd02b603cc1558c2083bb14ec33b856a82ef06041648129830200bc21d843f085e04a40bb81dd1e66118c8178f33088217ac3a5854b25a607e65678c2303f63f142f58e8d13a90776969843b087e090c21781dd05b207e415741dd8712187c61187b10dc23f141fc81dd0e4a2d64188824512b9090e2e583b882ef04a40c0802f21be385c231817709c2204a0bbd0df08c610ec21f842f21be090c70b92d311aa204c13984c50772185c2208e8105c21c9c62589d08253060401781290dce4b4c21d842f02ee118c1c0837f20b23ccc048831f0a1a114461983f918560c4450c41778b6e4b4c1398177050a2e8460f839d1312272c46342858a960b64155874b05ca0b8c289822118d213f42b541778a9614ec1a8902f0ad637642628feb02ee25f44c7898b07f20c4461441778b6e0e7427d82d90ca61434380820a82530604017843b085e437c23182430b6e385c16190df08824b4c46a881304e61314270812905c21ccc71f83c50e4a0ae42fd41298ca6307c1438344805f0b34094802f087e0c141b582370c52292c05a89af087628a40c0842f02ca11c40bb8a0b07ba01dc14289af1486065c1774305859a0b240c042cd887e00bc094843b14520e244d786cd030210bc4b585bf04520b34525828305a2434452183050e4a46ca182c2830bae08a41c48eb50e2637b413b929d146e061494f8a0a859b10fc0178129135e10ec0c0842f14520e2436691b30b7e1c9c3928a5f1f4a290c2a484e10bce2ce43d189110b8e28da094c02f087610fc16683050ea210fc21d8181005e0b3409480b518ca28943148165046e11c473c879b0f323a4475a871324b627c41ee8483050a286a094c129060b264493389aa82531d442ee894b144a0b5414182291cf21e6c3cc8a5f1d6a15bc09482772592286c0c2915b098a13741f542cd83020b240c0802f087610fc1668991089a1ccc3958633060a25e435f874f134217648cd43059d723d52166c181059a1afc23884411c690b362ee8181005e10ec21f894b059a1afc23884410e061914509831d0f360bf460388f6859b271c931925285931e0c3b18470850b15242f788230ff6130a0bbd29d0e22397c383841322f6043c0658f791eda1ea416e8604805f1b9c017416586fe0a3c3d482e902970344401402f887605940c082cd1882052c47c821f18ba43e418e82e9024e01b40438dbb02ee26949188c691a2600bc5e98be7026e2ee20a5c43b02ca06041668c4113260b4429a8a270b6e10fc366842f038a052c7fc8961050a253405a823700ee0b244118d1314d61aea164c45f018207b2142c37505921e347668284829710ec0b28181059a31043148535144e216c4c985b7087e1b34217810f024a049c08b8e490592253405a823713821ea469a828f07ae11c41428b6f08be0f74347844105a2052c0a6814f0d2e1a6c33f80cd17622eb45d7818709450b262eb828304520aec1ba85b914de303c1d0878482cb0b3421d843f0d9a06041648165043e317487c831d05d2049c036808702ee)) (q (ReplayFast.packedGroup 6 0x136c4c841d786d211640d840a181b201c413f82dd041e0b0c05089ab039608243598e5f1b66075c4c884591e6606c44d0808b15fe132c20292111b62099a0ebc11508962d82050cde921d61cf4310898f1312072c23a8527247d01c613f82dd05b20b0c03880a112ea075c4bc823912ee0da401881b108e6110422c83731d4225ba11cc97503ae25e4107823912de092421a8243037230e2124c5ad085e0774728845b09962ca211cc4591e6606c410583f7011627fc217921483af379c6f490eb12ee25c43aa896e8143028496689788143088c10f8221014225dc46181c525a625b42a5820f08a2082435a86b9037e1d0471782bb122603ac0fe820b062219ac5d2836f098a25c41b99254837f3764609407184fe0b7416c807103ae06fc11c86dd049200c46ec829f08060da407489b711b624b406f82bb17790a7e3f28472849301c46f382d9058609fc0eb82390dba277c46f852d038a083c6ec824906d206c2124c45908b6271c0748344847301c413f821d0432080c0798443042106fe03885e504fe0b7405a87450c1e06fc11c821d040508e603882dd0bca02d4307874503ae379c13f82d9041e0b0c85c81130116277c46d8031038a0bac23784591385075e038827f05ba058610f82230442028610180f30fca084203ecd95014101c613f82d900fa01c418e820b0bd63ccc6ec862b08b205840eb41fd8bd6152c312917d09861f2c27183190f6e174a0d8c0f308d901c616c80711bea3764177820a82c3280422d81dd06e9057e6048c3f0bee349a038c2d905ba3ccc6ec8071054a45f47c7801d172a06c2038c2d905ba15347998dd900e2232436e816103fa3e3c0af801d01c633ac0038c2083fb17ac2a681fd1e65058686985eb0a9a3ccc248816103fb130c40e8ceb08b22f3414f41618bd63ccc3128f8f02c200742bb80e319d610846104071837e0b647998dd9043a01c42a1918f0fee42dc00e80e3036333ac22c8c2080e30b6413f807d0a9a18940d8833f03fa177c0388e0905e647b41a941fd9e66073c22c81dd06322f3409841cf88b63cca0d8c1b10bd615347998dd905b2189485b84c3003a073c6dd852303fa092403080e309262c3411c42499b76073c0fe86250a46007400c802105b244cc124841d06a5092611c8a0102462f045e28355120508e69118423025d06c61a489d681d706c411c407d85b201f42f5820b0bda193c2e7858d05ba0b0c075821f044618ec46f89e3137607140c580df05e21ad475a8f9d1262030435640eb85b201f42f5820b0c9e0b7416180eb049237a427b82670ef20e744e64267896e06e43a14249841e0e82075c07d0bda09fc5008d951e9a092203ec27f05ba0b6410782c300fa03ac1338f3304160e546f483a193c6396c4ef439585b2099c79982c305ba09fc03e80eb041e0ec410589370ed9099e03e8a0104ce10fc1ca439d8996131c4e74395a51a20b2133c07d04d2194416182d905ba09fc0758a010492277c312820f1b2a36c48f686dd0b52099c2a1820b14ce1db2124c181025d03ae500821f0446380412480ea86eb365409740eb8446087c50084d906ea483c20f80a181d60284095437591be14e40e28a01041e207c3a6820b04ce04ac8ac8019002e2e5485b42679b2a30841f290b68493152c312853d0b4649942d4812a80fb0b6418e820b00fa278c6f489cf06ea499412489c480fb0b6416e831d04160b0c03e826706eb3ccc22d843f251a232436e840d13ae11ca133cf331bb211644e38267253224c2133c54d06ea087410c8715160e099c261917d01a21fda1bac9df1e66083c46f852d038a116c1a2c9bb01be29843d2407d85b20b7418e820b1bb2087c03e834503af075c6754345a41e276c4dd41d7843e153479986251842075c4b0917d09ba15942e685a480fb37a4829926500fa0d141418bba868b24a4124892680fb075c03e8622863b12a46fa8dd905dd09fe16c803d0082291413f820b05de1fd213fc2dd05b20b0c18e827f068a379c40782b705721f343d687451d76201c1b4c40301150d16522827f0ffe00f4026804f10160d144078de909fa1ff42648c3e868b202c3ff803d009e0ae43d68ebb100e37ac2658c3e84ff2914107834504fe02cc442427f839608b42f0818b05e21ad43598eb51b6609fc020803d06d10d161168a45008200f46f38345111217840c581cb05e21ad43598eb51b6609fc1b4c6c317cd0d1615c82b70bca17cc116803d03960d142f0884903160bc435a86b31d6a1d046d9827f095e388407884c5035a0a3430786d5016a19fc8ba91a7026e2eaa1a2c5e5148a005402688210f7602d43a28ebb0c1e4594706431d807a304a182c305163a0aec15b88d6860b271c47b82b512950bee079846a846b186c67f41e78a6e08d487281e685e30b8c17482c31d910b3601f86b68593162407542ab88ea17f2142c213038a2c6a139c5c30bd2137c0c783d10c190976295918a848b28046754243826204bc0368a01120508e66dd8b06846b14dc76a41fb91e6022c47c41f988021014401400b83ba002c202840108ce200c2ba860520120ba47ec81c1046e3de403280771a3507de15c823283bb002c230810d00ba3d3435641b99dd60ba20d5cd11224104360868181080610ec0d5803108161024233846103ba07e47a6842f03f63d34294808b07ee) (ReplayFast.packedGroup 6 0x2f3c0388bb5019a1a0c352802901de010c61680411806012c02682650336054c417816d094619cc5bd8485185e0c9483b8c2680e3090401f8bcf01de03846048043185a01046018015009e097c600819900e22dec0f287d5064a0c04613419999e201c6091807081c3010401f8bcf198607f411c819901c22ed20ccc03f179e0664091824917f106665bd802703fa010c61680150342093c1958325187e309c7a0901d180212140cc424f8472010401f8cc31806067c5e780f104ca011211cc24f04722ed2127c24122e9092609b8be483fb00fc5e78043185a0f041e18c35187a11940fe4239849a304a0fec03f179e010c61683c1186a0edc0208cc31806067c078804b009e07f436c840d0be60a2a0fec043185a30bc020803f19861e845e78c03033e03c42518bf883330104601819b007e2f3c0788cc303322ed48ba82411bc21a8436a82888333093c070c68b01c103d60cc80f5033a302405b8349015a239207ac32917f203d40d0802704ca067c33686a10756309c7e68c01049e3784242901e83f7067c13a868883730eac1d68c3508ce30e205bccd5016e30147248c14817f02fc69a81b8816f02dc082cd3505d102de05b8c59020a34dc01f83a901e634e2082c269020a34ec09d8db1197507ce5f08c2e83af08fc08b8f0682bf118407941578ad211ca075c4370c6d028639987250e1223c412887c480fb100c2f4807d14b2164c4d18615014215cc1bf838103250286201807d0c2a06f42f48a590b26268c14b80f3105211ca03ec07d25a6100c050802f08e5028603e84030d7d01f627984f5098a22b42018517007e00f400a800f0092012c166836708820d4c03e84630aba1ecc050843712062f241548bfe80fb100c239842f25a622b42628367059a110403e803f0bd2010c1f8838509c203ac161815708221c9c3338a5f0f3a18bc318886482af212c4278d450c5d03ae2018473115a13141b382cd08824b4c03e803f0bd2010c1f885a7073e012c024803d09e613d42708b5d021e2ffc21f80a11b5614d40e18605041e03ac3fc884f05ae00c62f0803081d710bc1508b2110c9028643a82e110b101f643082e110f901c601f8cea806b116c0d840318316460a006c00d1bce01c4050822d04fe01f401888931a96075c14f854d02bd00c6006807d05b209fc2f280311a96116428c81b108de10942058593006901f603880a1045a083c16181f305b209fc0068de700fa04342f280f319e6100c2a683b880fb01c40e582c3014200346f385e5045a1884107807d1bb2082435a86b31b663884087812f14021a34220845b13e24b242f183870af629843b5407d858609fc03880a1001a190c107807d01d6102c2048803100a07ec15c815681d70bac006407d8806116c236400d801a20c403e82c305b201c405080eb041e040411681f3839645dc7aa41e19d9a33aa006c00d03c2017c02e92cd2466151411241e1801a3d346ec82f7001a022c1fb80eb00fa01c405082d908820efc10f8c230bc6037c1c383c70e221c643698d8d030a07f41dc81150e450036075827f01e611cc1b9807d00e207840f98a25022a00320f9c071016602820f0d2cd251a06fe46489d6830f037c2b740eb80fa01c4050822d04fe0b7422c90eb1e6606c4075829f02be088c1108187021210ec26c418788b220a4187415f94061c0451d40eb84fe11640d88551252e022a03ec07d01d6057c2a8827f252e07720afc1f31bb2057a03ec0eb037e07cc16c8071014203ac0c381bf04720b0c2178a0101aa08b42db82871ea61b2c0f0856f09f2087c907807c84730adc15c81e1916a087c0f041f3940248541ba41bf837e376417b41bf830e03ac050807108ba37640df8c13056e276c49d41bf8882087c675810f18260adc15c8503116d061e0758dd9030e19442a582f7252e03020c3c0eb1bb247b4060815f88b20bda075c0a100e20b7416c82c302be06fc15c81f303c20adc2948dd90396083c5d080eb0166215442982090cd21d946048bf91806155c2ad80fb030e027a0f9c0a100e2087c05988f483c302cc27c415f80e20284161815e82c3111c3c8415f822a08b410781cb22ee3882050c161054a0284038827f041e0b0c0af821f25a63764133844103e616b40f08249118d07860e5811518de0ae411c88c482bf028406c8161054a01c413f8625041e0b0c6ec815f011610142f6845b08023ccc41281e1016a0bdc177c5891c49078629482ef187e132c865891a82bf09fc0b082a5014201c416e82d9058606c407986510c9e116c23982f1041e11040f980ad1bb218940f088c90dba42e46228d5d22fa0ae446590cd02bd07ce4c789830396045411c41e1859237641328219015a07846048c13184216445ea82b712c207c40f9908d13ae228c24a88ab1af20c8c678804485e309fc079847306e606c422080d9014214a40b082a500e20b6410782c3016a156c3ad848d0f9e2e82177c5c5131d0586050827f05ba0b640b080d906d200c4175c44308e50a9622c80a104fe099c14fd20f252d099e0d881dd011611bc06c80ad06fe087c40181091011092615c8c12814309fc050824924ca483c22c8f33134226140d88dd9067a222a124c0a100e2083c16192d3259a26444c281cb022a111c11cc38f04121c8c35940a180e209fc10782c301b202846f381cb03ae)))) (q (q (q (ReplayFast.packedGroup 6 0x394c5fd879a81371c0406f845106220eea040c52b039a3c3a035c1b903020722034c611081607cc174402b8596112c08a916f0b0a15e42bf85872469005651a8f15149500460088155071210c457a801503a246cc17e872700d21be48a184a50a7e292200ac01115ea00544f3880102aa0e24218801115ea00544f380692296043c17e85bd076601ac37b86f90e3e1e34015865c80d710c40bf406985fa16f439387250cce297c384878f0cba0ecc015c2510c6d005604087850e0a1bd425d8015091205540b38487005608ac00881d90b7a01a41c4843123261f1407c83af06be026c1288337036a19b4572905f010601ac86d41b595ea22ba040ce8b234100563e480150a0a0554115801103b212ec2de84750c3e0e2417e84310f7219743e088f10d3a0c7439c83bd0bea1bec386835f01f2026c1798d16802b00543e44069886a0adc31b401588ea187c2988e68802300541c484bb02aa16f429882fd086201a40b489cb0b8e1f0447880110e72009c040844107ee1bec386835f01f206d41b98468836b094c4f388af045606d42cf83bd0e3901a600a843105fa14c425d81550b7a1f0c3e382ab04a601a448842ab802a0a1647082851bce243a142c0b311a500560c881550b7a0a1448880150896028200ac4310a6218d400a878d0f16043c37c870902fd0a160aa818382d210c42e387b90e72043c37d870d02fd01a631a80150f1a1e2c52f86f90e1219741b290b301f2059c0348335013629e20b1c12f1b2e0f9a0aac4bb02c60e2424288ef0a6210c417e81550e161c9c3e283af01f2452c19b91a70d0e1bbc0c1835f0dee1c7c1429191088e0ffa142c96502aa1e3478792cd12d5060e0aa872722961c2c3e2848511de03e48d386870dde19fc17e838908620ebc19b87eb0fde0de433684d50dc2345a0aac53108620bf452f86f90cba0d7c8c981a70136060c035864b1fae05520c1c531055503e61c4843105fa1f1407c83ae82c714c421882fd0fd61fbc23a873305c2372447887270e4a069c19b86f90e120d7c8c987c5013603e433686a10bfa05560aa864b02d50126218846d08de0fdc1b98048823b06446f38de9023a4b5c0b18a1108620c4c4cc4163823a06446f38af502c60a1447a81c505fa11d46f481830c3a010c91e8dac850b11d46f481830322379c21882fd089a1ccc47887270cce1be42fe879d0c96378c467411d8322499c0c8816315ea37a42a882d7023a0d4c142898882c72bd40c88de724664b346f48b1925ae10fc285851309f216342ca863d0c821744161810f01b20d9c4a38a0f11e624e411485c70e5e1cc450b86c90836058c19f4367a296199c3ce849c86271134189411d83220b5c08e433f97fa258425e8501067e434c17443539bce23d41e288f3023b12743cd8a5f2321003e1c8811d001d0d2691180c5025d0d1626484cb13990d062199000863b16ec76e83ae8633280409542fba2ce04c2179c9810e350bc61c6847285df077423941af835e4572175c57308e6088c11081b883cf0ae40e381e6859b161c6d042b385d2003417142b188aa3964152c7e10f35066622d85ed03310a861088cf681c317443228fb50bfd02ee05d91d8801f003c070415f801e057a14fc00f05f506c600781b0806b003c01a400b801e002a017c00f005d0a3e007828e83f3003c0fc4129801e04a2079c00f01e50606007818082cb003c0b241dd801e0772086c00f0219026600780988517003c1a04289801e49da13fc00f0b51011e007804684d3003c4314267801e191a05ec00f0179097e0078850849f003c2724249801e1dc209ec00f027908ee0078398832b003c0ca4239801e20aa108c00f10510836007881a8413003c3ec4203801e20620fec00f056107ee007880c83e7003c40241c9801e08420dcc00f0405068600788028337003c7074023801e008a032c00f00c9064e007819283330b6432b41899a9613e204ec43b0139054e21a8c38809314c402440f181e207ea01ec213016d003e01e800e822304c4952813481eb071493d40e1816a08ec2bb409d88b210a421385190b36408a038cbdb025d013e104847f0419013645982b91241010e021896707e648ca024c3891b8d010e0248949008624bc02684591e66247c4ad81cb059608b40c58701041a24f4359922b24210136021892f12d2012e16784551e2636e2024c44b008624bc0e5891f008624bc08a81890dca199c8e3404387e648cc4b3804312d21f9c4158e611291010e3f3804310562522021c43505b21ebc49e874b12b60c4422887dd1292116495182b2808303ec04e8638807f0bbc1ed8f4c804b072476a40158a6a0092009c47308de0f34842400f98262fe4007801316f645d45da8135002a309c1ab83ab185e119c61a4013807e2f3c02080131769010601f8015184e33ac1d681271871005600a804f0601004e0918248801f0104601803f179e012c024804d009e01c45da801319e2027405b800f180211ec0ec8b76801f003c5c54013848200fc5e78071176a0334341867f005203bc0708c09008630b40208c030096012400a804d009e09945708c3f02a6300412c81990cda3d046138013022206e46178b7706ae2dea009c0411806067405b80e11812010c61680131f622dec0f980f521aa182c61a4199808630b400a83251e82309a0a9c241007e) (ReplayFast.packedGroup 6 0x68c0e3862103064b5c6f481330a5600549198b190a22164c215810f0092255c8c8873108ea39a2024c1c704560ad415180490dc5068e57a818303220a12099d2d70306064400a85b1259a27846f4896515ea242c15a81c70456031451886c5087a171c398873b1bb61abc36382a303d204cc12b419b802225340ad89c8832f0f1400888f883074b5c0c1843f21d9060e0068de715ea10fc96683b105d2116c6348f2b10120e0c0cd805f08e5049605c825a80af02cc4e14049856a2c94925401580ae10fc852822b1bce00546f48af500920f1450881c71a52028608a90da80932c642d5843f214a4b3400a8de915ea379c17e812511ea10c402484411b9202841fb8d4d23d60e52092c2fd00ae10fc852822b038e34a435592b50b3d015e00a8de9039a2bd46f389c511ba273c21f81832149005641a851106c200546f3843d106a14446df8593084a11048528de9039a015c4e789b908ea0e1c1c2897680af10f46f48af500ae11d45928d290789015e21e90a5045600546f388350a2236fc2c9842b021e10942208de91fa607242928af500ae23a42ed8b5480af34a463b40159bce20d4288843d1b7e164c215810f0a4a42947e981cd15ea18ac8758015121e27940da84750f25012e02b8997009625fc092819680130024025897f00ae265c7308197a5a6267202ac2b90075012e02b899700964b344cd404b80ae265c025899d00aa0c744cc405580aa00264c4843700ae265c025899d0a9614d422c865905860b644b8800912320acc147830e80ab10cc22383f90baa015c4cb804b133a152c02a91b5062a26520b2c08b0361015e0b28989024a267402b82c305b200344b880b704260f140cb899b1f2a16ac8bf4197824a267402b82d912e205941ba898880af05944c48125133a1ebc3a5897f0896265478184cb1332379c4cd80570f9d0596092899d0aa21164799899502ca19845e1899912fe132c22884d082cb04944ce90eb13361164799805705b200344b880b72442084c48c83c5032e440411d412584d6068c4b882cf024a246457a83c523ee0592136c403036109ae96b812483470734092c125133505966f3899882b70ad401d404b809626249668e611335012e0259265133504960258e611311012e11c804b12e1004e009816506f1004e0688c5b06a608dc0b286051cc615cc05a8629024a09ac085801304da392468d8064824b0424092840d079a11ba068c26f01a20a2c137823700a2088c0b280b502b6398c774808903450a2e111826f02ca08dc14486a705ba0fd47b6834b034509be11b80b504d609bc353829102b70a2c0ad4263838a00c2122c245025505be0de8a64827304e460e414b85e61852062ca23002228c2034c14b060d018e0b781b104ce364c81f81f506be0e740628fdf04c6018c03440c583a218a47318577018a100c204839b00d20084554439d8c120ba21afc60305d10ce6724827084cf219c0b7423184622532130c94b13220a0c512423193260a0c51341fb83fe06aa0b7c2e903a248943f1842d207e07d4314907104c6398c6b983a1046213dc133811b026a06c4662816f04c207ec02e81dd1dd224dc3a1426783ea40fc21681d1244a099c83882631cc608c46b985f106be0ce48f283ec86bf099c0fa903f085a2efc0e8922520e2098c73182310be2166c2c6862903ae046c0d88cc5079e05bc1af42319b760e7411843a1a29a041c14c439d8bde06c40858f8d07c212fa133c42d05b2099a1ccca010269099e86e8ef483db041c8bc40d3886e10c4080408983f240ec044812508c207b2044c1f92076088408482670112309410f8223198e11bc006845f23aa0b6a044c109034207e481d822104ce088c1a583f5043e04c4044801701a63de41cc82e305660b6a1ccc2dd16b90e5e0068e0685cf00bc1734395830211ca1c8cf6705790bce179837885d701f414b829505d608448428378871f3bac09843858c3a17744198de285d70a5c10882ea8663413c086846121be119c21783f700fa0cc421d83851452282c1c484111b921c9451b8713205e2d5c521438580fa0fdc233810d066210ec1c2838f005e1c821c2c38707ee00bc3908573098a13843c08384871f27c46e489f886630cc4086807d08762a5a198c10d08c2437c03e8a0b08760cc21c2ca1b1b9228aa1bcc0f308e50dd6294802a86df119c0c043698986420c25e436798be117a1b2c2b700750d7e17c802286a700bc433433f872e0be218ec02f05d20a5414b8211005e0ba42f28e010ae6182c0af8472862700bc174842f062615cc3058472862700bc17482f3852e0a54108402f805e003470b42e18162217207fc0ff16910aae3108c74801f189c00741c98b62254a0abc61f196104a66618c08805f088c1108129037200bc0ab8614825308841118293055606e409481c885570a5c1108210809b0aac315804d05760adc46142ab91a225e415a8920839b482408e404d809a244a0dac04313ca0ad4487417f991207945c1413b85ae0b444d640bf999a237a01dc0bf0076324c65f813719b502fe7248c128083005c069403b99b600ec6ad8c13027602fc65f403b8076365401d903b243e304a01dccdb07aa0f946ab8d5100760ca45008c63005205fc69e8845008234c40958eeb182505fe4228a0111b1059e0c0846c82ab15440c040f9889e)) (q (ReplayFast.packedGroup 6 0x3e040800f166a0ef4294854e801f02041de823911ba16dc0e58529009243ec007823305b62cbc3af842f021e0524038400f91ba08b41de83a50b6e010c30d843b001e01541c38515120a11647994081842602dc6ec855103b2020409d80b7020600ec16d82dd0dba05bc67580e3019e08fc0218e630576070c1ce8b1b070905be2a881d902de02dc36e8db102be0bda0b7c081027607640b780b70207040c171428f80da0e3a081c551111e02947958b31091e309405a810282df020416d803b027602dc16e816f073a0e140e28e7924321e6a0b7c1d90aa21b7446482bb008608dc028816f0392019447f8b7b015a30bc1ad8c3882f30aec15a83b881030394006803c80ab05e44dc83bb00aa05e44dc83bb01020d94021417984d628241dd82391cc227ba0bac117159d04e600680e4810323a409c84f907760c34040918113ed04e6474821f02720a3c174413991d2087c29f88a50ae205d40bc89fb06f103963d7813901ca39245d441398f5e04e20c0c181034509ae0cc87da849f093c1af411785b2045a127c0d901360bf20e9c39d01360e8209cc32f0271045e135859d1b56167412785eb0bca17b42cd858d0a26146c29081d503a6196417182e502be045c01182a1002623243bd8deb063e4aec250830705f10a860de92c284d71674156424f85b23bd20f9c08711c5026e0c5809a824f0ba4127821b05420844032826b196d018e0938c5d03ba07340c08405080207cc031415b82b60e0a1a3c0ab068e064a1f6c3710a5226f40a4854f13910a26144821f10110fae1a5810b00c902ee30380ba82b3006400e8158836b17848864015802a06d20e3c015038d0fa600a8d0281a700540694261802a098205fc015017d013600a804c877f00541df4305802a0c12080c01502010b4e00a82d283bf00540ef43e5802a31921f0c01518450f7600a8cce81ff005407f436b802a0daa1edc01518d5094e00a825287b3005496443d7802a207a1eac0150d990f4600a8a36879f00544d043c7802a25e21e2c01513210f0e00a8984877b005448643bb802a281a1dcc01513c50ede00a89ba8767005449843b1802a28921d7c015138d0eb600a89f08753005450d43a7802a258a1d1c015135d0e8600a8a3e873b00544d54385802a292a1c1c01514150dc600a89e686c30054521435f802a280a1a9c015134d0cf600a8a2e867300545244331802a244218cc01513bd0c5600a8a288617005451042fd802a28ea17dc01512d50bc600a893e857300544a542af802a22fa155c01511ed0a4600a88de85170054509426f802a25520a3c01513a1050e0a3806d0632050a135c06d1bb210b20d9c1b319890496021828b016609bc48a845100860a2c059826b024a0a44137891505560abc5d08b2d08b217ac68a833d1aed0abe00a8ed712410aae00a804304d60494137828b016624541fc89211b0a057c22c8d8308662e82148c015008609bc14580b3122a0fe4490826b024a2474045852908a21f3c6c2845917410a2e137892508a2010c489826f124a037c7bf8711002a1e1c787893084df0054021826b024a16c40a492d308b62e847998d1504de02cc08a8921123a0a16219927084df00544988913125a10cc387426b808609ac489826f242e2492137c015008609ac49885d104dd09ae00a80430ba2333c135826f9e5a05245d0426b8c86010c0928729122a00546678f131ca5049649980b31245031e0988135018e049212dc1ed0269068e766847281db430c2394049802a012421b88d08093005407688c503460124469925911a1068e00a85b711a103b600a804911a623440a48e61118d012600a88d10346233496981dd0092231c027c459013a066c19c4049802a068c46692d3118a234402485d50b5a096c46187a70f56045489187270e4a386c761873503960b2c076837106360c2c02741a3802a096c46188d10a52068c01588c684b70664157801511a2365416c8e4903ba2f220b9c015147e3304105411b82363c1a0adc015135e1ef4521411d8022255a08cc3870b760aaa007c45d001d012618e88ce802b10fc96b804902e6046400a85d108e611bc0888441023a02a43a382e4823b10fc57a825b1011046657a8173023237a400a92d7087e11cc23783f70882047402492cd02b60f144df8bf31285056e27389c3128e056c4794173887e4a3408c811d1fa64b340b98cc905f604d400b826e82e74b3421f812f026202ac1c6817284b704240b94119887248ec57a8de708723f4c3b3825b08ae0464137813510123324135426fa2f244ac178426b80ba0e5212dcdbf250e18fa12bc33101e505c60b88b0b0b2a3fd20f4d1990d2901fe03f8134839b11840c041618baa05820e4c1ef110d05862d9822b02c1068e0d1845902c9071e4d6890f149627d44f241b5912a29220a4c457087640e40cd843b2072115c39b830e828305046418cec828305240a08c848347115c21d846f06c220e422b82f70aa210ec22b90391dca22846d8419b9dca06c20c8c4c5099e125c025400f8bda44140074071a2d601c20c1c10903e504ce36a828c814307bc0db8561110d00060008fd480934b5c0c18191002a37a40d180491266274c00885c713921cc43b386f10882115c4de8fa312f501260d1818303224b5c6f481c70092066c50a895704560ad40504049887a) (ReplayFast.packedGroup 6 0x83408f8005049100066ec8215002e00045fc800314fe06dc01d800d05ba009c50082db02fa2ed43d4824d21ae001c00e8e251869009e0f180a11819001e0148265173a30fc24d84b4800708545fc80fb04ca000400b81b70076076410e81ef03c62dec6dd8c03033e000c6168b75186a28045da824d15de2a4c1fd81328007085400b8dbb1806067c0f78b7b03c6087c0ec8bf901f600ec0018bb5049a2a4c36a826515de0a3419583250be630fc1ef8c2680072804000c017036e085401d82dd0072076410e81ef008a01840038dd90002078c5bd8c3f1b7606b4013803718fe300c09482e1176a000c6168051186a0cdc7494051821220fa001c0271902063433c8002800f29fc7758ab08003011401c821d0d5a005c0f7821f03b2085463f803b001a0b746ec81e319d62dec6dd8c030252067c1708bb500a2001c61a8c2d033e009c01b8329078203c4338800080c337645fc4007896607ac0f88599000e32ca028c34b030501166ec8bce8073376410a804500a232340cf8039190a01845c18097004e31fc820800d05b601140308b83002e06dc16e806f00c6019c6518ca721720cdc657406f85ee02b41118c2f06b60dec0028ca880cf0bdc0db806308ca328a028cdbb002d011600b8dbb042a01140cf8c03042a01140cf81ad1a562bf400b81b7014a0894853855f00f101160228215002e019c690805104ea04dc6018eeb1971014610a801700ce3a3c1208045036e01bc028822480df02545b44067808a00dc030821518fe005c0db80670dba232411288ff012a02b45bd8c2f004e053c63f86990d362dcc8488c3f0936309a033c215002e088c02882751b7602446014051808a018410a805103c62da4022803b001a0b0c107804905760e8c09f8e59038a438a028c22301210116030821518fe005c16e80511bb2005c10a8045033e36ec6694045970e009c0f1806719ca00dc00b821500760b84626806f19de0114193832d19c633841768f40808b009c022824106ae23f4670406f99ca2e1c0f18027002e085416e84c5066a384c0228d7904820d5c04490d719c22324010830080cf00dc00b81b7042a00ec16e80ad2172089467781ad05c231340448ce71af20cdc709406386460ccc19a832d00ca329c61f8c9d0212126c0dd4061802e0b7403680611b7604a2030c06d002e072403082150076018c675806f024642f4606902f1bf22ed4601824d0205018e71d80191715018600b82dd190a01440368b0d002e072410a803b05ba31342a380b110ba06b40cf8cef19a613746fc405197022f7200bc215002e0b740288243053608ca028c01719a200ec0f28b8700da2fe200bc215007603ec123824b0542005c775823305360184132805116f1018603082bc80a3091c15082330536085401d824b01f6014415f80618dd241e2028c2470076005c10a824b00a20a840d280fb001a047c03385f316d2018c0308e11046205440a786970d4200440b64067842a03ec14686d714e5018e10a803b048e092c0288017023e003477582c3041e17cc030823100c6257c033808300e60472041c00d041e25942198b4280e7137461f4067898a135c269896512ae210c2c6909280c713341314017801a05dc00b40618076091c0ed820f1635014616e8051046e08ca00bc17f048a005c0319158802f0854123800d05b60a6c1508067010602a410a82470542003416d829b00ce020c03981d51cc6165400b817f04ca18a40318ceb04f6038c71280610dba174c8498303117a2de2041c03b0256020c50081e5047d05fe00682db05360a8410a803b048e0294036808d00ce020c0f28b85025604dc500817e854337640f18063181a29fc00682db04f63324675427b8db6280413d82a91b62162c36e427b825e15841b742479bb230020bcc179008505ae1ed804280c7085416e81d904660a6c031803b1802092c15e86eb0d4605ac7d981511f1e300a121c03b19a2092c15e86eb0d4605ac7d981511f1e334a041c24b057a1bac37686a30cf63ecc0418b96847f2e0c09b8b8482d7092c0d2816a8467003416d421585ba08545cd806d1811085616e82151922335c60481371dd632f210ac2dd0076335c04b8233029e1a5c572821503ca34040ec800d14020b6c3d490d700321994604423384f628045db4215a0be32f47758c08839306dc0e441f788a20e0a0fac1151d4626da0f4c60b05e505d60ba800a838703cc41641278342049a0bbce111ff20b6a0a0c14102ed05be87f87b5229a39c209dc4ef05fe2e3a08cc4410a6a16dc1c481e8820b07dc1b5409f8636027a081c19f16d1037623a8118819f100c1c940639bb201b40fa4009801210bc1068063086e0ec2031c4310013003c0eb820f00120e74168826b047201c41c283b1021e17741a64009801e083c00481d700e2018c1748c391e563ba2038c24302be041407b4009801e037416189a5041e3ce403884410206033c6dc839d00121e5c2da8787086e49fa067c20f001e01c404080ce80e343fc133806d024601c43d440cf9e72037416190ff021e269422080cf020641543cb8e5f0f0e46c474483b1048e2842081c3852362197c51340cf9e72033c21b8384819f110410a80dd058643fc0878241053641543ce86910206033c34b86e9057a00ea081c5dd143d033e0a780d7029901c687f8d7305ed))) (q (q (ReplayFast.packedGroup 6 0x31ec001410991c6000a081cc5b000503f62a888a681f715443bd40f58aa21b72078c551119103ae44c800281c71c8400140dd84d2000a06dc8930005036687c8002806700cc00140d7a5a6000a06ad15b0005034610d800281934a8400140c5a462000a058d0df000502b628f800281533b2c00140a58a2e000a050c4dd000502762768002813313a400140978ac6000a04ac54b0005023e2a48002811314fc00140838a76000a03fc381000501e61bf800280ef15cc0014073801a0b92018c0310fe206d2037c4550eb9018e21187f280c3003470e404f801a0d42022c1c107d500e61a7833e805f10d412a402d888206c200ac3791e3200a2001c0d9002a00bc016800300722dc41fb845f0361005606c802d002a00bc01c80030d3e27b2001c003005a00bc02289b7070e07ec01c80d90bba00542db861b1f261e64389925b09f2005c4968fa51c82082c23c89cc808b03640178039008a1e5c73c404581b202cc27c8017087600bc01c85dd005a00543c3804f008a015e6ca8051940204ba027c01512760adc0754045845a16dc30d838701be2ab43b4402f805a0054017826b008a013c4e181ff04be116421d80211e660c841058311086e35d2027c04f021e014401680150182077421b83e680a3013c087809d005e072c07282c3002a251c15b8757164a1864371404f8396011422883b501b1011600a8437005a00bc4f6843b009d00be016801504d601144db802f01b224ec059801709f10116223826b0712005421980e5058600b48d980d90e4a178c06f87131d421a4c0fa837307ee0bba01cc0150072288c01681ab0cbd00e60018039002e150201cc9e112ca2fdc00a82b7005a281420b80d8805f045441382b70456141491782a2805b03640168015005e00e4028826d008a13e47c4859501663cb44f08965045201dc2258a7701f901460178389002a10cc0a480d9005a16dc30d81cd23661c94333879d1cf203144b28fa5147a058c13980d9002a186c27c85971c9229d2022c02f0712005421980d9005a16dc1368f891e5a150402280f300a22804687812e80a33ee403b8270808b09b40168015005e03647c48f2d12ca24e41148149018a0e242db861b080a00a40d98fd90eea142c16890d11eea28f201cc0d9005a005401781131f123cb42a082370c5213e405980b5048214d401c816707ee00fc00a84330b6e186c03b91b308961f445e5872718a629dc06d80d71b860e4201cc015005e044c01680d91f123cb405a85410c5208dc1e687e906f100be0a480d9005a005451182d5005e044c95b84f8805f05240168a2301b20054017926d09f100be06c8149128e08a40168a230bba0b5400a8403021a0de41b98e790f361e6437c8eb500520a0414b827901aa10dc1f3853506c645e403f402980520ba2016c45b1e66033c27c80d902921bcc06c80b3002a09ac02b820b027210cc8d9844b08ee1c9c11a80fd1d22236c1138f59011e06541a2401586a6005401680cf06721774201802f06f20dcc3ae402d80720ce41a982d5005a0c2c27c85d7005e37c201cc01503320efa017c02d08960c2a016c149002b00541a9401790ce000436f4015802a005c19c40158c8600b400a8318805b0d7c22985e30c8a1e6438980df070e0f2c017864306be00b418882fc805f0d7c90b84f8805b0ce473c87990e26179c1af80df08a2178c1c3802f07960c240c784c3067a11d42dd802c805f0d7c228838701b2037c2f1818500720bf4017833d008a0ce416a8e790f3221cc75a83f703be09f41408c7c808b00bc19e835f01b2037c1c38451030a00e417e82d1008a0df427c4045830a037c7bf87190da610540c38227074e0b6411e884c805f0364168835f0b7611d406c80df070e11440c2803905fa00b42f1802f082a1b2c36891190ed21c5c185861d1f46062419c403986220322017c0d904520e9c05a82270b7611d40c2835f08a218a41c380df0bc600b4017830909720f8c1e5857705921c6438982f50da61e6483d827d0cfa0a0419c861303be0b6464a402f81b208a41d380b5044e00bc19c8dfb016a18a408b82c906be114406c80df17fa205c881801d179607f41cd402f81b208a41d380b5030a0d7c1c380df0bc639e43cc88731d6a0fdc0ef827d0bce0a04308402d88a20e1c06c80df0bc6146c2a683390c8a0b5c30e87970f3a1da434882271cca053200ac29b002a13e41af833908a6036473c87991d6a36340c2871301be178c1c3802d01ba0f2c17e833d0612318200bc35f01b2005c18584591e66093a00bc45101ca0b6420c8318801b088400680170071003600082e3008a190c017822106f201840fc8cc501a2014400588790019014610f80511059018621d8060808b0114031844100020c3c17180990361018e0228441072e00bc000806305c64a9c033c1dd07d1018e11081f9053e00e601c8210808b000402290b1043e08840fc80390342084495c84730876002c1ea8331062a0d8429c80f50e65018610f882d08e601461478088808b087c01782230002039417180450122117c953842f03ba0e0c19883150a72071453b8156808b0004171821f044610ec0488289105a0dfc044837880730004171821f020e070a014c00105c5009e17d83dd0765005e000809905c500361f0844507c9001e2378cc9022100160bc816a8007) (ReplayFast.packedGroup 6 0x7c84280af003e011c233846502a22c12023c01f008e017c233846502a241ac5a7405f803e42140574047803e042c8428021a19e02ba00fd085003e119c230843b01163d3403381950281007e085801f081a0d0c8679085166e0084060806d187e30bc240805e8043042c1c5801f8526007c1a38110803f011c14982950c06022c8428bd9011a1024049889d23ca45cc00f8021225601a42878b53218e0d6c0bd8087173101a603482e5054e04ba049d08506ba0d545cc80a3185d011e149810b008d0236204819280f711f405640798a52084c14e856c80eb17a42e180290c1a13bc0c9404f805a01d40a48315009e0dc203ac02d06e20b6c31081cb059614ac06c837707de1bfc6d08b2b1d9a29c2016c07900f6022c0bb806b07ae14ac03a8379005a04a407481cb0a5600ac1f783d90dfe29846d0407980d601e203dc06b019e018c03cc73d075d01d61e2802b078d01ae22c801880af05ac0a78028800f001c236405180420562001c2e5000601440388219043a06e402b806a80a30144775800300ea3092028c05102be050a028c05122d62d72032c07900ca059c03d82c300ca050203dc2c300ca3b940a140798586000a03acd731b6203d416f40658586000c032815700e20b0c172802901ea06f407880fb11fe0e6474c406585860b8c0af82970586019436f82e5008e052c02b8178808f10243048603008e0442032c14f0299017e2a980b680bb116c045801a80af000477a80290b2a167414b82030c1900de00c84570876015c01b8239184a006c16d4037887600340d1801900da115c01b805f00ba040c774812d00c900de0a88ce90032115c232840b187203340618ca91bb203bc071807723ca05f405b8ce91afe350c6548d6d035200dc628401d80321104262825d0eb21bf41f74019829210ec00e823b00320234053846e803b0bdc11d801d01ce267a031c06308b60454225822e80c709ac08080550c4a116c0b3805b031214a413592210efd016e17b8e4901ed0156135805b0a520154354854d00c60dd450c82b30792263a031c54f1389015603180550116263c0bb802901be441a031c08b00b60de40bb812b02a5016e13583b90762013e295802a808b432c4f2401b84d602c40af8045025e035c81d8045001a006c0f08076803704dc00680b102be035c04a806303463b3440b80910126040c027805b0036044c27e406381ae40ec675804581ca02c4327815f01ae18940228123018e00a2022c0b102be011403180eb012a045c404406381ca02c4327862501b602540af804508e6025c2c88079179a018c08f807b024202e41808c21093202d413f80d7211203b403a90bd03b2035c06d813712c2049485b84ad021210dc0c08bb307560944684410987c205cc08081d302c2046a03ac0b10c4a036c0af804508e62f34031811f00f6459a022c0450162057c09a804501620394327815f01b6189403a8348815f003403b4075816a119409c80db01ae04cc0848cc6808b036c09180b900ea04e4058846500ee02bc02280288163035c0d880b1001a05b206dc459001a036c06b81b102db040c206810b0051046e1f0809b078d044e2f58368821304dc7958028819b376406640d988aa07da066c839022501c60e8829b03b2075c038824121fe0f4c11b80010e5a00ec15e86eb0d0200a48a680d900da2ed40668bce81b307441e9800102de099c0af92ba80e30744038816d0536076400680d9012236ec01d80b718062e9c0ce82170d7a1ba41608071086e07440b6810902ea021468c40718472046c2db819f04d605c40c6807104623c3c13589930452175c3c6878b1d863ad439a90bf2346131450e82d1030e09dc4f9818521920ddc8c4407180e2043c08d85b7050901c608d8da70002075c21a8070831b09ac11c8a270d2a043c0c78da682e3046c2db852902e206341618d991b4e043c16a898f089a10d4741418d831e36646d3810f031a101c102898e831f000400480b682e30b5c95b811b834208e408d83b1073a11242ee82391b9a0ec208dc1a10472067c2d981ab031e06ac0d281a1033e499c26784c50472075c1e2828b04520b542a1849d03321e6490b811b1d6a0eb441d85ef030a13040b88316835706842e88239233609820d2c19f0b66068411c81a504c20a0c22683cf248614ac23b84cb0f363a443a485fd235a08042ab41a58472063c26581a4831f063c2be82d50789069611c83cf0ea20ea20d0c26b04721cf418a419f8342010c11c819e8343010c11c826b03420b5c3f641a184d63c3c3c28e8b1b3612748a4894c833f09ac17d85d123360ae20ccc5950b3a49aa0cac0010c01063e2268972831b10dc21883b0831302d401f41838b5a16cc1d94181994a35546928d0d08f631b20bfca011105020604083bc801f003c5cf821301660122055c213066101ce0148297018e02ac85e80411011000e039800282eb05d4001417d83d2000a006c00d0005049e093800282f315440df41778aa206020b6c1f30005033e2a880ce80c3018400140138026000a0b3c55102cd05ae12b800282af15440e641518626000a0a7c2eb000505361738002829715441ca413f8296000a09bc31d000504ce1b38002825715441b7406b8aa201aa03ec07d000504a62a8838c8017002c001411f8aba000a027c04f0005045e59c80028227)) (q (ReplayFast.packedGroup 6 0x17f40a480728013000403580a3012e0a0c00280e70452019432a808d011e175c0458f75098a17e452f877d0b5d001600080a3012e175c03582830452022c02985070d82131426486c9011a03540c2800904ed000e06d8003002201cc11c80e68007036c008807300d6022c1c380030c4208e40494003814616f4114847520921b0402687d68003000400a82b1001e013a000c00f0562052403980050002005c0084001801e0ac40278005001e0ac406d80170032000400140198562003c051806b0452019400285c3003200a400e808b01560714018873f011900760028543207e075c0e89171010a021c011813b0325006602384030009003e00c800f056216dc2198025003a0a6c07480ff050d00760148025000a04340078019056200442198529003a044400f82bb0426019469780011a8d00761408005021a003c2198019003a14a4158802101ce03ac03480f50b7234bc06580fb0269008600285c30c52008400a4025800a043400784330032103c00e85290562019c08480490b860b1406f8629002a00a4010c5e90806296405d814b216a01d2007c005001e100c023400f803a0ac4002800f002e04340a5820d1d9a03fc06680e71815003e15880a705a200740318213038a001400b810d08da02c41148031015e003c15880a7000a005c0588229003a018c15d82d104e6016c7cd81690d6212c200fc05500960b1402e401d886e0db41588005002e0434014801d018600540109047018e0f9c15b80ed182100760028029052e005c201814b02c607b46b98135010e03f405e833b073e296200cc0170009005611c8047016e059a007c047016e11b2004c06501e1001600a800505ae3c4c4238005801218a400280b5002a14a400c83410f0a3a2c8d7865f0d2a003c0a28155007e321200cc0090006000411c8071007a018a004c0090031003e78787851d161e2c384878d0df210dc08c87328013002406b80cf01b20a6c00a85b70a5203fc066801d001e041402481e7004a198c66c829d00f2069c2c18777013d007600480d90536001400a85b7003a0644728820f01c9002614d8015000a16dc16380b302060394066801d043a357c0ab86ad0336050a002c005003e02e4004802a803f009c00f807100ce000c000803c804f007c11c807100ca0054294803b05760124031834108660e243c587851df23ad4745856f028a471200fc0050033009c00a4005802a14a414d80ff0032001402140198b5a14a491081cb003e02c432d8018804f0db408b401f822a00ba00ac015003e01c4027401f802a007c039808b0156009c015c02d0005009e29680150056024a00fc01508760834027401580a200541dc82cf003e0a946dc401f8882113400c83b0802b014400a80bf0072009c0a480470032110401a82cf093a1e5c6d9804500be007c0878131025e01b46cb808080bf058c0878e490ace0bc41fc8c30807301bc01a8729002a01440c880be804f00d4167849d0f2e397c00a80270072017a013c03500a2030401382cf093a04543cb8db30acd030602881008103043c675406f806a0b3c24e879b0e92097202fd1a1055500e600e803500a200e201ac01500a2017c14892430f321cd4037808115ba0edc0a48034810313142678497028d01be028805f05ae490c3cc87351d6a1e6c76185d10766060c1e381870506382c85f83b723460614262814901ee43242978100802b0b5c00a405f8882113400c83ae802b16c424e87990e6a1e6c3a4852d0ba2084c2ad8373002901460228065041a01c4040849d0f36386c0288f9b055501460328674808b05541fb804500ca01c40408029050216c462b4045887610bc01a80398b02040201ac3b924ce0eba00fc621003a072c00f82f10bb6394c0378a390f2e0d64166401f8596159c319879f00bd007600b807101a600dc0a4801f085e052c0a4801f003a125c06091eb006a01b407e8ceb0676048c01c8051041100d60148135026203b401a4005800a0112055c0050155003e002800e804f00140134117800a0fb2089c00502b5041600281048223001408e4109800a065a081c005038d0046002801081ff001443c400b800a002a07bc00505a503d60028b9e81e3001407f40ef800a0daa075c0050b8103a6002890081cf001412940e5800a4022071c00507a9037e00288e081b700141e840d9800a26b206bc0051029033e0028810819b001416d40c7800a26f2061c005128102e600289e4816f001422f40b1800a2532057c0051439029e0028992814700141d14097800a0e1204ac0050705024e0028370811b00141b0408b800a0cc2039c005062901ae00282fa80d300144994067800a2302031c00511f1017600289d280b7001450a4055800a255a026c281005100b600080b680370a0c2eb818b1c15001600d803b000a00b40b2403589024532002c005005a02d43128035007e016a016c0e500d6001405a826b0c4a193c32886a90566057c02e80c10692031c0d18b0c800b190c135804f000a022c0b2815f02ee10dc61c4005819e00143548139006a38dc6248028800b09ac01680cf0292073c0318125000a082c02681831e1500b6135808b0c4a01ac07281650296055401680550c9e01ca016c26b005a16b403583050b92081c3c2401f803e00a202fc6490cfa0f0a023c0290043007c08590850042) (q (ReplayFast.packedGroup 4 0xa404e8cc4801b000c16b8001000a000c03e814900860ae42e89272800f0004006400580020044002807d008e04fa002c0010022003403b807f048200140d88467005233140688809000e04c47e5817e800b0004008800d00ee057c03f82410052001440481070026010485e401382be00a4120800e80230044014801300b2042c08380f3101200160008004802700a40e0824105320046000817d0051003e12d81308013004c0724005801a0b9403880cc800700040018009015a00cc6dd80a9000a003c6c78095011614e404684770146044c0e2818b0e820c44578866e801f000405280990b8600cc04185e900f6183c0ae8259169a05ea004c0ef047200040778065012e16c40048095070e003c04680a301c633ec009806a801f000400680c50005002600080050006020c0778009011a02842f780c901aa04f40d7400981de019404b800901460044367801b001e01aa008cdd30145002600281c501150016001800900020372001c001000a000c03e800980e203ba002c001000a025400180890146026c046806101dd0016000800300ae01c2001c00100060014004400f8002002600980ee800b005c001c001000a000c03e8094800b000c04a80a300d608a406d808b0a6611d404b82830bae00140738065038a00240c282770d9e) (ReplayFast.packedGroup 3 0x148005000600040a74005800600040b540038006000400280090016001c02180371cc2174448b8729124e0194038802911723694795809114f5002e29a80028013000402b8007000a04940008005000e000c03882390052002c03380b1001e14dc0e2843300da29d43ca4007800e00040044003800e000400480050006004c0088373001a03e4178401380020014001843b02d60ae493380428023001c000800500ee1314001861d08e611bc1fb834b0882003417885db002200a4140817d0216010c09382af0b1e15e40704011800a0004298826f00ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29995 : (runProg 6 (evenMask 217) (s29995,get4 s29995 0) p29995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h39 h42 h64 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u7 := (R u39 (R u23 (R u15 Z301 15) 23) 39)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u55 := (R u53 (R u39 (R u23 Z2822 23) 39) 53)
  have u57 := Z2912
  have u121 := Z2913
  have u37 := (R u53 (R u39 (R u38 Z1874 38) 39) 53)
  have good : Claims4 f s29995 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4353 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u23 Z1130 23),Z5811,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R u112 Z2273 112),(R (R (R Z6958 u7 7) u64 64) u128 128),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3086⟩,⟨⟨(R u38 Z244 38),Z4696,(R u38 Z244 38),(R u38 Z244 38)⟩,⟨Z1394,Z6102,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7199 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3415⟩,⟨⟨(R u68 Z574 68),Z5181,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6470,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2718,(R (R Z7521 u64 64) u128 128),Z2718,Z2718⟩,Z3684⟩,⟨⟨Z915,(R Z5477 u91 91),Z915,Z915⟩,⟨(R u112 Z2076 112),(R (R Z6747 u64 64) u128 128),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2921 57),(R (R Z7841 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4404,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1226 96),Z5833,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2334,(R Z7010 u7 7),Z2334,Z2334⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z353 4),Z4722,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1471,Z6206,Z1471,Z1471⟩,⟨Z2608,(R (R Z7277 u64 64) u128 128),Z2608,Z2608⟩,Z3489⟩,⟨⟨(R Z651 u79 79),(R Z5325 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1817 u103 103),(R Z6550 u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2751 117),Z7597,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3733⟩,⟨⟨(R u4 Z980 4),(R Z5501 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u42 Z2140 42),(R (R Z6862 u64 64) u128 128),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u121 Z2941 121),(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4608,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1288,Z5867,Z1288,Z1288⟩,⟨Z2401,(R Z7038 u80 80),Z2401,Z2401⟩,(R Z3209 u94 94)⟩,⟨⟨(R u65 Z427 65),Z5087,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z6298 u80 80),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2663,Z7367,Z2663,Z2663⟩,Z3563⟩,⟨⟨(R u15 Z715 15),Z5389,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u68 Z1857 68),Z6638,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2784 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3787⟩,⟨⟨(R u68 Z1016 68),Z5561,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2198,(R Z6909 u7 7),Z2198,Z2198⟩,(R u121 Z2973 121),Z4182⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4648,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1329,(R Z6033 u7 7),Z1329,Z1329⟩,⟨(R u112 Z2481 112),(R Z7133 u94 94),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3325⟩,⟨⟨Z517,Z5114,Z517,Z517⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6394,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2697,(R (R (R Z7467 u64 64) u80 80) u128 128),Z2697,Z2697⟩,Z3593⟩,⟨⟨(R u65 Z851 65),Z5412,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 (R Z1947 u37 37) 38),(R (R Z6697 u64 64) u128 128),(R u38 (R Z1947 u37 37) 38),(R u38 (R Z1947 u37 37) 38)⟩,⟨Z2895,(R (R Z7795 u64 64) u128 128),Z2895,Z2895⟩,Z3830⟩,⟨⟨Z1088,Z5583,Z1088,Z1088⟩,⟨Z2230,(R Z6928 u7 7),Z2230,Z2230⟩,(R u57 Z3014 57),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4358 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u23 (R Z1153 u7 7) 23) u55 55),Z5815,(R (R u23 (R Z1153 u7 7) 23) u55 55),(R (R u23 (R Z1153 u7 7) 23) u55 55)⟩,⟨(R u112 Z2285 112),(R (R (R Z6991 u7 7) u64 64) u128 128),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3094⟩,⟨⟨(R Z277 u102 102),Z4704,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R Z1415 u32 32),(R Z6130 u94 94),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2576,(R (R Z7214 u64 64) u128 128),Z2576,Z2576⟩,Z3422⟩,⟨⟨(R u68 Z587 68),Z5187,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1765,(R (R Z6490 u64 64) u128 128),Z1765,Z1765⟩,⟨(R (R u53 (R Z2736 u37 37) 53) u55 55),Z7542,(R (R u53 (R Z2736 u37 37) 53) u55 55),(R (R u53 (R Z2736 u37 37) 53) u55 55)⟩,Z3710⟩,⟨⟨Z926,(R Z5482 u91 91),Z926,Z926⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6796 u94 94),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2928 57),(R (R Z7850 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4410,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1239 57),Z5837,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2345,(R Z7017 u7 7),Z2345,Z2345⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z372 68),Z4727,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1487,Z6222,Z1487,Z1487⟩,⟨Z2613,(R (R Z7289 u64 64) u128 128),Z2613,Z2613⟩,Z3527⟩,⟨⟨(R u78 Z696 78),Z5334,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1827 4),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),(R (R Z7631 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3739⟩,⟨⟨(R u4 Z987 4),(R Z5505 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u42 Z2149 42),(R (R Z6883 u64 64) u128 128),(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u121 Z2945 121),(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4620,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1296,Z5871,Z1296,Z1296⟩,⟨(R u39 Z2415 39),(R Z7071 u80 80),(R u39 Z2415 39),(R u39 Z2415 39)⟩,(R Z3234 u64 64)⟩,⟨⟨Z436,(R Z5096 u91 91),Z436,Z436⟩,⟨Z1566,(R Z6326 u80 80),Z1566,Z1566⟩,⟨Z2668,(R (R Z7394 u64 64) u128 128),Z2668,Z2668⟩,Z3572⟩,⟨⟨(R u15 Z724 15),Z5394,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1863 68),(R (R Z6652 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2833 117),(R Z7738 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3799⟩,⟨⟨(R u53 (R u23 Z1036 23) 53),Z5565,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z2213,(R Z6913 u7 7),Z2213,Z2213⟩,(R u121 Z2979 121),Z4188⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4679,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1336 u94 94),(R (R Z6042 u7 7) u80 80),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u112 Z2501 112) u128 128),(R (R Z7151 u64 64) u128 128),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3339⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5162,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z6406,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2703,(R (R (R Z7485 u64 64) u80 80) u128 128),Z2703,Z2703⟩,Z3599⟩,⟨⟨Z882,Z5416,Z882,Z882⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u55 55),(R (R Z6709 u64 64) u128 128),(R (R u39 (R Z1998 u37 37) 39) u55 55),(R (R u39 (R Z1998 u37 37) 39) u55 55)⟩,⟨Z2904,(R (R Z7807 u64 64) u128 128),Z2904,Z2904⟩,Z3835⟩,⟨⟨Z1101,Z5790,Z1101,Z1101⟩,⟨Z2235,(R (R Z6935 u7 7) u80 80),Z2235,Z2235⟩,(R u121 Z3028 121),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4365 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1185 23),Z5825,(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨(R Z2316 u37 37),(R (R Z6997 u7 7) u94 94),(R Z2316 u37 37),(R Z2316 u37 37)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4712,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u96 Z1432 96),Z6150,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2597,(R (R Z7247 u64 64) u128 128),Z2597,Z2597⟩,Z3465⟩,⟨⟨(R u15 Z612 15),Z5192,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u39 Z1782 39),Z6526,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u117 Z2740 117),Z7567,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3718⟩,⟨⟨(R Z966 u87 87),(R Z5486 u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u121 Z2121 121),(R Z6808 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2932 121),Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4590,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1251 57),Z5859,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u42 (R u38 Z2353 38) 42),(R Z7027 u7 7),(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z389 1),Z4732,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u94 94),(R (R Z6232 u64 64) u128 128),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2639 u55 55),(R Z7298 u80 80),(R Z2639 u55 55),(R Z2639 u55 55)⟩,Z3536⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5338,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u4 Z1834 4),(R (R Z6600 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,Z3775⟩,⟨⟨(R u68 Z1002 68),Z5551,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u42 Z2159 42),(R Z6895 u7 7),(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u57 (R u42 Z2949 42) 57),Z4135⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4634,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1305,Z5974,Z1305,Z1305⟩,⟨(R u39 (R u15 Z2419 15) 39),(R (R Z7094 u64 64) u128 128),(R u39 (R u15 Z2419 15) 39),(R u39 (R u15 Z2419 15) 39)⟩,Z3257⟩,⟨⟨(R u78 Z478 78),(R Z5100 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2679,(R (R (R Z7410 u64 64) u80 80) u128 128),Z2679,Z2679⟩,Z3578⟩,⟨⟨Z811,Z5404,Z811,Z811⟩,⟨(R u117 Z1917 117),(R (R Z6670 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2859,(R (R (R Z7753 u64 64) u94 94) u128 128),Z2859,Z2859⟩,Z3806⟩,⟨⟨(R u117 Z1058 117),Z5575,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2220,(R (R Z6917 u7 7) u80 80),Z2220,Z2220⟩,(R u57 Z3000 57),Z4278⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4684,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1340 u94 94),(R Z6065 u7 7),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R Z7173 u80 80),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3353⟩,⟨⟨(R u4 Z554 4),Z5167,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1694 65),Z6423,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2707,(R Z7491 u94 94),Z2707,Z2707⟩,Z3620⟩,⟨⟨Z897,(R Z5425 u91 91),Z897,Z897⟩,⟨(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u55 55),(R Z6718 u7 7),(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u55 55),(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u55 55)⟩,⟨(R Z2909 u128 128),(R (R Z7817 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z3841⟩,⟨⟨Z1115,Z5794,Z1115,Z1115⟩,⟨Z2239,(R (R Z6941 u7 7) u80 80),Z2239,Z2239⟩,(R Z3050 u91 91),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4390,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1219 96),Z5829,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2321 u37 37),(R Z7005 u7 7),(R Z2321 u37 37),(R Z2321 u37 37)⟩,Z3105⟩,⟨⟨(R u4 Z346 4),Z4718,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1444 u91 91),(R Z6174 u80 80),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2601,(R (R Z7264 u64 64) u128 128),Z2601,Z2601⟩,Z3471⟩,⟨⟨(R u78 Z632 78),(R Z5321 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1813 u103 103),(R Z6534 u94 94),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2744 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3724⟩,⟨⟨Z970,(R Z5496 u91 91),Z970,Z970⟩,⟨(R u121 Z2128 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2936 121),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4602,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1270 121),Z5863,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2377 112),(R (R (R Z7033 u7 7) u64 64) u128 128),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z418 65),Z5080,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1509,Z6286,Z1509,Z1509⟩,⟨Z2659,(R (R Z7331 u64 64) u128 128),Z2659,Z2659⟩,Z3542⟩,⟨⟨(R u15 Z708 15),Z5385,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u68 Z1848 68),(R (R Z6627 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R Z7684 u64 64) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3782⟩,⟨⟨(R u68 Z1010 68),Z5556,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2191,(R Z6904 u7 7),Z2191,Z2191⟩,(R u57 Z2953 57),Z4170⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4644,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1316,Z6000,Z1316,Z1316⟩,⟨(R u112 Z2430 112),(R (R Z7117 u64 64) u128 128),(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u15 Z500 15),Z5109,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1583 96),(R Z6362 u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2684,(R (R Z7444 u80 80) u94 94),Z2684,Z2684⟩,Z3585⟩,⟨⟨(R u65 Z840 65),Z5408,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1938 38),(R (R Z6685 u64 64) u128 128),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2882 u55 55),(R (R (R Z7765 u64 64) u94 94) u128 128),(R Z2882 u55 55),(R Z2882 u55 55)⟩,Z3826⟩,⟨⟨Z1076,Z5579,Z1076,Z1076⟩,⟨Z2224,(R Z6924 u7 7),Z2224,Z2224⟩,(R u57 Z3010 57),Z4291⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4690,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1364,(R Z6092 u7 7),Z1364,Z1364⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7187 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3375⟩,⟨⟨(R u4 Z561 4),Z5171,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1706,Z6442,Z1706,Z1706⟩,⟨Z2714,Z7510,Z2714,Z2714⟩,Z3675⟩,⟨⟨Z908,(R Z5429 u91 91),Z908,Z908⟩,⟨(R u39 (R u38 Z2034 38) 39),(R Z6728 u7 7),(R u39 (R u38 Z2034 38) 39),(R u39 (R u38 Z2034 38) 39)⟩,⟨(R u57 Z2916 57),(R (R Z7832 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3860⟩,⟨⟨Z1125,Z5805,Z1125,Z1125⟩,⟨(R u42 Z2245 42),(R (R (R (R Z6945 u7 7) u64 64) u80 80) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R Z3073 u64 64),(R Z4340 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4354 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u23 Z1134 23),Z5812,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u112 Z2274 112),(R (R (R Z6970 u7 7) u64 64) u128 128),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3088⟩,⟨⟨(R Z249 u14 14),Z4698,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1398,(R Z6110 u80 80),Z1398,Z1398⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7200 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3417⟩,⟨⟨(R u68 Z580 68),Z5182,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1762 u106 106),Z6477,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2722 53),(R Z7522 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3686⟩,⟨⟨Z916,(R Z5478 u91 91),Z916,Z916⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z6763 u64 64) u128 128),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u57 Z2922 57),(R (R Z7845 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4405,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1228 96),Z5834,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2336,(R Z7012 u7 7),Z2336,Z2336⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z361 68),Z4723,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1472,Z6214,Z1472,Z1472⟩,⟨Z2609,(R (R Z7282 u64 64) u128 128),Z2609,Z2609⟩,Z3491⟩,⟨⟨(R u78 Z683 78),(R Z5326 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1818,(R Z6562 u94 94),Z1818,Z1818⟩,⟨(R u117 Z2752 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3735⟩,⟨⟨(R u4 Z982 4),(R Z5502 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u42 Z2141 42),(R (R Z6873 u64 64) u128 128),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u121 Z2942 121),(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4614,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1290,Z5868,Z1290,Z1290⟩,⟨(R u39 Z2412 39),Z7042,(R u39 Z2412 39),(R u39 Z2412 39)⟩,Z3211⟩,⟨⟨(R u65 Z428 65),(R Z5088 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z6302 u80 80),Z1553,Z1553⟩,⟨Z2665,(R (R Z7369 u64 64) u128 128),Z2665,Z2665⟩,Z3566⟩,⟨⟨(R u15 Z717 15),Z5391,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1859 68),Z6642,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),(R (R Z7729 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3789⟩,⟨⟨Z1023,Z5562,Z1023,Z1023⟩,⟨Z2207,(R Z6910 u7 7),Z2207,Z2207⟩,(R u121 Z2974 121),Z4185⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4674,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1330,(R Z6034 u7 7),Z1330,Z1330⟩,⟨(R u112 Z2482 112),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3331⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5157,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R Z6398 u64 64) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2698,(R (R (R Z7473 u64 64) u80 80) u128 128),Z2698,Z2698⟩,Z3594⟩,⟨⟨Z859,Z5413,Z859,Z859⟩,⟨(R u38 (R Z1948 u37 37) 38),(R (R Z6698 u64 64) u128 128),(R u38 (R Z1948 u37 37) 38),(R u38 (R Z1948 u37 37) 38)⟩,⟨Z2897,Z7799,Z2897,Z2897⟩,Z3831⟩,⟨⟨Z1090,Z5584,Z1090,Z1090⟩,⟨Z2232,(R Z6929 u7 7),Z2232,Z2232⟩,(R u57 Z3015 57),Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4360 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u23 (R Z1154 u7 7) 23) u55 55),Z5816,(R (R u23 (R Z1154 u7 7) 23) u55 55),(R (R u23 (R Z1154 u7 7) 23) u55 55)⟩,⟨(R u112 Z2287 112),(R (R Z6992 u7 7) u94 94),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3098⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4706,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1419 u32 32),Z6140,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2581,Z7218,Z2581,Z2581⟩,Z3424⟩,⟨⟨(R u68 Z592 68),Z5189,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u39 Z1770 39),(R Z6494 u94 94),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u117 Z2737 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3712⟩,⟨⟨(R u23 Z935 23),(R Z5483 u91 91),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6798,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2929 57),(R (R Z7851 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4414,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1242 57),Z5855,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,(R Z7019 u7 7),Z2346,Z2346⟩,Z3158⟩,⟨⟨(R u68 Z373 68),Z4728,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1495 u94 94),Z6226,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2623,Z7290,Z2623,Z2623⟩,Z3530⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5335,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u4 Z1828 4),Z6577,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z7632 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3741⟩,⟨⟨(R u4 Z989 4),(R Z5506 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u42 Z2151 42),(R (R Z6886 u7 7) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z2946,(R Z4131 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4628,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1299,Z5872,Z1299,Z1299⟩,⟨(R u39 (R u15 Z2416 15) 39),(R Z7077 u80 80),(R u39 (R u15 Z2416 15) 39),(R u39 (R u15 Z2416 15) 39)⟩,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨Z440,(R Z5097 u91 91),Z440,Z440⟩,⟨(R u23 (R u15 Z1567 15) 23),(R Z6330 u80 80),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2671,Z7395,Z2671,Z2671⟩,Z3574⟩,⟨⟨(R u15 (R Z729 u7 7) 15),Z5395,(R u15 (R Z729 u7 7) 15),(R u15 (R Z729 u7 7) 15)⟩,⟨(R u68 Z1864 68),Z6654,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2834 117),(R Z7743 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3801⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),Z5572,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2215,(R Z6914 u7 7),Z2215,Z2215⟩,(R u121 Z2981 121),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4680,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1337 u94 94),(R Z6049 u7 7),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 (R Z2502 u80 80) 112),(R (R Z7162 u64 64) u128 128),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3341⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5163,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1659,(R Z6410 u94 94),Z1659,Z1659⟩,⟨Z2704,(R Z7486 u80 80),Z2704,Z2704⟩,Z3601⟩,⟨⟨Z885,Z5417,Z885,Z885⟩,⟨(R (R u39 (R (R Z2000 u7 7) u37 37) 39) u55 55),(R (R Z6710 u64 64) u128 128),(R (R u39 (R (R Z2000 u7 7) u37 37) 39) u55 55),(R (R u39 (R (R Z2000 u7 7) u37 37) 39) u55 55)⟩,⟨(R Z2906 u128 128),Z7810,(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3837⟩,⟨⟨Z1103,Z5791,Z1103,Z1103⟩,⟨Z2236,(R (R Z6937 u7 7) u80 80),Z2236,Z2236⟩,(R u121 Z3036 121),Z4309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4366 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1186 23),Z5826,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2318,(R (R (R (R Z7000 u7 7) u64 64) u94 94) u128 128),Z2318,Z2318⟩,Z3102⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4714,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u96 Z1433 96),Z6158,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2598,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2598,Z2598⟩,Z3467⟩,⟨⟨(R u15 Z614 15),(R Z5313 u91 91),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1789,(R (R Z6529 u64 64) u128 128),Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z7576,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3719⟩,⟨⟨(R Z967 u91 91),(R Z5487 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2123 121),Z6809,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2933 121),Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4592,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1253 57),Z5860,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2354 42),(R Z7028 u7 7),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z5073 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1499,(R Z6234 u80 80),Z1499,Z1499⟩,⟨Z2645,(R Z7304 u80 80),Z2645,Z2645⟩,Z3538⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5339,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u4 Z1836 4),Z6606,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3776⟩,⟨⟨(R u68 Z1004 68),Z5553,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u42 Z2161 42),(R Z6897 u7 7),(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R u57 Z2950 57),Z4155⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4637,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1310,Z5978,Z1310,Z1310⟩,⟨(R u15 Z2420 15),(R Z7097 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z490 u106 106),(R Z5101 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u23 Z1571 23),Z6350,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2680,(R (R (R Z7422 u64 64) u80 80) u128 128),Z2680,Z2680⟩,Z3579⟩,⟨⟨(R u1 Z814 1),Z5405,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z6672 u64 64) u128 128),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2878,(R (R (R Z7758 u64 64) u94 94) u128 128),Z2878,Z2878⟩,Z3808⟩,⟨⟨(R u117 Z1067 117),Z5576,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2221,(R Z6919 u7 7),Z2221,Z2221⟩,(R u57 Z3001 57),Z4280⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4686,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1346,(R Z6076 u7 7),Z1346,Z1346⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z7179,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3355⟩,⟨⟨(R u4 Z555 4),Z5168,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1698 65),Z6426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2709,Z7492,Z2709,Z2709⟩,Z3642⟩,⟨⟨Z899,(R Z5426 u91 91),Z899,Z899⟩,⟨Z2030,(R Z6722 u7 7),Z2030,Z2030⟩,⟨(R Z2910 u128 128),(R (R Z7826 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z3854⟩,⟨⟨Z1118,Z5795,Z1118,Z1118⟩,⟨Z2240,(R (R Z6942 u7 7) u80 80),Z2240,Z2240⟩,Z3052,(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4398,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1221,Z5830,Z1221,Z1221⟩,⟨Z2322,(R Z7006 u7 7),Z2322,Z2322⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z347 4),Z4719,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z6178,Z1447,Z1447⟩,⟨Z2602,Z7268,Z2602,Z2602⟩,Z3472⟩,⟨⟨(R u78 Z633 78),(R Z5322 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1814 u103 103),(R Z6538 u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2745 117),(R Z7588 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3726⟩,⟨⟨(R u4 Z973 4),(R Z5497 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2131 u106 106),(R (R Z6838 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2937 121),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4603,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1271 121),Z5864,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z7034 u7 7),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u65 Z421 65),Z5082,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1518,(R (R Z6290 u64 64) u128 128),Z1518,Z1518⟩,⟨Z2660,(R (R Z7342 u64 64) u128 128),Z2660,Z2660⟩,Z3543⟩,⟨⟨(R u15 Z709 15),Z5386,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1851 68),(R (R Z6628 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2780 117),(R (R Z7686 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3783⟩,⟨⟨(R u68 Z1012 68),Z5557,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2194,(R Z6906 u7 7),Z2194,Z2194⟩,(R u57 (R u42 Z2954 42) 57),Z4172⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4645,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1317,Z6006,Z1317,Z1317⟩,⟨(R u112 Z2433 112),(R (R Z7127 u64 64) u128 128),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3263⟩,⟨⟨(R u15 Z505 15),Z5111,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z6370,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2689,(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),Z2689,Z2689⟩,Z3586⟩,⟨⟨(R u65 Z843 65),Z5409,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1939 38),(R (R Z6686 u64 64) u128 128),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z2883 u55 55) u64 64),(R (R (R Z7767 u64 64) u94 94) u128 128),(R (R Z2883 u55 55) u64 64),(R (R Z2883 u55 55) u64 64)⟩,Z3827⟩,⟨⟨Z1081,Z5580,Z1081,Z1081⟩,⟨Z2225,(R Z6925 u7 7),Z2225,Z2225⟩,(R u57 Z3011 57),Z4292⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4691,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1365,(R (R (R Z6097 u7 7) u64 64) u128 128),Z1365,Z1365⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7191 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3376⟩,⟨⟨(R u4 Z563 4),Z5178,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1712,(R (R Z6446 u64 64) u128 128),Z1712,Z1712⟩,⟨Z2715,(R (R Z7511 u64 64) u128 128),Z2715,Z2715⟩,Z3677⟩,⟨⟨Z911,(R Z5430 u91 91),Z911,Z911⟩,⟨(R u38 Z2042 38),(R (R (R Z6730 u7 7) u64 64) u128 128),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u57 Z2917 57),Z7835,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3861⟩,⟨⟨(R Z1126 u94 94),Z5806,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u42 Z2256 42),(R Z6946 u7 7),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R Z3074 u64 64),(R Z4346 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4355 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u23 Z1151 23) u55 55),Z5813,(R (R u23 Z1151 23) u55 55),(R (R u23 Z1151 23) u55 55)⟩,⟨(R u112 Z2275 112),(R (R (R Z6981 u7 7) u64 64) u128 128),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3092⟩,⟨⟨(R u78 Z262 78),Z4700,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1403,Z6114,Z1403,Z1403⟩,⟨Z2560,(R (R (R Z7201 u64 64) u80 80) u128 128),Z2560,Z2560⟩,Z3418⟩,⟨⟨(R u68 Z581 68),Z5184,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6486,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2725 53),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3707⟩,⟨⟨Z917,(R Z5479 u91 91),Z917,Z917⟩,⟨Z2083,(R (R Z6778 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R (R Z7847 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3873⟩⟩,⟨⟨⟨Z35,Z4406,Z35,Z35⟩,⟨(R Z1231 u87 87),Z5835,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2342,(R Z7013 u7 7),Z2342,Z2342⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z366 68),Z4724,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1473,Z6217,Z1473,Z1473⟩,⟨Z2610,Z7283,Z2610,Z2610⟩,Z3493⟩,⟨⟨(R u78 Z685 78),Z5331,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1822 4),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,Z7623,Z2753,Z2753⟩,Z3737⟩,⟨⟨(R u4 Z984 4),(R Z5503 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u42 Z2145 42),(R (R Z6877 u64 64) u128 128),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u121 Z2943 121),Z4126⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4617,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1291,Z5869,Z1291,Z1291⟩,⟨Z2413,Z7048,Z2413,Z2413⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z5093 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u23 Z1564 23),(R Z6306 u80 80),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2666,(R (R Z7382 u64 64) u128 128),Z2666,Z2666⟩,Z3568⟩,⟨⟨(R u15 Z718 15),Z5392,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1860 68),Z6646,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2788 117),(R (R Z7731 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3791⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),Z5563,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2210,(R Z6911 u7 7),Z2210,Z2210⟩,(R u121 Z2976 121),Z4186⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4676,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1334,(R Z6036 u7 7),Z1334,Z1334⟩,⟨(R u112 Z2485 112),Z7145,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3335⟩,⟨⟨(R Z541 u79 79),Z5159,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R Z6400 u64 64) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2699,(R (R (R Z7478 u64 64) u80 80) u128 128),Z2699,Z2699⟩,Z3595⟩,⟨⟨Z864,Z5414,Z864,Z864⟩,⟨(R u38 (R Z1949 u37 37) 38),(R (R Z6705 u64 64) u128 128),(R u38 (R Z1949 u37 37) 38),(R u38 (R Z1949 u37 37) 38)⟩,⟨Z2898,Z7803,Z2898,Z2898⟩,Z3832⟩,⟨⟨Z1093,Z5585,Z1093,Z1093⟩,⟨Z2233,(R (R (R Z6931 u7 7) u64 64) u128 128),Z2233,Z2233⟩,(R u121 Z3026 121),Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4362 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u23 (R Z1155 u7 7) 23) u55 55),Z5823,(R (R u23 (R Z1155 u7 7) 23) u55 55),(R (R u23 (R Z1155 u7 7) 23) u55 55)⟩,⟨(R Z2292 u106 106),(R (R Z6995 u7 7) u94 94),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4708,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1420 u32 32),Z6142,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2582,(R (R Z7226 u64 64) u128 128),Z2582,Z2582⟩,Z3462⟩,⟨⟨(R Z595 u80 80),Z5190,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u39 Z1776 39),Z6514,(R u39 Z1776 39),(R u39 Z1776 39)⟩,⟨(R u117 Z2738 117),Z7557,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3713⟩,⟨⟨Z941,(R Z5484 u91 91),Z941,Z941⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6800,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2930 121),(R (R Z7852 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4418,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1248 57),Z5856,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,(R (R (R Z7021 u7 7) u64 64) u128 128),Z2347,Z2347⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z379 68),Z4730,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1496 u94 94),(R (R Z6229 u64 64) u128 128),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2634 u55 55),(R (R Z7291 u64 64) u128 128),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3531⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5336,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u4 Z1831 4),Z6585,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),Z7641,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3756⟩,⟨⟨(R u4 Z990 4),(R Z5507 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u42 Z2154 42),(R Z6888 u7 7),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u57 Z2947 57),(R Z4132 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4630,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1300,(R Z5954 u7 7),Z1300,Z1300⟩,⟨(R u15 Z2417 15),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R Z3237 u55 55)⟩,⟨⟨(R Z461 u14 14),(R Z5098 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u23 Z1568 23),(R Z6342 u80 80),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2674,(R (R Z7396 u64 64) u128 128),Z2674,Z2674⟩,Z3575⟩,⟨⟨(R u15 (R Z731 u7 7) 15),Z5396,(R u15 (R Z731 u7 7) 15),(R u15 (R Z731 u7 7) 15)⟩,⟨Z1865,Z6666,Z1865,Z1865⟩,⟨(R u117 Z2843 117),(R Z7744 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3803⟩,⟨⟨(R u53 (R u23 Z1039 23) 53),Z5573,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z2216,(R Z6915 u7 7),Z2216,Z2216⟩,(R Z2998 u106 106),(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4682,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1338,(R Z6050 u7 7),Z1338,Z1338⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7163,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3351⟩,⟨⟨(R u4 Z548 4),Z5164,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1689 65),Z6414,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2705,(R (R (R Z7487 u64 64) u80 80) u128 128),Z2705,Z2705⟩,Z3602⟩,⟨⟨Z888,(R Z5422 u91 91),Z888,Z888⟩,⟨(R (R u39 (R (R Z2001 u7 7) u37 37) 39) u55 55),(R (R Z6712 u64 64) u128 128),(R (R u39 (R (R Z2001 u7 7) u37 37) 39) u55 55),(R (R u39 (R (R Z2001 u7 7) u37 37) 39) u55 55)⟩,⟨(R Z2907 u128 128),(R (R Z7814 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z3839⟩,⟨⟨Z1105,Z5792,Z1105,Z1105⟩,⟨Z2237,(R (R Z6938 u7 7) u80 80),Z2237,Z2237⟩,(R u121 Z3037 121),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4367 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1192 23),Z5827,(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R Z2319 u37 37),(R Z7001 u7 7),(R Z2319 u37 37),(R Z2319 u37 37)⟩,(R Z3103 u128 128)⟩,⟨⟨Z334,Z4716,Z334,Z334⟩,⟨(R u96 Z1438 96),(R (R Z6166 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2599,Z7260,Z2599,Z2599⟩,Z3469⟩,⟨⟨(R u15 Z615 15),(R Z5318 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1799,(R (R Z6530 u64 64) u128 128),Z1799,Z1799⟩,⟨(R u117 Z2742 117),(R Z7578 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3721⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5494 u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u121 Z2125 121),Z6810,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2934 121),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4599,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1254 57),Z5861,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u38 Z2356 38),(R (R (R Z7030 u7 7) u64 64) u128 128),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3183⟩,⟨⟨(R u1 Z404 1),Z5074,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1505,Z6242,Z1505,Z1505⟩,⟨Z2649,(R Z7305 u80 80),Z2649,Z2649⟩,Z3539⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5382,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u4 Z1837 4),Z6622,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R (R Z7672 u64 64) u128 128),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,Z3778⟩,⟨⟨(R u68 Z1006 68),Z5554,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u42 Z2162 42),(R (R (R Z6900 u7 7) u64 64) u128 128),(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R u57 Z2951 57),Z4166⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4639,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1311,Z5982,Z1311,Z1311⟩,⟨(R u39 (R u15 Z2421 15) 39),Z7098,(R u39 (R u15 Z2421 15) 39),(R u39 (R u15 Z2421 15) 39)⟩,(R Z3259 u128 128)⟩,⟨⟨Z493,Z5106,Z493,Z493⟩,⟨(R u15 Z1572 15),Z6354,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2681,(R (R (R Z7433 u64 64) u80 80) u128 128),Z2681,Z2681⟩,Z3582⟩,⟨⟨(R u1 Z817 1),Z5406,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1935 38),Z6678,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2880 u55 55) u64 64),(R Z7759 u94 94),(R (R Z2880 u55 55) u64 64),(R (R Z2880 u55 55) u64 64)⟩,Z3809⟩,⟨⟨(R u117 Z1069 117),Z5577,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2222,(R Z6921 u7 7),Z2222,Z2222⟩,(R u57 Z3002 57),Z4282⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4688,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1349,(R Z6085 u7 7),Z1349,Z1349⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7185,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3357⟩,⟨⟨(R u4 Z557 4),Z5169,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1700 65),Z6430,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2710,(R (R Z7500 u64 64) u128 128),Z2710,Z2710⟩,Z3671⟩,⟨⟨Z901,(R Z5427 u91 91),Z901,Z901⟩,⟨(R u39 (R u38 Z2031 38) 39),(R Z6724 u7 7),(R u39 (R u38 Z2031 38) 39),(R u39 (R u38 Z2031 38) 39)⟩,⟨(R Z2911 u128 128),Z7827,(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z3858⟩,⟨⟨(R Z1123 u94 94),Z5803,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2241,(R (R Z6943 u7 7) u80 80),Z2241,Z2241⟩,Z3060,(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4400,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1222 96),Z5831,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2323,(R (R (R Z7008 u7 7) u64 64) u128 128),Z2323,Z2323⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z351 4),Z4720,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1469,Z6182,Z1469,Z1469⟩,⟨Z2606,(R (R Z7271 u64 64) u128 128),Z2606,Z2606⟩,Z3481⟩,⟨⟨(R u78 Z634 78),(R Z5323 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1815,(R Z6542 u94 94),Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R Z7589 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3729⟩,⟨⟨(R u4 Z976 4),(R Z5498 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u42 Z2137 42),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u121 Z2938 121),Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4604,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1279 121),Z5865,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u78 Z2384 78),(R (R (R Z7035 u7 7) u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u65 Z422 65),Z5085,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z6292 u64 64) u128 128),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2661,(R (R Z7352 u64 64) u128 128),Z2661,Z2661⟩,Z3546⟩,⟨⟨(R u15 Z711 15),Z5387,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1853 68),Z6630,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2781 117),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3784⟩,⟨⟨(R u68 Z1013 68),Z5558,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2195,(R (R Z6907 u7 7) u94 94),Z2195,Z2195⟩,(R u57 Z2955 57),Z4174⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4646,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1322,(R (R Z6026 u64 64) u128 128),Z1322,Z1322⟩,⟨Z2439,(R Z7129 u94 94),Z2439,Z2439⟩,Z3317⟩,⟨⟨(R u15 Z506 15),Z5112,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 Z1637 96),Z6372,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2693,(R Z7458 u80 80),Z2693,Z2693⟩,Z3589⟩,⟨⟨(R u65 Z845 65),Z5410,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1942 38),Z6690,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2891,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2891,Z2891⟩,Z3828⟩,⟨⟨Z1082,Z5581,Z1082,Z1082⟩,⟨Z2226,(R Z6926 u7 7),Z2226,Z2226⟩,(R u57 Z3012 57),Z4294⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4692,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1366,(R (R (R Z6098 u7 7) u64 64) u128 128),Z1366,Z1366⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7193 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3412⟩,⟨⟨(R u4 Z564 4),Z5179,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u42 (R u38 Z1729 38) 42),(R (R Z6448 u64 64) u128 128),(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨Z2716,(R Z7512 u94 94),Z2716,Z2716⟩,Z3680⟩,⟨⟨Z913,(R Z5473 u91 91),Z913,Z913⟩,⟨(R u38 Z2046 38),Z6736,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u57 Z2918 57),(R (R Z7836 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3862⟩,⟨⟨(R Z1127 u94 94),Z5807,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u42 Z2258 42),(R (R Z6949 u7 7) u94 94),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R Z3075 u64 64),(R Z4348 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4356 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u23 (R Z1152 u7 7) 23) u55 55),Z5814,(R (R u23 (R Z1152 u7 7) 23) u55 55),(R (R u23 (R Z1152 u7 7) 23) u55 55)⟩,⟨Z2278,(R Z6989 u7 7),Z2278,Z2278⟩,Z3093⟩,⟨⟨(R u78 Z268 78),Z4702,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1404,Z6126,Z1404,Z1404⟩,⟨Z2573,(R Z7205 u94 94),Z2573,Z2573⟩,Z3420⟩,⟨⟨(R u68 Z586 68),Z5186,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z6489 u64 64) u128 128),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2732 53),(R (R Z7538 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3708⟩,⟨⟨(R u23 Z922 23),(R Z5480 u91 91),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2927 57),(R (R Z7848 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4407,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1235,Z5836,Z1235,Z1235⟩,⟨Z2344,(R (R (R Z7015 u7 7) u64 64) u128 128),Z2344,Z2344⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z367 68),Z4726,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1485,Z6218,Z1485,Z1485⟩,⟨Z2611,(R (R Z7286 u64 64) u128 128),Z2611,Z2611⟩,Z3505⟩,⟨⟨(R u78 Z687 78),Z5332,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1825 4),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),(R (R Z7626 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3738⟩,⟨⟨(R u4 Z986 4),(R Z5504 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u42 Z2147 42),(R (R Z6880 u64 64) u128 128),(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u121 Z2944 121),(R Z4129 u91 91)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4619,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1294,Z5870,Z1294,Z1294⟩,⟨(R u15 Z2414 15),(R (R Z7052 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z5094 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u15 Z1565 15),(R (R Z6310 u80 80) u94 94),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2667,(R (R Z7387 u64 64) u128 128),Z2667,Z2667⟩,Z3570⟩,⟨⟨(R u15 Z721 15),Z5393,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1862 68),(R (R Z6650 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2805 u102 102),(R Z7737 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3792⟩,⟨⟨(R u53 Z1032 53),Z5564,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2212,(R Z6912 u7 7),Z2212,Z2212⟩,(R u121 Z2977 121),Z4187⟩⟩,⟨⟨⟨Z175,Z4678,Z175,Z175⟩,⟨(R Z1335 u94 94),(R Z6038 u7 7),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u112 Z2491 112),Z7150,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3337⟩,⟨⟨(R Z543 u91 91),Z5161,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6402,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2700,(R (R (R Z7482 u64 64) u80 80) u128 128),Z2700,Z2700⟩,Z3596⟩,⟨⟨Z879,Z5415,Z879,Z879⟩,⟨(R u39 Z1982 39),(R (R Z6706 u64 64) u128 128),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2901,Z7806,Z2901,Z2901⟩,Z3833⟩,⟨⟨Z1098,Z5586,Z1098,Z1098⟩,⟨Z2234,(R (R Z6933 u7 7) u80 80),Z2234,Z2234⟩,(R u121 Z3027 121),Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4364 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1182,Z5824,Z1182,Z1182⟩,⟨Z2295,(R (R Z6996 u7 7) u94 94),Z2295,Z2295⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4710,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u96 Z1431 96),Z6146,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2585,(R (R Z7237 u64 64) u128 128),Z2585,Z2585⟩,Z3464⟩,⟨⟨Z599,Z5191,Z599,Z599⟩,⟨(R u39 Z1777 39),Z6517,(R u39 Z1777 39),(R u39 Z1777 39)⟩,⟨(R u117 Z2739 117),(R (R Z7563 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3716⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5485 u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u57 Z2095 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2931 121),Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4420,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1250 57),Z5858,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2348,(R (R (R Z7026 u7 7) u64 64) u128 128),Z2348,Z2348⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z384 u80 80),Z4731,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1497 u94 94),(R (R Z6230 u64 64) u128 128),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2635 u55 55),(R (R Z7292 u64 64) u128 128),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3534⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5337,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u4 Z1833 4),(R (R Z6597 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),(R Z7648 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3763⟩,⟨⟨(R u68 Z999 68),(R Z5508 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u42 Z2157 42),(R Z6894 u7 7),(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u57 Z2948 57),Z4134⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4632,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,(R Z5970 u80 80),Z1302,Z1302⟩,⟨(R u39 Z2418 39),Z7087,(R u39 Z2418 39),(R u39 Z2418 39)⟩,Z3256⟩,⟨⟨(R u78 Z472 78),(R Z5099 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u15 Z1569 15),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2677,(R (R Z7397 u64 64) u128 128),Z2677,Z2677⟩,Z3577⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5403,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u117 Z1914 117),(R (R Z6669 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,Z3805⟩,⟨⟨(R u117 Z1056 117),Z5574,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2217,(R (R (R Z6916 u7 7) u64 64) u128 128),Z2217,Z2217⟩,Z2999,Z4258⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4683,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1339 u94 94),(R (R Z6061 u7 7) u94 94),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R Z7171 u64 64) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3352⟩,⟨⟨(R u4 Z551 4),Z5166,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1692 65),Z6422,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2706,(R (R (R Z7488 u64 64) u80 80) u128 128),Z2706,Z2706⟩,Z3613⟩,⟨⟨Z895,(R Z5423 u91 91),Z895,Z895⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u55 55),(R (R Z6716 u7 7) u80 80),(R (R u39 (R Z2002 u7 7) 39) u55 55),(R (R u39 (R Z2002 u7 7) 39) u55 55)⟩,⟨Z2908,(R (R Z7816 u64 64) u128 128),Z2908,Z2908⟩,Z3840⟩,⟨⟨Z1114,Z5793,Z1114,Z1114⟩,⟨Z2238,(R (R Z6940 u7 7) u80 80),Z2238,Z2238⟩,(R u121 Z3039 121),Z4311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4368 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1208 u32 32),Z5828,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2320 u37 37),(R Z7004 u7 7),(R Z2320 u37 37),(R Z2320 u37 37)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z345 4),Z4717,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1439 96),(R (R Z6168 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2600,Z7262,Z2600,Z2600⟩,Z3470⟩,⟨⟨(R u78 Z631 78),(R Z5319 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1805,(R (R Z6532 u64 64) u128 128),Z1805,Z1805⟩,⟨(R u117 Z2743 117),Z7586,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3722⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5495 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u121 Z2126 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2935 121),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4600,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1268 121),Z5862,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 (R u38 Z2365 38) 42),(R Z7031 u7 7),(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u65 Z415 65),Z5079,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1507,Z6258,Z1507,Z1507⟩,⟨Z2658,(R (R (R Z7306 u64 64) u80 80) u128 128),Z2658,Z2658⟩,Z3540⟩,⟨⟨(R u15 Z706 15),Z5384,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1838 4),(R (R Z6626 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3780⟩,⟨⟨(R u68 Z1008 68),Z5555,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2189,(R (R Z6902 u7 7) u80 80),Z2189,Z2189⟩,(R u57 (R u42 Z2952 42) 57),Z4168⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4642,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1313,(R Z5990 u94 94),Z1313,Z1313⟩,⟨(R u112 Z2428 112),Z7099,(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u15 Z499 15),Z5107,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u23 (R u15 Z1573 15) 23),Z6358,(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2683,(R (R (R Z7443 u64 64) u80 80) u128 128),Z2683,Z2683⟩,Z3583⟩,⟨⟨Z833,Z5407,Z833,Z833⟩,⟨(R u38 Z1937 38),Z6682,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2881 u55 55) u64 64),(R (R (R Z7762 u64 64) u94 94) u128 128),(R (R Z2881 u55 55) u64 64),(R (R Z2881 u55 55) u64 64)⟩,Z3823⟩,⟨⟨(R Z1070 u87 87),Z5578,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2223,(R Z6923 u7 7),Z2223,Z2223⟩,(R u57 Z3003 57),Z4290⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4689,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1363,(R Z6089 u7 7),Z1363,Z1363⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7186,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3373⟩,⟨⟨(R u4 Z560 4),Z5170,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1703 65),Z6434,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2713,Z7501,Z2713,Z2713⟩,Z3674⟩,⟨⟨Z903,(R Z5428 u91 91),Z903,Z903⟩,⟨(R u39 (R u38 Z2033 38) 39),(R Z6725 u7 7),(R u39 (R u38 Z2033 38) 39),(R u39 (R u38 Z2033 38) 39)⟩,⟨(R u57 Z2914 57),(R (R Z7831 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3859⟩,⟨⟨(R Z1124 u94 94),Z5804,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2242,(R (R Z6944 u7 7) u80 80),Z2242,Z2242⟩,Z3072,(R Z4338 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4402,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1223 96),Z5832,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2325,(R Z7009 u7 7),Z2325,Z2325⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z352 4),Z4721,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1470,(R Z6193 u94 94),Z1470,Z1470⟩,⟨Z2607,Z7275,Z2607,Z2607⟩,Z3488⟩,⟨⟨(R u78 Z635 78),(R Z5324 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1816 u103 103),(R Z6546 u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2750 117),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3732⟩,⟨⟨(R u4 Z978 4),(R Z5499 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u42 Z2138 42),(R (R Z6855 u64 64) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u121 Z2939 121),Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4606,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1280 121),Z5866,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R (R (R Z7036 u7 7) u64 64) u128 128),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u65 Z424 65),Z5086,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z6294 u80 80),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2662,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2662,Z2662⟩,Z3550⟩,⟨⟨(R u15 Z712 15),Z5388,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1854 68),Z6634,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2783 117),(R (R Z7711 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3786⟩,⟨⟨(R u68 Z1015 68),Z5560,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2196,(R Z6908 u7 7),Z2196,Z2196⟩,(R u57 (R u42 Z2956 42) 57),Z4178⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4647,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1328,(R (R Z6028 u64 64) u128 128),Z1328,Z1328⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7132 u94 94),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3321⟩,⟨⟨(R u15 Z512 15),Z5113,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z6378,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2694,(R (R (R Z7460 u64 64) u80 80) u128 128),Z2694,Z2694⟩,Z3591⟩,⟨⟨(R u65 Z849 65),Z5411,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 (R Z1945 u37 37) 38),Z6694,(R u38 (R Z1945 u37 37) 38),(R u38 (R Z1945 u37 37) 38)⟩,⟨Z2892,(R (R Z7793 u64 64) u128 128),Z2892,Z2892⟩,Z3829⟩,⟨⟨Z1087,Z5582,Z1087,Z1087⟩,⟨Z2228,(R Z6927 u7 7),Z2228,Z2228⟩,(R u57 Z3013 57),Z4296⟩⟩,⟨⟨⟨Z228,Z4694,Z228,Z228⟩,⟨Z1367,(R (R (R Z6100 u7 7) u64 64) u128 128),Z1367,Z1367⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7197 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3413⟩,⟨⟨(R u4 Z566 4),Z5180,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1741,(R Z6454 u94 94),Z1741,Z1741⟩,⟨Z2717,Z7520,Z2717,Z2717⟩,Z3682⟩,⟨⟨Z914,(R Z5475 u91 91),Z914,Z914⟩,⟨(R u112 Z2073 112),Z6740,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2920 57),(R (R Z7839 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3863⟩,⟨⟨(R Z1128 u94 94),Z5809,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2267 u48 48),(R Z6953 u7 7),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3076,(R Z4352 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29995 ok29995)
