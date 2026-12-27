import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s34195 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 990896382364074016) (lf 90117)) (node (lf 1035920284480454790) (lf 1026915281094344748) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13624729743) (lf 1035953266674679908) (lf 13624729743) (lf 13624729743)) (node (lf 909411) (lf 990896381021896716) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 1035926879268028468) (lf 936853181466918972) (lf 9597722763)) (node (lf 104465417158798) (lf 954865381221548086) (lf 104465417158798) (lf 104465417158798)) (node (lf 119311307415701) (lf 1022413882503069718) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007251) (lf 990896381156114446) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283283) (lf 1035944471454072916) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136297) (lf 954865383637680186) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275482) (lf 124809335144496) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 210014103650366) (lf 6493947550754970746902) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2214813719) (lf 1135033558861054054) (lf 2214813719) (lf 2214813719)) (node (lf 97926681115941660810297348) (lf 8855401042256591503444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 7231790286609372577804) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473723) (lf 7969786158045244817434) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3187075) (lf 990888686051000356) (lf 1335435)) (node (lf 11879653541) (lf 837768491838160948) (lf 11879653541) (lf 11879653541)) (node (lf 12396716465226405969936) (lf 1022413881831981068) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1126029664382959786) (lf 7305577264003856629774) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 774698310208405636) (lf 119855693643830) (lf 127558113624124) (lf 774698310208405636)) (node (lf 16174686381) (lf 138546787221558) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151174) (lf 124804905009178) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131093) (lf 7674539170375017906196) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214797335) (lf 1035945571099918422) (lf 2214797335) (lf 2214797335)) (node (lf 11584834533905444192282) (lf 8855446063959214129210) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709890978005) (lf 118753900298300) (lf 123709890978005) (lf 123709890978005)) (node (lf 3178761) (lf 7674566193072293806102) (lf 3178761) (lf 3178761))) (node (node (lf 4228046863) (lf 94563100704812) (lf 4228046863) (lf 4228046863)) (node (lf 127008023044291) (lf 8855473099850629562452) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644005) (lf 6789095450437302304780) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375437) (lf 7969849208440028119066) (lf 3375437) (lf 3375437)))) (node (node (node (lf 122887) (lf 8925921287) (lf 999920074561929252) (lf 122887)) (node (lf 1532075) (lf 8265096207105371308084) (lf 1532075) (lf 1532075)) (node (lf 5839151171) (lf 1022407284896333838) (lf 5839151171) (lf 5839151171)) (node (lf 15906676909) (lf 5903651735997144842254) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 954865384510095418) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579237) (lf 1080983764853276726) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 1022421579755667488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 738671706776043540) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 119854821228549) (lf 12416458905) (lf 12416458905)) (node (lf 68723570810925) (lf 1080980466318344268) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376087639) (lf 1022439174357893188) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 8560117995003019984918) (lf 3490077) (lf 3490077))) (node (node (lf 3422855203) (lf 9297996777246626889772) (lf 3422855203) (lf 3422855203)) (node (lf 14564270279) (lf 8855464093750886432854) (lf 14564270279) (lf 14564270279)) (node (lf 135805189808295) (lf 7674566187574735667212) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293529) (lf 738678303845810208) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1187975) (lf 1035922481221517356) (lf 990899681972748336) (lf 1187975)) (node (lf 792728653582860428) (lf 8412724202890844700724) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369429) (lf 1022407285298987028) (lf 48933972369429) (lf 48933972369429)) (node (lf 132506789224625) (lf 7969714093854136991758) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111379) (lf 125353251864652) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319140) (lf 1135039055815114806) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103971162662587912732344344) (lf 1022435873675477028) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056411) (lf 855765297222090772) (lf 2056411) (lf 2056411))) (node (node (lf 981886983751221386) (lf 1135030260326170720) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515697) (lf 1080987063388209228) (lf 1515697) (lf 1515697)) (node (lf 1585320401054597152) (lf 1044959923018727518) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211569) (lf 8560289131788860375062) (lf 3211569) (lf 3211569))) (node (node (lf 125906229436579) (lf 8043744281021662281772) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698504387) (lf 8855473103149164445786) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642313) (lf 792710504258076684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375461) (lf 828750296393383968) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 90119) (lf 3391859) (lf 990900780410650656) (lf 90119)) (node (lf 3825541159) (lf 9298194935630231552044) (lf 3825541159) (lf 3825541159)) (node (lf 114362766901390) (lf 1135032458745413732) (lf 114362766901390) (lf 114362766901390)) (node (lf 811051) (lf 8560172032700990390284) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 98964099989511) (lf 1044939574134423612) (lf 10403045515)) (node (lf 1369121227708629008) (lf 1026922976333217846) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 134704470204565) (lf 1022425977131155478) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023635) (lf 8560289127390813863950) (lf 2023635) (lf 2023635))) (node (node (lf 954862087049461892) (lf 116556286296071) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511308765289616048152) (lf 8486466146488078221370) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350227) (lf 882806688678707256) (lf 122610379350227) (lf 122610379350227)) (node (lf 2072801) (lf 7231817313704694988822) (lf 2072801) (lf 2072801))) (node (node (lf 2214780943) (lf 1135039056553410672) (lf 2214780943) (lf 2214780943)) (node (lf 1026930679425286276) (lf 8855419056655101018196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 8559955859918876213260) (lf 827491) (lf 827491)) (node (lf 3309885) (lf 7010591495007622332442) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1597603) (lf 3416479) (lf 7010591500505180471332) (lf 1597603)) (node (lf 15637815465) (lf 837768494790950964) (lf 15637815465) (lf 15637815465)) (node (lf 16175079633) (lf 1022421578413490188) (lf 16175079633) (lf 16175079633)) (node (lf 7584194637) (lf 6124994650483552600078) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 123154362794038) (lf 7969930296323065118788) (lf 1171471)) (node (lf 3959857203) (lf 1080980466318344246) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 1022431474957811738) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566517) (lf 6051252713483388846100) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 117656670634070) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078634) (lf 1026922977675739194) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160135155924) (lf 124809468690492) (lf 123160135155924) (lf 123160135155924)) (node (lf 3293449) (lf 8560009908611962896406) (lf 3293449) (lf 3293449))) (node (node (lf 10551960966120767406094) (lf 1026915279751790636) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 4899528773) (lf 1135023662652391508) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 7674539165976971395084) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211601) (lf 990899680496353306) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1171591) (lf 837764097616855084) (lf 8560118003799113007142) (lf 1171591)) (node (lf 1417261) (lf 9298113875234985246772) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 124804099702798) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 925807) (lf 7010456380421731205134) (lf 925807) (lf 925807))) (node (node (lf 9731956877) (lf 1008908580038639674) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 1035951066443415606) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061472918) (lf 1022435873407041568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974935) (lf 6789194534027151147028) (lf 974935) (lf 974935))) (node (node (lf 1269787) (lf 1135026961187028999) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1008923970718318668) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 1022439174492110918) (lf 15101321435) (lf 15101321435)) (node (lf 3522847) (lf 1044917583901851670) (lf 3522847) (lf 3522847))) (node (node (lf 12013854883) (lf 1008900880974053420) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 1035945570093285462) (lf 15638012101) (lf 15638012101)) (node (lf 1108012517094375590) (lf 8560009903114404757516) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3440987) (lf 747685503100567584) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1187973) (lf 94566926450732) (lf 855785088431390776) (lf 1187973)) (node (lf 1062944631225090188) (lf 9298167918430513791028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544182333624451366932) (lf 124804502355988) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 958547) (lf 7305649321597894688782) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 131950321729612) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296204436) (lf 981886979388571706) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622509781) (lf 1022413883576811558) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711436585663037500) (lf 120956211658772) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1812111373) (lf 1035953267547095140) (lf 1812111373) (lf 1812111373)) (node (lf 4765294659) (lf 1080989262411497548) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 5903597691702104670220) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375413) (lf 7010483408616565243930) (lf 3375413) (lf 3375413))) (node (node (lf 8412490009117514285188) (lf 9298122878036193493036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124497688531386436) (lf 9298239996915272777818) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404901) (lf 990888684440387596) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359079) (lf 8191183119025716002848) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 8191327234213792120864) (lf 548883)) (node (lf 7046766629) (lf 837768490630168628) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 1135039055815180400) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 8560262104693537964044) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 5100716037) (lf 1044942872669356092) (lf 13624369291)) (node (lf 1450157) (lf 1135009369000722486) (lf 1450157) (lf 1450157)) (node (lf 9002984002601856041108) (lf 1022439171270885398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056371) (lf 7010438369321756573716) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546404981246148614) (lf 981902375437156438) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 8265123232001670463546) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1022435875017654328) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 8191048005539336503318) (lf 3195139) (lf 3195139))) (node (node (lf 6375612431) (lf 6862999537914772619308) (lf 6375612431) (lf 6375612431)) (node (lf 1630279) (lf 8486511196778003169364) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 675616913946230796) (lf 1859779) (lf 1859779)) (node (lf 3195205) (lf 855768595756974106) (lf 3195205) (lf 3195205)))) (node (node (node (lf 172037) (lf 3539325) (lf 855774093315112996) (lf 172037)) (node (lf 3959791659) (lf 981883680853688372) (lf 3959791659) (lf 3959791659)) (node (lf 132506252353681) (lf 1022435872064864268) (lf 132506252353681) (lf 132506252353681)) (node (lf 7315693613) (lf 7010438366023221690382) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171595) (lf 131950321729590) (lf 990910679236673616) (lf 1171595)) (node (lf 12550840499) (lf 1008923970718318646) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1022439171539320858) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 7010483405318030360596) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155865) (lf 1008926172358901850) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 9298194943326812946490) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295956) (lf 120959030550590) (lf 138553499295956) (lf 138553499295956)) (node (lf 3293455) (lf 7231871356900223533078) (lf 3293455) (lf 3293455))) (node (node (lf 794657) (lf 1135001672419295276) (lf 794657) (lf 794657)) (node (lf 5436416069) (lf 981902374564741206) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 8559982881516640485388) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 8191291202118238208026) (lf 3375445) (lf 3375445)))) (node (node (node (lf 139269) (lf 981879285692973100) (lf 7010591507102250238000) (lf 139269)) (node (lf 33538393350157) (lf 963869284357554228) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 1022435872199081998) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992464) (lf 990876589946519566) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 102262634921989) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 1035953265466703926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882133) (lf 1044959918857977888) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 8191147083631627206676) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 1035951068523839584) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 117655797940300) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 1022439175163199568) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 8191210135125922136086) (lf 3309861) (lf 3309861))) (node (node (lf 55528357437477) (lf 1135001672419475500) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 8412724223781565628506) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 7231862344203410636812) (lf 66528037642343) (lf 66528037642343)) (node (lf 3318163) (lf 792721499374354464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253521) (lf 837768495663366196) (lf 120958627577912) (lf 1253521)) (node (lf 12819243151) (lf 9298185932829023305780) (lf 12819243151) (lf 12819243151)) (node (lf 12544308436063486509076) (lf 1022435872601735188) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974899) (lf 7305739393590442262542) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 138546787221509) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 1080966172667117626) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622509721) (lf 124809335062566) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980549869) (lf 990896381558767636) (lf 16980549869) (lf 16980549869))) (node (node (lf 4093911061) (lf 125353252028516) (lf 4093911061) (lf 4093911061)) (node (lf 14161584323) (lf 126451891093580) (lf 14161584323) (lf 14161584323)) (node (lf 15101321377) (lf 7674485122781442850828) (lf 15101321377) (lf 15101321377)) (node (lf 3408183) (lf 990879889286758426) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 981879284820557868) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531337228) (lf 1026943868396666976) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8855486620552901755048) (lf 7969822179145682452492) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309929) (lf 936836688792485920) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 6789194542823244169252) (lf 1335429)) (node (lf 11342766245) (lf 1026919677798301748) (lf 11342766245) (lf 11342766245)) (node (lf 53331750395921) (lf 1022401787203895308) (lf 53331750395921) (lf 53331750395921)) (node (lf 1859755) (lf 5534689832924518449166) (lf 1859755) (lf 1859755))) (node (node (lf 42334217707533) (lf 116557158711350) (lf 999913472794427452) (lf 42334217707533)) (node (lf 1974449) (lf 123151745384502) (lf 1974449) (lf 1974449)) (node (lf 52232775721031) (lf 1022407285701640218) (lf 52232775721031) (lf 52232775721031)) (node (lf 9224480056518695862450) (lf 6493947549655459119124) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117657945956486) (lf 1026938371710943318) (lf 117657945956486) (lf 117657945956486)) (node (lf 11584834534455804051498) (lf 981886981401952314) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9224371956933029675162) (lf 124807320944700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 720658407778156566) (lf 3416479) (lf 3416479))) (node (node (lf 6375563287) (lf 8855247897879028072492) (lf 6375563287) (lf 6375563287)) (node (lf 12027736550504451858438) (lf 8486529211176512684116) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 107598678076773038304280644) (lf 990874390789013516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227975) (lf 120956614311962) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 3441023) (lf 120957285400612) (lf 1220741)) (node (lf 11611234467) (lf 98964100186164) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 1022398488803180558) (lf 6107603027) (lf 6107603027)) (node (lf 16175177957) (lf 7969669057857863204878) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473615) (lf 8053506055) (lf 999920078051590232) (lf 3288473615)) (node (lf 12550824083) (lf 1135024762163740726) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 1022408385615937568) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 8191075026037589147668) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877015) (lf 1080983764853276677) (lf 14563877015) (lf 14563877015)) (node (lf 4094124077) (lf 963886874261880908) (lf 4094124077) (lf 4094124077)) (node (lf 6510338139) (lf 1022425980218163268) (lf 6510338139) (lf 6510338139)) (node (lf 3326231) (lf 8191147084731138834454) (lf 3326231) (lf 3326231))) (node (node (lf 6509830161) (lf 8043618180232095678508) (lf 6509830161) (lf 6509830161)) (node (lf 7047094345) (lf 8855446079352376918102) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563297027211302) (lf 6789122472035066576908) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359063) (lf 1044956070164627482) (lf 3359063) (lf 3359063)))) (node (node (node (lf 204817) (lf 1008900880973791239) (lf 972874282441343024) (lf 204817)) (node (lf 97318390292621) (lf 8486484157588052852788) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 1044959917650018318) (lf 14698569923) (lf 14698569923)) (node (lf 16175177937) (lf 720654009731645454) (lf 16175177937) (lf 16175177937))) (node (node (lf 14027071633) (lf 119855693643852) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 1080990361923141686) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 124805576097828) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164280) (lf 7674674278363839266836) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 119857170497674) (lf 1080987063388209159) (lf 119857170497674) (lf 119857170497674)) (node (lf 1564857) (lf 1080983764853276748) (lf 1564857) (lf 1564857)) (node (lf 53332287299617) (lf 1044959922616074328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 8191291199919214952470) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414891845003001860) (lf 8486457131592242069548) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107521035) (lf 8486529214475047567450) (lf 6107521035) (lf 6107521035)) (node (lf 62129454227529) (lf 8191093036038052151308) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473761) (lf 7969786161343779700768) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646745) (lf 981883683739484212) (lf 990906279579484216) (lf 1646745)) (node (lf 12819161231) (lf 1080962874669400116) (lf 12819161231) (lf 12819161231)) (node (lf 117112149942421) (lf 1044959918052671508) (lf 117112149942421) (lf 117112149942421)) (node (lf 13651122103079349665842) (lf 120955809005582) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1220629) (lf 1008922871206674437) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 8265096210403906191418) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008925627905540248) (lf 1022424879364341808) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7449862207) (lf 990910675210141716) (lf 7449862207) (lf 7449862207))) (node (node (lf 1279055281669750804) (lf 1080990363332509798) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 55530505150531) (lf 138546787582028) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101305041) (lf 6493920523659648335884) (lf 15101305041) (lf 15101305041)) (node (lf 3309881) (lf 990883187821690906) (lf 3309881) (lf 3309881))) (node (node (lf 10846928731713944436742) (lf 8855446056262632734764) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14966988999) (lf 1080987063925211232) (lf 14966988999) (lf 14966988999)) (node (lf 909421) (lf 972854491232043020) (lf 909421) (lf 909421)) (node (lf 3539307) (lf 1044923081459990560) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 8191210140623480274976) (lf 155653)) (node (lf 1384489) (lf 9298185928430976794668) (lf 1384489) (lf 1384489)) (node (lf 14966939791) (lf 9298194966416557129828) (lf 14966939791) (lf 14966939791)) (node (lf 909387) (lf 8191210129628363997196) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 1080962875541815348) (lf 972881979022753852) (lf 10403029131)) (node (lf 104465014505614) (lf 963872580610506806) (lf 104465014505614) (lf 104465014505614)) (node (lf 134704738771093) (lf 1022418280549646358) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007219) (lf 8191210130727875624974) (lf 2007219) (lf 2007219))) (node (node (lf 117110136316053) (lf 1080980467727859796) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279136281) (lf 9298113878533520130106) (lf 66524279136281) (lf 66524279136281)) (node (lf 1558297154224209946) (lf 1022439173015715888) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720439936224313406) (lf 6789095455934860443670) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 2214813711) (lf 131950321795184) (lf 2214813711) (lf 2214813711)) (node (lf 125907571876035) (lf 963886876543598676) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101272225) (lf 7674512144379207122956) (lf 15101272225) (lf 15101272225)) (node (lf 3506491) (lf 990888685379911706) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3219847) (lf 8191147092427720228900) (lf 1597579)) (node (lf 12416524453) (lf 8043618184630142189620) (lf 12416524453) (lf 12416524453)) (node (lf 12396716473473078722576) (lf 828739303894351884) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941613) (lf 8191020979543525720078) (lf 1941613) (lf 1941613))) (node (node (lf 79174300680324) (lf 123151745204229) (lf 1044957166320730172) (lf 79174300680324)) (node (lf 132503030833297) (lf 981901273039798326) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151126) (lf 1130507970409906202) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131061) (lf 990876590349172756) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410071) (lf 1080981567239487574) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276715) (lf 1008908579166224442) (lf 105015911276715) (lf 105015911276715)) (node (lf 139103322218715) (lf 124809065988156) (lf 139103322218715) (lf 139103322218715)) (node (lf 3211529) (lf 7969714098252183502870) (lf 3211529) (lf 3211529))) (node (node (lf 6375530511) (lf 963864884029079596) (lf 6375530511) (lf 6375530511)) (node (lf 15503909063) (lf 1035944470581657684) (lf 15503909063) (lf 15503909063)) (node (lf 128108474179749) (lf 693631312455745548) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440973) (lf 990896381961420826) (lf 3440973) (lf 3440973)))) (node (node (node (lf 188423) (lf 131950321729543) (lf 8560289139485441769508) (lf 188423)) (node (lf 1400971) (lf 8412670159695316156468) (lf 1400971) (lf 1400971)) (node (lf 5839151123) (lf 1022408384407977998) (lf 5839151123) (lf 5839151123)) (node (lf 16980484269) (lf 6493947546356924235790) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604689) (lf 963872583764852794) (lf 3288604689) (lf 3288604689)) (node (lf 31339638579221) (lf 119854821228598) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 1022424878290599968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 7010501419716539875348) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942553) (lf 119855693889626) (lf 14563942553) (lf 14563942553)) (node (lf 8389107765) (lf 116556286296140) (lf 8389107765) (lf 8389107765)) (node (lf 778331) (lf 1044959921273897028) (lf 778331) (lf 778331)) (node (lf 3522845) (lf 855766396733718550) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 954857684640301100) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 1026938370838528086) (lf 15638012103) (lf 15638012103)) (node (lf 1108013067185963206) (lf 7969714092754625363980) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3342681) (lf 7010501426313609642016) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1253511) (lf 1035922479140667399) (lf 990906279042613296) (lf 1253511)) (node (lf 1062946280693907620) (lf 8486511179185817124916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734814781461) (lf 1022408384810631188) (lf 46734814781461) (lf 46734814781461)) (node (lf 16174948529) (lf 990879888481452046) (lf 16174948529) (lf 16174948529))) (node (node (lf 5570224147) (lf 126450682920965) (lf 5570224147) (lf 5570224147)) (node (lf 1098979476296319124) (lf 138546787582006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103972048106303450790821912) (lf 124809335046180) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056379) (lf 882786895388966932) (lf 2056379) (lf 2056379))) (node (node (lf 2214813717) (lf 1135030259721961479) (lf 2214813717) (lf 2214813717)) (node (lf 1515681) (lf 123153356161100) (lf 1515681) (lf 1515681)) (node (lf 123710025212121) (lf 5460875833932270125068) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244337) (lf 6493974574551758274586) (lf 3244337) (lf 3244337))) (node (node (lf 99517413531813) (lf 8265105209906579554348) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698504331) (lf 1035947769116541018) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642281) (lf 7010555458514021908492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391845) (lf 7010591498306157215776) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286727) (lf 3424627) (lf 990906277968871456) (lf 286727)) (node (lf 7046766631) (lf 1080958476622889004) (lf 7046766631) (lf 7046766631)) (node (lf 122059750981774) (lf 1080990362460094566) (lf 122059750981774) (lf 122059750981774)) (node (lf 614443) (lf 990906276626694156) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 98965107179572) (lf 936856480001851452) (lf 11476787339)) (node (lf 1369155862660448272) (lf 1035930175722176566) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9003002018649834406084) (lf 1022431474689376278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 954862087250813060) (lf 1135023662652096517) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622761) (lf 8855401027962940342330) (lf 12416622761) (lf 12416622761)) (node (lf 122610379350219) (lf 1022424879901212728) (lf 122610379350219) (lf 122610379350219)) (node (lf 1974497) (lf 7674539171474529533974) (lf 1974497) (lf 1974497))) (node (node (lf 4228128791) (lf 138546787581957) (lf 4228128791) (lf 4228128791)) (node (lf 8412670170696942895236) (lf 981901275053113428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843875) (lf 5682272791614206427148) (lf 843875) (lf 843875)) (node (lf 3350935) (lf 7674674281662374150170) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7231952429390097743908) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 9297996781644673400884) (lf 15637881001) (lf 15637881001)) (node (lf 15101206673) (lf 1022424876948422668) (lf 15101206673) (lf 15101206673)) (node (lf 7584194605) (lf 6493929531958414721038) (lf 7584194605) (lf 7584194605))) (node (node (lf 1215980696489771014) (lf 125353251864630) (lf 8560226106682844512324) (lf 1215980696489771014)) (node (lf 3557187603) (lf 116556286296118) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881991) (lf 1022435873004388378) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564565) (lf 6493974571253223391252) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893717) (lf 117656804851798) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078618) (lf 9298185936127558189114) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520916) (lf 127558583386172) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326217) (lf 6125057705276382412822) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613844508694) (lf 1035922479140749356) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 5436416071) (lf 8265123247394833252438) (lf 5436416071) (lf 5436416071)) (node (lf 8707908163813707907236) (lf 7969687071156861091852) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244369) (lf 990900780007997466) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 94566926090284) (lf 7969849215037097885734) (lf 1237127)) (node (lf 33538124898341) (lf 8043744285419708792884) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430150867) (lf 1022424877082640398) (lf 14430150867) (lf 14430150867)) (node (lf 909415) (lf 7231817309306648477710) (lf 909415) (lf 909415))) (node (node (lf 10805715087) (lf 1008908577555300359) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 1080987063388209206) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 124809335013408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974903) (lf 792714902304587796) (lf 974903) (lf 974903))) (node (node (lf 483355) (lf 1026943869269082208) (lf 483355) (lf 483355)) (node (lf 4228341815) (lf 1026938369496236108) (lf 4228341815) (lf 4228341815)) (node (lf 15101321431) (lf 1044959921408114758) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 7674701301061115166742) (lf 3178789) (lf 3178789))) (node (node (lf 12013887651) (lf 1026915279751970860) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 1080981566367072342) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 6789140486433576091660) (lf 1908841) (lf 1908841)) (node (lf 3473755) (lf 7010510433512864399392) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253509) (lf 1135001672419213317) (lf 882806686598266936) (lf 1253509)) (node (lf 1062946280693858444) (lf 8486529193584326639668) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486623764) (lf 1022424877485293588) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958515) (lf 7674638246268285353998) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 131948912148487) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 1008908577555447866) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441764553) (lf 1022418281623388198) (lf 119311441764553) (lf 119311441764553)) (node (lf 208915598835772) (lf 999880487445430292) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 4093861909) (lf 1035953267681312868) (lf 4093861909) (lf 4093861909)) (node (lf 5570601027) (lf 125352379449420) (lf 5570601027) (lf 5570601027)) (node (lf 15101321433) (lf 6493893502061884063756) (lf 15101321433) (lf 15101321433)) (node (lf 3424565) (lf 7231844337501482516506) (lf 3424565) (lf 3424565))) (node (node (lf 8412526037914533249156) (lf 8265123224305089069100) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12248998395249496195084) (lf 1135026961187274842) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132506789388489) (lf 8191147079233580695564) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408231) (lf 8560118000500578123808) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 999920074293493792) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 954862082686631988) (lf 3825606697) (lf 3825606697)) (node (lf 53331750395977) (lf 1022395190134030348) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941707) (lf 999920072951316492) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 8926101558) (lf 120959567183932) (lf 7453250302387237781643)) (node (lf 16174686381) (lf 116553870311478) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 1130525562327777302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859795) (lf 7674521155976508391444) (lf 1859795) (lf 1859795))) (node (node (lf 118207768879251) (lf 981902375571374166) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638710399019) (lf 8412697184591615311930) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610245066907) (lf 124809335210040) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 8559982887014198624278) (lf 3227907) (lf 3227907))) (node (node (lf 6375858209) (lf 810742496027377708) (lf 6375858209) (lf 6375858209)) (node (lf 12027664485213765386246) (lf 8855446078252865290324) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859747) (lf 7010438364923710062604) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 882790193923850266) (lf 3342661) (lf 3342661)))) (node (node (node (lf 303109) (lf 3359103) (lf 882795691481989156) (lf 303109)) (node (lf 3959775267) (lf 1008905279020564532) (lf 3959775267) (lf 3959775267)) (node (lf 1080987069898621072) (lf 124809334849548) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8389501005) (lf 7231799294908138962958) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 131948911968263) (lf 8560262142076933308496) (lf 1187857)) (node (lf 12148170915) (lf 1026938369496236086) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1130525562596212762) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549845) (lf 7674566191972782178324) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893333) (lf 1026940570734198874) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 1080966173204283450) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 138003474792510) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157))) (node (node (lf 6509830169) (lf 837764093791649836) (lf 6509830169) (lf 6509830169)) (node (lf 5973286981) (lf 9298140915524447191126) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 6051252709085342334988) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 990910675612794906) (lf 3424597) (lf 3424597)))) (node (node (node (lf 204805) (lf 981879282806915079) (lf 8560118009296671146032) (lf 204805)) (node (lf 33538124849165) (lf 9298122882434240004148) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698602707) (lf 124809334865934) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992432) (lf 8191048001141289992206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 102263507845178) (lf 11879456909) (lf 11879456909)) (node (lf 93091568007182266614972436) (lf 1080989262411497526) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287348809) (lf 1022408385884373028) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577773782) (lf 828743699323617300) (lf 16577773782) (lf 16577773782))) (node (node (lf 120409073868947) (lf 1035951068658057312) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564859) (lf 1135024762163740748) (lf 1564859) (lf 1564859)) (node (lf 53332690018385) (lf 1044959922079203408) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326245) (lf 8191237156723686408214) (lf 3326245) (lf 3326245))) (node (node (lf 55528894341157) (lf 7896161321232462676012) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167996995) (lf 8855446081551400173658) (lf 5167996995) (lf 5167996995)) (node (lf 62129454243913) (lf 7674584201973245181964) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375457) (lf 7010555469509138186272) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1384593) (lf 98964972601396) (lf 999900278654730296) (lf 1384593)) (node (lf 12819194023) (lf 8855473082258443518004) (lf 12819194023) (lf 12819194023)) (node (lf 119311307530389) (lf 120956211978260) (lf 119311307530389) (lf 119311307530389)) (node (lf 811091) (lf 8191183109130111352846) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 138547391594572) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 102262635069498) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905638600) (lf 1044959919260631078) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16980549853) (lf 8191210134026410508308) (lf 16980549853) (lf 16980549853))) (node (node (lf 4093911053) (lf 125352379449351) (lf 4093911053) (lf 4093911053)) (node (lf 14161600707) (lf 1135033558256894028) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 8190993956846249820172) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424567) (lf 8191075029336124031002) (lf 3424567) (lf 3424567))) (node (node (lf 30239321546787) (lf 9298140892434703007788) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027415751) (lf 9298185957018279116896) (lf 14027415751) (lf 14027415751)) (node (lf 1049465172316979368) (lf 855760899175579660) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359083) (lf 972865486348320800) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 792723698397610020) (lf 1138823)) (node (lf 11879653543) (lf 1080962874132054068) (lf 11879653543) (lf 11879653543)) (node (lf 62127843418129) (lf 1022405085738827788) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056395) (lf 5903624714399380570126) (lf 2056395) (lf 2056395))) (node (node (lf 5167751181) (lf 116553870131207) (lf 120960775290940) (lf 5167751181)) (node (lf 11879686313) (lf 125351037075510) (lf 11879686313) (lf 11879686313)) (node (lf 52232775720983) (lf 1022408385213284378) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 6789095454835348815892) (lf 2007157) (lf 2007157))) (node (node (lf 117657878806662) (lf 1026938371845161046) (lf 117657878806662) (lf 117657878806662)) (node (lf 11584834534455804051482) (lf 9298140900131284402234) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9224371956933029609626) (lf 124807723647036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 7010483406417541988374) (lf 3449251) (lf 3449251))) (node (node (lf 4228079631) (lf 810742498980167724) (lf 4228079631) (lf 4228079631)) (node (lf 14430052551) (lf 8855464092651374805076) (lf 14430052551) (lf 14430052551)) (node (lf 107598678076773038304280612) (lf 8191029985643268849676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260743) (lf 999883785980313626) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 3473791) (lf 999889283538452516) (lf 1351813)) (node (lf 12550774955) (lf 1135006070465986612) (lf 12550774955) (lf 12550774955)) (node (lf 5704933443) (lf 1022399588314824718) (lf 5704933443) (lf 5704933443)) (node (lf 16980517101) (lf 990874390923231246) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957263) (lf 138547391594550) (lf 1044956074325377112) (lf 5435957263)) (node (lf 837768498751226002) (lf 1008926169741606966) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653068487) (lf 1022413883174158368) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443416757) (lf 8560009907512451268628) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780629) (lf 1080983766262743130) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 1008922871206674508) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338135) (lf 1022431477776384068) (lf 6510338135) (lf 6510338135)) (node (lf 3375389) (lf 7010591492808599076886) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 8264979109117012951084) (lf 15100813457) (lf 15100813457)) (node (lf 7047159881) (lf 1008923972329013334) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288199) (lf 720652910220017676) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424599) (lf 8560289133987883630618) (lf 3424599) (lf 3424599)))) (node (node (node (lf 335889) (lf 1026915281966759980) (lf 120958090706992) (lf 335889)) (node (lf 95119232770189) (lf 8855419039062914973748) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 1022399588717477908) (lf 14698569875) (lf 14698569875)) (node (lf 16175177905) (lf 7010483402019495477262) (lf 16175177905) (lf 16175177905))) (node (node (lf 14027202705) (lf 119852807847943) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 126451891093558) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865689) (lf 1022421580024102948) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466033208) (lf 7969822183543728963604) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 119859250946194) (lf 123154228772960) (lf 119859250946194) (lf 119859250946194)) (node (lf 1564849) (lf 119854821228620) (lf 1564849) (lf 1564849)) (node (lf 1585320401457315920) (lf 122060555444318) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375405) (lf 990910675344359446) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414894044227608580) (lf 8855392013067104190508) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1663171) (lf 8855464095949909688410) (lf 1663171) (lf 1663171)) (node (lf 62129454227497) (lf 8560027917512914272268) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490145) (lf 990888685782564896) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646761) (lf 1008905281503756340) (lf 8191291218610912624696) (lf 1646761)) (node (lf 104465417191590) (lf 9298239976024551850036) (lf 104465417191590) (lf 104465417191590)) (node (lf 121510599237829) (lf 1022401787874983958) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023669) (lf 999877188910546958) (lf 2023669) (lf 2023669))) (node (node (lf 5704458261) (lf 1008922871206674439) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730988573316399126) (lf 8412670162993851039802) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008925627771322520) (lf 1022425978875985968) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 210014640652382) (lf 999920073488187412) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1279055281669750796) (lf 126451891093509) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 55531042086981) (lf 8265105231896812109908) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 6789068428839538032652) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359035) (lf 792718200839471130) (lf 3359035) (lf 3359035))) (node (node (lf 10847144904496058220550) (lf 1008900882584829996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027382927) (lf 9298240000213807661152) (lf 14027382927) (lf 14027382927)) (node (lf 893027) (lf 120955674787852) (lf 893027) (lf 893027)) (node (lf 3285391) (lf 7231979448788838760480) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 8560145022098342395936) (lf 286725)) (node (lf 2751782949) (lf 8855473077860397006892) (lf 2751782949) (lf 2751782949)) (node (lf 14966907023) (lf 1080989262948466788) (lf 14966907023) (lf 14966907023)) (node (lf 909355) (lf 7969876222341210996748) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 98964099989509) (lf 120959030247484) (lf 11476770955)) (node (lf 1450033) (lf 981886979388424246) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 124804636573718) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056439) (lf 8191327224318187470862) (lf 2056439) (lf 2056439))) (node (node (lf 810731505810817156) (lf 116556286296069) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 8043744288718243676218) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1558295504352788506) (lf 1044959919931719728) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 16980517089) (lf 693636810013884438) (lf 16980517089) (lf 16980517089))) (node (node (lf 4228128795) (lf 131950456012912) (lf 4228128795) (lf 4228128795)) (node (lf 125908377182403) (lf 8265123246295321624660) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101206689) (lf 990873291277369356) (lf 15101206689) (lf 15101206689)) (node (lf 3522875) (lf 8191147086930162090010) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3375485) (lf 8560081973902582349860) (lf 1335443)) (node (lf 15637749925) (lf 8264979113515059462196) (lf 15637749925) (lf 15637749925)) (node (lf 15101206729) (lf 1022418279878557708) (lf 15101206729) (lf 15101206729)) (node (lf 7584194661) (lf 5682272792713718054926) (lf 7584194661) (lf 7584194661))) (node (node (lf 94567463469188) (lf 123154228576310) (lf 990910678028714046) (lf 94567463469188)) (node (lf 1466419) (lf 1008922871206674486) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 1022424877887946778) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566565) (lf 8191048004439824875540) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893719) (lf 1080981567373705302) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 9298167921729048674362) (lf 105015911276699) (lf 105015911276699)) (node (lf 139103053766869) (lf 15235514428) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227913) (lf 990879889018322966) (lf 3227913) (lf 3227913))) (node (node (lf 6375858199) (lf 981879282806997036) (lf 6375858199) (lf 6375858199)) (node (lf 8486466154191170060422) (lf 1080980466855444564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497435301) (lf 7010456379322219577356) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457357) (lf 8191210137324945391642) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 810742499852582956) (lf 6789194543922755797030) (lf 319495)) (node (lf 12550758563) (lf 8855392017465150701620) (lf 12550758563) (lf 12550758563)) (node (lf 6107586627) (lf 1022413881966198798) (lf 6107586627) (lf 6107586627)) (node (lf 1135039063399366828) (lf 6789095451536813932558) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5436088337) (lf 981886982274367546) (lf 5436088337) (lf 5436088337)) (node (lf 33538661834773) (lf 1135026961187029046) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571222) (lf 1022425977802244128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 7674584206371291693076) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139161) (lf 1135026961187028997) (lf 14564139161) (lf 14564139161)) (node (lf 8389107757) (lf 1135023662652096588) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 1022435875957178438) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 120956345876502) (lf 3359007) (lf 3359007))) (node (node (lf 11476967587) (lf 963864884029259820) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 9298185951520720978006) (lf 14027399365) (lf 14027399365)) (node (lf 1108013067185963174) (lf 990879888347234316) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3359067) (lf 990882088712699936) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384583) (lf 1080958477495304236) (lf 990910677089189936) (lf 1384583)) (node (lf 8707655931444491223180) (lf 8855446060660679245876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 1022413882368851988) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085497268139327664) (lf 8191075022739054264334) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10134659219) (lf 126452763508812) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 954865381221695546) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584074776) (lf 1022439172210409508) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 936830091722719252) (lf 2072701) (lf 2072701))) (node (node (lf 2214813709) (lf 1135030260460388448) (lf 2214813709) (lf 2214813709)) (node (lf 1450145) (lf 1135030259721961548) (lf 1450145) (lf 1450145)) (node (lf 15101321437) (lf 5534662810227242549260) (lf 15101321437) (lf 15101321437)) (node (lf 3260721) (lf 6789122479731647971354) (lf 3260721) (lf 3260721))) (node (node (lf 125906229502117) (lf 8855401020266358947884) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921925) (lf 9298194960918998990938) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487591464) (lf 7674638245168773726220) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424613) (lf 7231952427191074488352) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3473779) (lf 8191291205416773091360) (lf 548875)) (node (lf 3288670245) (lf 9298239971626505338924) (lf 3288670245) (lf 3288670245)) (node (lf 122059750949006) (lf 9298240003512342544486) (lf 122059750949006) (lf 122059750949006)) (node (lf 13355938164704931299370) (lf 8560226075896518934540) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13624270987) (lf 1135006071070359604) (lf 972885277557686332) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 1080966172666970166) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8117540287063797563540) (lf 1022435872735952918) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056419) (lf 6789077440436839301140) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 1135023663256404052) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 963872582892437562) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 1022425979412856888) (lf 122610379350171) (lf 122610379350171)) (node (lf 16913400032) (lf 7969687076654419230742) (lf 16913400032) (lf 16913400032))) (node (node (lf 6375612439) (lf 138547391594616) (lf 6375612439) (lf 6375612439)) (node (lf 1026937276495052932) (lf 9298140914424935563348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876195) (lf 5903633720499123699724) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 990893083426488346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3473789) (lf 7674674287159932289060) (lf 1089541)) (node (lf 8560118009301034123428) (lf 954862082686812212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174948497) (lf 1022425976460066828) (lf 16174948497) (lf 16174948497)) (node (lf 8389501029) (lf 6789077437138304417806) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956875) (lf 126450682740741) (lf 8560262135479863541828) (lf 9731956875)) (node (lf 3959873587) (lf 1135023662652096566) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 124809334964250) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 6789122476433113088020) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825475609) (lf 1135024762768031830) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998013082) (lf 8855473085556978401338) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138553499295962) (lf 1022431477373730878) (lf 138553499295962) (lf 138553499295962)) (node (lf 3195149) (lf 6789140491931134230550) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613844508686) (lf 1080958476085542956) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 5973286983) (lf 8412697199984778100822) (lf 5973286983) (lf 5973286983)) (node (lf 9003056068993060733092) (lf 990876589812301836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260753) (lf 7969930273233320935450) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1368199) (lf 954857687928700972) (lf 7674728331454972461094) (lf 1368199)) (node (lf 33538393350181) (lf 8265105214304626065460) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698586323) (lf 1022425976594284558) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 7674539167076483022862) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 1026922978548154426) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 123153356161078) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 138003474546720) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 7674638249566820237332) (lf 7986798647) (lf 7986798647))) (node (node (lf 745499) (lf 1026943869403299936) (lf 745499) (lf 745499)) (node (lf 4228341815) (lf 1035945568885194828) (lf 4228341815) (lf 4228341815)) (node (lf 14967070935) (lf 1022435876628267088) (lf 14967070935) (lf 14967070935)) (node (lf 3195173) (lf 7969849206241004863510) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 1080958476085723180) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 9298239994716249522262) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243941) (lf 738667308729532428) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490139) (lf 990883188224344096) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384581) (lf 1135001673023848492) (lf 936849882932019256) (lf 1384581)) (node (lf 11879669903) (lf 8855464075059188760628) (lf 11879669903) (lf 11879669903)) (node (lf 102762974708232082422267924) (lf 1022425976996937748) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 8191147080333092323342) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 8053686277) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 1026922976333365306) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441764505) (lf 1022425978204897318) (lf 119311441764505) (lf 119311441764505)) (node (lf 208915598770236) (lf 1044916484390223892) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 4093861901) (lf 1080989263820882020) (lf 4093861901) (lf 4093861901)) (node (lf 13356277955) (lf 1135032458745249868) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 639588116927201292) (lf 15101321425) (lf 15101321425)) (node (lf 3473717) (lf 7674566195271317061658) (lf 3473717) (lf 3473717))) (node (node (lf 8412526040113556504708) (lf 8486484153190006341676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124497688531386380) (lf 8486529217773582450784) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1080992019110461640) (lf 828739301277106188) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424615) (lf 855771894291857440) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1044956070567280672) (lf 1138821)) (node (lf 7046832169) (lf 981883680853508148) (lf 7046832169) (lf 7046832169)) (node (lf 62127843418185) (lf 1022398488668962828) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941675) (lf 1044956069225103372) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 5100716039) (lf 972891874627551292) (lf 1155085)) (node (lf 1450153) (lf 117653516156982) (lf 1450153) (lf 1450153)) (node (lf 9003002018649834291348) (lf 1044959918186889238) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1859763) (lf 8191029990041315360788) (lf 1859763) (lf 1859763))) (node (node (lf 83573018345606) (lf 1008923973201428566) (lf 83573018345606) (lf 83573018345606)) (node (lf 33539064487963) (lf 8486484160886587736122) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245001371) (lf 1022439173552586808) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 6493974572352735019030) (lf 3293443) (lf 3293443))) (node (node (lf 1812127759) (lf 8043591158634331406380) (lf 1812127759) (lf 1812127759)) (node (lf 12027736542807803314182) (lf 1008922872817385556) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 7231799293808627335180) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 936833390257602586) (lf 3162439) (lf 3162439)))) (node (node (node (lf 565253) (lf 3383707) (lf 936838887815741476) (lf 565253)) (node (lf 3959775243) (lf 1026919677798481972) (lf 3959775243) (lf 3959775243)) (node (lf 1728595) (lf 1022439170599796748) (lf 1728595) (lf 1728595)) (node (lf 8389500973) (lf 7305586271203111387150) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 131950455947318) (lf 999920077514719312) (lf 1140973581)) (node (lf 12148170899) (lf 1080981565829988406) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1044959918455324698) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 7969714097152671875092) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 1035947767908483077) (lf 10805780631) (lf 10805780631)) (node (lf 4094124085) (lf 9298239979323086733370) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 1022439173955239998) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 7674593214670058078230) (lf 3162391) (lf 3162391))) (node (node (lf 6509830161) (lf 7822257251347178405932) (lf 6509830161) (lf 6509830161)) (node (lf 7047028805) (lf 8412724221582542372950) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 6125039685380314759180) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473749) (lf 8560262112390119358490) (lf 3473749) (lf 3473749)))) (node (node (node (lf 335877) (lf 1008900880973791237) (lf 855780690384879664) (lf 335877)) (node (lf 90673421238059478307651596) (lf 8265123228703135580212) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134467) (lf 138003474399246) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 6493974567954688507918) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 1135009369605242938) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 125352379449398) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 1022413883442593828) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 7010591491709087449108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120409073868939) (lf 1080987063388209157) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819308721) (lf 1008926169741606988) (lf 12819308721) (lf 12819308721)) (node (lf 53332690018337) (lf 124809335472216) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 990900779739562006) (lf 3162407) (lf 3162407))) (node (node (lf 88253503491431971867082756) (lf 8043735273822407524396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 1008926171352268890) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243881) (lf 7969732107153134878732) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408225) (lf 7231916398394055458848) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646737) (lf 954862085975212084) (lf 8191210153817619808312) (lf 1646737)) (node (lf 11476983951) (lf 1035926878395613236) (lf 11476983951) (lf 11476983951)) (node (lf 121510330785989) (lf 124809334915092) (lf 121510330785989) (lf 121510330785989)) (node (lf 811059) (lf 8560117990604973473806) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 138546787221511) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1135009369000869946) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8265118743802991411352) (lf 1022418282294476848) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16980484317) (lf 7969930269934786052116) (lf 16980484317) (lf 16980484317))) (node (node (lf 4093812749) (lf 1135032459349426276) (lf 4093812749) (lf 4093812749)) (node (lf 8338874188302428700867) (lf 131949449314380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 5682263784414951669772) (lf 15101305049) (lf 15101305049)) (node (lf 3227961) (lf 8560009910810986151962) (lf 3227961) (lf 3227961))) (node (node (lf 56628540153895) (lf 8412724198492798189612) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966989003) (lf 8855473106447699329120) (lf 14966989003) (lf 14966989003)) (node (lf 1080992019110232232) (lf 882782497342455820) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3391851) (lf 120957016965152) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 7010555471708161441828) (lf 1204359)) (node (lf 12416524455) (lf 98964100005940) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192777) (lf 1022407284762116108) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056363) (lf 666610814203101198) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017446539126980612) (lf 117656670355510) (lf 999917870841004092) (lf 81000834017446539126980612)) (node (lf 132503030833321) (lf 131948912148534) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 1022413882771505178) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 693635710502256660) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 1035945568885194757) (lf 1253401) (lf 1253401)) (node (lf 11584834534455803985946) (lf 8412724206189379584058) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9224362949183415074970) (lf 124807857881148) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 7231844335302459260950) (lf 3514795) (lf 3514795))) (node (node (lf 6375563279) (lf 9297969755648862617644) (lf 6375563279) (lf 6375563279)) (node (lf 14430036163) (lf 1026937271326900308) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076771388835266596) (lf 5903651734897633214476) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 1044919782925107226) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1613957) (lf 3506559) (lf 8560145024297365651492) (lf 1613957)) (node (lf 11611234443) (lf 7896161325630509187124) (lf 11611234443) (lf 11611234443)) (node (lf 5704933395) (lf 1022401787338113038) (lf 5704933395) (lf 5704933395)) (node (lf 16175177901) (lf 8191029986742780477454) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 138546787041287) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1026940568519524406) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 1022418281220735008) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 6493992585651732906004) (lf 2023543) (lf 2023543))) (node (node (lf 12416393365) (lf 1080983764853276679) (lf 12416393365) (lf 12416393365)) (node (lf 8389107771) (lf 1026937269984591948) (lf 8389107771) (lf 8389107771)) (node (lf 6510338135) (lf 1022435875822960708) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 990893083158052886) (lf 3391773) (lf 3391773))) (node (node (lf 123156108083344) (lf 8855274919476792344620) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490512069) (lf 9298167937122211463254) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 7010483400919983849484) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178841) (lf 6493992592248802672672) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598033) (lf 1026915279751708679) (lf 999895880608219184) (lf 598033)) (node (lf 97318390243469) (lf 981883682867068980) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1022401787740766228) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 7231844330904412749838) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674638256168252850316) (lf 119855827861580) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322458773) (lf 1135033558256894006) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769417) (lf 1022424878559035428) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496542763149099064) (lf 990893083023835156) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 119859250946186) (lf 123154362990688) (lf 119859250946186) (lf 119859250946186)) (node (lf 1564833) (lf 1026943867054456908) (lf 1564833) (lf 1564833)) (node (lf 1585320401457315872) (lf 124809469722718) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440941) (lf 8191327228716233981974) (lf 3440941) (lf 3440941))) (node (node (lf 99517413499043) (lf 954857687056285740) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794251) (lf 1026940569861783642) (lf 1794251) (lf 1794251)) (node (lf 66527500738633) (lf 747674507984289804) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 8191147090228696973344) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793767374980) (lf 1026919680013271092) (lf 990910677626060856) (lf 7379454317793767374980)) (node (lf 96768433111182) (lf 1135006070466347060) (lf 96768433111182) (lf 96768433111182)) (node (lf 134705007239381) (lf 1022405086409916438) (lf 134705007239381) (lf 134705007239381)) (node (lf 2056437) (lf 7674701296663068655630) (lf 2056437) (lf 2056437))) (node (node (lf 5704687637) (lf 1026937272199315540) (lf 5704687637) (lf 5704687637)) (node (lf 1515577) (lf 8486457139288823463994) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1022431476434206768) (lf 1794139) (lf 1794139)) (node (lf 210014640652350) (lf 8560289130689348747284) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1279055281267048460) (lf 126451891093511) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 97926090784102505085681668) (lf 8412679184486756958292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101304993) (lf 666609714691473420) (lf 15101304993) (lf 15101304993)) (node (lf 3391803) (lf 7010555466210603302938) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120682653817520134) (lf 9298167914032467279916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966988943) (lf 1135030259722158176) (lf 14966988943) (lf 14966988943)) (node (lf 893003) (lf 999876089398919180) (lf 893003) (lf 893003)) (node (lf 3375473) (lf 7305766425083811184672) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 8191237162221244547104) (lf 548869)) (node (lf 3288670247) (lf 1035922480349102124) (lf 3288670247) (lf 3288670247)) (node (lf 122059750981830) (lf 9298240002412830916708) (lf 122059750981830) (lf 122059750981830)) (node (lf 811083) (lf 8191237151226128269324) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 98964972961844) (lf 999903577189630012) (lf 13624254603)) (node (lf 62125695672337) (lf 1008908577555300406) (lf 62125695672337) (lf 62125695672337)) (node (lf 134705007206549) (lf 1022424877619511318) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023651) (lf 999920073085534222) (lf 2023651) (lf 2023651))) (node (node (lf 954846693886673028) (lf 116557159006292) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511308765289750265880) (lf 8265105217603160948794) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12765570287405265141786) (lf 124806918275128) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2072817) (lf 7010456384819777716246) (lf 2072817) (lf 2072817))) (node (node (lf 6375612443) (lf 1135039056419192944) (lf 6375612443) (lf 6375612443)) (node (lf 954873085387358340) (lf 8412697198885266473044) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8302034753247350751392) (lf 8191020978444014092300) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244349) (lf 828746997858500634) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1597587) (lf 3391869) (lf 828752495416639524) (lf 1597587)) (node (lf 12416589993) (lf 8855274923874838855732) (lf 12416589993) (lf 12416589993)) (node (lf 16174948553) (lf 124803965485068) (lf 16174948553) (lf 16174948553)) (node (lf 8389533805) (lf 5903633721598635327502) (lf 8389533805) (lf 8389533805))) (node (node (lf 94567664820356) (lf 123151745204231) (lf 999920076306759742) (lf 94567664820356)) (node (lf 3691421747) (lf 1026937269984591926) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 1022425977399590938) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566549) (lf 8559982885914686996500) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797333) (lf 117655797940229) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 8855464078357723643962) (lf 105015911211163) (lf 105015911211163)) (node (lf 139103322218709) (lf 16846127164) (lf 139103322218709) (lf 139103322218709)) (node (lf 3260681) (lf 8191075027137100775446) (lf 3260681) (lf 3260681))) (node (node (lf 6375858191) (lf 1008900880973873196) (lf 6375858191) (lf 6375858191)) (node (lf 1646665) (lf 9298239993616737894484) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 7231817308207136849932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178833) (lf 8560145018799807512602) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 94566925910060) (lf 8560081975002093977638) (lf 581639)) (node (lf 12550758539) (lf 954862085102796852) (lf 12550758539) (lf 12550758539)) (node (lf 6107586579) (lf 1022418280012775438) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 693632411967373326) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436219409) (lf 1008908577555300357) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 1026943867054456886) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076770979996205891734) (lf 1022431475360464928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974951) (lf 747678906030800916) (lf 974951) (lf 974951))) (node (node (lf 7969822190145161576596) (lf 1135026961791287386) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11658900734477227950124) (lf 981902372551442508) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 123710025195735) (lf 124809335324742) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490079) (lf 999881586957058070) (lf 3490079) (lf 3490079))) (node (node (lf 12013838499) (lf 981879282807177260) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 8855473100950141190230) (lf 14564270277) (lf 14564270277)) (node (lf 1044962122311188646) (lf 8191075021639542636556) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3391835) (lf 8191093047033168429088) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646727) (lf 1080958476085460999) (lf 1044956071641022512) (lf 1646727)) (node (lf 1062946280693907596) (lf 1008905280631341108) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623812) (lf 1022418280415428628) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974965) (lf 8560009904213916385294) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 131948912148485) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 963872580610654266) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103972048137830297449857048) (lf 1044959919126413348) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 208915598835820) (lf 972858889278554132) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 4093911067) (lf 1035953265466703877) (lf 4093911067) (lf 4093911067)) (node (lf 104465954111648) (lf 1035953265466703948) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025212065) (lf 5682236762817187397644) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309873) (lf 720660606801412122) (lf 3309873) (lf 3309873))) (node (node (lf 6641602578041397330052) (lf 963864886311043116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388872717) (lf 1080983765390327898) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 7969786150348663422988) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457381) (lf 7969822190140798730272) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3506547) (lf 990910676015448096) (lf 286739)) (node (lf 3825541157) (lf 1135001672419835948) (lf 3825541157) (lf 3825541157)) (node (lf 122059348295822) (lf 1135033558257041510) (lf 122059348295822) (lf 122059348295822)) (node (lf 1941731) (lf 990910674673270796) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 102263507337270) (lf 120959432949820) (lf 11476885643)) (node (lf 11879686313) (lf 102262634922038) (lf 11879686313) (lf 11879686313)) (node (lf 9003002018649834406036) (lf 124809334931478) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056403) (lf 675621311992741908) (lf 2056403) (lf 2056403))) (node (node (lf 5838921751) (lf 1135023662652096519) (lf 5838921751) (lf 5838921751)) (node (lf 101716906541208) (lf 9298122885732774887482) (lf 101716906541208) (lf 101716906541208)) (node (lf 121510733439131) (lf 1022431476971077688) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 990876590483390486) (lf 3162371) (lf 3162371))) (node (node (lf 4228128783) (lf 138546787581959) (lf 4228128783) (lf 4228128783)) (node (lf 1026937276696404100) (lf 8412724220483030745172) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892579) (lf 6124994649384040972300) (lf 1892579) (lf 1892579)) (node (lf 3178821) (lf 8191183115727181119514) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106501) (lf 3506557) (lf 8560118002699601379364) (lf 106501)) (node (lf 1400875) (lf 963869282075770932) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 1022431474018287628) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315693645) (lf 675618013457858574) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187983) (lf 126452763508790) (lf 990910678565584966) (lf 1187983)) (node (lf 3959840787) (lf 981902372551442486) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881943) (lf 138003474497562) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 720657308266528788) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972959257) (lf 1008926172224684122) (lf 5972959257) (lf 5972959257)) (node (lf 1126002723126591642) (lf 1035930176930496570) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138553297944788) (lf 972881979761164350) (lf 138553297944788) (lf 138553297944788)) (node (lf 3244301) (lf 8191093041535610290198) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 94566053494828) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 8855419057754612645974) (lf 7047028807) (lf 7047028807)) (node (lf 9003074083391570215076) (lf 8191048000041778364428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342675) (lf 990906277566218266) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1630343) (lf 963864887183458348) (lf 828759092486406192) (lf 1630343)) (node (lf 26941055082509) (lf 8855401024664405458996) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1022431474152505358) (lf 14295916739) (lf 14295916739)) (node (lf 62129454063665) (lf 7969687072256372719630) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 1080966174076698682) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 1135030259721961526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348821) (lf 1022439171941974048) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 7969786154746709934100) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 1035951066443415557) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 1080981565829988428) (lf 516155) (lf 516155)) (node (lf 123160269373654) (lf 124809335406672) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227941) (lf 990896381692985366) (lf 3227941) (lf 3227941))) (node (node (lf 55528357404707) (lf 94566053675052) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638143177) (lf 1135024762164019286) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 7010501415318493364236) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539291) (lf 6789194540624220913696) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646725) (lf 98964972421172) (lf 972878680487854136) (lf 1646725)) (node (lf 11879637135) (lf 1026919679140855860) (lf 11879637135) (lf 11879637135)) (node (lf 12544308434414017740820) (lf 1022431474555158548) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 7010591488410552565774) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 8926462028) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1035930175722324026) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 1022431475763118118) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436585663037500) (lf 7674701299961603538964) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2214764557) (lf 125352379449349) (lf 2214764557) (lf 2214764557)) (node (lf 13624713411) (lf 1080990361923141708) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 7010402336126691033100) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522869) (lf 7969714100451206758426) (lf 3522869) (lf 3522869))) (node (node (lf 8412526040113757855876) (lf 8855419034664868462636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124496039062568972) (lf 8855464099248444571744) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080992019110461608) (lf 7231952416195958210572) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457383) (lf 882793492458733600) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 8560289137286418513952) (lf 1204357)) (node (lf 7046897705) (lf 1008905279020384308) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192781) (lf 1022399588180606988) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859787) (lf 8560289126291302236172) (lf 1859787) (lf 1859787))) (node (node (lf 5167521805) (lf 116553870131205) (lf 120960238354492) (lf 5167521805)) (node (lf 1450129) (lf 119852807847990) (lf 1450129) (lf 1450129)) (node (lf 1761367) (lf 1022405086678351898) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 5903651739295679725588) (lf 1728691) (lf 1728691))) (node (node (lf 963853893275631750) (lf 1008923973335646294) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064422427) (lf 8855419042361449857082) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675210) (lf 1044959920468590648) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 6789122477532624715798) (lf 3326211) (lf 3326211))) (node (node (lf 4228079639) (lf 8264952087519248678956) (lf 4228079639) (lf 4228079639)) (node (lf 98531217821732469624815622) (lf 9298167936022699835476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 7969669056758351577100) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 972862187813437466) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 3408255) (lf 972867685371576356) (lf 1155205)) (node (lf 1417387) (lf 1080962874132234292) (lf 1417387) (lf 1417387)) (node (lf 5839167571) (lf 1044959917515800588) (lf 5839167571) (lf 5839167571)) (node (lf 7315497005) (lf 7674521152677973508110) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 8926462006) (lf 1044956073788506192) (lf 2214731791)) (node (lf 12550824099) (lf 117655797940278) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 1022407286104293408) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547861) (lf 990879888884105236) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393367) (lf 1035947769988956250) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 1135009369001230394) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338139) (lf 1044959920871243838) (lf 6510338139) (lf 6510338139)) (node (lf 3277079) (lf 8191102048734865047574) (lf 3277079) (lf 3277079))) (node (node (lf 6509830169) (lf 7896044227642150830124) (lf 6509830169) (lf 6509830169)) (node (lf 5973352521) (lf 8486511197877514797142) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 6493974566855176880140) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490133) (lf 999920073890840602) (lf 3490133) (lf 3490133)))) (node (node (node (lf 598021) (lf 1008900883457245228) (lf 882802288551755824) (lf 598021)) (node (lf 90673421238057828838834188) (lf 8412697181293080428596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 1022439170734014478) (lf 14430134419) (lf 14430134419)) (node (lf 16175177961) (lf 6789122473134578204686) (lf 16175177961) (lf 16175177961))) (node (node (lf 11879587985) (lf 117656670355532) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 1135032458745249846) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 1022418281489170468) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 7231952420594004721684) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102264984453258) (lf 1080987064797626464) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819308705) (lf 1026940568519524428) (lf 12819308705) (lf 12819308705)) (node (lf 53332689952801) (lf 1022439175700070488) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 8191246163922941165590) (lf 3309863) (lf 3309863))) (node (node (lf 88255274378863047984037892) (lf 8265096202707324796972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167996939) (lf 9298167939321234718810) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642341) (lf 990882087370522636) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440993) (lf 7674638256163890004000) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384601) (lf 963869285229969460) (lf 990899682509619256) (lf 1384601)) (node (lf 12819193999) (lf 9298194940028278063156) (lf 12819193999) (lf 12819193999)) (node (lf 121510330785941) (lf 138003474448404) (lf 121510330785941) (lf 121510330785941)) (node (lf 679987) (lf 855761998687207438) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 963886877416013908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 8043735281518988918842) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905638552) (lf 124806381404208) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1139548161054703836) (lf 8191291198819703324692) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1279039888104259596) (lf 1080990361923141637) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 1613893) (lf 1135039055815114828) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 5903624713299868942348) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277113) (lf 738675005310926874) (lf 3277113) (lf 3277113))) (node (node (lf 56628540137507) (lf 8486511174787770613804) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027415695) (lf 9298194964217533874272) (lf 14027415695) (lf 14027415695)) (node (lf 1080992018976014504) (lf 936825693676208140) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3457387) (lf 999887084515196960) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 7969786163542802956324) (lf 1204363)) (node (lf 15637749927) (lf 1135006070465806388) (lf 15637749927) (lf 15637749927)) (node (lf 12396644407632368042000) (lf 1022408384273760268) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1663147) (lf 7010429358823966933006) (lf 1663147) (lf 1663147))) (node (node (lf 95117487743115) (lf 119852807667717) (lf 122060555403324) (lf 95117487743115)) (node (lf 11879686289) (lf 8053686326) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 1022418280818081818) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 7010456383720266088468) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910037) (lf 1035945570965700694) (lf 1677910037) (lf 1677910037)) (node (lf 11584825526706189451290) (lf 8486511182484352008250) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956382669815962) (lf 124808529051708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 7305631311597431685142) (lf 3383707) (lf 3383707))) (node (node (lf 6375858203) (lf 837764092583657516) (lf 6375858203) (lf 6375858203)) (node (lf 15503777987) (lf 9298185950421209350228) (lf 15503777987) (lf 15503777987)) (node (lf 130307766132901) (lf 6493947545257412608012) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342663) (lf 7674701303260138422298) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3539327) (lf 8191291207615796346916) (lf 1105927)) (node (lf 1400995) (lf 8043735278220454035508) (lf 1400995) (lf 1400995)) (node (lf 6107619411) (lf 1022405085873045518) (lf 6107619411) (lf 6107619411)) (node (lf 16980484325) (lf 8559964868217642598414) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 102263507484730) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286643) (lf 1035947767908483126) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804653068439) (lf 124805307662368) (lf 135804653068439) (lf 135804653068439)) (node (lf 991351) (lf 6789140490831622602772) (lf 991351) (lf 991351))) (node (node (lf 14563877013) (lf 1080983766396960858) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 1035944469373550668) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 124809335308356) (lf 794719) (lf 794719)) (node (lf 3473693) (lf 8191183113528157863958) (lf 3473693) (lf 3473693))) (node (node (lf 2617548835) (lf 837764096744439852) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 8486529212276024311894) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 7305631306099873546252) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277145) (lf 6789140497428692369440) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605869320014184452) (lf 1035922479140667397) (lf 8191210149419573297200) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 9298140896832749518900) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 1022405086275698708) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175145137) (lf 7674566188674247294990) (lf 16175145137) (lf 16175145137))) (node (node (lf 1543675923) (lf 123154228576332) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 131949449314358) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769369) (lf 1022431475628900388) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072827) (lf 8191183112428646236180) (lf 2072827) (lf 2072827))) (node (node (lf 981886983751221386) (lf 1135030259721961477) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416589985) (lf 1035951066443415628) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401457250336) (lf 127558584336488) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457325) (lf 999920073622405142) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565667) (lf 9298113870836938735660) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663115) (lf 9298185953719744233562) (lf 1663115) (lf 1663115)) (node (lf 66527500738601) (lf 7969741114352389636108) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539297) (lf 8560081971703559094304) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006739467) (lf 1035926877187244037) (lf 882809985133166652) (lf 1006739467)) (node (lf 104465417191566) (lf 102259682132022) (lf 104465417191566) (lf 104465417191566)) (node (lf 121510599237781) (lf 1022408384944848918) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007267) (lf 7969849201842958352398) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840614172431630340) (lf 1035944469373550597) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 8855392020763685584954) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224275530) (lf 1022435874480783408) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 210014640521278) (lf 5903651740395191353366) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1279055281669701644) (lf 1135033558256893957) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 97926681079912863791333380) (lf 8486466160781729382484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272273) (lf 7010429357724455305228) (lf 15101272273) (lf 15101272273)) (node (lf 3440955) (lf 7674638252865355120666) (lf 3440955) (lf 3440955))) (node (node (lf 15503515811) (lf 8855464070661142249516) (lf 15503515811) (lf 15503515811)) (node (lf 14966939847) (lf 8855473108646722584676) (lf 14966939847) (lf 14966939847)) (node (lf 892971) (lf 1044912086343712780) (lf 892971) (lf 892971)) (node (lf 3408241) (lf 7969849211738563002400) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p34195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7416284cb09e204528d4d1a921ad46be1ef83db005546a62a28a51069214cc371888b110e150c29f8a5d14ce0f740aa912502a6114c52391890a2e148c53e8a390d4e18cc8d48a75235b1b9c8d5d15f234d46a61d186d10b9209e420751a78d8e192c37e45b98b1616e286bc6e30a66150c2a28a5d21ae29428d2c58f07461b442e451a3843e08642d447f38e3e1fcc30651a18136380a3e6c71d0f99467e41487c6a33b0f8c8cc519b8122054c8ccc3e10055445688a87c6a32f009c0ac51958c86098a8c9c70914f946462e685b6a2e345c441c518b8cde1bea8c4c5910b2600aa8c3c82d0f4b20143d2516f90661fb68b786fa8e370d4c3f68a750482163c32486e303e246248c38329054a1a2c50e86cb06a21bf441988390e3e1c6c3fe87730ca60bec2e5918aa31b46348c7c35114394636324916f0df9461e3248285143a0d443718329143a1b2c19681490d2e1a2c15281f10dfa20e441e871b0e3a1dcc3a382fb05ea04348c382fd06ce06bc13f80a9021e06b452885330995462e8c385c2a31318a451c51878746043c52851858ca6209c41487fea307433c3fe518187aa45fe41b87190f8e20cc38f88250dce19a427f517d8c921bf23f6c3530d8e16c432481f11116221c86c82a50d161a5434b90d503920ae403b807b0436287408a824104fe0d44058802b0fda1c6c41c86fc8fdb0f6c2c587730fda0bec2db85b9021e17341c88a5114de0dd426584c7070a152c27d517b8b1a1ac431f85a8a2f3090413f51778b1a19048a45175869a28728afd15f106545ce1a2899aa2e3206c3f6516f8d9628728b6c139022945ae31386e6a2d31524533516788a6145a8b2c8250dcd458e3e288350f4145863e2915f906a2092183c30700be45763bb87278ff61c9a174c03b0432070c0f542df85be1a0c174515b88a614628acc0eb01d21a628abc2b1065141be04382430c410b16345869709810afe15f82c3058a41ba15fcee7057e3b6a254c4a9095a1a628aac039027a01f28a9c1c303d2079c35c82e2a2a3070c0f4514f867643028a6c58d0b220e228a5c21b0432098a8a4c6e30476188289fc04d227d3f1e07381049f8b3f1c2868fc4a28f084c182514582ae056419391438a2a18828a0c0e7027a041289fc20100520e9225bc4bb096e1a6289ec04f078601f289dc44d02b13f4e1ac83611fa5028601b80a08e9b208c3a65137809a44da89cc219009a070c10051378402006403e4001801a0024000805f07261c843cac8210f291bbe38f88250ddd44d63bd87830e3e1c7441287cd0a02140c33485fd0ddd44ce18f86770a0944c611d826904c60cbc04180d301451e8e0e9833f0f4544be36583510e0544b635386c9086e44ae89586ef104a1c7c3bd88070632182433c512b8bf617fc33c83192253202c40d877ea24f03940845125889a148487cc6e10a9243e2891c34f220a448686e87028f470dec355809b0b1216743f2871b0eba1e8c5e3860b07dd447e41a877aa23b0ab436583212237437437e5119a1fe156a88bc8350fa5445638c8836a2271a5c28f50bda17a147a888c39d0055420683f8df307ce4202887c6e304760cb2886c77d0f061c6438e88370f9a1bec3018502978f18dc5e3510b8c86099a87bc5890d5a18c487b510985620b9a2d3c58d0b4d441e37090d6a20b0d3c0a59103867208c418e510182a20c8287fd0cf0fa525e64bc8c0aa1fb043c0d550fb8dc2114c2a690f987ba145a87ac6e108a615341ee851ea1e71aa431a83410dd143c637f87010cce17e437450eb8a7e052c860d0c10e3e209437586670cd61bfc871c31b21bb20dc864c8290ef943063bd8833063619c437f4bc78136095a4bcd0eb181a25e434f8bff0c7e1a845d0869b0dbe154437b852521922f824bcd0f121822cb48758c0d0dbe1afc29f89790dfe2f1c53982b10d6a437430a864306520cbc5b78a0521c605245f08155014a06c404d90f506ba371286ec8330e3e1f4c8758c0d0dbe14fc37b90f321b92f1e29f86bf0dfe20cc38f881521d630345e386db05fe2b625e3c8330e3e1f8436f84cd09ae13545d08bc70d66112c87986f70916188c31f864306ee2ffc502858921ef074c2ce50f38a4a43d40a68be0a18343cc29f86bf069e1bfc41b87190efa052c860831aa1e7052c29f86bf069e1bfc8758c0d21ea43cc19a8a72a1eb20dc38c87c710661c7c3e981b10aba135c5d0852516de437c5f050f38d6a1b7c37b864306722812875c6bf0a7e43ac412871f10661bfc878c35115b143ae34e86e70dd6188c316863517fe2814875833d165943b61e485f4a1d71b8c11d90ed21d60cba876c23b21da0c941a18a730d720794877c26306aa0b82876c6e3065243ae158834314e543a63e287c70e3e1c64412883721cf1b9c2fc86faa1cb0bfc36d50e38a7e1afc1a486ff106e1c643e3877d06a62cb40a885030a02182c33b8320a19343245fa50e186a6436286fc3d50a0543765d084d721b706c42ae50d98dc6090419450c9a1922dba86bc3dd08a6147a3fac60d106e20a43fa50d5856e0802869c43909fd43460a8831ca19f20d441950cd8d661bda864c53707aa432441b87190f8e432e0a68502a1932b64863c6cb06a21bfa862c51d0d2e0cba861c09b02f543061568ad8a17f147485ec45908b600aa2f7c5250a2d17b62f6807b0bdd) (ReplayFast.packedGroup 6 0x1b8c195432d8dc60cb2197c6e3065d16ae2c685aa8b5f16342d746f78dbe1bda901c63d2405462e370918aa29b00f48a652258c662a72387c70f002502360468620a44714340ad5221874a16441b98698a43f186412382450d32487622a84570055486e32585b6a4330124026827ca42f14fc90ac54317ad484e2c9861903d60992908c44b09213dae0b1816f1b593c7677d816f1c25397672e8f1d032a3daa907cf711e4a06547314827803600740ac477ba19e1f8238dc71b104d1d6e3ad877aa41b1a9431686e88ebf20143af520b82d2325a904c43f0a821402903d0890b2e41fa902c5410df5368e3f38dbb02d23d9a3f3c16302de368a377c6ef0ef51db616787e7100a1db2901c03700764806149823704c944a68948678a3ff081467951fd807200f424884cd0ab5458e8b183e8a3f720143f351f98c9616d2392c8130e4a017a8f0c42323c2017a8f5c05f23d607528fbc7e5103620aa39ac8210e69202641488090cf11cce41187328e631d9c3e88730a3eb1dd43b14431886201f23b9c81b0ee547ce356880b9036202c33c472d90461cb28f8c0d900f947be1bb8466a3db1ec423551eb8e9a1c8a8f4c4e70e4f017c39387bea3c31c9440987aa8e9f204c3a751df819e01f20aec14500f9056e0ae801f02b5463e149827ea2cf434c35385fd0dcd1e1618e87850a0d12561ee9166891b12343408494a31b462c28e862108b6116411e8239005545d60d8855ea2df0dcc1b6848a8f0b1e143c687cea2d30d3483a51178abe1f1688b87c4943b1b3c50e5133846208cc0ea47bb90361eea2f7c44d0bdd43460a7913290671e343c247ef900a1fba3fbc2ad0fdb0d2c18c4611899228a43088a5d0fda29e431e863b133629f419d8231231e209441a877b069e43423f6ca39231a20cc41a882522d229bc2c4883b100a1fdc324861114ba1324514862307aa1834118899b0c861fb28b4c4c9145218fc3f6d18f14f91df68ba8a288c23132451486230c2618448ef863f0c76190c37a86f114de29e451c899b0c9208c48b4844d0bde1474299814922de20d43e991250fda299c41b84170ab620a41a784cd0efa0c84245831d0cd60ddc8f05169a3be190c4cd863b14f2192431f8a6f14721bd431186130c22291c1bd86ab22d21c24533841723c220d441987ed0a6614ec28b91e788a629428f0c5890fc21e842ce825307e145a65378a39148e0dec3098611110e423c1c6838f08b20f1428b9169212d477e2648a290c46184c308860f14fa463c41688050fce47844cd86410c7a29bc53c870d14721624352864923be294422985470a2e1484523837b0b32172c2e68a750da20e8c2e151e1899228a48c78825106a47828f2c6fd23c719c418c51e18ef613248828a28a3bf209441a883323bb1b242a286faa387447c412518f8c461b9c37686a5067629bc320899a911310fc29a84fe8fb74624310471b90521f52264c7db238629f4120835309920d144cd82910c7a09ec38d8a78899313248e18a7d0fb6188c37688250e3f1c7c419918f1111476e363864b0df5462e30b86930a39287608782fa8fb7473c51c82410dc60d4c1948695143a0d443ed5143a0be462a3edd1c314fa09043ed84c90dc641d48bf914314b9470e12087db0dc6221c1a9832d06520ae450e870714f21c6c8e18643050609ec51c899b019a022404d80a702b20d442868e00a3871b8c120835306521a0c3838a790c92287436587db09921bdc2b286fb14ce06c48e151d9882e157a8ebc09b06f60fba8b4c41722d1431637190bf065e431415b82b923394756393805ea17f1b8c30f8245048e42fa3bac8130ee91de63e88778a3a710fc25151cb89d2472a8e2c5bf0be51d6e38f875aa2cb19248b251b98c921bea8dbc7f70c1946661ee8620a3271b8c34b82b70572466428f47dba3261f6c264918f210d46d622c802a8fb7464c8e28a5d0fb61324371888b110e1c2c3848a7914fa19243138345133608ec88783290d2e0adc3f6919b1066145c38f85212371464e3ed9193238a29743ed870b236e29e441986270e3e209489291b4a3a31a9c52347198e32209a8e2c14d238945fe1ea863322fd473e371824106a60cb28e6c2410c41459682f91652315472e22584c4a3931a0c34b848ea38b1f6c26491c514fa417c3858a792316189c32491658f8a1bec38f866722c9471e41a87c4a317140c28086032315471638487db94ce06c43ed84c9231e1c1c53c86490e02470e419871f0fa6157c8e0c4171471444e371815507c6444c8dfc6e3048e055419751bd80ea01e40de51b786921324444d07514391f6e8c787db14ce1324444888506b60d741ac8a1d20ea20cc38f87d303623f748db8fe88fb71f6c8ddc6e304820cb28dcc825236b46c452350758d961bfa82fc833106e1c7c38c88250f8e46d23edca7d06a6463c82f471d8e3a1f6a82fca67036205242648889110a400c1b28363210e417c83a8345133608ec8db87d30e3e1d140d680a904fd46de109855f0aba031c1db813122bb017c8ae8308a36b140c28085fd0cd21b9a8d9c0a9035946c635386e6a35303b408d50d78d66123a27bc2fd050a0d9a279c4f300f213da227c44f08a200aa264c2410dc646a486b83288987132434484c2a1af1a5c2a28a5105720adc34585331116221c86b85430a7e297453381550056)) (q (ReplayFast.packedGroup 6 0x459a861d28b0a924aac5708acb25164ac45548adf0d7e149422686e10a6606c41ee854d0a3a2ad40a484d50aba1f543e9873d219e476c37f897906920d3c2c78a8d0482455c3108a1b0c862a744d6833f21854ac6565928b0a662b7c26b92b121b54ace21b8466a5631a8435f85330fae1f4c86786fb0dfe18041a4834f151a09042a69157156a286c21b82c2a55f1b2426786ff21fe1572406c34f10194ab611d8328a55317fc190529185621a6238dc71b0ab94a2e56092a925162b049558ae10d664a4455442c38f661f94405846b05861b6a955c6e50e194a2e560928b25532b7c299854b156a10fc946870915c14a9e3e6883d0dfd4a3635f869d21d14a2e299854f158222d65658a9d0e1a1b7c9458aa908960f5445a88b10362053428187cd238e20f43e991db0aba25e4266858f0da20e8c34c85c30b924a34263528b87aa20a43e6883d23b625e436883a30b86172c56f86a109ae4a2a952c62d0d4a1b9a948cadf159614cc21c9290a54708ec8ab52a1848e113a94fc08501414a762608573080d4a6e0ee8262a5331afc21c86a110521f243e6880b107a0a9437f929786920d3c86c8a8ca52b10e48b352938e8205ea948c4d70f89454e3689152a51f439c2ae52818746170a8a9c3dd0b1e114c1d19153098149ee1b88386a1d343a427f85fd0c0649ea8b3c6a722ce43a427f883725014a3610f81c90dbe03bc8d7811500f201c42fb84330c7e102413a8620a5171afc36b8817102a207c8cf90cf0e3a140c37f9289830a1572943d0e9228705348a1528589aa15723c6c78d0f55439e3ea87d30e32433c8735283a19e13fc940c6030df549fe2e583910b8549f63e68500a4f71bec93cc8370e321b9a93bc0fd02f149d62e59273899a1b5a938c44d091549be8af86e8a4db1edc417526b8c8a1882934c6e923860c6a933c44b091502b612180ad04fd499608a84c6a4c701e4883839b09de44cc2615261a33e13fa92fc3430dd14976353922ca4b70df43c9805ea4b3134425052578d3e166292ac6d70f722052929c2fd05c11ebe3e687aea46718fc919518186f64602928c719102d493e076924d826e0452925c69f0b9e1b62924c22b0be9491e3f287c8a48b09fc140823f04011d9e3b38722a48704f40825239a472140a920d159020948fe3918767051548f62e790d18c5e43428c0d181105148ee0f282e0a473458437452378c6a1ba23e2c1b1029a1f128b3d19f0e32459a91ac37706f62b4c31f85a68e6b044439a8716a4671ac42d35225a44a1b9a918c0ed02ad48be14b829500f922261ea8888a18706c486147c58a021f142ae522d8c661b9a915c63323f248a68b086e6a44f0f742918516a437470c18e521381b206f2900c4ab09f147e621f91b787aa13fa8c6c2290be1460623387b30f91454e229851f0d32132c079916ca26703b408a51318d42135c36b511d829a437a875c7230ece0a32869c4c30982115c08a50d186f6166285ec4d50dad3f4e11485f4906b134436b482987aa434a411c6e123192086371913090371634909481987aa4342409c6e12179204601d9152901f189c8c0480d867a43aa403c34d223920162c5921a8fcf05c43f348038b1647e23fdc63d24011fa601991328fc70d8c7e945998b1216622dac58b0b69075e01981d683b300cc0ec41d5806607521bfc03506fd0df601a837c870300d41c0409d805e0272088c043022103fe01880fe8157010405541fb808a07ea0fec04503f907e602281f883b700cc0ed4395808e0e521cbc047072d0e4e02383928733011c1cc45b78b1616da39ec8290e791f7641487e28e5320d439447b9906a1fa23d6c8350f711d1641a87448ecb1fec3b2479b8ff61eb23ccc7fb0f351c4e40987128f1b204c3cc476f8f1a1dba3a4c78d0e911d0e3c687428f6f1f743db47478fba1d1a3a0c7dd0e811fe640291b68fe3201440147e5903620623b5c81b0ed51ece40d87b28f17206c3f244498f1611223c9c78b0f251f0e3c587c28f3f1e2c3cf47d18fa21fc23c4c7d10f111d9e3e887668eaf1f443ab47518fa21d42388c8230e211e4641187908e1f2084387475590421d5233cc8110cf11ebe40786788e57203433c4729900e19e2306c7f90c1911263d7844880bf1cac02f47238e52017a390c72300bd1c5e390805e80271c5c00947158e2a004a389c71300251c463888012a323191c2c591908f8f150c1a78151063619dc18e860b0ce21814381883710521f1c283459b8b12166a2cec5890b391e8e31b87a2a2db012c8b644958dc212528c7c237231d433636f90cca34716348d15195847646528d4c04b2351456e370915aa2af1b8c8ab5151843245428a0c03922813f1e01c8fc68403013410043a5809e0e920f4c03b03d1435602690d48a371b8428d45198dc21462198c6e30661147e370851e8a2f1b8428b451d8dc214722f7c6e10bdd029601b80a4814700dc05143758b220dd2084c0390211041e01c8106820b00e408245c98b1e1722893c039224d045e02581168237012c08d411980960462053c037014d04560258114821700e408545a98b1a16a22d6c58d0b59171e2c785c68b8b163c2e245c38b1e170a0f3c03b03cd07be01d81ee83d700ec0f541ed807607b21c4c03d07110e1e01e8386871b00f41c6438b807a0e2a1c7c03d071d0ca637183288657) (q (ReplayFast.packedGroup 6 0x4db63f286d8a6d7150494653698d561ab434f8a468a6b1b0c26a85350941427684e90950aae3fca9b3c6bb089e12429b2c5f90df94d8e05c80b71fad4d8606280bb1ca94d7e1db8d528bcf1c8c3e885e6a0cb3f6c831d0650ab2418a9aed21d09894d6e36391a722e2200a9acc7e510714d5e0df81d4a66b09740f453338e024bd687f855e83e707cc2b292f50a4a4ccc5c98bf905861afc86388390f764b6c2a68bb8a6670b0c863883d0e3a06c42ae93330a9a4cd29aac35105854bd62b2870ca5e70d1431a86eca367457c9625051827e042a7f1c683065d05fe04d817e927b0ae41974939840209f23f1c825219e4c8226fc0d1014d07ce16181f30aca2f4c0d890c7107a1c742af84110aba0edc3a388370e7a20e43f287730d960d442a792f50de624e449e8be709be135c5c48b59083241449798cc11fda46cc52d86a305fe0cfc36c8fe30fc6085487551b38dc60ac48ab832b096e187c0a491b308114bce3798be720a224e449e835906b64bcc52d82a705fe3f8417a93551f9d4bce5ac844b127e24ec37182b105c603e4242810126ae27bc04d817702924bcc19784bb0c3e0914123837500554d5e11d910b065e4c560418158a0a324e449e835d06c60d9498a8a5b054e0bfc17a906920a24d5619f820721d54c561b1835d05624c5419580e705c54d4e0448158a6a3032405352f583e64bd45f4534f832a396a9a6c76b05a14d2e07e82d0a6931a743755347868a48da96dc43725b548de3539236a68b133c2ae53438c5e4c1a9a0c3ff098d4cfe1ea83ee89c74754271533d94ca2fbc0e989f8a6771afc37f5339907a431a271c7bf09c54cde99993359702135c5e5533389aa133c5d253318c661bb2997c0ed022d4cb615382f6a65707341bb85aea6531afc97d53278d761a62991c6cb05854c5e3e787cd106620f498b48eba646140a473c09b01fa05f21ecc071020d07ce2b2932305861b2c9858351218e20e441e87730e8e1c740a692e3088a111c33b850307aa0f6447388eb16c206c42ae855f035a137c26e80bb03e54c960a491cea6471f3441e9321a18e0b0a98fc1cd0b354a063689280a63b0f3c2fb531b83a61ab42cd5319854e202a98bc34f0e021bfc30286710641459e21c86bf22cd4c56194832b048e0562989c5ff0dd14c4611b8266a61f08dc13f530d846e18824e6c63313994c2e88e8b74a61310e4280530786f61672982c1e505cd4b56156834b25a94c0e88a8502a60346bc31052ff8ec61dd418452f78c664bea97ad2f505861b2c1a886ff106e1c649628a5b05622f9c34e86e70dd618b431a92f717b627bc1ac923b8d7248ea97ec69d25f71b9c97cd15f0dfd4bde1a2834313de4a8c52d52f585860d4436592cca5e7487c19752f18da21a62977c6b90b4d4bb630384fea5d3053497452eb8c662d82974c15b1f494b9e040802aa5cb18d437352e3829a1402970c6a90d4e2912963c353258d4b7e34e86e6a4bf1aa492f50ef856208ec35c81e521de0ca289ac33d226a1f1a96ec37707dd4b6e08784a389a2128a94cc2ad25314b660998114a5af0ac419752d58f9e1f34419883d2202181489752d383ca16a2968c6cb0f921f34405883d0c0244ba4e6c63513994b3e36885c48d9b162c366880a8e270ac419541f388421eac3928713060207cc17a52cd829a417c37f52cb8c16140a964c24706594b1e1209156a58b0d0c35486eaa5871f9436d52c1830206147a652bf8d3a1a9c5d252bd8e52209295dc2ad14394ae634e922ca5330a9c51352358c3e099a861c1390231356e6ad8a7b066a2cd26adc343067a289a55ac07300ee06f23ebc5cb0b510b0e1618ab50fad1f6e0aa8153064e1f6a55ac7090a7e2b2a3ecc07507111f5e3eb82c321861f6445ac3dd0bdd1f6656082c30e122b2c56f87d70d662a741ea81b1029a140c8e387d30aba135445a8ab48faf0b0c38482c321862a745548acb25322b0456f84d721b61a8435f87d90fae1f4c3d287bb0fca433c6ad86d70dfe1bec20885cb06920d3c2fc860307d22a3491a868321b14a6641487cd107a2b7c35f92990c021bea95bc6b7252f0ef41c4528b891e123435b8388a4b3112c2475161a2c2140a161c70d058649642a191251581496638682c3224a4964560527786b60ca292ccae115be1a74912c6bf250d12562268494a2a701c42194f5d82960c6a56cc2b105c50b0e57090c305861a04945870d092a2aa43408a9d0d4e18cc3738825219e1a0c33d85751eba151455a84c107462b6494b91a69ebb15e454e86a70c661b9c41290cf10561eec56f8d5ba3b62b6435f83dd080e0e441d19259156912561ee851685872aa457090c32516454c93b82c30a8a4892161d0c3092a1a9c8618d5b156a10dc3648adf09a242e42c190131eba1bfc853883906b21ecc161880b08d6286c15280f905c53d760c2818b1f6e46a47af4e859eba062474252b5826a045293bd1532516430c565927715522b7c26b90b9092a13ca93bc53d244b125455a5153a5162b8455486a70e1a15e4912882b104a20bc3dd90cf0e821b848618adf256a151455a910722a6052456c91a706920d3c0c98a8d0482455c50d834324ed4ad635f86e12186476c56c83dd22a6101c55a839124b310dc92c47338e661c82958c1e50c8216ba955c07109f54a2e5708aa9158210e456f86bf0a86) (ReplayFast.packedGroup 6 0x1c1c2f694970b2632f46648cc319a21b54a4194bd291a51b462f94b9297e0804a5d54bf8266039408354bda92e163c2c686430cfe1c1c2f68cd1198632f466486d5290600ec10b83b3006a04c43498491297e52f41488cbaa97b18641428267294a52f2a5fc58d28660ba4a5d54bd857a040418491890eee020461f804101724752a5dccb90b1e16342f68cd1197a31f41778ad515b6173456f54878b1e16342f68cbd19a252162c6858f0daa521a53ad48514e9284e1778a1298d352ec63482c718c152ee16482cb19b1520e65f8cbd0d2a163433f8cb705c20b1ca4154b980ee078c08554b78af2516aa5acd1f0ab2348aa59c58f0b1a1c1c2f64cd38422082c66954b187720ed469d54af837e47aaa56d4ad02e2059c62e54ad98d2058c65054ab817a031461754a9997e306c0ba8c5e970712141c64b7d96fa2e0aa53d49b184e05bc634549b82e2526aa52c01b00c2028aa51c617080d0b6616c9454a943354c2ac8d58a93f325c65f949d82d6317aa4bc6430c32163c2c994972297452c100549786c2525aa4dc173182933a66748d05040e33ca674c215041633a2a4cc1711a5551a61e09468a92f18641ac827aa92b52546648ccf0aa6331aa4ad4951a9a15546a854958ab2155c6ab549398e215646375491998e058c6544c5b98da127462d53e38c4a4f8aa47c13b021552362c6858f174a2e8e5ce85cd1745522e5a18b3f0b9e2cf2a44c0e70211521e53a8a6f290b173453c54838b2e29baa19c133286551562c6859328a9520668986d51aa951fea3f8bed0bae2fd2a3fc5cf0ba22fba3b4d11f0ed151f600f80a2a8f7165c6615479818643aa5bfc0a3003e04125bec58d0b1e2dfc2e78b7ca8ef1a1c34984c707f2131204fc07d013e4622a3ac58f0b260802a39cccb1a9e15646aa54718c161412a37c58d0b2608940f5546d99861194664546b8b1a164423d838a8fa31f4439154698b1e164425583a4a8cf0f141c4546585de31f2a27c039289d518e09e810aa8c30f14a2d545fa282123aa2ecc3302de31d2a2dc0d508651d9e3b38288a8b30ba413d54578092013c2075455844607aaa29c839234d35266a48d57093a3242a28c62f06f20f4c1f7544f81ce51360419188a89711fc82854498a3a2f52a23c6b10ded511632486bf0df94b4e35c92d2a887150429b8b06a8832c1429d8b10a38b0f0c8e247278e4e13823c6c78d083d50fe3918779228d50f630a827ea8771e643df543983920aeaa1bc2e9038650d632085a6a867039408251c5843e4712a18c36d071550be1ee840aa85b0874100542b81ca04cc08b41c38386079a29ac43f0a6950a615b82450651509e09d8104a84b16bc11285a69eef3ddc6e681691d814b260aa92c8a84704fc7e353cf8d3e4f3a81dcdfd2076093c82e53b989ae1afc9dc855ca36b187c12291b50a2d464e34b9192a843187c122824710254b0e9618838a83f1b2c37e53bda77a2052a0ec5cb25014c9e2c786d108964c9aa0dc8150db5506693786faa82f068472c50bf8d2e142428990bf0661494637392510dad50561c88411080d504e09b8118a8231ee4412540f905a1fc432851938a3e0f8c8c9540d87461b4426052058d924812a05c513218950263208266a80f175c36b540581060cb2a01c525219902ae11c823d015550062a3915aa7ff4f3436b53fd8dfa181418c53fb8ed61f9440582d108c21b6a9fcc6d90fca20029fbc6d10b854fd636a8466a7e749ec1c3836d09814fc68fd87caa7df0a9c39453ed8f9a20bc37653eb8c9218a420b8650a7d308c418c53e78b964f961428652a7c7192435f85d723061bf29f0c1e527bf098c134829f01454a8634b93a725420cba87ec35121f9494e41d883923f61f942cd86d9039a494a9eec68b05c14f6e31386eca77f4efc41d53d98a8e13029ebc2b122120b8409e8106a7ab079432082628fff1f743ff536da6da20e29e9c5d70b364f3436c53d1889613e29e7c5d70b314f363ee8816a63f47ec98f53cba19e1bf29e4c53f278f20f438e9174901f192429b880f0df54f1624282dea78709ac13381dd047a00aa9e0c33d0dd94efe3f88652a77b433c37d53bb8d520cdc37453b9a1fe1bea9dbc62724bd4b4e32092d2a307460c32853b592f22fd2067c433019e103a089c025003e044c9ae53b3859607529d8c0f101de1a629d7c0810192028a9d6c1ff04f54eae9638156a7531d5438b53a7856e091419753a58276041a0fdc5b303f51d663d5841e873316cc0fd83990f3e1d623aac75503f112c62dd84b107494e8e35c85aea7431e7c39c539f81f20b2c232849105ca290a7abc04700863d5a9cec07709f14e6e06d8432a73301c427c49e78cf61a2424749d393ce135c26a89d293cf277426789e6a72f050c27c539581da45b28c2c62723094e4e309861f04c54e461858366a71f190c9c6c6b50ded4e2e2bf8432a71303cc34c45a1838e07aa16ec225004a456416e85a103d54e1e2d185f68be301cc21685f0a70b039c08353838b7e17d29c0ceb102ea3fb29bfc08301454df60478158a6f70bbc0df81fc81570ad4015407f80fe02aa8f2c47f020d19d633687f90f0220ec8f2466d8cda19d49bcc6fd21ba0c629bbc08526eb03540515373844207aa8c2d1850dcd4dc611181e88023475402f87370f3e04440088392a6df0edc2ac80c523c1)))) (q (q (ReplayFast.packedGroup 6 0x511aa98d1570d6a54be30a86f6a1fb08dc148943d04cd1d2687e8749107e44baa95c5452a5554b641691fb0b390e2e2c8858d071554ae86390fd0e8e20f2a94c29904fd549e33d868b05c5549609d8107270a03ac28e55238046009c22c81570a39548619a831aaa3f0344a8ec0830141546e34e9418aa3347543df84e4aa2f18e42d455158daa0b2c528538981ea4e2212dc25b0c4153d61b494f4aa27032ca7554fb9ef653ec76555118aee06f2a87c3c9070d09ae2bb814309f50986130861504d554363ca94f4aa1701c41875367803e007400b802526cd4e8608893a1072d54260a194daaa0f16fc10055058a1a14aaa81c369072554061e183a4a9ff079ca1a81eaa9fb034405154fb82c63f42a7cc0d1014153de1b683bd070d53d61d58392a9e7113428e54f1844a44f2a77c44d0a3153b607391e4a9d7005c00e807ca9d3071c15d54e7802a006c03e54e5a2b2041aa71c36f0711538611585f2a9bb12bca6e54df879604e425784f4838708640e1439586d216cc1ca54dd82724cbaa6dc03701a201f29c5c3cb271553661d4836907260df43c8879686e30dc41c6440188021882a6bc26d0c415356127809ca70701dc03c9382a70f0f249c354d38ace06f2a68c139095e045a3bcc7230ef20c120fec75703f903c625c80f1022d479609f91e4a99f08140df81d88f3308ac11185a8800f1e648ea8007072535d616d848728c51f9e3f38d7502ce35f2a66c6b50d6207aaa64d4c902e6059c60c4c958c3216342c99357014601cc06981eb04c51fae24e8c948fbb1f743f554c1a93e059ca5a54b79ab215546b054b181124622a4fccab0ab232a2a4bcd2b02ce32d2a26d4a528994d5e30c935698d331a466b8d07059a319aa36c0b7189d4d5e134937304cd49de3278cc6a3ff11fca5f4b998ba22e628a6c5cd16e1334e2c6858f14d629bc2e88a6c990b334c8ff8ce68cbf0b349ab425d8cbe17b204fd49728da52cc8a69277299a0974321861904c616442c6867f0dee0e2412494ad297253040f1809f297e533c0b38d2b1a363214a5883b5008652dc326949ea99f32d46528c7b193a0ed4021949f0c9a193ca5b8ca8a96334ac67b8c851a3e52c43278043293d027e32186192936040c08094a5013d53062c6859303d63286039807716fd0976a66869524ee190c33f86f7296651b4a4b825d05c252b4a6094331942060464254cda4ee52cca3694970c8619fc37b861904ce5304a64cca102ca309a93bc6190c8649dca6482690442099aa64d27700e64dfa3acc7250eb149dea4b94c900c24dfc031801d0036190c33f86f70c321a542c6859304d2099c0f582e3020e149493b815ea99316442c686430cfe1bdc8a68389296651b4a4b861929361a542c994bb299a01c406680d304d207ac15e82e301ce041c23f94cb025a53146958d2307765322a66c643229a1864a4d807d26fe047432194970b22163433f914d071252cca36861929361a542c9826903d60af417180e7026604fc8c48089299653146248189190953160b98c37185630c460983bb042e5312a65cd0702e63092a4dc03b006e09a28a6d4b328da525c321867f0dee019c037807500f201ec1d3914d293634ac683937f299304b410b86190b1a164c13494a7184e07ac073802f017a0af4083918908fe02246918c490daa01048ae549b8c3216342c9817326fe09a4a4d8c37184a07ac0738217025a0af40839189090a11fc0448c2b1862304ca62c0350daa010405b915ca977186434a858d0b2619fc1338263289e52ea8a6c3a700f601e403a94b328da525c321867f0dee18642c68593295a52e409694c504ce098c8a681eb057a53240b38cb5193a329410b80c3006a028c00f8081020e30f423f8041298e32aaa64c12d00ea34ac67b8d1b018600d40518217074e01e400f8081020e312423f80411a46531e8ea86d50eee0c22a62d46d295a01e403a94b3292e190c33f86f70d2a53046508165184e09741708b7ea98352e4a5686950b1a164433f817302ce306465a825d17060b8464c8ca528960b1c2cb8cab0daa29baa5ccd0702ce327aa4fd49f042633dc0b38c9c9a3b34740b38ca6a93f04b4a5c816719ee527c68d54b9825a3274652949f806a51e2a36d4970c8619fca3686f70aea527c30c86952982530c171937304d2034c1b294b8a6e716342c99372a93f1634321867f0dee51b42ba94c129861a54a4b82e30c32164c133826303d601cc03b937f037a527aa61c13f08fe13eaa60c58d0c8619fc37b946d292e186434a859300ea01e403d94c104ce098c05181eb003e479417154c180f601e403a858d0b260d9465f94b9266a52a460d847f020e039ca5ec16d192d52e665f86190d2a19fc13482e126fe512ca4ed49d192d521e06380b9189d51b62c8858d0c8619fc37b946d071201eca4b914d0b1e164c100948706ca32f2a43c6430cfe1bdca4b946d229a186434a858d0b26521c13494b9044252ee17181eaa97316342c88485297e0e2c1e4870706ca52ec66486d519a1521e34a86430cfe1bdca4b946d229a16342c8825d17060b84634870706ca521c664514d8c321a542c685930b2219fc1318b83229a0b8c03d81eaa8db1c24a36836506ba1a5430c864304c61634a4b867f29720b8c174861904f552e6321861904ce52360689483827606f2a36c58f0b1a) (ReplayFast.packedGroup 6 0x1a9c367519d85664672b17c3dd0a351b3e21b86ceac5b58b42b285711fe958b67fb857d213d0dfe2cb837eac5705a46e256298b96589e1bb85a6a257065474346cf8d9e44aab12c6d708be4f3ab04d11f238e10e40a79608ac47114c87d857528195886026804f0b91572632395c8ac3b1b14b0e561f87aa0fb2b0ec2a727f516de32385d10d8216dab0dc60307d95866018803508dd585e2e886c10db15856038947cac274564084561187ba152428d560f848608fc015446b81f211aa2dac6c10b6958362298698ac1713c40a348358d4220d2b04c5050c160c72ad4c6a12b51581e1bd93ceac0b020c0af5603829e5712b00c1490a3557fe00f8106906b1b0c41a55fd80f201dc2fb55fb8efe1414afcc607101557de0f295e500464f7aafac2372b4957ce0b4846e8e2b1d4438a55f189a211aaaf7c22f0ff11f3e3e487cf101620cc3048320a7f71a849fd55eda02e399c0d18f28abd708dc2c6864125620dbcaf255e9807600dc130550fa746543c2d455e78046009c0ab44a38d86128aaf2d2b12a1e4b4aaf1c6290c4a2db20b0c02702c14c1635c93048fff0dec3ff53198d8a4c6212ac09b0c6e0952af0cee91bf605bc7fa4e619e46068c73055df9cb23c640d18ff6abbb05d47fa55db9cc63c940d19012abb33cfca9f8f469e7f06340c48e7a9ce739cc7f48f170346395a739ce731e7e064471655d7aba605d4aeace8b1d72068c70d55d39b8e35a40d18d8caba304f49c255cf82d63d92ae6c23b25ad572e0c88e2aab9317443295421a842464c19755c78bae303aae2c4392b814f4e31293d2ab8705c40b98d88ab830f5428255bfa0de028aadec17102e635eaaddd3df010609a23ffc6250bae4f3c3ff865286df0dbc31055b981a6029aadbc36f071956d61e485f6aa5f54bc19755b39cf23fd40c48f44ab63078401555abab563f42ad7c8192b320e1a8cbc023232d56b67b1816d1b6d56ae6f081651ef556a636184d10db5569e2e581cd0b510e8602783a1005541de06a951c9dbb41f476e846520ed569613395a3a75e4c3aa12c3c3284956862c69198ab3f0b14aced16d0995566e2fa85a8a84b50942fa85a6ab33206403d83c903ce16a2acbc4391011468e8d190ed8b5243b42d75595a842464c19848198b5e50940f3460d87aa18343fc88330f962062930d205087e15049308836ab27020c052531f8bae1a7c31293bf288a0a1441d931f04c54dc6158959301ce44249b882e2ab270ac49eb81e900ee088c08382e2a7bb19ec9ee529b84724a6aac8d1fb0fe2166c1268652a7cf09ec9f385c4ab1f504c08c813305c527765a1809b13b9563635f86cb1555562e31686a50b35467634b82b5233a147aac4c3e30055561e22c83e10a2d45861ea91612549561637491c30fed450e2a19142ab07152420555818c7a08ec131557faade4e9aabec5d72af74db4a2253bf8c921894a2285d7277d55e631d864313b5556621888250c0a5562abbc2372aeb18f431047858a86054438086ff0c0a180c3378784aae71ab42eb9564aae318f41ee9148aadf00840128158a4730f5491c53f9a7f2194aab6c02104724f7aab5c6310d5a175cab293cd263555a604d833f1b9950160528085280949be9ac9444886349bc37e442f885e10c2ab3c2a9066a3d729f4c2a906664fa25ccc5d71731559617f86c50db155862c793008fb71b8c3ed555f8c4e5582a8dc6272abd000e1d6800293cf112c4f351b5848e46d2a5dc60f2975001e023800687330ebc1cc536f825e4dba957c53b255d487e371921ea443013c910511b8d96446a959c6a72565510e35f951a8e9315143a45441a886510264ac60f1929044e0358112a5b3039496c540b8a12502a336c6010cd94b6e36792daa3031aac8c0481b8c1e206a408c21910211fb615687eca83f1924a0f44e78776139a8f8c04b23e1535605f94d4872b0ed41ca552387c2548a32fc2050cbd513601b944c83f7082c0fd53b3841e4eca0f9c53303e5537e29f90c6a5ab150c96a524b8d82492a931c54924c54ade1e292b6a6cf04049b345698ad2537a9c3c225270d541e10f9506a79f18949e753578c1e4d5a258c3cf096101fe05a807ea66b088499a536381764d8a9b0c0c726c1273631389cca44f152491348058d8e2012401c6c71005558e09d9384a8630ef4a18546b878e51aa958c6b92561454601d9150a2370d3488d87f68fdb08c43f647f58b161fd48d34e73831206347395561a4f2507aa9ac2b52a69557e937941eaabb05bc769555b85264c42aacd11f0631555e0a78502aaab53dc2e15551aaa22e5c3198b3a8e07140c88a8702aaa71c1c5c953798bf217fc9bc55518e0e2e4c3148b3aaa9f0f3c27d415d844e0572aa6c22103cd552e11485f685b704f408582db29c950ee1db80c70e2d1cde06a80a689131adc2d6447988f2122434c40118932154c008943b09c1004624c83928007011c24e8011000e000c39b8110a5df079c97781e883af082c2cb81bf03ad16f610f85bd0be5552633295478c26102aaa2c63d0cc9139e09886d509cd550e069951caa83187c207553f832238baa9ec0d526fd54ee048808f0c41545e35b9516aa7303642195537a3460802a9ac2b300554ade2d2838893cf279c247848d256e131a8f8c13523e14a463719290aa670acc15a91aea73301d49cc54478c7e)) (q (ReplayFast.packedGroup 6 0x58de236915b046258dcb2e86490672446ab2ec45d09e611b41a682ad0d7e456c5dc96872d4e1dfab1bc231069a58dc324965d100d58de5b0809b067237ccac990f49a5f11b41a682ad22b60c54b298d2f2cca20dc86496372d0f0ce43f65665a88a469c5fa565394ca20445304d2f88da0d34156915b062a34bcb1bd04b2beb190c971550d82960c8298cc14b100d4b8e14895f49a5f0c5435a8d2ea5b70d3415685170a3a14cc0a496a50dfd34be2368231069a0ab435f915b062a1b7c35083392c92446c21a84370c922ee43688d2ea09727e440889f49a5f0d3422e82310672446cb328649099a2fbc5b0837b2c6d2046b4794448b5300940ab446d950e0d4454386c51196231c350915b16425114324883b10721fbc3f887e508da125c2d48b1f0b161744b0b85b710061b5c181830105d6202c21d8aeb0c52194c328950d287516a696d8b11087251142a18837233e4b8a236c7e5150e1b1418a86a108ba13cc583843709a256a4b5388351a5e0bf417582a50b96175c98c904b163a1ad431f92d30b5211b407c8810a8a704e4aa752dba88a20e43dd8a87235634c458351ab8a8a4b6a8adc7070629448607e8d7e9a63114c2a696a121e90c5618a834f1a6142969d8811a9a632a1c1a88314976f14c48ad46cfa2420c8218ad0a51a620c54350845d23561b1415696ab09e61b3c5de945317ed1b3e15686c50d420cf43679379235a2edaa29d6a728a546ae5678ac9235649fab04d13904c5470e19e968924fd0c562c786e10d421c3418a8acf0d8a0ab4b558bbd086e592419c83dd2aee27f2896c14b2ca50c5638686a108ba5acc27991c315620cf493f84d10d8644b441290cf223e0c54b4351c3855a470c36296b30b1e1b84b579608ad671a8419e927f0d7e2094867911f0dfa1814b2e831cad630cf493f8825223e3d72852c45d2d6213cc58384d10a624292b58cd312d571174b3553efa7de506aaafc6492abd5a9e35096a6ac13117427986a113c65aacb0456af87ba55dab29c22f100d58264f184372d45459e11b93d49a631a8422e852b1a62459cb2984392c121b14405877f0f925abcb518b24ad5f053ca38d4710641594e22e852b17ae2c4419e9084a2cf117435096ad2c120ab41538b25144a1c348b38aeb0c6648b4ae291ad06f62c7c58e86d10d7218e4b295609959e582454356ad96220ab455d52eda5da45a2b55c4d11a5d589635085d72c49470e118833b246e470c18c53ff8bae4ffc9e756a9a912042415c832aad4f10dc2688d2f101548f6350923cad4b437419056a18da20e8ca069129a72a132a0a8c54306960ab421c81512d42141c305860722524402b51c809101620dc4159364ad430d2c15681510f9d5a7e35f91b8a22b482488a9204ad3b1bec976c83925da20dab4dc34f220a4374a224831886e20c2b4cc08329f95a5e1a793e8ac53074c19f8ec088db134421b86a10f661f94236962910695a56a9d8156a1c7052c1a790e30df947b6350843709a21ca48f642c18bae189435f86a1107620e4b4791fb0fca166c16086d88f370b042cd441f8f36107ab49c62b0c522722b48c80b0f9213fab47c5d70b121afc350883b107247ec3f2962510155a3630f827eabf3064473b531797ae485c21c8151262e1bfc28395f910710c5618a9082ad1718e42d35365a6ca1b9aac4d5872b12145ab44c825219e447c9fe56878dfa5a16302831cad07173c4025275a50249d4a0656818c7a099ab3fc5cf263559f632585b8acf705e40c991daac130cf4b045559869e0cdc15493792ab24eea5f6c5d717d950fe109943ea4ff0cf437544a18d86134421b87bb0fca128493f8834acf3098432081ea9a431a8421b84d10d86348440544f78ba2585c27b8652a46f0cec91b567790564a92acdc6250ff156660f395992b3559d611b9198ac6720ac3d9882d23f61a845589633158e10dc9fa5673907241d21b8d5b706e2147ab38c0a52b26021c28e558584625612b19c6a1159e2ac4b19922cacdf00f401c8edca3df543c8f7566d8a664beab35c53121f559a60b18ee6accf117c1f75665a106346422e8699054a592422f846120fe3b84b31d4f72cc352fc263565f807600e4173565d829243d2b2dc2fd06f61a843c587b3260e43440e686d505be03e423856598c961fd2b2bc529288d59562f49280aca717a4aaad5550b4d59460a88543262e1402b04c6eb2c122092b27c5451755569611b863d05265692976c80b233e4bb28b3d44122cd58fe8c5963f0a39593632486270861592e9e58824ac8f1dfcb2356498cda19e440588332c8f20e49fe466d8c1219b2b22d1152611459e58891671649583e2a1929488ab1314261868f0d26115c22a804f2c1d4c665129319150d590e9fd882a8ed31da4ab356418bd21992b1fc45908b6583eb078620ac7b3a047a78189200158ee37392a50c662d723ebc1cd0d621f5ab1cc1751b391f1629c87c4a7df1b149f7530d8c86027c9865637a0fe420c1e3838eab6318fc2d7550f807a00ec2d751efab62543a36ec6a10f661f9436e86db0b9619bc8f785a6a30310e48c055f1886e57c2b1acdbb1fe20f9c7f744a3886e128ab19c82b0fca56a29fad0d106f64fd2418c4d1106a58a4233476f8ede20c2af9d06f0149571641291c72b8a10e441587b3105a1e94af9933eac63185c34c46cf855a) (q (ReplayFast.packedGroup 6 0x48b457341c1acf62c2a000c6cd00021c1c56586bf0c920704af88aba83831b3400088a3114e0abc1a4870715961924a22883b106e0b043af90c9158e2a6431482eb150e07044d381d92ace285a3e7c6a110611e9e19e927f0296486a366c001159e1b3455d84390ed3150c94646cd855e0d4c00086bf0e1a2b3c15783490d422a1c3668ab1086e134454c8633245a58cc2fd91ad105618e41548ac90f66285c2f484670d72589a366c001150e000456782af06925aca33cc2ff2659181e2988516887b1ae48f743838fca1a842c4838288774de42184415904a181488f87f687af1f3ca3843d38d4258ea1c1d62510150bae1a982ae80030abc1a9800083ef05342a1930883eb1a8417f80fd2aca569c16941cf8b1e0e0a000cbbd2c0200040e781f5055e0d6c36282af06921a843b481f722ce0f4ca22883721925a1c0a889ea83ef0ab436282af06921a840a8814b17a6181ca2241cf855a1b1415783490d42188c321863f20960ce4b4382310f0220cc8fd87a50ebe20fca22895512b22d845f79651178e09542c490d10bba0deca2881cf0cf20fc41f7843d018e0f5c38787a7084507d60009601177a07d415686df055e0d2435081f7107220dc3f290c905d616343589687082a10ecab29675132d10ee15682af069211742e585d10b4e53dc21d85c727ee07c4978443baace298a20ad56714c90bae15783492ace57ea0fad601055e0d240fb81f5107107dea229075262e59120fac7e5177a580400082ad055e0d6c36286a1107620dc3d287f121925a1c0fa86d90dae0c0c18084d903ee459c4fc885910aa2724b4986490ca2194c20d876683ef1f9435086d70f160abc1ad8349209608dc0a5910b04c60c8404a81cd0bfe1824305859b1016599c5ae41f580022ef4b0082ad0d6a20dc86496870f7611742e581f525a627e42e891ab13ee278c368955483eb0abc36f83492096027cb3a4001ac022c843628649000257c45884001ac022c841578349288a20ec575862910721f943dd87f10fde192446588c70d4246ac5838d31163e1744b0b85b726b607d40fb865106060bac20a841b0d9a1c84000843d08761c423b4c6c5055e0d2435092d1055a5aac17f833501fa1da416856ab82a22952968ca2516220a9c21c814d25a159960b59596ac031c1c5de55a185fe56a298bcd312cc92ef61578353262e56845eb845d0a6243ec5de55a18d8a0abc1a486a12d562094867911f2b422c44b5693fcab430abc1a486c50d425aac41290cf0dfa181483a8533223e117429890fb2b420ab419083dd2c015aae91686eb067a2baa98bc4fd0d8a583c98b8b24ad4720dc38c92a4aca710dc19e9648a7fb0cf49fe55fb855e0d24b295471abf651c2b39c0ef02351bbe3778318ab0b0cecac2564b8dae19443298303060250ea98bc2ad0d8a0abc1a486a1262d17eeb5185fb0c02592c3734bbd977a0abc1a4967323562ef2b3dd1ab2ce715143dd9672ac8b15145dc551b8c92546aafac5d72b2156865758b070c66151497d4a338ed60b3a336c3370cd90abe51995a1159e1afc1578abb0e0e2b2c32495f18a860534b2286fa855f28cc15795a1159e456c22e92c7142e042407e95f51532269ca02833f013635f2ad0ca330d7e5684b078abaab4328cc15786a1258e285c1a180fd0dd620ac412882f0f66433c3a09597156234c487a8ac9029259ec8d355978d4257c29ebc30b03d147b615882e701ce4f5a519ca332bea47b2303c6a1106e5a3c3038bd0a3db0abc51991ed08ba5684b554607a33e10e428286072b2d5ad61a89444ab4318fca2386e30482568429456ab8e0e0d4415790e1054a11748e794892ca6412c07e833f1dc15a9e2a18500aca3026c4fc52d18a864b4295ec589257a4a92b1dc2ff054e0d0c9a54a3394660abc120870d053209fc27e82af239e5876870958181120ae40ac52d1a5a214029f9c39d06e9456e15c8153065531ce0a081bc94670abc3508a3318e62f5c963915b14a94d3670081751de147b696382ae98e71c3463982aea2b70bfc15392c501fa0d0c9a6882a98e718e42c686e304824662519d15b2d561c341578241053209ec0f892c70d8a1a8422e91cf21c25224152853125e220ac519963b01fa2ef463991eca5e31b143b987bb25e20bfc1a882f4a5e346ac526515b855e2f5c5e88589254a20ac8ad92c714a9456e17f83432c3934be37190e10d2a4732519ca69245a28ca236c2a12b010c561489166855f0c5423682af157619d621c9650862b0c5433a82af288e117429447158d7e1a840a8467588da0ab433a834d288a5a3c41b8649055e1afc3508bd12b2e18240a788068ceb456c350846d0d7e0abc1e9c15117a50abe18a8d2f2d4e2b1c31f915b159611b41a782ae8707114c97842af953218a432488a3114e511441d88370ebe43240e092e3134d0766a2288390fca1afc350845d2bca4ac496981e50706172cabd88350dae0bf455884cd27ba15349f941c184620ce49f48675178e095418c83d307ae070410681d9055e1c52b53cd2f22b62b2c236831505820d3ca2256a588220fc2160c5d70c4a1afc350968f05820a9450b86b524a534be2368d2f2c6f0cd4336c2ff069a0ab435f96470cda5872697cd2f062a18fc97183150c7e1634236834d22b61b7cb1b89f9288a20dc864814b055a5976190822f2331) (ReplayFast.packedGroup 6 0x27d44e589d983624762451d3cf27be0ddc266848a8fdb40040b98e008ac305244fc81b12a5615344f242558e0e1c242b0834d13b2511441b90c90c92228c31f87ed0d6218fc1a69445107a1c7432487d704aa290c89695f6948728b420b94088fdb0d340a595670fda201c52089d7045e57da451c34d13b2511441c87e5107647ec36282ad0fda501c4ed8a43262e13549e4841716722cf4229854d0d3e189445153c9a7925112a04c53f22e94c5ea22883d0e3a20dc86488390fca20ec3d2864927be4c5c59e49db869a511441b90c92acd276636f834d055a2e4c29f814b0fda45a4abc89db106e027c864965c84ab0d34a22883721925a1c41e871d10761fc43d28649055a270c31484170ca2172c2e885a713b20ddcaaa83e90da2182c4e982552235501ea22883b23f619245c78b3b2aa2275c2c493e3279e190c9fbc3e52bde4c7a9efc69f280d290e516895514851f5e31f834d0d8a0ab417f86a3066a591c3b587e5059e1f5cab2535d869a1b1415682ff0d460cd436d87e52c8d4cb634f86c504625a1c19c809b22361e043bf86030f4a1d7c3f283ef178e165c36b45618e12158298bc25521c5158600084d70f8e20f438e932c84ab18a420b93170ac2182c12a532d8a7e436a98bc4170ac205cc1f6530d8dbe4c323f6c33904621fb488d88330c9220fc3e38b92a6131a7cafa43d78d4210e41eb52f1878e124a381c3210c0a182c38152d1820601f2949c37709254a362a18502a4371a7c317859a85a70bfc16951efa33e140a8e1c339066a26623e3c53f22d107663f68833107e45a4299823122361e0c3a087810ebe1e94324860312c6257c156834d26f211341ee851f16ca05240ec809b178e05f40bd83ed07de083409380c3076248fa3c2c7c721ba1e128d5c5451765412e3018506977b187c13e47338d8a2ef207fc73301fd2ef634e8414959314dc8db495988962562529c52529dd2566274940c92ab105c9f148cb829e570221dc3a30995076611881d92d0d1056156834d26f21ba420a843a914f37b47f081651f0d215611b827c906b4a4c3c147f7a75e09f217bc0732a1509560b3832083b31d6c12a41c180021a8438581c1069a076417b8835288a1fdc41c87e52abe2eccad08a5e906b0d3415686c50d422ebc5f484370bf51fde1a686a12abe0d34a228837219220e43f282ad10222ecc5ef88350b964b4c336d68713e50bde38582f70fee2fa43368a5a8fef0d34350955f069a511441c87e50d42297c17f95652c2e172c9408be485ef0d3415686c50d42117417b8811288a20e441b87e521921fdc5ef968713e64b4c0f292b10b9655ec36b82fd099a48ec9ee82df0d2e598a3fbc34d10aa0bde1a682ad0e161b1435091c317d107660e0834d055a000438586c50d42076417b88a70c92511441c87b31196255421b9649101618243fb4955ac6e294a465c34d10a9229e1a682ad0d8a1a844538a7b179a0bfc21b95a9102e205440490cf0c021bf2453c34d055a1b14350866d2ca6293a17bc00105ee07023fbd665100d0bde0ec834d055a1c2c0fa88cb179a19244088bc52d36052c4f48807045e2562055c0ab27a907662a384530dc20d3415686a112aa1fdc5648811288a20ec41c88370fe21f9486482f70c525a1c0ec83dd21f643d42ba8579080e50bc027808904ee055c012801701da4d7434384012ace29c4320899c83b343ec2be88a703b20b046988a0885ef0bdc51d4ac98e1658dc53d47f7869a1c2c36286a12ab2557c51b8633235a1fda453d5e303b2229a4aac8cb12aa151c564835921f615d42bc90f5285e01240448157004a005c15a80ed01ce4d7433d82e295932b242be90fa95930d34a2288390fca20ec3f882ad102219242a386e10d421174b1190f50292201c2ff823103b2229caf58a0892b30a449ea49558e16232c1a682ad0d8a261c4c4854707ba588c87d90f5181a15e4af384070816192c1c8808921c64d6c0ab95350672173c0738a0d260a301a465c6c50d420ab427bc34d238507d61a8967a83830d440e080010e161b1435081f50c92557caf88b1a83eb2c5cb078b34838307041a8800103ea13da463c23b2811228e2eb859b0db21b5c0e682fd099a4f7416f94bf098907d64518855288a20e43f2876b107647ec350967b16a6581c5e292c714a60bfc15380fd05a20b4c19f81cd13d208ec32081f527be1a0c8df48a390aa151c22994451072228c17bc7e50ee61dac36286a108ba0bfc15380fd2ae65594b0b86db05ee0b4c2e584cd021a073426284c30cf61b44a7b85ad1805228e42a8547288a20e43f2883b0fe21a844518629258e588c87d8a770afa0d4c0ec48a79a62300a451d2c71475216636884c490ab1a84aaf44f786a213da366c76b07a513de38586cd09ee1dbc963967b149d1b3638586cd10aa20e48d38d31181921562a3870b0d9a114c36286a10ee61f949638a7b05fe0a9c36d82f7099a043426288318d164382366c6a10d9a1dbe1e9876f25891b3638586cd0c6646b496387f78a8e588c53946cda58e28da27bd67b17990706000835103810bae2a396228583190497141d98c8e13da0e0c6a10382511441b87192abe20e43dd883b0fde46ac0ec90fb0af20f742a39623080e2cc41c882af8ba2200a0e0c70b0d8a1a8459a8af10c664bec8d68533165a588c0e041d9961e))))) (q (q (q (ReplayFast.packedGroup 6 0xa4411b826704c602540e6832116da1a7c2cd814b25510c8629f81b1029605dc2ae832101f213342ff860b25ba1242387c70f11bb18f422247818aa21c32387c5cb0dc20a4411b80e30e66004c055834d04ce098c3cc82370dc21e0498f85d10e1e300a3ccd3af0cca09f406a91390146163c83747818dc2154460385cf276a1c3e2c791988c131c3c07186088e1f004c4ea87c681c71ccc00980ab069a1b1415683150e1e038c38ad0e514bd038e3878641046e0a4413181cd0e66004c2a880ab055a0bfc07188390b39038e351876b01c51c3e11b86410b1a1c0e37091988c130a4411b86e10e66004c055834d14e228ec4aa8a7b0c7a098c0e6853f22d2466441d858f23f629dc2e7921a8b3b485c8b444478a7e4bea222c0130aa202ac38643d7902e205438c90cf26c90dae208855a85f71f943c041c18a6e4bea009c0ab002619340e0870c84ab011402182fa83830704009834d04a907061a680131066052c222801303820f5c22e834d288a20dc86488390fca20ec8fd80ab0d8a0ab41908609046a08cc8928949128a0c545ef869f277e55f49f193cf27be202c063830306020dac1d987272876110c38744458382004c1a69445106e43240559687224a27ca1ebc9db015628c20e0c34d002616740e0883301560f5c222869f0d421e62222c0ab07ae0d34a228837219220e43f2883b0fe2192436282ad0e2a243c485814f064217fc304823504660c544058b9f088e1114abe85d70e1e592a1ebc2ad069a511441b90c90d8a0f5c0a7952087af0f5c52441c18b3a0d3400980ab0622070438188338d3a557a381c0ab13b62924381869f0f330c5446d47038156276c524890b121e09241a69445106e432441c87e5107647ec36282ad046e0a449ea8b9f02964efc312957d0bae4f8c9e793df06420c0c180859b018e0ecc11991ea8b3b004c05586c5062216743508151038116761a69445106e4324224869d067a546a224d68713bd004e39988dd0156004c5fd80ab224a20cc5f4401380261c2c055814f09fa0d3436282ad242a45a441b90c90e0507663cc830e80270d3405581d90e162f5c4fe863d127e20e43b582a1055a004c5f9823722ce098c53481cd05fe1a8c071c335059d004e36280ab03b21c2c4fe845d0d3e0ab41a68bd70c7a24fc41c8589101620dc8648773107647ec150896312be2d94317823704ce098c9d781cd04fa16740a581f106d60c8417d8a1d046a08cc0718449002524fe37091a7127e2fda0ecc0ab0d8a1c2c5eb833903b128c68928a5e91bb237438a80ab0622070446e493f8b1e59d246ec0ab11ba1ccc5cb48dd81561c2c3998ba691b72e7c399c33d0e651f5e1ee85490a3d1e0626b965b0db51dfe3519564815702ac1a6878104ab511441b90c90d8a0ab40a785430e0502ae1a68781288a20ec8fd877f08ba095449f80ab14864f8c9e78417006a236c20e40ab927e0d343c09445106e4324b43883b0fe21e943bf86b304aa18fca23950f0fae29644e38a3111ba02aa52cc649069a0ab431484170ca2172c2d3837707e20fa4305911b02da0c82521c93f069a1e04a22883d0e3a20ec3f8864904aa2d5c31484170ca2172c2e88bd914b2156c26a8a4294b314ec521d2811759275641b90c9069a559a49fc34d0f02511441b90c92d0e20ec8fd86490efe1c2412a89eb16aa190c314893f17a216249f193f7279d24fe32190cd04aa1c2449789310fae2954055d2b1127e0e14242836101564c1249fd447107f07949e292b08f031e04419c34d0d8a0ab40a785431a411e063bf86b30e0e09545ac893f127620cc5ed863f288e1f5c52d878113de07949588385090a4c1416f953506c208f49ea478184625a1c19c86370136446c3c086030f4a1d7c1f7932b178d20ce12a877f0e0e2d643848bd313aa296c41989ef0f8e20dc41e90c90e3a06c429f855d09aa2ebc0a586430e0e24ec49f86df069a0ab4190822f05224c341318267275e54cc13e9327227120ce31782312d0e0ce404d932d22361e0441986030f4a20fc1f6855322d1275634f834d0d8a0ab417f833526ba591c26a87730fca2ebc17a9565249607c42e592cf12f11dfe384877f14b2290c4ea512d846218ac3fc4a43869a511441b90c90d8a0ab40a790e52d0e0c6c19089d7066a08bc148864314824c7c8b38b8e93ab0d3452c9445106e43243bf870904aa5a1c4ea912d148510761a69445107647ec41c86c5055a162434f93bf2afa4f8c9e7880b018e0c0c180841d06d6496a521c34d288a20e43f28a430fae28fa52cc77f0e121b1452c834d055a554c872c14f0a6e3486886870294b31dfc12a870717111dfe38482550efe000426b86a10d8a0d34a2288390fca1b6c17f86d70ba2172c41b90c90f660ab440890e52d0e296435a8d210c7e4b4c3e789e1250227b2690c0010f662f6494084f3175a4abcacb81711a41296652c899514ae190c35887cf2502292a3bfc6c50d421c2400090e509ae0954383935d14b61dfc4f7912d8a524e3a3bfc6c50d42439426b834d055a08c4b4383390efe592488d87e5086e192c36b8baf283a25e2872c2ad21c90f5e0a783d6a1cb14dc21c92ec94872e1cab98a3e8ac3135487242558e121b1438382550d6611342929447219a184c32185ef25b61474299823122d220ec41c883d23f61f9438e85611146) (ReplayFast.packedGroup 6 0x4b1c547521586a2485434d86bb0d6a0544aaf9217a58e2cca90ac69b0d761ad40a88675a58e2cda0a8c1510cea2aac96a914282a32ea40a88ae2980f19243804a5983622962596d2c716012cae95284f6965321ac8fb86e886d717341b54afba1921c64989831c89ef1ae457d84f715a90546365815089ef2bec35c92c716520ab4595869b0d9613da57dc6bb0d722cb45538013258e2bea596cb2b180e2cb28f5c69b0d0249d2872c3dd0a3d301e96386b9180e2cac35c862723d6209486790e5288947ae595869b0dcd477619387db2b7607748cd51d98c4e46b28dbc031006a11c2596cb2d0001459e1ce84caa2bf15742ad812d018a1de2872c34f06a22a22603c70b180d2cb629f81b11659434614c866498134b1c54546c18d82189c2e89250980f2c9c0098ad29747189c2db94110dcd2cae35c86b5165630225ccc1b10a7e4ee2595cad700264b1c5954809886e1b24156880896cb0d445474b318d7e4db4b4f4b1f97362e942e78ba095fb2e645d147d18ba2173460445e58fa21792536cafd163e2a2c5364afd83622bf2597d69f162b105c88c4afd8e362bf458a84d7165d2c564f4855d0fa6433c5b24b0990524fc446e49e995162cc429f85450a862c7c58489e916292cb635384d70d7e4a3a545caef09471c6c57e925d104a471c2518b150a8620a2251c4a30e362bf492e8825219e1c2c5978b2d288a0d445454b9f811248c25b2d0c7151514f632491dc89471c6c57e925d105e1c7441587bb0c661a9c58f8b65161214f452c8b2f0d86128c0c592fa96cb1b9438d966a94b314f49a2471b980e2cc452c8b1515de18cc5b28b1f0362113438d8b090a9a43d429f8b9f0aba157c2668411285e02240ab80ed098a1af45978a8b0d3a0d4497d471b95de2d9458f8c07166206c429e8b2f2572135438d4f5d8112055a5cfcb65163e301c598853f0faa1c649168667173d301e3838aef165a301c52c8b150a4a2d9458f81b1082e157c3e990cf14b22c545b28b1f21f62f5c5844d21a37a54e2603ca59162a14cc45a4bf785425a0252ccb65163e14e459786bf14b22cc434e928694b32cbc35f8b65163e2bbc1ea8707165a192452c4bf38c6619bc3339229236d2d963848b310e162cb43138b2f0d3a2d9493c969e96cb150c5b24bdf829a3dca5ebc53b178f1b248dc4b9fa1ce1a745974b6d889a148428b4b65a24a2c52538c541245529b63848b308eb70a9c3ad4a598c5214dc20b86fb107620dc41e87a5233e1c74521c3ed0a0605942af4a33847e1c0a518c537252928768af925c94134a0454149f3a6b248124f4c453244d081610294ae819b0f1c01e8049019a05724efc52129de161c4edc13b1f8d03fe15c833081c304ac07080fe93ab0294ac98247065d274600f807102091ebe444843f0f5d258e19f875a80230eb4008495fa1e60d040e98a3310552566b0d86509293562c8fb92a48fef08dc14987f704cd1e161a78784928b18c4b3f46ab8d564c1a1bfc3b506fd24fe0b795dc885310a4ac1411380c6044a487c54b12b1242e31c9640839f1b840e748dd8d564d0a46dc6c72cf921ae35590d08fd318c498d47cf808a4ea23e3c2fd273d1e6609694c48e231a7c929430b86161c423b6c0730bed1d6e318931b03a61db2399c64321991c5631885cf26364f349254711844a0b7a387c6352b0919b62e885cf14d9182638580008b3b0cf41a544a5808e010c25245998f661f943e744498c7e543a222c75b178d110e03a92aa888349fc412843ba23e0d2e156834b1eb90dae323865086070ddc2e5923285f71b4421d42358bde038e30990cc81570db41c440138156004c2a88733046a1674362834d0156004c3998235106e038c864866d055a439212ac4170c52195211ac0130f8e0ab441c836b0b121b1434f880b086a0d343b98255107a1c7441b873d21921f9441d91fb01c61ccc00980ab0c1217fc11a8233046221ac4e88445133a0bec22486bb08821b6436b859b0b320c0c18084cd09ba13543f48377092227a43a680f921ea1c840a481b9012e05da220c86b0d3e1b142e585cf0bbe1774504928113d214ec26a84430882156c36d871108320c0c39044458d3e1b1417f956505ea1b6c92585cb03e2135450492cf13d10dae222836b0c130ab41a688372192543220ec6490ca10dae37080e30e6602ac11782311406163431c9198864318a44e840e38e66004c2a880ab0c12167415686c5069a20e43b98255107a1c743f2883b23f602ac009873301c6182446e8291046e154420e88db0c7a099c13193af039a485c13e81f105ea0c841b591310f310dae2e586d506d65512190c2ad0d8a0d3405580130e66182407188dd10721dcc12a841d11b618f434f8589101610d44ea8715107a1c7441b873d219220ec3d291fb0aa21aec3878320883b1ccc00980ab069a0ab44aa881111e2107246ed0e517bd1c3e3628291046e099c9d7827d03e20bd417e82632272078ca5286bb2bd2172c38795450d0a1a4406a85c305c60efc96848dba1ca2fa2304c0130f8e237407188390fca20ec8fd86090dc20a4411b87330026154405586c504c60734387913111b61e6690d8b448e1f0a4411b826704c6172c3cc870c8c13004c3e386090d760ab41a6883d0e3a20dc39e90c910761e948fd844d01c61ccc00980ab0e1e0c8431e87808643)) (q (ReplayFast.packedGroup 6 0x1a6c44d8a812abe13ba44dc15109ee18b435f869b0d021f5c0a492a5067a2094218911f2d09225e0a892c71412004c07d86f90d7e13dc35d82bd0d36283c416882b23f61fc43f28aa51136225c549870b155218b42eb9185279e4f7c36c8651076604c420d943e941f13dc19e920c94131aec1a88a8089df1c2c57f4467a6b6469c1c8883909821f94939442f8d721a0433d9621281a0e8c94084ef09e21724233821f002e53ac2fb842f13d302bc20648bd8bae2cc2404cb1b00262b123fcc01315b91e2e8e392828ecb135c000472187aa4982250cb3500262b82119c013154103ee34d86b509ee05443c580fb04661fe49638b352d3e175cb478b31107620e433b91fb0f664fd457a423389ee08ccb5191da8467054427b862d0d7e1a6c97d84f7046659da149d2c7150908ce3f2878b02a21afc07d8293000219ec60484a106a208cc9638a82873b0e74203431d8d0219ec9ec42338a9647aa07dc76502a21afc27b834f01f64be490640fb869e03ec99d815081f70544009834f02961d943c584f7057a1a6c41d8839106e20f48fd87a50f6643243a3831d220a0c6c2ff860b046619dc45e85dd0bbe20241bd88dd08de58641f783e903aa03ec060816f0e9a1c8402081ac917b054400984f710d6202635a8aa08ff305443c582930c111d960a882930f16000438587648f730ce44d8476589ee05443c5876509b61aac3dc81508ecb13dc0a8834f00261d949df82c28ecb054434d82bd09ee0d3c3b287b980260b0a3b2c0130d7e5a7c31286492afa4f8c41d8213228e031cafa87770eca0a223c5c4f702a21afc3c587f9067a1ee23fcc1510f1613dc96386bb10121fe457f4809ad465a7a3fcd2c705261aec3858af88f73483441290cf069e1bfa3c5c6b50d760544395d2c71606004c5564293a58e0a4a355c6bf2d3e4d649ef429382a21afc27b86b50526431c1a88013107220dc3f287190e5659ec3559131161e172c2e78771a50229b2395c1510526431c41b8719002613dc35a86bb254a2c0a149c4f7052620dc38c92a50e561aec35a8aac8e570a4c41e871d106e1c6441c84f70d56054427b87e50d7e44c42ef85dd0d36135c36d87b30d6a0af48db88bd22bd0a4e0a886bf23b61bec37f85f9069e054435d867b0e562a04149882b23611cae35a8a90852729b43f284a12262172c504415182a20a4c40681510a7e0a4c27b92a5104a433c863921a88530d3c21446ab8c5a46c22f2c24f20ad054627b82930c5a054435d869b0bca2e545b1837b0d560a843958b290dd2172c41691fb0f4a23740e687fb012a5a94aa2472b8bca0a4c19e92c716451aae2f289fb0d762e5427b8b6306f60a4c31686b90d6a1a6c3408531068a4d1c04d8dfb211e5714ac995b7289119d60ad937f0476099a338c0d326fd1796385815088531c0437f860523c50e3e903903085271ad49638b370d762ea40a884f70d7219fc33e8b7906f60a4c2a185450a7e2fac5e78bfd07ba10a49319577275e0e3c5078339013637d2149c6b509ee1aec5d4829316f24b1c59b8151131e262c326869b0cfe19f42f28beb07ba55dc5078671181e1b1c32591228ce31ad427b86bb17522de433892c7166e162434d867b0d5647ec43585cb250219d45718bcf10121dc2355c6b509ee1aec5d492c7166e162434d8ae31a621b2c1568bcf086e1caa33ad2810b8a2b8c5e781f1257519c635a92c716562cda2f2c3d5087218bc1bd8589161220a48c087cb0f9247ec3d287f90f6621ac1f783e90c9611bc10883b9018204ac2f242938d6a19d430285ff0d6a1aec5d4815109ee19fc33e8231141e55dc1498b7915c61b2c1a69393039a1aac9e587e088cf1a0433d959d0981054635d8151174a1924233958d0d7613dc35a8ba92d461bf2303c33d029610c4338926888cf1aec0a88aab069a2cb20a8c15108ce2f9c3c5869b0c0e557c56146078c0e4b1c58c4607869a2b0a253c34d1599119e23386b50f01119e25385330d6a1aec340846707ba181a233c7b9229e192424b84f70f1618b434d82eb254a20b4415882523f61e943d990cf13d21bf48d6866f16e225f44bd837b10d6119c23785db0bb204aca8c841b012e0fc24f4c4f70f164a9441691fb0f720bac1ee914f094e0d2490a89e90b9a21ac90bc34f15e527a64f4834d15b5485635c86b50cfe19f412092a324d5453e27b878b0c5a1a6c1758c0b235a401e56f834d242d1ee625387b90a8a2f2a3dcc78b0d361ee455b880186a2557a3dcc545094d1e2e25381510d6a30445f5853f17fa1ad427b853316f21e2c2a28bce8f170f743248625242a0bac4358c0f0fc21e2c3dc8801100650543284b2b869a2b8a253c6b50e1a1ad40a88b2b17d6129c32484f72d46054437d86cb15852cae59584a69c0f0d3c8a74b2b8c9213dc35c86b50d761a6c340867b165620ec41c883723f61ecc38c854921f24a945bc837b10d6172c2e69215181e2f3c21b85c308de50c42be8579200e50bc0b793af1c0d2cae37d86cb0d922cac1758ab69657476c56d44a7a4522cac41691fb09ee20948678b7510d6172c8ed8c0b10561eec0a88be70d6a304434d867b05d62f2c2e186c9086e0e4437f92bd094e0bc456f4b2b8d6a2cac60851638c4a0dec1ea8829082e458a914c6b50e1948562e585cd2502303a0a8c69b0d761ad40a892152437) (q (ReplayFast.packedGroup 6 0x2f9c2a186f917960fc43fa8b3325aa0ab44148c0b0c9644bc41b90c925964402414c2c103c22f9c4878b752c062e923fac351058207845f385430fea1be45e582c103c22f9c2a1895d1816243c5ba88291749257616081e117ce150c325912f10761fbc4ae88db07220fc416086f91796152c1a881e117ce150c1a98fa521c21a2c34b91290589257616081e117ce150c12083f10df22f2c2a5835103e20d4c7d2961d0505232e07981588df30b040f08be7029a0b040f08be7087e0d442a186f90a0e1fd63e6883d12b51be616081e117ce0f545ba43f1858207841f846738c9608c431b87f48c1b0d3456f44ef92ba1f3419c814f07aa183446585030df213ba306c2310672232c31b86730c192c8e321823b1fc61bda0f0c1e10a4630445ba86330a424afc5918b33067a1ba4412911f06962b7a591c1e10a4207cc594852318222e945ba8b23141608ec9638a790f4e0d0c07e83531dc12c8e1a29347013620bc3a08b2301fa4b1c53c4b23930a260c0be814928412bee1a7814b164507862a481e095df20dc3358afa83c358443848aef1822078453c8b292366256a594c35115bd07865779007015e0524ac389851306256c41b871916462ccc0aa8153236a0ac4015915706b20b840ee81e1141630141a2920c96470cf48604aef8a8a43ec5e549fb93f61bb2566c16f1be5299e0c18e8293f718cc5ba495ba0ea2b7a1f8c14d17cd0c5e321940285830b045fc83f116510b0632482c11646256c4fd831726322b3218bc31717aa0fc45fe8643013e08bc381495b8c920b0459182310672299a403c3bf07490fc61608b23067a256c1f886ec894f1b84b18851e862f2bbc5fe83170e0e2fe218bc64905822c8c5958317029e201c566431785822c8c3058317094d2cae160878516452ca63838bfc961f1624acd4b09904a1bb2253c4a70f9a4a32577c2c11646053c19e86e509fa056c2968f9887e3209488f834b15990fae1f885fd07d52ab62c7858d0be5299e88d8acc92b718cc5b146b5a4ba47dc46e44a785822c8c253895b17f220f435a917c92bb0cec31a82310f0620bc0a786e90cd60c7a4adc70717fa20f43c182c116462b3415686cb069a4ff2160c2c1239d225e115830e90d708940f44245856e091419842c186a621ac16089fb16c6564c04d8df3067e225a49ed0cf238e10fc2a0904b2409225e9638a6690d70d4456647f9904a1eae8e3914289ef026c0e98dd685830d4c27b82c117e11e9e084948912791cae1a492e28ddf18cc92f4609a19e45f227bd1cf0dde2ff4321860917aa500c5ca8acd0d964b1c53382a716c61ab42c4823b2b76073446e87e10e5213dc288930c8ddf18245ea8acd06a24b1c53386ad12ba256c395815302aa4624377472b8c122f5456683510d962d8c31792c714ce1ab411d895d12b60cbcb3691928c130d4c2a18acd04760cb40a486090f9a4ce237ec35108611bbeaaf957117f11aee041802a8d734a9c28146b58d962b32304c50307aa2d8a302c6e12c1913de32190cd172a10dc21c8bbb21f62f52277c6770cd218142fc86ee89b702bc01d803905c9054605782b12cbe0542233c5cf051d0816022820482a30544ae644238d8642f2149c63d2ab50a3e44b886a83ab20ac92e4151a3ba4a8a07dc1b1250902be0ea80af069e0d449638a7e815f07540a880af09ee18b435f869b01f64a948d68825219e1bf430287a7258e2bba07dc1d502a202bc07d853305261a042a286bf09ee1aec34d8aab254a209486786fd0c0a1e9c9638ae683ab054405784f70c5a13bc07d853f0d7e0af434d837b24ba2824416882b104a47ec3d287b30fca433c43588dd0bba177c019828f08ce1bf430183ef07d2030421191e10f56002c3a791d703a9119e340815109de03ec14984f7015e497441691fb247a151429986bb069e0d449638b2914d90a3e26d86db025211c2057c29307ba03ec29986810526145c587815109de14fc000867b253a1a0435d80fb0a660a4c5878aab0c124b1c233854509de054427b86b50722013c057942f08220a3c5848a6d069e4f8a147d23d0fba2ab2057c6b50c1203ec29982930d020544277853f00021ae43958645161e498c963851f0cf64ebc04480af02ae005c07684c509e201f414781e304c11cae34086bb01f614cc1498b0f15560544963851f09ee1ad434d867f0cfa19eca9d815701da131426584cd07221cac3fc460981f60544277853f0c112c3e96380fb02a2151435a8ab9961e004c55c446781f614cc14986810a8a1ad435d8b5315562dcc233835115412ca65558a8296132f345558c0c941f1afc50747f98ff229b2581c391155b173c4014aaba5025034175945305f52a2e416882b0fde1f94b4182ed2495119e07d853302a213dc2e786bf0d361a0433d8466885f1344555429381f6150c0a886b5258e202496384ef01f614cc0a884f70d3618b455682930a7e15141a88001160a10bc8d68a8a955b13dc31684ef01f614cc0a886bf0d36004c19e853f0a8a0d3c0008aaf086210bc3258abe95570dec92e926d2565283e93793de8e571afc3954a09ac0e225e8fb925c89df03ec29f84ee8e57173c92a880289df054435a86bb0e5613bc0a880fb0d76225c00985431545225e27780fb0d764b1c2a18af689df225c0a886bb258e13bc44dcaf900262a92277d2c70d76) (ReplayFast.packedGroup 6 0x24c426f8cc2926324c48b88c6b289e440665281671a350ebe33f86f681b734fc6a0917118d646c406d83af29da34f42aa8cc31a7304ec90943afa3621a1c34986950cfe129c1d78c2b01aa029c04f852c875f32940b68d1a81b735048d891e322e231ac34386930d2a19fc06d84a70be2312c8f583ae8be3012488043af815235048b88c6b0072185c20783bf100e51dc8f881911985036e8f18d3d236235048b88c6b00721a1c349858d0b2614a422e8d39092e131436684c1026603941fd839b2312312c020852d013e1cdc615802f016a47dc8f881e929ce330c66e80db0be204bc67c8d43041a0ebc39351f780e61c1c21951eb83222ad46614d399a7a201c69c849923d614b2134c6190c1e09a28f5c09f0e6e47ac61548078b1e164440351eb93c6026c5a451e3a36245c463591df8796530a8d8d17118d6185c8d88cc3027606f4065840aa3bb032c0de51d781ca00e402591890c2e020420551b19a82321c0c38ca4a32713843b284e4990f45c46358039031a06446438c4b00962ca28b8d171232615f469f5193a32618641ae8ab528ea09ea8d0c57d1985464e1b291708d77164c2c880370d75460603b81e8a2fb061c6a05171998605c468d4dd7a5b2321a1d7c3a71bae0ebc2408d38a2d31a5433f82e326e509762c6858f04b9456e05b80c31889453e2e785cd07c5451e17f89bea22344440c08183187544a6024804d050544862c6858f0e1617b288dc58f0b26086c10050c1a18232f2888cc7d032a30fa880c0390b26164404480e700554306a328cb8a17f0cf45364d079a0e32f40b894cb289e319a85ed44f00c25472803d0071989415e82b83bb0772353282bd35f1ab1412e2c6859128cd401e65c85b319a13f8e31686a52a5a4a926ebc3b5077634f2670c58f0b2650b263dc58f0b2215341d24c5d99c211946304c3d985630c42328c148967183c30c949b00fa0a8caa284b304c530460b98c369817165c6704c0996c6334259acb3519fd30161e78228974b2e945fec16f02ca3172114c22915592fe62c6859316652fd665d824d197d2fc6a2a826297cf186430782a104c52f566138d1b07ce347a5e5cc1b1976093c65b4bbb98f630f40c48c96974f32dc65e82c7197d2e969058c5e97430f3c5564b9580ea01cc5564b819a02338c1278c3296eb0ddc24844b380761864307826703c6035403e44818b1e164425983a4878f12041e34b63a8f632da59bd4b5197d2cd6632846519f10f1e1e3838a966708840f44b2d99a249dc65d4b2b99c6165c69f4b2981da52c22f8c58d0b1e17c256fc3cd155929e61e591de91b7476c8b888da94b300041604a0d867e2232505c6bf0a6e1a843b2878b283527ee3b286da93bf112c86b4989887e4daa4c1c6330d3a1744a07922c92bb056c0ab844d00425622492c04f00922492360c69d0d8124962bf840c8f0310cc206476f87ba103a37ec18b030a3c3a175c03b29e105ee0bd82eb0dfa1dbc2a28bcc8edf1c244ae46fd8dfa1dbc29f87808edf14cc1ee85ef0a7e2fea37ed1250df90c765b686170c3e184c274852108a60c7237ec4530a664d5437e870906a61dba0efc64103be55b23b7d0f502aa054c4c48453124a09043b749258476260c194476f96ee2834ac9809b22ae2e9ca44912114f51bf6913898685d705ec49282eb0df91b36025804f09950bae29982c306a20f745b692c707c61dbc17586cc8edf2d043b78a368d9b4b84319922d235a20ac5d086cd14e5261615382ff27f5260e15b911108cd1bf6299853f0df91e065c980010f011bf687a898314ca0d0c2298b610c661bf4b508bf48dfb299435482c30c961b1c37e4983815e0ac40e782c3276a0f8c1a8869d25d646b2492c92512bb151429f8bb8924b15140bd9125124a054c5a7863323524b1c5c081490212293c92f80fd068620bc3a08179031a3a3a492c5330a8a248c492942088cf1a2cacf43f386a650a218ec3f3091e123435b831c82f725744c18b35130a14845788aff0a8a2c2c17590f514da0524af3817b068a356c4de95e507c6119c593417b95fe1a9c57886330dd220bc3a0817b144e03f40bc8193235905ee578863315fe1a9c374882f0e8220b48fd83e3247a46b459381932bca05ec04d89bc87e713a4370943313be0fcc261431d89d2500422994e300f20ef47e3831d091d261687d85451615260e384895d8a7e2c82414c0a3014e18f483743f387e61882306c2f706cd0f8e5ba81e18c1a2ccc1a98b290c1a2ccc4c186f917ce261441490bf03c22574ac980a507c607cc28e495d83c2282c04d860d166620a40f98e0090530784505860d16661be45f38985130656543c09593234107863068b330df22f9c0f0878110524a8c56f92ad2592456c34181b106a225740f99003210e53f4a138e0302ea3bca4aec60d16664a8c53c9085068630444adc6430ded20d69a69084905318341a98b328feb0ce404d88352205183630687818a7e0782306c60d12b620dc86487810fea1be45f383dd21ea0524881895c8feb20a45d28bcb03c21fd441e871d14b120a64148c110fea20dc86486f917ce500c3219105141520a63fa88370e3220a23fac1e1179614ec3fa495da61a282a3c0c78103c120a619e89fa8feb45a456f46f99652078429b895b106e467c98541e183c22b7a1f8c709058107861a882c103c2)))) (q (q (ReplayFast.packedGroup 6 0xf1c65843cd879a19821e3c18504e234d21c6c0c3018a456c6698cfd01024dd21c5cc53030632b206dc61723c5033606d80cd28d60f1c8f540cd81b6219c1c6838b09ce0e3453a820b0f860e2c0668ce118c605bc60f4a758f8603343e7d49918f1139e273858d0b264cd46708ce88f870e341c582d909cf3384642438d8716036c88080cd071a139c242813d270a32ac0c094bf1919139e1c68c71019a036c0b18cab09ce375c61844e7871a03340b78c70871b03341c6855901b6412c2c6859109ce0e2403a8163293e05bc9bf8c2e89cf03341c680db2202412c2c685911706524a1c6c38b01b64404825905709ce1f3c066812f05fa16342c8838d0712117424287c318ce29d4393849717fa504c62d4bfd8f9e04bc22e82fd14ea1c9c03c8163092e2ff40b78c2d093a4cbc60b4bfd97fa3062633c0db2096139c62fc61719f129d60188033005e482c60a47cf99c2330a3e1c0db209603340598b912956020405144e7a17a036a1c5c0db2202412c82b80cd0b1a164462f8c6b0716139c6ac8d53186e52840628b8318f20e341c4803108ba0ef46a580470e4e1f3c35d81631969139e06d910118d60e2c0668c5f2096415c2c6859118da117424284e71a22343c6128c670ab203140188389077a34340238727093a320c0b186bb193d139e06d9101209631b42428a7518d60e2c0668c5f20ae139c0208cd70f86156461793af189d139e88080db090a117482580cd19d635346388c31018a375c2738163293d33ae88080db090a412c06681af19d61564a498c2f1bae5242675d10101b6121422e904b019a139c0628b91275e30ba53ac58d0c1e163c0188a7518e245a436a86652429335e635838b0b1a163c02087c30daa0b044b9897d0e16453a3e1cc31275e3142273c0cd01b6017c3e184e718e230c40b18dd7195531b691480da98d718642c6860f0b1e164c1018c6b042e08441058cd719d6452c0f44c6b8406163c2c98d1704120804679438ba2020e2c06680db02de059463c8c6b19690e2e88080cd01b60e2c0b7816518ce327c635c48501ce31aa1c5d21b019a317c06d91012096415c9138c6d18e212141c58079270a05946554c6d819a02f401780db0b1a164436a92972452117424291e9008e31b2914c58d0b220e3290dc0cd01b6412c90d816f2925489e0b780cca437033406d9101209612141c58079270a0594a4f521592f6453c4b74ce7842a08341098ce705b2345a880c0cd220230cc0b98d24a417307416c8c24a40f0a843325101a20247ae8f580cca3ef32b40b18c74a3d731d40b88d24a203036c8258617220217c4a2791e3809e102268dc04b1a3546c699a82e099db33b46565101995a0334676c1671a49334e06180bd1841330e023804519d931868be8d4698bf04bc624c12d1a212e46062946c94eb00c40198c608fd72e442e78b8e8f9f35643f58d4a819b036c06687cf2202032c30b858d0b2206f42c28571252e101a539c58f19a629d48a785d714e51f3e62f80cd1986036c3e78c5328d6412c6288c3918b21a54307867f06ca0d8c62482e30cca311c16494848f9f1f3c6294ca586ba09fa62fc86701b530ae2c6858f1855033606d8cc3187e0334433c5910b1a0f241c440cda09603323e7c58d0b222e0a066c0cd0b1a16441c68485199503366688cc70772317c9d78c1b0182219c3e78129025632f40668cc88f9f329465b826f197206fc6688211006600f4905826f197201245948c7d0f9e2e9617982711981219e66393af1836030462f8cd10772329465b82110066012401e86190c1e32ec5968665179609944338ba5165231f408f90ea974b2e9460d518d998232dc1378cb9037e317c30c86950cfe31f41798755197e0b9c194874b059a197c19c8a10994b332c6688ca5197a412c2c6859328d6332436a918d22d24cd42f891a1983652f465f518d8c1e2cb433283e2994b0b6462f93af194929d62c78a7519a524c649882c0a31315bc69c46618b1a163c330918ca2fb355424e8c8ea2e310dc23751018b1a164403c8388a17b16342c892969a8716046a14d499a92322685e84990936322285ecd45093e32326ebc58d0b221f6604187d901451aee02580ed0d75330e06d904b1985350e06c8d41828606f269fc35d065134f630b8408998702a406d86170b1a164494b8408994b306c0ba8cbe990f4b642634c6b871601e40834c4b8782120206dcd3f01b646846258ca501b615946438d409897036c2b2917c96ab1a1c349804b009e131a37cc04925cd036e8b88c6b16aa330c09d80db0df2185c6254b55a2e231ac5aa8dd69a77198c9cd4d0b827e0f2c27c4c4b837a46f406c80cb18f610225aad17118d606040c48ca50be2312a498c58d0b1e51fa37cc6f912621c342c7858d0bda350c69f90bd16aa34f466186d506c6342a68dc0e523110286aff80a099f34ebc20446f98df224c6383852d1a7d1be6498858d0b1e1be42f68d430e1a34fc5aa8cc31a360d9406c8cf90c9e34ea85ed17118d611fc2944cdd88fe14aa498cd3f126214b2615c65d0bd924c604f8d3f0b1a183c2c9893116aa330c26f8c2b1a3601d403980d901ae07a469d8cf919ba093c4e3841713de2ab43324d1ba2e231ac09d94d301b52d5604f917118d62d5461590bd22012d560b98d1a9263027c4f589311856026c5aa4931813e) (ReplayFast.packedGroup 6 0xee491f4097a0a202bca72405b88e6120c34c40598c1e0eba007c05b00b2161400780590e6e016c0598d4101be025c02c805b001e03341bb86930d2a16342c9867f091651dc4038d551a8e45f40889335079a0b846af948f02ba2df2088c0df001e4ebc02e40df80b602cc6a0809f00b214c433f869300b603341bb8d390921025e1b1805a80bb340405c8c5280b3016c007805d00b24ebc088405da75e353c05d8c5280b3017402d80b3019a0ddc349867f00b212440a1951080b301641b2805a80b3017402d800f006e02cc34386170d261a54346858f0cfe037c024805926a203dc04f80970a5606f48de850d0286044c9108406812f1a1c30b860f0b1e16442bb856708aa101c1d2807b29750176007805b012e017409d86950b1a164c33f8059020a46c406f409780b6003c04b805902230d7c06fd487188a02ec67e4097801e0176059947c80b7003c072805b198e02ec9d78c3e80b7016c007805d01ca325c00780592221016e072800f00b654f4663405b801e039402d858d0b2602ec0638c3f197617c499a82712319017600f937480b300dc2c985910df1003e06f80bf022204cc0a09477100e003c67d8c81017e33fc24e80e5197602cca4180bf019a0ddc59a8096801f037c05a80e503f6003c88d835f18fa30fc5d28cb8801f07ec06f80b501ca003c137835f187d003e0fd8141079a04cca3b880701ca016402e805b019a086c1af8cc91972401c6628369093a0e5c9d0879d001e07f210dc1fb01ca0d7c63e41fb82820f340999477100e039488d81fb06ca32f42c78cc919a2401c36a8ada83f7446c1b290c082bb03342c68c5d08ca1d9463c8c5b0b2e2f0a0a0c14101bd04ce06f8133028303040728cc7017e0d9467e4133819a050406f80bf016a31141fd8cfb190204cc0a183cb02221a1c34983fd0996340c27a849f08ba025e04b94d882830d94099c0df017e02d40728c3f19760ff41fd80e5079a09bc8038cd1198a012463e83cb016603341bb86870d2616342c78ccf0996127c5df891f16c605741109169027e29e2088c0df01ca044409985810ae6332a099c0c101ca160c66341118d0e1a4c088854b0989044606f80e5022204cc0fd814118fa15ec64741fb999215ec6aa41418aa202fc05a80e500b20174066858d0b1e161461f8cbb198a0f341378369093a401c1cb8b4d177e1e541bd87bd09c104ce08880df0182039430b8cc71a9e159c203411181be02d406080cd06ee1a4c2c785910cfe201ca808c8b189e35346a984051aa2126c0cc8ca90be21244637846516f9037e06f8c2d01ca306c0888c13017207ea088c0e518360fec10d40df982e04cc60a80df028204440d18c128223127c066836901ca306c02c805d072606943cf8c290e7209e40888c1f05de0d5c61241418266039460d8c35071a304c1ca8c2f018e30841378c1f02820f1c2b38c328283305460b80cd06ee1a4c34a867f0282050c8b48c25187a124460e82e50596284a1e3c0e5183602cc0de4395986a0e341fe8c12871b30d40998c1701ca306c05d80b9185e30841c683c7072a30ca1e3c3cd186e305434a867f0282050ca3b9169184a0b94618951518390e560728c1b0166534a1c6c0bb185e30d40728c1b0ade033405983770d2619fc24b849d1862050c1e584f529a6124a10dcc2f018e07ee1b28c20826704cc61780c7184203941b28c1a83b704eca69413381ca306c0ed81330722185c299840e83b7039460d8c170be230640cc8133a31230d2072c0bd016e0394a558c130266305c1fe818d186904ce05e80e5071a52ac1e68c37016e304c1378c1f07f630b42d981db00922ca409941db819a16342c7803b12d2165c60e4133817a039405b8c13295630641fe8187186903961c680c501ca2e44024826f1a3e33bc09981db195209c40c28d2c83b7164c2c6933519be513c637865f0492550a099c0c501ca164c1c6858d266a337c5c8826f19de06fc040805b0e96076c645875502660bbc69683551a1d076e01b86bb1a3652b2099c05b05e61d52072c0cd016e07ec0728c4d06d20e341e68c590b26163499a8c410b2e00dc02e80b30c2e103c0ed804b02660f2c2b4813908ba01f41c0821b0f1e310c3ca8394826700dc0fd8593071a163499a80b7188203940ed804b189a03341e68c590b2e017405983770d261a5433f8c51078e1204621821b19c201f462381330f8e30e2240c0cd06d2165c1ca87970e9a1e44a678381057a1174232912718710f1e2128427016e07ec1c683cd18b206e449841db816e3134066838d079a31642cb86870d26163461d81db0796109462884c7093a06e45da41db816e30ec066838d079a31642cb858d0b1e076c6289477093a2efc2d9911b1885076e05b8c3b019a165c1c6805b016616342c7911b18860e542d9879d12d61d5c0ae937b188d03961c680b703f61a1c3498807077e0fe462980e5098a15cc331945a81cb02dc1c681fb019a0f3462c85930b1a4cd46208597100e0efc1fc8c5318ae125c02c805d00b60ddc349867f090231442aa83c708ba1244270813301ca04143e08737057a1d4412481da878f314406683c708ca52fc61c43c78b1a15e45c741fbaa7a0e341e683fd078e07ec0c38cb483f7164c1c6858d266a0ff41fd83c7030e09bc0668c9b1932329c1ca81bf0f3a1d5c0fd43c7871a)) (q (ReplayFast.packedGroup 6 0x2bc3a984a59176004c96388d488270ef420992b910da09c438a888c882720b454591fb108e1fa443743bd9302218444081d312910afe34f88392d461f9421182bf10a2244422584fc857f5a8c226848109fa21b20e0c0e10ea21e7434f86bf007200f4497844d09022584916882b0fca070436b84cd092202bc43d877f11490706070892f0ea21e74226806b007200dc01d803d00da01bc2eb82bf12ae13e49018491114a215c057809b10f60c3c0e982ff1b950386035806f0ea21e7407081c109f2112c266862f0d3e1afc2ca806d057e1b5c40e8817102a47ec38c90cf0b3648b44b086b3077a25442c792810da217dc45292030026215c46481d3252221ea1dec54323b50afe2e585cf250225420e0c69f007200f40e0922d1312209448a90cf0896124433d81d112a2469c54588a483a301ac00b87c2838300e401e83d50d7e25843598491086a1a5c22589150a8213fc3e6883d0dfe0d244528013077a2322070c0e106920d4c0e840e18df207041ea87510f3a1a7c35f8039007a03840e884130b96129429a86d70db2133415f8491015e1acc13842bf88960afa29ac5370f3a1afc3a88039007a207440b8815103e47ec8cf878b0e3a1fa42818435083212442669288894b222492384228827074437c87510f3a14dc3a581c10d3e1afc2c4802d0ce62b243c587c90f9a1f4c40a87bb101620f48ed8739082613548e9853508461b6c2ad84a505e20eac2ef888f0552457a339c79d0d7e1d4421a843f082619cc27e91db0e731f1c9da44fd907620e48fd87e509f919ce3ce87510b9e1f1c3a641d18df21d443ce85370e9607041ea86bf0b2a1bfc41d8839106e47ec3f2919f1592222421a81d109fa172c2e784130f8d13f634f8039007a1fa436b84cd0922106605786b31119104e94082bf9186004c44e41d180da01bc2fb88cf124619cc39c40e18df21d443ce85370e96165422e806900da01bc27e85f70866210c04d82bf0a6e1a7c35f8039006e00b401d91db0b9e20e441b8e0d1bb636243f2919f0826106486f81d303a2038436b42bf8ea21e7429b874b09fa01b403785950bee1a7c35f858900d600e49da928109f2248c96387af09aa0c3c15f888289fb13f412081c10a6e0f543a8879d0d3e1afc0358039007a01bc41c88370fca467c5648503086a052419886830922133427c86d70b96173c94087c689fb1be40e085370ea21e7434f86bf00d600e401e806f23b61f1c1de86830d2e0ac424884cd09f24a042e586d7103a47ec3f4870711190ef612084fd07791f1e38389808df31d443ce85370e96070427e86bf002e005437c92030f8e1f3441e86ff10ba21240ac87fc90bb480c407c013108d1ff61a491ba8f8f14dc88e46f98df221923a5c62f0c92175c20b91832d3d1be60888986838314dc27e87510c5e1e7434f86bf0b2a01b4037922b22fe203c0e0916123b60d240a487c70df2480c2fb874a8df31e7442380130df221223e3c7510a6e45840a4862f0f3a1afc34f81c122fe13f43fe87c706761e123fec3490df11f1e863888e8df31b9412083310d0614b437c479d85821d443ce898d254a2094867853f218e22da3cec8ef05821acc24089430a6e0f5438381e10c92105c9308929089647f43ea87d3233e433c564878f8cde46e23a8c7510f1e25c23a8c7510f1e252a3a8c7510f1f04cc32f870c8ea71afc01c803d0d3a4ae441588250fca471c36b8423099a124421a844d08962b2448847518f1e01b403788e10f3a1d442f987530d7e01ac00b869d257220ac3f286d70846133448c844b0da21f0e1d192648f3b23844b686490c52105c328870d0ffa120486789330f2f14dcb4f478f80d601a401c803b007a01b403785cb091223844a589710ea225b421984171156004c46692c710fa0c3c17f8755a05a3b64166906c8ea300f401d8489129625c447087510ea71c1c4ba4751a5722094867853f218e22aa3a6c5cb0bae173c3a5c9230e734a049da472f9276175c49946f980d600e401e806f091a4f442494661854e0bfc4af465f807600f435b85778c7216ba240c44d007200f435984808ae701ac01c803d00de123487d84f88ad316248f944f583a655a2273c25120451206292849288e718cc91c4455833a065479344499cca066471344019f7e0b347f043cd8d2e124a1e3c69709210ef600b801502b20cc21d7cf69269e3c6a1d2ceb72c563dc21cacd7d1d5e059474e4393825a3b6a1c6c8cf002622c21bfc8bb002623521afc35f0026233409988d486bf22ac09988ba850722bc940889c84eb228443c82ff128509c645d888d05fe2632110c1d30136372a10dc8d70a8223620fec8df0a6e23620fdc37b21ed075e14895e882bb160c7d94141807200f4274848c82671ac42244111846e190ca4d409d809a012430f8282801b02fc12781d70ea61d3c3c9872f06fe003404e40df808238f40228f3704de037c89c8111275e0982088c0451e6e037c89c8f2f008238f41378f390222093c9a88d9a8223037c4318045008e236a06fc0451e6e010471e826f1e72037c3098f57192632442df8f61022255dc31c915126a23cbc6cd824f10ba165c7a980ab877a02aa088cf57008a3cdc2df8f61008238f413c8f5104de3ce4088864f07f63d62088c3511165037e0208e3d008a3cdc7ab8c93192209d420040b38c9e) (q (ReplayFast.packedGroup 6 0x19242eb93d327f209341278dfe82831c1c963838c81c323bc00a8039007658a407e80e11131026601c803b013205040fe837b0222078443488b704424b1c46982df069a0ce401b803b007a40cc83f8df506aa1792110c7a3110d0786088814106f601ac01c803b007a01b40f0884700262124963830f108a0bfc76b902b059a41aa0f0c14103c20dec0998037007a01b403787070bee088445841e182820dec0998037007a01b4037801303c24b1c38388cf0bee088632485d7044107860a0837b026601ac01b803d00da01bc18781e10e0e17dc44182f10c9208863ff8e0904a242420f0c03b007a0bfc0f041fd81320504099806b00da25c4455835f258e0444187887d10b60bfc01c8037013603f46bd41e183a640aa0a0c015120e226400988c1258e21d4070c13311fa075c426956b0e0e240a04cc015121a263435086bf00d600e401b803d00da22ec1bf92c7111a0c3c13880e1013237bc6bd8c2308c611949f740e1802a01ac03784fb0a6259ba04cc015121a26341bf92c704e201b4035830f111a00e401e80e1013200e401e8edd07ce15fc83c40e1802a24344c6837f258e09c4036806b061e223407083e7007203f42bc8ed881c300e401e809981fa3b5a00ac221057e005420c86b703fa25d40e980af01c2026c0358037007601b418782711b95005615f86b7015e088407080370076005404c88cd09ea21c204cc0990282148415f80af044203840f084ef10f1078600a8221057e02bc07086370d360ef4412911f2d2d050611080e10c6e0afc34d80af03c200541de882b0fca1afc04c8039007a12340a084cd059e1b6c8928274877b43cc374833b10e1005612082bf0d0602641a98331224a005c00a8158859f0afc34d81e101c248b441691fb13121adc0578221013221dc48c84130fd10afe0fe81e108fa129444686a303fa11f40f084a501320afc4a383bd125a1504167827116621c2c4c3447d859e026415f822103c2038434e847d090243cc9a4887906764b1c4624481859e026415f81e10d7e00e401e882b0fca1b5c36c84cd05fa124434b84db04e911f634e86bf007200f4916882b0fca1b5c2668491084710d43b442cf81320ef415f81e1007600f42e58489059e104c385872e8827262448c85d70e16248a167c03d0076172c244809903fa078438582ce877b00e401e844b09d21242178c87d0bae220a167c9750bae261a110c2210e160262110c0e1013200ec01e806d00de088424486b70b5e17d432088650c920afc4288721121e213a15fc039007a113429084928443026411081d7224a2142110c06d00de17dc15f822103ae216a15fc1d710c9088607083d503fa07843249261044224b4b5185432d3d088604c8039007a03840f081fd044213342eb869f0896124405782bf2d3e2cc48bf8270857f00e401e809901c207840fe8221099a112c248867b00d6005c2998115239508862eb86490c5e1a7c35f80370d564f7c9ff8541103a205c3f887190ca248b41f3892d09d238420fec709013107860708099007200f40f085210a4e250c4c681fd1252112c27484910d361fe491641fd8d9210fc2a0872121d2192435283e30cbe25c20f0c0e1013200e401e8141125207f44b886b70cbe124c0f0844d044107f604c8141125203840fe898d0e0a12040f082219286086e324872083fb038404c814112521a948928a71128503864778099007600f4036806f01c2238409984890d6e197c47985cb0bea23a434e864903fa148446c8989121e235a0fec6bf007200f424681410926133446b844d0dae27cc46c40e181321a7c2c486bf01c2133427481fd102a20949ef88e924061c1442588f30c621b9a0fec8d7219e1eb489288d9043610fc8e986ff0e520bc444940e18d3e00e401e848d0a42149c46c88f3131218b437388d7105a112c3f78491121e152c33d88e51606130204cc0990f3a1d444498013117e4b1c43980e111e618b415382ff0d3e257c373884b1056480c3f2957311d103863ce80991126004c45f92c710e60bfc3a8869f090207f438388bd11d102663ce87510b2a038415f809909021c1c39740998ea21e7415f85cf0b960384167809904424b1c45780130e350886057806b007200f4037928109f20706248844d0a59026615f85cb0ea21e742e781c100d600dc01d803d00de088495c8825219e0ef49018099108a220494084f910ee026c26a8e050b2e37521dec5d70e9a14ec99042cf80d600e401e806f091a15cc27c9281126d02663ce81c10ea20afc35f92b910561dac2e785cb0d3e02649408861115e074c1a082ab85fe0a9c167409980da01ac18792b910561f9434f801700de13e408b8099108e158442740998bbe177401b803b03a6026436a809b1ba902660e992b910561f9434f8039006e00b401d895f1b963afc36d8f2d054e0aac04c811f09aa010c39a42218ea21e7415f85d700d600dc01d806d130e2234901886d061e09c411042bf857e480c088870c857f03843ce8751057e21444508013118a4b1c43c87e9279a1dfa15fc06b007200f4037844d09020afc1de80af092234c427c43bd890215cc15f844d03821d443ce869f077a21b44468a0d117609c43ad43bd8d7e4ae43a9882b0cf611f43f281d108461b6444e82ff10ed0afe3a8879d0d7e03840e082bf09fa0ef420991a689fb) (ReplayFast.packedGroup 6 0x21fa38dc34510bd1c46326871114da189c017803507aa0fbc3d087a5238e20b491686690d52141443f814905621c56120832e8e230cf44bb8627005e00d4471870587aa1bb48c383ee802b005453c46f9802a257236bc01526011ad600a94208d5b0054ac4469b802a58fa1d0c015074119ce00a919c8cc300548f8465f802a54d231bc015236918c600a93c28bff005495045e5802a502a2efc0152ac1177600a921c8b63005491745ab802a1f6a2cac015243d15ce00a881a8ac300544114535802a431227ec015235d13d600a919a889f005422744ef802a204a274c0152279136e00a882080570054015407d802a01f226cc6e30dc2056a268c0150c7a4f0a252c25121d5128e128824d1ba51226133823d0476055a240c6932526033223ec62d0d3e4a9454591ac88e31a4c344868f0d024292234c5511415119e3189308812f050c04b406f846201ba18ec5470639118e34b8466840b00cc10244618002226a22fc6ad12c5114631e87f6888b1b8c8e64431826a06f2217c13529a510a634e8ba286bf1a7c1af43df8752540a049c3df012510660578ad8882b02bc94842e7815e0b9a171c0af05c5037e02180de882702bc38843d3815e4dc21dec6252b210e66a9d9144871b02bcac74383815e47b21bfc6af26950d7e35f957c80070494001435584160e6218cc71921920aa49dd85ff06310cee0c18e3a813b01240278409013a187c1ad921885f35a7c3bd93ce85e3184c20442ed831e062c71e42e588061882170c0af05c904de09b8115023212fc9d84097a37a13e202dc13f00b6025a168c6250c4e2b5a167c3e729a90afe37182b1264d0a3e03a80730be90a1e35f86c717c50a0e34e86a923a109d61e58d3a84e31b0c26a93de844317442db96170dae194c20e8207076e04c4063872683fb114489d41e185224c3a0b0c02302c1075e05782e083a30494091907c8163005434586970d9a4fcc0154093848602c4049414188e219a42344133848209ea088c64304c2099c0e281ea81c30d64956409985fe0f8a037c33903a611149f4406d859a0b2c6f6406b8a22057a034c343086100f6353955e80770fe42e140398d9214eca0c4037815e4422016d11f219e14fc214401990761fc420e40178c92194a00ac015006e026434e80e1002e006444c801311824b1c33088748033005c01b80e101320064016888f246e20b444991fb085e0a3c91e889d0b964a04457402d8032005c0708037258e21bc0e986b51125006600c8037068a038200cc03701321afc00b858900261a7400a920d105a20ac8fd80390076202c21a84370872006496388c3118a153445f8aab247a128a00cc03701321a7435f80170b12483441580390076202c21b882d23f60e0c070802d002600640368871110621dc1208353053209ec1008873283a0a3a01dc09905fa005c01b920d10561ecc41691fb0d7e03842c4802d0d3a19dc15284db27ea21ca01cc099002e00dc906882b0fca1afc0708589005a1a7436c924b0db656a42e5803910160a9401d84db11024a0443b403b80d601b418780af2cbd00e601c803d08c2117c771402da1e60d0417f82a72c85005e070803701321a7435f801500d600f4036806910561f94016830f002e23f4455887d05fe0d040a086da802f00b40348825223e038404c801700265a5c4374017805a01a441290cf10561f943b98017006e026434e8015007600f408885ad0b5619ec34086830c2a18e409981d100de21ba0e8c069105e1d0441587e501c200dc04c869d0d7e0d040e886db05fe223c44983530662052447341d1806e03841a0806d00d600b418780691056005c04c869d0d7e00f4268828302831dac17f82a727f60b442328d0882671afc44c890110ea240c2e282ff054e5a7c0f886db0a660be4266810d0936131447b4111805a01a441587e5006e026434e86bf002a172c36b811109a222643bf8874822301a441587e5006e026434e86bf0b961b5c26686d9104a433c41687f1002e038431a806b0032044417f888f115e227412083530bd21b4445886492d3e4f9c299950721a504460348099005a2094867801710de22042f4806fad6a220a016c06910561f9441687f1006e038431a80990d3a1afc00a803b007a01b403782bd015e4b1c08893a30b5a18e42e585f50db21b5c17e84cd09b61a2c34b802d118213440e888c2805b04c401680131132210445884d90c92194c143943e822322ac00988cc80d300dc070863525be026200bc03701c218d404c869d24f200dc070863501321a7437380370132469c1a4806900da01ac03785b1226e038435f80151056005c2e8811112da22ac14c801304f6090446641118b1600ec01e85cb0ba216ac2d68639015e22c448188830682261200bc82b0fca20b43f780370132469c8ed853300d61a7435f80170db21b5c4018805099a0e4424c82ed113a045426140e1802a03840eb884c81c300dc04c80e1258e075c42292c510561dac1e9884681c302640eb8132813302640eb8868813300dc00a89070d4e026445b86cb082a234c9638353110e00e407e83511dc1026601b83410676221c96388d2806f038401b80990222212a099c80f109100de01b80e1813223ca01bc099006e04cc470403791de0384439869f0d7e18c40998039006e00ec036806f0e0e0b7c0a085f705fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40a225cc4b908e11ac6358863f284a48ca234c43908d11f9e52c8b928e031dfc532877f22622912222c39502e61f9a1b7c6d1098d0a5614a863f0dc60d4c120942925c61ac431f858d10320dbcad74295a88e1ac4383863f0a4a55fc1a982410e021114acc95370529162e29b93030b15111612094470a4a55fc31f858d0dc6438434582b90c42588427e405186a64384222942900a121d672c8f67032a3c62439c16b02da35da1cacda3072921c67838f6903123922437c86f033606140cb8e2690df0ebc0c181811c61115622484550302061c71e444990de1154224486f9c823bfc0d18f728a0b10e429b85052d3921b61e2843290d33c3c7ae8e3a87d30b548a043038c521fc43d283e906061942433c23710cb1634320862090c3112c275849090bf039c98a40158092005242ec1c503cd216e095812f02623ab242bc61b081111de23b852a90a30224427c08f04fd026604c82c288ab060c22a484d9c863d8c0c48f009097133c5eb853b1629212636485452245211e74f8f6902de369240bc021102d21160e482009087269c08789e290830434907818103123942411d03f059641ea215c81f0855208603d84328d5f01e408286ae885710ac4f5481f8a6e14ec4f048158552205240ec16902ca3ac240dc14b029a2c423afc53f0ebd1fd60a581b10fe9205e00f82ba902b0a9c5434813854e1b2cb4e480fa1ba301a3d7c04d043e01f22d7c7af2b5e0e1c2d748038f4a467c38e87568fff446460341c7838e07b23fed33d2ad115060ba81731d7110ae2a089e2884b10ac212807c8ff3184ca2b47f78fee14dc29d8a4a8fef29542a08a4c8ebf150cb2744e7a076139c12682531bd5139e2738dd88e6b1cd49c08dbc8e6b1d7c0b887348fe7289c1a68a1a8fbf37f4775816f1fed1f6e12987c98b2e1d423e3c14d13711f0e1278df88f83185489447bb806a00cc0178dd08f6f070c0f78295852a09ea17ac6cb05e916be0e385ae8f6b40142cb8ffa8f67047403e43ef829e0fba3d7c02700520aea3d6cf110312394a2f3c597076a179a3d1ca23054e2a12382c27707ee1882280d0c9233e053caab85010c161c123d0c0af056254ba3cec77b082e4bd2220c6a9066e11023bdc53f180d1da6818906905963b823afcacd1dc11d6e0d893b88eaf0f54314841714851d463ab8a030e1227d44d4870713fe14fc0d8875129bd1d5e4d4875713ea1c2c50089ff0d3a20023abc9a90d96280434e83510a7e4bec31989ca8ea70acc0f4450787aa141a3a8c83d0e3a157c20b89ca8e9b1a64245837701991d2e07381588e871a844fd473f87aa105c29c814d0362445c28147398476442a39aceb102e635fa36dc2ff0d8a1b6a397c1751b711ca632187008e370254142910a8e234654321823b2b760d6c88746ed8c861bb437b470186a64b8a376c68321c10b8603c91528457089411582e08dcf18cc9f688888ad30aa42b446afa5e2123a300d36914de1abc5ce45f9844e088c13045b9870e0e2435b848e875b04941d6849d2325162e35f85370df50c6619b83188a0b180c300969089cb184c83794fc87df0f6429b927c8167085405943d98a6e20f437f8537107a301c99187070a6e20f499d882f0dfe1c0483a86670bf21b9c57143138d661242169c105004a079a0fcc0a5014e007c1ec41d5805e00d47048def0daa381202bc02f006a0b4a02ac64b2409014e041815680a30ae427e4007977a1022002c14103aa1c244c5858b0c96001448288ed0c661c443d087a5219e20b48d383ef0692471c31983d5245a1fcc37686690d520c4c282888511a2052438940058e12262c353871b0d4e192c3638551000a0144029805700aa23b4319922d235a46dc41684e50fde1f043df8757000e16e41a881f88e371ecc415916b07d71c2c1f141d58e12262c1f588ed120a05f6353817d0f6607521f5c7091316449447689410c660f5421f83eb0f42471c2a084fe8e230fac1f7d12512810fae0178035267d05f601a803122e105060a0894f07de1c244bf414191c605f449a83ef12fe25ec1ee81410a4a17bc38890fb0a661d0c48e81b10fbe4a120a0c17d126a25ec1ee86bf0aa20fbc4bf86df006a0334017803311fe05043da87b723f61e9440f88dd07d644c44b38411082e172c358863f0b4e25dca7b840929ae1992388c17d126a0f741f7897f005e00c429294f3029206c40bb4141806a00c43b2814085a7105c1f5417d82fa1c4453683ef12fe00d4384870712f6253c4bb85372d3e20ec41c91fb0ed64f3c4b382d310be0cfc39442d392f600cc01888ad08de21fc35182a705a51c464bd801311591c1633b831e82fb05f41f7897f11c618a4383897682fb00bc01a8031029a05f439f87a5267e238a237c64121dd0fbe01780350e22238c31983ef0e0a24d21f7c8e30c661c442378977006a033401780330dc20f7438d882d0f4a1d7c1f7860b04ae55dc42f471b91c618cc37687118e2224d4017803511c618cc1ea83ef0f42471c1a28343067a217c43f8a6d2b9a0524946471188de25dc01a80cd068a217cab890be88df11bc397871a88df238c38889350c4e00bc01a80310dda20b4415882f0f4a1ecc3a083eb02fa105c0a4894f224a1f5c47f84350d4e11ba397c8e30e2224d40198035067a29b411d834310fe3f8c1588967237e19049f04729a58e) (ReplayFast.packedGroup 6 0x5a3420448d1ad1a1a6a107c8d11f7a083c7e749ff80e607a2458c8b113fd2b360098abc941b28347d74ac99c16193c70a4aaba02e3f74327900c95173d8c7ba864f1ed929e684f8fb702ce404a4aeca7912ba3adc0b38ea292bb29e40b8895c94f33ba47fa81631f3129d67688efd0c9e3bda538d05d2146193c84c4a6b825a048479e4a4b92b64d42522c24d04a236ca521cd2702ce32ba509c34106662bd215dd4e90576072c1314a0d9f06193c7dc4a0b80a6243a2e2d543121d072602785c5073e0722503c0d92715280e312862b0ea128063a981ee92eb28044ba8187031a3c3a500cf711e4a066480949ffa29a2daa0afc0e702bd248ea3e93a48df3248c37c42c9a0ce0b246f449fb9b6e3ef47ea8fd10fb63f7a4a8c52d0a62238e226851e91672c9419a8a6891132224af6489991321d42455c8e312a1030e45988aa8177030c05d49f593ea575caef49f593ea05cc0b888871ac527d679f953f0fbd22ce45995cb1e710b2682d90210fb6418212fc2c904bd27ce42e86209397197c17349a98156538c204498d856e00aa164c2c91d920b1c75e488da2222eea061c0c31119261e0ba8da8930b05a40b58dfa91433a9c0ba8db090df21bc450497f92fe3c2c72681a11f3d25fe4c2897f1c6d26160cd81951e9526067338f75032a3ca246dc16702c63bb2467c06700c613e2439c40329ad213672e88db030606047194841909a21040c181811c55210672a81951e290e9643983a48677233c420833b241d25fe0cb8e7c92f70f2c2194977889a43924bacfb703023d7a4b8c18b031e38ba37ec961121d1726202826f0b910ebe37e83ae92db105448148ddaade209c0ac84fd11b9258e79281a11cc5252e82d89631fb5235646a894b1af205cc76548d59fa236dc0ba8eaa9113222446a8e3e92d7561c8cb494b82de05c46f04949918224524a0c2b113a924fe49f89411bf605947cc494182ce2502222c949088a230a486c94b121925a67ce8eed02d237fa3a9c75305c5245648a8ff88ea71d4c16f4967a016425c0b98e0a92c705cc6f449618a1a14b24afc23909dd25760b58f7092af197c17149519e52405c0cc8f74859b4e4c20542c984be0b341649018929f04fc9c2488f8086223a46ac18d1d11233e4208f0e9183238c46088d5031a06047c248cd919a233c80c821120a521ce7b58ea302ca3612222c1751b810e56222839510e658e474b494bab8637fc0b78eec929305c40b98d82928f0cd41a18a90928701ec9ce494182e636b249fcff51b8a05b47b8493b9e4a40040cb8f70926f51a469e49358b06025a499cecd02d63dfa497c12d22b924b66e0816d1ed924a6307861904cd248e00d8156923f405470a81732141247677281631f29246617188f6922b3f443278ff09223184c91a490f9222243c75b4911abc205cc0b88d84921f24fc6e2490d9ff23aec0ba8dc89163175c2e88b66823f22c408f49078362176a481c13f248124060e281ec91ff0a0413f804d0c3e08fc121844e91fb13f4204425fa036413c1658eca84b7097c12d466d8c9a19b42eb8a6a89271acc249444f8056113c1ba48f7a9fe1adc0f5440188023aa475682c71d5d1d5647b87551dca0b2c81a48f78eaa0b241638ec48643189c31583208fa31f44ae38c0291cb00c401a802f1b0102f605e88e4911f011c447411f823e3a2c0918eac91e7175c50348ef86ee0334a71926a91d33f947f08feb1f7e1f6c6dc48cd919e2332473c64d0b1e17b459640bd818602f2472c0bd018e02fc6e048b78c9e22da471c8e30302061c7b048e39e2606347dd48c18c9e2302470cc0917961d4246fc0cd04c2308467b8d050fb6335246ec089081517661e092008ba717642f085d31801120633f8480875f3e8c0c08f4e818303041d743cd8d060f3245bc8b71cbd23064608181030e3d6245fc043117d236e72581891e1123660c88e248393072401548d78bea17b411295b091833ec40c68f0a915f010c460486f818622ba1d7c3af10de39040d08efe9187230c75948a1914222ba46acf01030e3ce2469c181031606347d248b1824e22c2468c20d04263efa450c0c71141233e10a820d0426232481748cd919223120e3c1c703da164c34c48c9840650dc43c48c5841e085c81248c39d56193c75d48c1808e011479948bf808a010471448ad808622b23dac7b51f85100620082c905963f0245ecf41031239d245dc615047e08dc97748ad8082389a452c21711010e4e42d839290e33c340c58fa08bb722b4160411f8252049c08f8f168bab178c2ed85d5180103064378871031e062c71240bd818202f40628de4818336dc0608fd68177229472a80b51b6d02de05b88bb018202ec6b448bb9b8202d472f40b7817a031405b8d70916f3c840d1900c916706240c68e6c916304b40908e8c915f4d8c9b08e6a915b17445f648ab9caa3c540d18fdc914b02f405b8d6a811b090c046827c85134bfc144488391063a4a450c0b91cbd2276422913905cd226e85b8559217522662eb85cd140d224e1278750911f010471a47c9849e1f22446c0b9017e35a2444c19103123d82443c19103123a52442c1891b35220e75081971ddd22061dd94c690ff0b8408a487d8dc2153a43dcdc302da3dba43cc87910f60854103904890f721e4822820b20a521e610482170426411a43bc2c9059a)) (q (ReplayFast.packedGroup 6 0x425c6fd9093076e031424e83ad13c61efc04d841e98274b1c4524a0ba35206fc5998a0b06a6062a452c8a506860d144cb4a0b941656cc601cc03068a0cf44dd4c0393fa0ce45924a0b81da50ac5054b338a9e145459949638d4a20020c5c18b12c658f2599c4d92aee1c3254cc6a525f522ce459833d06862892534cb1100262aea521caeb00262a624ffc34f06a22a1a4b3c36103ad17e61b385f9061d22964fe833f14d1212632488489137049444d4111a88e4e3c088489b82623c5a3e1c8a5206e1f0c82c41bf837e226c4b3853f2856304c7db816b1df5259e44d81bf12e9179e5218ccc87d33dcc0cb8f26837f06fc2f3889b1826217c1f481730a7e404a474c427085a45522f3c90f113654f42f3489b837e153a410c64d0e190fa67098e0f0aaa37121dfcdb51042372214ec689091506fe0df829d18760f14071c0e329e50aee1ac80c0853b06fc61d895b0d0229aa0dfc1bf18760a741ac82bb2a62450461042bb85760d844ff85e6857741dc48795d101ce0fa48668c430c2a0d64011832902ad0a7661d81bf062e57441ac890f275e078212cd01302e23bea0e8c2bb0d3106fe0a481d11876511c12c85e7180214cc28983bf18060d9caa188e902aa054ca1495312a9a00ac2e28967184650ac35986af184a45bc14e954b04de156444d8fcd183e3f140df900891d330ec12c83bf03a2300c1b38c012a86259c2e280e70bce1454a2381490bde21a4a158157270a522420480b7004201e415e943116660a74aa587bb0ab2226c456863711d1300e2f3835b06a627fe2f78c010292564c60189d305391bc68e189bd067e289a2f7c513288e433435990d7182e49c21dfc2590bce14549868c3a84b317bc61d836703a20f7412c86f102aa054ca14802b08b20efc9cd46f1abce310c62285c484b317bc61d836703a20f743708643062e31143108259121d17be0e883dd1876313c628907707ba1bc42f78c468de341dc19283dd0a2616ac3788c4705c2511c86b927118863f1c436802913fe075a628c6432291313e0e883dd18764c3483b95e71886311e4878c4585c24e12621d4470d66519c9384869a75e02244344c418fda42124a3c947142130f60f58260803300646034c3b83a21c323b6c0750ed930e61a789c0984b4334359927101560bc260ac85d04f9300e8328c1504a2300c6e24c159c1e09448318fd89137226c80a494b9be2365c1778dde914b22946f38253203d2296128824d1ba920862d98dbe8c6f04c445245e585c20bdc410830e83a317940e895710a6a4b1c61145e583a214d431b85e70bca252a14ec29d02e6403a4a5d0e106a60a64963868328be0d9a31bc1d10a6a054c370894b0c6e0f745d1494b83a215861fe84b984820d4ca9441d1929607442b083c592ba07e449f41d1878a179c4a586e10a2a0a64abb9593121e57440738367073218e40e843c5982a0f74b17851d07fa12e419d43bf878a0efc1ba4c15885a4dfc3708c39121d15861ee863d0ac12ff61a78351152126461a2899092972ff422686e1182a0a644a54c158c721adcb4a80e7091d252e6128c3b089a59c40e8885110d3055c073890e83a302f40a4864d0dc20d648d481d112ce243c4a580e72d2a055c30a8657182a022413e891f22a208541dc87bb247e010c0208868987730ec5fe423395ea08cc5bc4c3b889a1b8421395e7251630e607386592d2930c634e9328985f185413e46d98d7e4ef436c4c2d8d3e1b62612c6e12d5d272664a808326ad086e4fc89eb13c6086c4e44c23a9123086ac9890e983f3c94804849d201d30663249114982f039c60ac0ab2a46055ca33808905e11fd61a787f494d70f7428e41d194d607447924c13a1363fd42aa909e9803426c7fa8559212d179e2f38c010aaa155c85845e7a01e404c2a9900a842308442f34c038ab2382a11cc2390055300685a855921712ff62268b030a312fb6073969481eb1b841ee962f0a2e03d4b4a429d9c1e564c7d941038202040c015829d25352f8e73281a11e4d2f5e7d28ef302d2380a5e5d351014a1cdc043840a977f2ba40098a96977b2c740098ac6902b2c840098aca80df004c54c89a7142e01bc563445f944a26ec58e8a87102a0bfc22f4bbb97763ae46e381691ee52eee5dd8ea502ca361a5ddc16f02c636ba165c2cb049e264a5d2cf5f22563eda5d1c6590c412e460cd81a11e1d24ee7818e4503123d921e5c3cf079619921d7c3af1275062e5c8818b03123a025c8cf4f031e38ea404c80917d52e0e06683b50752352a5b3c6bf0d46537c17f92c294931a8c3508a4896c70124027840c85473a1c0c18fb6853b0a74151807c969b1aa45204a4b855a0aa450a45a9804216a21bfc2a706fd260e58b834d15812366313916490f3576c5a68f5f03123a1a40bc19d1cb51eb616080011675115640b80a488931e541cb435588aa11243d6818d11b10ba6108821710f20ba480c41bf837e0d5249bd5d92bbd0e4e3598a4a824f049c1c9445582921152035c09100d5248e0688922918b24dc466461b84262312272c61b09c909d62bf827492b318a44ac4607869e181a059c0c70165191e32389828d371b8434d480f869e203a5a6c18d032238ea59ac16518652cb60c381911ca1203e407831a9653186c2074b1588c20b02466c6170815232646488cc9607153c1ee94f295b3) (q (ReplayFast.packedGroup 6 0x236a5dcd433289613125dac09f2b7d2e4602380411ce12dd61db8726969b3e1c76981631fc12cd670e81631c8d044e085810920a2044a2a9c5550aa63fc2247c44d091d2cce7cd8eeb02d237f2590c48716412cc60b48ee8964304ec9204b139d9637840b48f7a8f6b40143da8ffd1f9616cc5ff4b09875a026c4e945018a0220da566cae500262a4a565d0990ab23fda36dc6a30db508c635f8230869b0d345894a6794ce2c5a4c8d17314f90c7e19e899084630cfc11882a9029e443418f4a2b90065a7a4cec9c1133a28aa4e0c33f066a0d0c4e04803907620dc401883c93a302944e880a6958356b40b381731b3d29966f6955d1fc126563648a648c1b0d141a18994853f0a7c3064ab9939e004c4d04ab79716004c5514a6780262b02532c6bf0d962ada0afcfed1be61cd40b2815f1f21294655c8bce94975404206499d866a0ce44ce4a3d8d7e1b24586443b8d4e1a74580434d959a2f72156c34d0d960ab419e843b26f22c22505c33d1445251e19e894693f3126c24c8f548fd3175c3f449f3a562121498247a38d0e1e8a28cc6a71699117e298851880df01bc22f47118c7227cc2bb45a1a55a1c4495182950b41278e4f1816702d63aea4f1cea702e23dd246dcf9d11b63fe24bac2f10bb304fc2ec4847908e332a4b6c6e312d9238e8fb8cca908f2cd4656481da95a32fa144c21305111f7e423881d1b7a058c6bf45418fbe15046e381711b0d201e9bf80a3010e238a207c807081d247e48f9088871f0e3c82a495f9f223b840b48df2927b13f422740e38a4a038a48fc91f1f391476442851c923f065c7a448a39bda3b4c0b48f868c370efc13f42e98c360ba4817820d20a5224ea3f82c0910b1b8430995be87d33d9c0cc8f18846b0fa411a900290e3126c24c8f1e90d30f947b481a51dfd21266c681991b39202e72c819d1ecd1ff633f869316ea03323f3c3c327061eba174c21505d11f86018802f1af91e8e33f86950d261d323cdc22303cd0eb61d6879a80db35f40368dcc8f372ce426b8b508ebb1d747408f4f032a3e8a3aecb911ca2065c71d46f98df2135c2678a508df328f426a8a46837f06fc7b78fff032e3c8a0b0c41902c2255a29ac5350df23d340ca8e7e8df3065c0cd8e388a0f141c1f981971c791abe488930c8bdf219c11b9458882721742cf82e508250e3e1c79031112637ca252c213094915a684a8fad02d63bd229ace4f1f420684786450783360fca05ac507017202d46cf45079c8602fc6b3446d8086010471c4413838630521f4c23507d10fce7418fa5032a3d421e4c3c90f5d06161f9818514cd0fce7d2818f1ca508d611a88d31e22064c78343bf8c2a19920a0c02f077e05021f2c199033e3c6a1d6c4d5099e2d0a11ac18503023d4210dc183030238ba0eec6e107ba257caba41bfa58221c20aac8871c4503d606280f50ebe153c6ae40f5818a03d48c586950cfe1a4c34686870e9a16342c99671121e308cae893852302075a07ad18b0cfe183c37b870d1392186430795bb03c62fdc150953d26fe199403a8aac818b06fc06280f502aa1d7c11a83e482ab06fc07a82c100021c1ca2380c5075a1afc0aa81dd170a2decaa88b93171e10fc53c969f0b121a7c3df85d702920fca0eeca79288e1c1c160873304360524ac9890f213e50ac7af84132d3e192441d883708ce467c0ee44139772043c565415585821afc0008707288e14d40aa81532b0e08d4015955117262e3c15b969f0d3e175c5528b3108260bfc52043ad962a08d453c83ad213d0fce49e8839064a2cc420987e110161e6c52041dd976a2f442838b5c81eb07743af80c501ea07742b4815502a6561c1f9802a83bb031453c80f5018a404c357825903ba427c42f85ee83bb039c84f81552b0e00ac0ee95930bdd07760ee846d0e191abe809909f04b23f1c038937f0bdf05cc709425984b2427a2e4cdc7110a35ca24ace831ea2062480140f5818a03d424a8569ac5e1d7a24ac0c5213e06fc07a80c511663edc4ba881b2856504c20fc67305c503d607a815a875b404c12c817301ce581470940f58e1a052406281bf075a03d41f282c100022e5c57c8e0713ad0f9616080010a8a2dea07ac63d01e90eb6062849484af039c37c40c5837e031412b841f0a9e4b1c16080010e0e511c29983ad0fce55445c783530f7d0eb628a930d02a6144c3839447219a1acc938959321ae1abc05592431f8e01dc17081ef0bee0bc41a990e106ce1a2c2e483ad0bb6247a1d6c7fd13f1095e0df80c505821c1ca238533075a17bc4248b15219a1acc12b86230d7e086c1f2969f106e467c21a8bd1176a47e45ae443590721f9441d91fb0bae104c34b88a287cb2c845e98339029e3e6212bc3ad05821c1ca2390cd0d66188c12b8095127d095e35f82570c925a7c41d8839106e47ec3f887e5233e2ef452185890d3e175c9e788a30ca210d41f2880b09fe292c3d1425796422ee45e98a6513f22fbc99e843f066608c42b4875d04ad21260718b148bdf06fc06285ef0a9d1ff653287fd16c11efe34f85d70c925a7c598883b05fa1fc49f283668a0f10fc28345ef8e0e0eb416080010bde2be43f38b7b1092275a1d6c7331629031606283ad275e24fa20fc5350a9d0eb6062854f14d6116c08d833a818b46a40df8b3314161014434935107fa304c84d8ff51e8a) (ReplayFast.packedGroup 6 0x14b43ae40c98e1a01bc1ae836501a210c4a4691bd156a056c34280c90a564ebc3ae40f798ee32bc0b58d268193112c62184c7074617cc35b852d24b101be0ad80c90e0e03dc1ca94330d1e05fc1b0835928c6490c09e893f0d66121401286f518421794496820f080a0dbc44b85f9061e0764a16879b040622bc3dd81bf04620ba416089ff112601ba174c15b082e06c44588fdf122a2a2c6e4825102961f1a118d35526de1ed2107c359041d05fe0ad80f7127e14a406480f702b624fc61086f5072a1a3ca1986df02fe08c420288730d0e131a118c17f06b603dc0ad820f872a072ea1980c082ff032407b815b127e308437a83950d1e50cc36f836702fe10142638687038f09dc172417f8192056c07b83950d1e1c1c49f8c2128660d9c1a484850de61bd407c86df0a6602ec0e3841128ee0fd41fc82e10c42223c1b78105004a4c3440c85ed120223243dd8841039605fc16093e3177905fe0d8855f13021f5445888990e7a29140bf41cb8de20c4c5658726838f03dc05d80c902b60e543478707127e3084a19848508ba1bcc37a86df092e14cc06e892d26222234420884d006a0ec411884bb07fe0e6c1d186b1096e49048ac862111ae071ca1c811d0396232445f820f0c9e26040d8881b05d23ed2107c84101761bc410791e1043630ea118c15b109a0ec401a88410176223c204836f0c3e09f40e191a30bda2324189864f130222f40d8823086271bc491f87b30e4d0746a6488e081ef074407b815b0a5225720e8c8c301ef03240ad80f70e66257207bc0c90d66112c9d787070dbe056c37a94a5075e03dc1ac81d1014e029403a80730046008400f80850f36177c8768389062612bc06041d18d664ebc36f815b013e04dc06040f781921bd407b8c8b2b7103de0ad80c90e0e1acc2df83af0dea4ebc36f80f7095612bc23d88c509520744124845483a3047c447886f02b627f43f98841109a084c01a83b10ecd03de36f87fd2be61ff4359844b0dbe03dc25f93b103a103de359844b0922027ca5293af0dbe56fc83780751352077c1c2802b01ee1a2c9a0930c875f274404f94330dea1acc9d786df075e0d6c06043af93a256fc0398071020a490401286d1046e24e2064c15b019214ac1d780c90a56056c4ae88c38212585408540c98192056c296893e875f0e94a198a65075d215e46d890711850326064815b0a5a2574256d243003e120e17b80a28193056c53b84ed09562dfc06480d5118a215c296895d090612b25bfc52d16fe257253bc70d0532056c6008a77019214b40ad833a980350cc296895c94ef0d9c1a4870d0896056c62185cb0cba1a142638391080a0e8c53b852d1802206c7b381899c8e06247824a77a6b629b419e833514ed1a1634286871051310ea5280a7014618f4aa28021003e0214a3b83f90dae1a142634b4d81561a2c263495392a641ca4fecc431699254e7f481711dbd1a3e340868f0d121a4c225961288fb11f44a949f78ea2269c4fe847d13ed322e36f809f1773034cadf411382262ee2642cc8502da05d474d4c859af605ac6d048a1914205ac0b68d889907320c0b981671b15320e6c6816d1dfd3206487914106cd12b6256890298fb3bec0ba8e1298e30d8c4874c13a31e304a62cce791f32066c8424a6586ba24fa397ca652b7a1cba47cc6bf0d9623e248ec91d18b1044e225811298df31c46378db898e3059c0b98da09887310c0b895ce8e5f1cbc7f04c6f82da3d92636c44b098d31ae91f80bf017235b233ec7fd092219f48374c67826204a47734bff82522ffa44bc13d112d00367f7800d1ff1083e1078dbb1f82093c8754acb87760ecc8484553a13a154c5654c5da8de096a622cddd1d8e05bc7e4400d9f923f040068dba9843512c1ca4bff82463a3a598c61711092706a4491068bbb00ac2ee9166933b19ec34084c491f737ec5988f9891f31b1c56d42318582261c17f89a7157608c4543489b8582000447c88fb16e91cce39989d090c3190cac947e7890212a22dfd45b26ea518429482e1003e041443043b98772317485983b5215100160ea8004859f1f9c2df828e8013011402180091e56363c79a82cf1e61216e6108f628fe72ffc3f943b9876e0ee2093c12710b6319a3bec77d1fe500ce01880331d810c7e4ce89c1063d1ece097889a8e4f3fcc6228f9685d3013c0f685ed01561eec174822d0f661c9a4dcc9b91e31313e3aa833f066a105c4d94993882e264a4dac33f189e0cd48a389b498b7420c83486d5211129c662d8a7091872a2c461816b1229319e7f38129025a3ad21dcc3b1077242b2631d3b31cd131761d983bb2155316e53a8171155531661d9908a98af010c0208e2e942f3e5c6fc81691dcd24761db83b121191fce48e8ff08efb59a47cb466d8fe619b43be49878582285c0098a2491073094441816b130d31467478f0502d2364214fd37f053e564a627c335067e267a623d4c9197d1cbe3978eac93733a3c0b78d90936b0cfc19a89b5137e11a44dc4c4582ca37e2621ce9b02ce3ab261dcf670ab23e5a43bc8771d860b1c76a4c259f2a3b940b48df6984701b41278f7693c73b944f18ff0984305ac755492d983e24b40b381731b51307e6fb8f9502ca3fc260bc0650055305698780d118274a7c13f4bff97fe059c0b88ea097ff3db40b58eb293c705bc6fb48db93c6)))) (q (q (ReplayFast.packedGroup 6 0x17d45569539051a1b840ec8b150b5e073c209825f142e15a43e18c4f1325044608b800b059201bc075823106ba03c437a931081e3038c55a9447022205fc09a80f114d505fe55a8a01237a17dca9c828d02fe15340ec8b1504be0b9432785688593045c386429390ca17da146c4431a8108c61189699001508c60378117001603ac149823106ba14343869447237a579c3708389051a2ad4286870d288e17dc2d481e70a1a579c289928b0a9a1c34a238389059220d458a935515922c2484d81751df10a368de93971a82110c1e6828c846314341184293822e34840054231956a04443864117801608c408b84de84d739dc7a181951f21045e03781170462002c068826b0a160a4c37093af237a102463d9576852703440de8063156a1b8439b93750c7a008400f80850dae098c2c681ea84d71b848c5882884631c1c118425f93a61be419f8c2304bd08c608b864d001603ac07b8293063e2c4c3f0821304623094063826b019610c46a08bff142e0edc91f804318a109ae18f8b13184a031c07b82130fc21934165826b0082319c50b83b7247d09ae18f82cb11f62c4c61280c701ee084c3f0864d237a4e5c13584af08f62ffc62b835d12be48fc0cd83b11f250b2e70e8d6d02d2391a118c293022e002c07583fd063e484c0a18a1701ee46f455a866117fe2c4c10987e10c9a315c32e8969077631aa08bc06f0a2a1b8400581172a3e014c00e8ab5297655da08bc5a900de144c28695e7001646f455a80eb022e1c1c18f907103ce0b4c16593971a8212bc0658230859716e481c8ee920b637ec847909707ce0b2a118c06f0a1a002c08b835d0e0e0c7c075823085a7002c8de8ab50cc2045c037850d0e0e0c7c1fe80eb06ba08c641a8e7903423d1208bc06f0a2a002c55a86e10ae655da005c0eb00de002c286890f00de002c029801d010614342a680f52732028a005c0eb072a01bc075800b022e035439b86e112ba058e38686f51769045e005806f0a9a03ac0b193510dc2257438686f50a4a1bcca5280a5014e008c010801f010a01d403883872b5e177c46b811711b6215c44986f107fd058e005806f07ba4c34386400b80de0f742a680eb0dc21934169842707fa10b41fc873726ee028c41482490e0e18f44328021003e19fc34980cd02c6412c118867d006a250c27c94d115be07ac08e800f11922e0c00542d38e0e01bc2a680eb0dc20b4c9a8831f10de27f411687f3042620744fe93510c9a029405395f30042007c03893990cae18e40f681170efa236c0198c570c6e4dbc20042d380de55141ee86e118ba2f9cabb428d8d661f9c4ef423181aa14c48c5851c845b53ec42d816702e23a62005c28d21d61d8c3a780470082002c5c88c631c4103ae075820d80de1b84a1194890a1a1e8c7e3806313b6153406240eb80de03ac10680e3291d08360758707075e50cc03780e3127e042408590510dea1bcc013802500f201dc08e82e105d20e1c49683b72622079cad787bb2bfa232458a855913f608340218c831e31083605e83130ece291448a40eb80de0834084853101d629aa106c70d075e01bc1068ab506ba04eca4181052426032c116831f0462121462c4231956a04ec38681052426520c065822d05a601848de86e104fe0a04a1e8619077e234459084870aee16f2116c0250dc20984118954503d617a423c420d80de1c3432683af28661b841068077040604140128455063e0d9c49f95ab188e512c2858485090e0ba43d9852b097a19745d18273045914ae112968b03d90836037870d0c9a0ebca1986e108aa0c7c1b3893f2b56311ca25850b090a121c17487110f6607bc106852b097a2e8c13984ba897b1eec48e84bd04f20022295d5ab041a1eeca19893f28960ba43d98c470e1a193429584bd04f2002413b8ba280131eec05e828b247e1d843968008897b02ec25e452b874e17cc56544bfab5602ec3dd84bd98ae48fa106c213041a409a22ac70d075e115225dc65d07f2171a254c3bf0b76102223cc54d0da5115631e931087ff06c443a43af80de0ffc1d744518b1e1c0a1ffc9d1062e230a1d7c06f13a20ebc38643f581ce014a1d7cca10c7a1b841d7858f2b7e01c406a8105121600940f593932aed0ebe31e8451046e58221cdc8b1082e224a1b7c0d729050ba6393887b02e6059c6d542e59d9e3e040b48de685bb0344639406f80de153a118c0e9004a4d5c130847905ba23da0b1cc651976058c64e40c98daa0f8a037c06f0192350406580d909560d741b28ad8841f090ca7c40c980de0d741b291bd156a032421884bd0cc2032c56c40f7990a228a064c06f06ca0d74064870701ee46f455a9539041e032c0de813b04624a040df85f70896595a118c15b0bea08c42948b150222511c47d883502fe26d433642318dbe1ff44ef86f50d5e0b940ec885d22f605fc44988b1082e220a107c06f01921c1c8de836506ba54e455a820f046214a4a2385f725024912118c44b0d661ff40df86df0502211425b8ad8841f2ad4347813b037e04140128201050107669aa86f112bd05fe450891e81ef4ebc60a40c980de0d741b291bd156a056c38680c901ee50cc21884bd0cc2032c20489110a5a0c7c47d40f782b605fc07b852b11f6569418f40f782b61ff429689e711f603dc1ed9577063d06fe1d1836e82ff056c09d81bd0196) (ReplayFast.packedGroup 6 0x1b7c1dd4021804200249d7808d0181008600587070012050404681d9014e01cc03a93af01ee21bc0b1864d014a57cc01180210c720e240f4835905ca0b7c23f83b9022d0766abb850b0a59045e4208117109a084c10681c5806a48fa0b1c0430082315c45681671c4905060048087011a179c005808d12ba04040048b03275e02bc07b809d0282029c03995f30c2a0bc413e84b7074621120a0c63d253613f4abb40f781aa20a2046c08d018b4b1c005408d8012020c005922302ae579c9d783f5003a255c1ac818a8117386c0ba8d6880df056c9be9156807716cc490400985321c1c037893f0a6201bc49f870704da002c213800906ce0b5403780af0e0e24fc164887d0d32002400586d3007601bc49f8427090a04042a7850b01160efc332943d275a1f04062408b801601bc213893f0076153c28586d3090a040432b85bb03b210240458049047e113a01dc06f127e1c1c136806f127e1c1c1dd80090016109c1b382d5272201bc0578707127e0b2434c80f7009a23a2004c06f127e1c1c298806f05960d641188213127e109c23f82e90f6600ec05e8485001602bc383864d00120b5c04695452d160ee429691510dc2058c0e784b7115e48fc01a802f0282369c0c08d9482c7002c0578707084e01bc49f82c9090a11fc01d800905ae023429686e10d325514b459151077e0e3c13e408d80de24fc383826d00de002c213803b127e11fc24280090cae0b5c38382c9127e002c05787070a5a21f40ec82770a16058c34c400985960d64118821305d21ecc383864d057a075c348800907721eec05e82e9059612f491f80431905002649f86570a5a24fc326850b0c420b2c10980bd05d209cc25e83050012320c17783b3076e413201dc00b258e01bc49f87070a5a002c213803b05ae01bc49f865d0cb2121408080af0e0e0b24370850b0d322e8c1cc81c50dc21a6436884b722720dd40468c1711750e6613980f6807701bc1ac8231127e109c23f82e90f661214005870705920af43fd81d727ba1a4401d84c70a5a1eec16582130cba24fc326850b07f62e8c05d8273051622fc1ff8763247e300c3ba84dd061100ee037893f0e0e14b4005835903ae0acc348806f127e109c24287bb27ba0b2c1188213015e1974b45847f05d21ecc08087070c9a142c5d1803b07f20e621ffcacb097d0e6613b8243127a02ec4478399247e134c26e892a80df1c1c4b0806e87330b044b2894d08fa22a2037c00b258e01ba07bc4bb0da501be213806f01ce0e62037c00b258e03dc21380e709b201bc0ad854d01ce055c044809d01ea25d41ff44278e0e1bf41ca44138d1a104c3d186bb297e238a209c6870d261a543468111108e52fca6e874c80cb019c0328aac87ff0c3c0ec43cd87aa1ae21ddc6e10a590ebe993820083b321f40ec439982ae02240c5438f83b21b4c31c8657080a45442e343138c724542187c61d0c2a2fb2182c213051647d418242f788fe13ca169c4850a610836096820c8593142423b40c581261014227400b80160314164869513aa0b2430c86950016272419742c985a60b22172c65720dd0b4e062959305a6002c32182e50a1a209c02842e585a61bb400542d38e1a002c06293af09710b2e56095aa8593473c005429384c224448bb81ea818b002c06291ce84db43d4296425f876e43aa118cc6f114d083609181311e4507668cc854e82ff3c6c6c981651e0d058e25486d2822f24ec08b8e57032a3c5a08bc183030238b2085d4a72951031600580c50d2a186408583288223517466540c580160314286882702221bd4028411192c2031207bc70712c1031606280f706ca002c1ae8ab5237a1c3414a85f70222101412090d904f61a2c2e190d48223002c1ae917881ef03141b280f7018a2ad40058111013a12e412090d9080a09ec345805121aa195c2e141118ac2002a07bc35d018b002c48794331f8e5224a118063021603dc14a86b3018a499c3478b4d21b103de07b870c82170d4c00540f780160d4c14c8c8080df19641cc401f8042006c00f823d0dad002e037800b0dc20444a19836f06b60d8408b80f713a224fc285829902c61bcc37a80e30216042403b8027004a56bc0f395fd018209b4a6b845129922e9c660866d19a1058e005813d85321c3208bc20d0223002c1b2806f00160034adc80f78522002a043c2a12b7100361ca850d121d002e005800d05ba12b4006800b05ee029c00582f7010e003403786e112ba058c03780870016257428586e1046e18f45f8957681e301e403d830e81d72cd472c4087801a002c1ac829e801b002c043914106c624fca2582e928c612140378d7524860094292813d06b21c342fc830f112e0c7c3cd821d2d160e3cad589ff01d6307c2ac9635001903ae1fe8280810f0d8c6389223072902161d483b31a89002e03786e100162ad48de811704620b2407180eb01a2137c0518643004600840438085070e098ca66829329fd03ae005806f01d6045c11882c906ba46f4a9c80e3051a2ad407b80f10dea044498881d9140205fc2b48755184a24cc25188a10daa266a0bfc0f702fe0b2c16988a10daa153412f82c085a72c4c32789688597285c172864f114107668bd923303ce00a41c3417f87c61bc450b86d512d10446164806f01d6002c08b823106ba03c437986f501c604448de8ab50bee)) (q (ReplayFast.packedGroup 6 0x1a1c21584a903ae044c199408581021c1c040809f028a1cdc08580d500ea12ec06683770c1e164c112808525de01ec0398432810b03341bb858d11c2237c23d8085296d08964988cd1186e05cc69541458216035405080750976183c332949512623344695847702e6513c61b410b814201d425d86870d260bdca6183c123fe132a06ad4b30101032605080750c2e1a4c29284f881030284064808100ea12ec30b86930d2a16342c9852d0a3e2ad44ed892903d20d8c0eb40c9810211e405080750976033401a83770d0e185c34986190d2a1a342c6860f0b1e164c33f80c904ce035416c92ef03da454403d8203057a530c16492d9098a09cc910810b1706322438b879509ba103c1ef85f109e5042e06680351ac234544408d5681ab032417780810c32183c133858d11be11f4243875100ea10ac05084bb0b1e1c3433291df01aa27dc16040d5819a52dc2aa8c0a8193028403a84bb0c2e1a4c615852d097a147a040c4bb01421a5433f869300ea1a1ca2784a719ba0204307814500ea0b5c050c0c906ca032403a84bb0b1a028404f80d5021608ac46f847d090e12b434a809f04560b9c1b18c6903a314fc4cb410ba966028206ac60f013e1a542c685930e6e547c1b182e303da31a4a59866514e634ac63c816b1969028606486190b1a183c050826701aa08ac46f847d0d2a08ac17386191a7e0c7a06acb95019212ec2988d410ff9028625d860f0102051406480750c321a54307836305c651bc05040c98216032406a954304d9035625d80c9013e0a8438640c98216032406a822b013e12ec30781d081ab032406a869505c60bbc63486190c1e098c39b866514e61f3a06ac0c90976183c06a822b013e074604081458cca1c3206ac69505ce09b404184828103035404040c9821630ac03a858d0b1e032411285f30786528a064c0750c32183c050c2631795020603a84bb0596201c296407580ea0d9403a84bb0d2a002c040809f09a5020625d800b00ea1a542c685930a12076499a896680eb12ec0058081013e12ec03a83630d2a16342c983bf03ad0216243830480eb020425d814500ea027c39b81d907f2477c34386930a1a321c2a74075897605140408085013e0324a61813f08fe53b403a80a103b103263078665019a0ddc2c6858f03a2032423b800b1a0e513c2f882bd0f322f546958b3711622d82064c60f0cca16346688cbd1992239c06441d18c1e199430c82d906b20bbc23b85f104fd0216a59808183a2020425d83630776183c06683770c321a542c98267156a4bbc04243bb810212eca468144860b16342c78751229e23cc50241d1828a020425d858d06c6186434a860f0b265234133886b010b075c0054081828a12ec307808129860f2c38640818c1e115425d81d10e1a19941fc80850c9a0b240a280810e6e12ca040c0cd006a09244949375289e0204182842719ce43aca3c83ba83a311540a284bb0c32183c16c826305de147439b86190c1e098c2c680cd06ee25840e8451d8976183c33284770a1312ec4b042ef8c32183c13180cd06ee16341774477a92e53044984455897630ac1ff845508ee0b242c7858d0bda193406680350d2a164c00581d710d6089412485f329760f0c18284f3008e43ac10994b9197913ce68e8cc488ef12ec23b84b392c2076223bc619028a0b642c6858f29c20f0c307826318564d4469e4145828a12ec04f87070b1a163c2f6851d04571a542c6859309e607b20a2c50909761a542c68593028a0b8c28e81eb12861534296414589761424115860f028a1c341e5851d08ee515411184b28a3b1a542ac422b8a1212ec34a83cf155a08ac00545098a1212ec2ab450989761a542958509013e147425d869508ee1566173800a8a3b12ec28e85578d2a0d8c295c2e3001514762c7858d0bda1c1c284c7fd0976541413644bb8af212ea27cd3850a3d12fe2c6858f15fa12fa279c47705c512ee2be84ba89a72fe44b344bb8976159426984dd897a0762269c4bb021512a606683770b1a163c5ea84a91a5622c45b444bb8aca12ea25fc58d0b1e2c7a25ec5f1119912ee9d788cc895f15ec909442b895a34a2199c7f708560ccca2044ad819a16346b08c350fb63392132c6190b1a183c1328b810ea112a60668cd90b2e34aa251c0cd006a332c4978d12890f09341288c1c841308241038cf485df32dc6048bf50ea109a613480cd0b1a0bba23ec0cd0b1a309c66c87c91a5511ee69185551a5111e60728cbb017e306a23bc0cd06ee183c2c9822325dd11560728cc7018e32ea042c08501990b261648c491991109e023804118990ffe06683b1076635321dfcab503d10eee05c8c3e873335746a7855719950e3e073944c860b33dc64e816719750bbe65b8cbf18361f6c66842d7a3ae1a1c30b86930b1e16442629501080d0b566768cca859714c404f8736859304c40978cbc84e701140218c7e84db2074a56949c841b027c05341d9a99246820b1c06700c210ca0a0c8610ded04de0b9894a811b002400580af011a1b8c96c813708310236004808d022e050436f86e10a5a179a0a0c009011a002c057813725b20b8c15a811500e220a208bc0ed00a5023604680f7a5b20e52046d22325b2243a043c2c100021faa010c01d00c6041a004c0210e0e14c4004808d275e0cea010c021010e0022010c1410042) (q (ReplayFast.packedGroup 6 0x303a06ec52f0a8e114c35a911302a614441a980dc81cb0a0c8b5880123b2209486794451a622b6a06ed42901ab00ac1ba83c3074249247e98366817b1ad4287851101b902b62b280d5017a029c8d480ad02210376007911302a61054a14802b0da616ec1ba40ada6fe564c958876c814f02041ca40a5814a02b405340bd8a5e1b841ac835b024e106416f82e3083e0c2caf391a90cbe14440728147011223942a080bd11aa1cbc06e821305d6539c44783a70ece24dc1a2854514a1035606a810b0235022e0458e58823746a414f81118a821cd40d281931e323a2c0ba8d8c8217035429785110dc2042c1f182c3002605ec072854082170d2429785110dc20d4c0728541132a151452882831002251cb2640e5a6fe564c433876c81b74dfcac991770ed903562978395275e50ba066d16b0c0e209451e860881930a3c44240b1832621a2050c0a10162067c0c981a71c8102c605081851ee6066c73240a1814202c440b8f688163061c0c88e4881430614801409f87ba444c15b80b0810f0224aa3808681034ebc0408354810f114452540818232585408d4075801e096caf940658292141a031c4d7165d017eb39838c80bb061c1f240598d3a2922026d17f17e646e2023c6c50e0100fe48087b6807717144ae40118d160722007c011001e050c01f860f00760d9402392130cc9011e386807500b100ee01f800f00222e546a0400f80ea355434687a3007e004406680350076357c026948f297e0af40078c8f008618dc023404d80ea357c0668d550d1a1e8c0088c750142119406a804d18660f9c6a7866306c6520449489dc809b01d46af868d0f4635540668c7508ca035409580a10b1e163404383b3002200d426f9699275e027c8c58cad18a60104026866306c6340402e9481042a2ea45c5816b0dce138a026c01109be183c903403b80ea00fc0088b950076520c63a403b80ea00ec61981751a49011e1b18d12807f01d48908d5f007e01d401d8c33008e01d434687a30022558c656816d1a49011e03a8d550d1a1e8c00880cd18ea119406a83e70b0a353a01fc583002100ee03a868d0f460044491969918ea32b40b580751a49004603a8ccb002202043468075007600843d188cf092e01940278b830096003c026803f00ea033401a8c8f19e2351c6af812104160da42d984490e2d00ee008806300ce020403a848109f600ea008c0750022332c0648275021601d461980c9019a00440238481027e017c6af83b51996039404080351a02036c16c8d13025a0444039821912f633c43268045094a3492088c0750902163430785930b2207ac0f481010c61042e03a953d275e0e2a06dc075019a0ddc5958264819301d400880470902117403a8d4f027e017c6658081019a03241cc94691a8e036c1f38c5f1865036e066836900ea353c6af83b501ca16342c788b106fa1e443d48420819301d46a78d5f019a03241f38c33071e33b2064c2c10b1a163c5ae85cf16bd017e03a8ccb01ca16342c78c050bda2e541e78ba10c9a53843d782031a2604b402f8075019a0ea41d88d471a9e51a41fd8c4b10f1017e03a8cf1008a34040e280cc808f004404080750886332c064894f00ea33b2008c01101b601d4040858f0d1a1e8c2c68011010e51cc6658d550aaa35741fc80cd0d0e1a4c02384cf08ca1d941bd8c752cc22f0a023c0cd00ea02042c7868d0f461634008808728e6332c6aa85551aba0fe46a38369008e04bc07283b5006a12fc3318d01042a017c3cf87930702042c24b84e30b9e0e5a085c01100ea02042c7868d0f4616340439473199635542aa8d5d07f219fc5be841318c1036e03a80810b1e1a343d1858d010e51cc6658d550aaa35741fc8d47008e04bc07280cd076a00d434386930216035445883ad0cc611943b284c71a0231d41088215224e338c15e82d90945004600880751abd004661580810d1a01d43d194730f5a0ffc2c7858d019a16446658d551a9e039409783e71866036c00895010786471424b822929c233c4104889a81b72e54106401180ea033404082c10002332c6aa812f1a8e004427087bd0f2a53d2008c0810582000434680750f462e5c066858d171e0de46658d55025e351c00883e718661a7c63086bb231648ac5c2403b96aa0194027804d009601d42c78d5f19e2351c630803a810302042bf80da8217163c2c688b116d2453c5b740db80ea0204665856b1aba528c625818d191d03562c6858f291502063858080819301d4471937f02210206050808100ea1a4c87c40a18b1e16342f6868d00ea1e8c0668d551abe31d423284be810301d46928ccb05aa05cc42f8c3280eb12ec0408075010b018c03081bc810301d425d808100ca013c026804b0d0e1a4c2c6858f0d9a233c6a4892b122e246c49085cf296e401a040c075003602049ba807503b21434413408180ea012406d407581020d94042808100ea032404f8bf901421cdc2158bf904d20d6c0c980d481430204064809f17f2021408580a100ea12ec34a9495027a075c4e882690e0e12a44988c10827b0d8404040d5819a163469b8c2919b61f6c68c40c9810212ec09e408584ba020605084bb010a04ec9098081013e021430780d5097603341bb859301922ad497740c98d2a186404280810c1e12ec03a809f014204ec06a84df0cca0d7419483630192) (ReplayFast.packedGroup 6 0x1a744008a9680b311d40a2863302f22094867845d0a7a0614561889f155e0164096418586a2507a0bfc2b108de27542a0417d821204da070c2b1006e10649c3836106b203841868713280a1cd4899890d11aa064c0d2864f1e4105e692f92a5266248b41a2869d13e22f742378a5c82cb05340a58b1a81d70e549d780ea827b150c1e640e597d6053407240058e160012085c7dd1289016634e916b10561f9441687f10c4e1b0421486472b92585c02282070836042a002c0050a42016409e815597d22ddc1ea814d0a8623aa09ec059000a148409e8153828a2d620a3c59d0585051631983e30d3a48b441290cf028a4c842a28baf089650345f093552359051629981f3130630c209ec059026f0f8c097c69d0a864892043c543009901be08791a91e4d016600285210aa2159402c806f10122fac043844b02572b141a8944510721f94095940d17c904ae2e8877f0255021e5f580872d3e20e43b98bb30d7e2b1408783510cf204ae9638a5e80df01bc225845d029a0394089c4970c92150c35f969f107620e441b87ef0fe21f948cf96a70a0619a42fe83d511ea23c4a06822116e503965bc854307aa140c3e6883d218e2b8a037c14d01ca150c60c969f16a620dc1ea91ee80b3001408480590c4e1594290812b0d3a01bc324860710022a12037c69d22d620bc3a08825219e20b43f7844b0a422004a22969f0692064c0cf806f02264ab4306817901f2484433d84c107220abc096d40d157d04ae313864902562c6419e8607069e4f6c333866b2d1104ae56188010d524b1c52e40598a42016434e916b104a433c29e8801155d01665d88545178e20dc38c93db276e0cf452e805916310476428815882271a0c34581132421042e0988b74821305342a188d881cb30645e740598c4e01bc4ca805906920d1461892fb13e21a949588bdc80df4d9c037871281b702f406d40df801e1b8c20a9240816f0554aea40878a8646aa02cd3db104a433c8dc8bc70d962a540268aae800b016404380050a5e159405b40dd9552004c57f40b787c652fc06a80dd01ce574404080b681bb0d5445593af01920d6417486d5046102de73988890daa02b60728e610322063471c4005810e01642b294bf077214bc0568453138213144ce82bd0da2037407393852ba201c408e937f010200147398889016e085c06f87d10b5a44e449b88bf0c6e1de407281371cc1037e10b80df0d3a1b54400846d0ef1037e096830910021ddc353890923a902b604380590aca52fc1dc852f015a03740a480e7270a5224ae88071023a0af4057937f010239cc44480b7042e037c2eb86d501ca15145e295470b4d0396742901081bf2f3c4c7898b060e24bca9540dd86aa4ebc064835b11822a2c555891502da2122056d4bf0c4e02b435a8355275e03241a4835b02122522056d4bf0772039c9c294892ba201c408e82bd26fe02047398889016e085c05680430082037c2368e371c6635942a286d507ce2d42056c0ad0d3a07544008778815b0c243bb91d5120a249c0be88ec810302249d54059810e14bc04083e300b204ac25092bf0d7e0b0c9aa801302f64bdc57840598a5e02041f180590aca0b0c009817b015a15049d7829f014102b616186cb06920d644a98099146e4bdc53d408b8116150204fc19101d5020604385650a5e02042298649013e037405683212b26033439a8351069e2ff40858a8f133e29fca21809b032636ea056d5e7052202b4ad18735261e0d441a78bfd01122a3c5408a7f02ae28240768a89133a50d2056c45306920d640668083015a255c07240dd8dc2147c30980dc813f020429786b502a6027a096c8b9060d03361ad88d5121a193c22289e2815b4ebc9bf8071226613144ce88890da250d43e8409f813e4382040c52f132a04b404080ad06a20d3c5418a8114fe287429e40ad8c4e192406681090cd6438c21d408194a215140568080825b4b1c35a835302350296adc80a482570ac401b82e304460d640709157285218549774111850645aa066c6270199037600783950fe6236c5dc864f045902060408bba815b15043388a70810f14bc0568565010e52fc22984c509861b441e185f5220e01dc9c240bd87d2061c0c68f04810f003c05685650a5e035405e80dd01ce0c3caf3808702ad042e1a7835117fa0d144cf41098c920cf421d80cc81bb003c06a80af0dc219cc3eb868908b2116ca7282db00f201dcafe85f501ba167c0eb40dd88a2090c21e40db9f3658b40b28dfc817b1ad41c180bd270a1444afe859f0b550356084948908b6439202ec23500ba21a44698f06819308d443488d3032605fa056c00f0a5e02b42a384530dc2036c06e830b01aa0324085830d2c1657f416f80ed0b3e5a52085d133098a130c2dd828f09d1032600780af08a619cc1ca851f039e032206ec35906b61064171841f056a0b140ab82cf011e022413e40db8a5e02b42a380dd07c6036c06a8d5b05864d54009817b210d036e1f180590a5e172c1a480db0586128400986cb07ae1dfc51340db86221ad40bd851101b6150206ac4530d6a444c0a994290a22035206ec52f015a151c22980dd0216048414f873517fa498c088408b8326069c0454121872a4ebc05041118c92172c1419185050a0d9ca0692488217172c297834901ca0f74698840707224d6c56e8a6d0026))))) (q (q (q (ReplayFast.packedGroup 6 0xb0438f882502be291c372880d268e1c3451481211335077e8e083e282fb14fc160411182be1c2453e8111104a02c438f411182220faa058c54523ce02c20afc611089a05f4412815f280629f20bec0b10e3d057e89292a514de1b94445800b147218cc99893c1132228a40ef86b509ea45da058c88b0a7e0b0405890f882ab067c0cc8f428227052c19a8f9a816b4b640aa84c4814b084c10b865280ff1c24007c00f0e0e0b3c87a881b13fe0b0440a82c91485003e87a82cf0a66112c0d8807f001e02941a486490ef64ccc41d8837107a104420b87ef233e432438e87470416157488284cd15e62ba40a6850304e606b41e8810d015210240df8391055e29b2052c0a5012602d41a88223069e2a14b4f880314fd02d60d880b50c921dec9998837082e4324105910515d205347c88da506ca09447be400f8c86003c97140b582be3da40b68dbc801f002c32186df001d01fe87a86df00161c1c15d82cf014e053403f864325c6003e1ad929b261a08dc089800f07b64e4c90c88550cbe078c1d7407f87c60b0c9aa86df0dea01fc7c88f6906ca137c7be8da504a2004c4de407f86b20d6c1ae8f65001e3d8c180817d016a39041458d9d0e6201fa116c3850459044e089809285771acc37b863b057612ac27582cb127e281c16a42cb8d661bdc31d839305950b668d292810eda1eba16ac6b30dee184c20484ed23b90aee35986f70c76184ca23895b0896499c92c80ab05aa4b6426382bb081224fc16bc0cb29050aee1fe82e110da519c9098073004e00a40f4810505764f7216ad44701561acc37b863b0726518417842cf8e2a0ac400542cba8b60bc20ecc1d9190d06567c48f3b032a39ba0c0cf4703023fda162cf731f3605c40b98ea51b5e4b6416242c9a88a20dc8cf8a690a86437a162d3af06a9039607284b521850a86134831704d222d41508269280618ec00582c1258e2052150c2692806188c292853305825a7c41b90c904d2511c00586b305821afc21a8751220a4b1c58e42318d6614941188a52853f04d496c8115056a0b8a14ec67b05390a3e1db81310e450a0e13089110bdd09f607692b484eb558c0738089224a05620a7c14f07de0f6433786770f9a555c30586030d9d09ce2a181aa84db043c10c40e581ca45b2134c2c1000200fa132c3ab07ce1e341ef4263a39e4384148825d86a62144465425b88de0a520fbd44707a61e8201fc25b148209745cb8b3b0dde2094867853104c607dc57c824121f604ac5bd853d17260d4c25c81210c724d444eb8b8f007e13da131c25b148209745cb83430a322e140a6854308e62cea12ec25b03ee2be4552835114820a541608b8f05fe0d7caa9425b83ee4b1c57c41f786222c5201ec03d16a61c2411c4185807a2d4c11c85230a4e2d1c0fb8b38807b08e401e870b169d00f654a8351007a2ce411c8185106e467c8a19125168d095e00285868473095c517823516a608e49628825219e431c54a4257969208d45a98257138a08e44068ae7254611bc1a48a9516961b2c3168a9884af08d45a992c715ce2a54387869d16a108d65a886bf0e0e2d3c3248235138a08e48dc883b23f6448c57392c716a228bc14a87e9169508e629f8b48846b190c3838b4f0c922d445a4823528062d1c0a6858b07a24c3211acb49036214fc3838b4f0c922d449dc8b38805b14fc1a78337005a0c64412883721e108ce9ac91308463095c24740b18afa02c2116c23d047108ae2b18004843b087413d42298a8615145d740b18aea001202ec23501620172112c4fd073a00aa111c34f16c908862378a4e84331b1433c4211956e2bda106c5cb0ba21dc2105cab91365082606e83e28407150c5ef41c79ee63e6c0b981711b5e3a949d794bf06a9001638480048047579c01140378e6a00dc2a0413386a604ca002c5790009003e00781c6803f003c00f41f3801e0b920eec00f061d00260078008811b003c04641d9801e25b20ebc00f03b907560078a32839f003c5d141c9801e5a520e2c00f2b7d061e007870482ff003c439417d801e57ca0bcc00f04b50556007890280a3003c0284153801e139202dc00f00b504f60078604825f003cb09412d801e54ea095c00f0e05049e00795768243003cab8411b801e1052089c00f20dd041e00794d681d7003c9c440e5801e4ec2070c00f096d036e00786208193003c34c40a794ce0f8a045c6490c96303202cc38503d1001638580048047008c01483e109dd00de0d289b88067022c39a40058aca001401980370a5e036ca7b840d21ca4ebc22d927b00f2041c1ca40378a4200dc0b280e50d7e08cc4048bfd027900de2b28037090a0d4c09040378aca14842a8815501ca052423a845d006e044c0954037890a0d4cab7811b01c205fc20c92a327ae00da019c00500b2159406480330a5e036c87a80a681b753dc288840680671174290803307c604bc0a9403382b6154406d849702420d641ad83950fe627f41168127275e031c327821311b64e1c16f8033059a0c7a06dc15b014d00ce075877d006601045ba40c9890a52fc29794f7025a0d5406a84c306e24ebc33980c906920d6417480db24760d1419e8c83139a26fc4db849b1861051619e86070cce19ac871412dabce4e1403c838680b3001402c85650d6a144429094f7080d01662a8852f0aca05f402c8b5916b6) (ReplayFast.packedGroup 6 0x23e432486fb107a1c7441d87f115aa25bc4b98b6b06a2095420b93eb0ffe08542af85d3005706cc0da84e280431c240258649003223e412d8707004200ac37d883b10721fc43f2806f02822b1c449877f258e29820a0c8f90c921bec41e871d106e467c41c87e510761fc43d2811d27d62a6c3bf92c7146904763ab88b080df2d5c5e88bd90ba24faa015c54300550086010844b0e0e1c24037853321c2473c34582b911ba21fc262406f8096008435982f906ee48441a992c7239e276c072404b80321c1c38483e3276a0b0c024864b0096173c34f806f0db2026405ad2c714b501be00c87070586012c3848049276a096c2f68353258e50a407581ed07c61a7c2e7864b05861b6404c8351146e2664844903d0c5e0f54125965880971c24383804904b62f6c5b48bef06a20f641ea87cd2195008641880208093150c29f8bd2805714fc5e840218dbe1acc22587090192046c15c80210016118a010c6df0d66112c08d84ab016a096c02480ab0896124c359802b0dbe032415c82b700421bd406d40498dbe1acc22580c9057213b427591cf0092047200cc25b0e0e0064037814104b60064359844b0da21c1c025921107460762025c6d10095050600c825b0e0e13ac27682d880df01ec03b82d8809702acada85c280334b1c00c91cf02921c242a7875f0d66256c4ca825b0e0e0504abf81ed0096192437d8837233e01bc0c289950c921bec41e871d106e467c41c87e510761e9411c8c1915762af41388ac284732ac411c8757155d061632483510e9208e486f8bab176225545d6406f835e3c74a1180f480970b0c820909f1c2631f4129817313b601bc4f24019830a46ec0c2804f258e55fc37a86b30dbe006406483230572012a0c2c6f50dbe465c870812d0011006635e868b2afe1bd412d87070e120d241ad83590ebe1bfc41b919f003208ec26d873905360cba00cc7090a9e1d7cabf825b03da27542738019029a482486f818484b74b1c14a40198e0e1c24167829504b627c44f589c713de511400c883b103e1fc415f93eb0ba227b2167c7070e121ca44f889eb0ea2271c4aa89ee85370c948cb867510be1f64039876d123103ae32185a1221e01cc14d867480331c1c14a825b13e2271c4f78b2f0c52105c26a801913c2174415f89ec80570c8c015405381d6014a158c6290c4a2d5a153c34f0ef505465a18151258e2b320a8ca9316861afc0168649059e2b9451682ff06a20d7ca228b3d106e0a5438c93b7168900b60168707168100b65a0870b16862b3401f802d167e2d145a1853f23b620dc38c919f02a2450c10841518d3a2d049728121138500b65a08151005a1c2c01f402d945a2d0c14c8707168a00b4572824106a62a4c13d82a705fe0d44a6f81f110721dcc17a4151968205443838b4482a32d0c566815116861b4405782b1027a0844211811a82a30b5459c8b431526004c57282db0c4618d40a889c285b70d442a286c325f90b561088b3913122d0a167ca2d05520cd4871421184220b2e5518351059e2e249638353239e438451f919700120b2c0418089171a43f4354860d2a350b3e16782b921c10b3e1a991cf05320472165ca3f0e0e0a545c58b89170e0bfc1af42c986a2111a00ac3a300290aee1a992c705220784157d3af05050a2e2b285790afa15d412b407d815e10d2004c00900f9082e004820a83c700240f1401f8012007a088c0090221095e0048256844b002411240238012008a002c009000909ce00488fc846f00242ee416180120582081c009020503d600480f4846700244ab422f8012272a115c009089d0146004805083af00242684163801254220a8c00902a1028e00486b4813b0024356406780121a6a030c00929b5013e00485fe809700242ef4049801216c2015c0090b29008600484fc803700ac004c09d003600240b1401d801e153a00dc0210aca013c00e801b0092012c0308159067501862a48020809f15c4010c1d7009e2d8c030801b0146019c89280210b0a1502033c01b16c60074024804b02b216141aa404f809e1fe402495410096019c261822b0a8604ac489422b809e075c5b18067009608ac2bd89f9215e127c7ad422b80ce013c024804b015a21c424c849b032238d20ebc00903ad019e0048061009e012403389250f0102160d08f1080131c2c0428009104e08ac02780490edd08b6369811a84571b84004850d0a2a002400e801b0092012c0c58157013a0c9c0e7421f831a396a004c04900960d543858008842f003c5814139ad3e1afc11940e58c4a1efa03ec0f3131a055a00ac21725020f3c8d2821f0da2588411582fb027201f44f4822b05f604e4940954f0da258841e791a5043e01f42168015263a2ca435b80e484574a04225954f08ae469436896210456101c0ff84fc84574a0432e82e0842f4a041e791a5043e1b44b1084f1084a27a403e420b845a4ac20f1c0af0cbe03220ebc16316c5057e0c88e1c803f18f4370801f03ad04462b3822a816302c42648a288163044453e83f10162297451c83d5022229f438383e3082e19240ef830302be29ba0efc5370f9620ec3c784fe82bf16240888a7d0e0e0f8c32484170c5202c452e83d50f4a1fc4587912d2c3e1954117871b1335044619e80b10f0a2972058c111058206c4058871f0fa6157c0af8a7d0e0e077a0afc0b10222)) (q (ReplayFast.packedGroup 6 0x209455991c722862af418e8547154e270407e8018832f14ec26a8b2e832b2b446988abc830b195c06d418387ee34ba099c0d10389046e292821729dd008e08d802303c503ce17184190ea603cc31c8132805700ac0d281a7033e38920b9c1a7034a38ea0b6ce5103463c3a0b4d0a703463a020b3c56f242503ae11d80eb2d32013a075c35d0659013e963823b009e0984b4082670e7203ac386815d0d160cbc4ed87a7284625ac14e92b704ad058e0bd8228809f4b1c075823b2d021ce448888c704c21e9c0278fc700ee1c341498b6d2afd013e3d393a7065e013c0f5868300ee037a075c23b2d02058c39c835d221e4ab4386815d12d603cc2c280eb11b9058e11d96810e72243c0aec28b0e1902deaea88871c32063405b4155a85216a20a7c1110119050607383f509110026044800880fb1afc03e969e801f27fc007413d8a7e44ba099c4d90391049635182aa823b14dc0a74015802a5032081c63d0205043e087833d0f71043e4cf83451521032613e80c881d74ab488792c9001103a634183c681930cac15c92b4815721dc3b440a5829a052c58c40a180c23d1c7cd8197210d01860aa8f91034a3c1202dc003195e315402d81831999016e62a835d033634ca013d0d10e19000e9d7893f06ba024c03080c91f06029449f80ab1ef23e8c96c8f0f05e6081c6d680bf019604eca41827b0c3e08fc0018faf004e4e94082801b015e15c42c1916f080d009e96c8f0f004e048c1b18f8c804f03a40138043005e32bc05080b3076e0eac7dc8fb31f5612c402d40038b020fec0018fb2814302fc2a88043005e1d9c04d8759034a02847d740c986ca24fa055c26f0196520c6d6815d005e4b6478780cb0276520c7c180bf0b0a3ebc2a88043024a0edc06487af07920f0c0558fa881933ebc7c18fb9141a08548f0400380063eaa055cfab093a0992030c93f06ba029496c80ab00c205b40cb9084815736640b68f44814b029447d898502da3612052cea31b5a03e404a817511f502862b78fb680c336646d681971c01017e00490e080bb034421740598c9a0b82014c02900b1015e06581da80ab421c7a181a31ced00d604a8c40801f0154005800f0e26017c01a814b160e2a1c0878f4302da05ac0b38d931d22523478d40359f2200d49d78da502e605d47b482d71d3d00d602a800b001e017c05782c104d200d406080970a6a015ca4682dd032a0b8c16f86d50d2e3e9c248938703e653f202bc0550016003c02f8f0701823e446d281751d3e0dbc7be825121fa210a02ac05500ae02940508ab5237a04d40308bd70156017474f40ab833a387c0b48d6e806b1b8c3708034814b01549d787df00df2ad48de81352a264ad202bc04b00de015c9d78bd680df3a7c9d7805d9b4a05d47c8405783323a440b493af1b25015696c805d2906032c025c3f3005700ac0ce81991c6100ae72481a31e0d003e134800b001e00ac025808d0e19012e96c8713291a520c065826b21fa300a015c00b04d2112c015804b019631cc2188d4105c61a2c20284c6805700ac025c269011a003c386402b84d2002c007802b0d1601261b182e280571c4c4ff80af089600ac09e80c9006b206c651402b8e2627fc15a92b50056257c0f08c02805702bc8de8ab505ba058c16f802b18da137c0f280aa80570704246402188b6006a00cc28b1dd1005e3848729002e00841658019005609a43128151082e0f540ef87a50fe20fb49f585d713b900ae00b802105960064384815104d2192420b83d503be0c0c5ce93250b150086010870914b1008600c92c7052a008401590e1054a00d450a8a5706a2204201ac5510eca00d429f86aa806b2d9c55e402b8d421afc01a4021a58e0a5400b8601004200ac01ac505054a4382015c0190c9214fc01086fb107647ec96380b1052a2f7413189f103f62d6a010d2c70032005c3658ac3052a14dc21c8649016218044098a9f22c62b5200cc709002e55fc00c852903ee1c1c02480210e0e012400b8529003255fc0fb94052d52002c63e909e804314a41ae800b14f2522412c4019aafe005c321823b0e1214a44ad8b230d0656ec95694cd06b601cc33a401780961c2432480210032096c0158017058200d43128055082e2d440a68c1880ab192402b8b5111622dc48c1805480af19241ea926103be2f243f8836a806b2f0c3908b6a802f00ac384864900421d7c00c825b2d3e20ec41b883d0f4a1fc48cf871d002e00d45018651023a176a01ac0210e121d7cb4f883b0fe21e9400c825b0e0e03ac1a4835b27c61ce40a08095112625645ae4017aafe1c24010854f0ebe1c1c12d80190bda1b941cd872921465a7c41c87e510761fc435f86490622280c00b80c7006a1d4412682512086385c4a081ec806b1fc43f791fb0d3e495c61693df08ce166c01a83b1014a04c41638347040a1e1c2db88630e4900ae38486490042153c3af870704b600642f683110dca1ca414382b10df620ec41c883d23f61fc43f2871d005601bc34f85d724ae30b49ef859b2146005c3288035014a0ef41638347018e214c3c4828e80570b044ec8b5a8043006447c849704b61c1c384845d0096192401082c10a7e1bec41d883d0f4a1fbc3f8871d030a00ac31282c111f24fac00b8b71050a46440f8813280570b042ea88b10736174c2e680570abe156c4be802a830b) (q (ReplayFast.packedGroup 6 0x150c88e401d869e017429f933b106e20f4864871d2ace27643838a1a801b005c0098a87001a001c005805d0e0e22d416180751509004e00b800700ba004c0238a2505fe0a8440d801d1622056c2a1800f1f1e0d5c16240478a7e537c41e871d13b2005c02e801329be20dc8cf8707000e289c5b384cd09aa2c2c29f800d002e001c005911d0462034a006c01700ba0034023870701b9011e006805d002e11843b2853f21b614fc3e990cf218e1c1c161400d80ba005c0068460802f001c02e86bf06220a5400b800b0542028c45a81490e0e011c03184170a7e45d487f91b880c701740038311052a005c150800b116a028c0a48707008e19245cc8150808f0b0c0bd81b129be0d4441c883d0fca1c743a380470aba06ac36a84cd09ae4cdc0868b9b08a606fc9258978800f4b1c003400d80ba14fc05f40078e0e017403180070026003403f8a9d0102268431580a500fa0482040c05d0026190c18b8a970e56047203fc05d00261c1c161805d002618a403a807f010201f629288b5288e14cc03e801881031fd44d2407f80ba004c9c78317012a2af41a7895480eb01d43cb400d800e0a8402e8a4300261afc03f8aba800f017435f800d000e2bac588807f87aa206c4ff85430d71003603180af0a4a500c07188b50c26218403f9523012e03d40068d0b0bb204040408408812f1494a2391bd012e0e24938407f80c6149487d40078e0e017405c800701a6053457883d50a6e1afc9aa86b8800f1c1c03180b901a601743cb807514fe112c24b845d00ba001c536801502b601fa003c797107a1d1c41d87f10fde01d432485370ba220142da81f10722536417c8aed062a26cc31595c90ca20a142088007015206c40a683510359034e0538ae9150a192420b80d3107604f2069c62900ba1fc4106841c81731c1c02e80d301d602e405340eb80ba1c1c06984d5087e1f12069d44100ba2c145858a2b046902e60cb8ae880c701741348707015e02e4069876501d603dc07c806302725a7c35585d110722bb4536863f0b3234c407e40f980ba1c1c13480b901a603ac07b8a8d01f207d458540f98e0e34c407c93b481fb017411a8063161503e602e864b0eb503de29f826881d709a429f805d00261c1c069876504d20b0c02e80af057a192403181392d3e1aac9dc8891112a178c2f08839003206e40db863f0ef21b72069c20902a209a429f8269017f105c9e3969e8173017413487070172084410485370f2e200c0a840b980ba09a43838765017e034cb2b80b881a701741348765017e1c1c4c1853f0c921d6a05fc6a10d7e14dc282843908d20a943c582fd05c61ec423540b9814e283c1a640a5867214dc2808796803b09a4150815b003902564f9883f056a0d8410593d480eb14dc401405d80ba034c05880a50e121c1c96382c10a7e05241f182c1036201d4579834f054e20dc86483dd22064c344e7405d80ba052c38482c10a7e034c05881b10e0e0f8c04a8349258e1e7457940958e262bcc03ac649082e088c999405d8e120b04052853f0236034c05886df00ba071c07586f50a1601d41ad8291020e56e407b80c080eb034c058870900ba0b040d8807506b21c4c1118f6880eb017406980b106ce0d2438482c103623d8c7b280a50a7e046c0e380eb0a161bd438383e30dbe01d412480b901f24c440d8809502ee1cec867877a81730e5474b93af0252390405c828880eb3d947b380b1017e0b7c03a8394817f52fc0fc8eff1b3a048c05f40eba71e0f1202ec7090582029429f811b01a602c40d8870706ca0d7455a83630e2603ac02e938f271a511c30995250ea501768de9539051a0f8c160805d082e0544579854d069e4abc01e405d9f2a3dfc7c58fad026202fc6d493af00ba25fa05fc0bf04a20a22052c709058203f400b815b014a06c438383e30a52511c7b88365237a2ad4a9c85f7141903f638482c10a7e005c0ad80a50e0e0074075c3e305820b141ae91bd2a723e947d88417242d034e38383e30e120b0415e800b01a6005c052815b0a7e05147cd83350e7e2bca069c709057a002c38380fd052a028c45a9489057a002c1f182c1036214fc0698365156a5a6408980eb03de139a069c54126fe54f4069876d1555044e15e800b07c60b041b291bd156a0d8ca9c80eb0bee07bc4e78a75082e208a07ec709057a002c38383e30582044c0d8817d0a7e22d457994891602105c07e8ef71a423ae20bec7090e0e044c0a483e3066a0aa40be880e82271c24383811b057a002c1f182c10a7e044c5808af3109643d458641458e120af400582c1002e056c29f8113002e2c62090cbbf16b500e616089a7002626ea00cc019032a2b5a00cc019151200e44068ac68033006455e91430f9a20bc97982630ea100660a2801915a60d140908750828b00e45638a9b266220948678145156614fc8ed81b2828b065456b81450a761b2456a869d21ce03ea0cac0190e0e2b4a0a2cac7007300643858ad2803300e40ca80191512192456b82d102890656324803915ae0b440a292c7151100e656a8709158e14fcb4f883d0e3a276454d401980322b1c50c853f00722b5c00b8ad5001622d454d8063154d00e629f86490c4e1aa41a19419007204243638195156506ce6988ad08033286400c88370e321c249db8ad6803300643848ad6803328641a193b70a7a) (ReplayFast.packedGroup 6 0x197400941078cae004a07bc63d002503d631c801281bb193421940cd8e16004a05fc64d01b902d634e86a9016102a615b80be814f0f7407a40118d16004204dc2270439026637182ba811706940d1402d86ba033200ac14d0a8644d2009c2c30d960d440098543259a0052009c013005a029c00a802d16b218cc188809905860f8c0b18351186100b6892808b0412022c108831102f600541f1869d0586431c41b8719245a00b204cc2c307c61b1400a80a90132296c1a186a9011608442258351013620ac41287730fca433c10c86db0dfe469c08684cd0a6621645f04099a58e02a458b8099067a005204cc0a90132209488f80a9162e051c00a40a980c6004a04dc0150dd218cc5ac4099802a4cc45ac408b81161544009408b81160b0c0fa83e28117022c04d831102c61f8c04c409b802a0b0c15682c326aa022c00a86a702c62c2c21b86cb002a17ec97d92990c6a18b44de8315164d026604580150d4e4b944f28181258a0882045ca5900c6022c0538a5900c6022c3718099057627ba04cca5900c602d400a934710561dac1a282c301320dfa045c137002b00541a88112802b022c0c48837233e0054083911d01ed022e00a8543020d005608d81310a7e046c2a6811b08a6005404590f502920b0c0318351225e04f441e81b10e8e06b4054942f0822026a098c0630279046e0898351023615141f1815d026209b43b98839031105761f192c7037d05560ae81551cf6063c843415d9fda39640d38ff682ab064cafc406d880201b40b7815e82a324fca44803a823f017409a81bd01960d7407c8151214e3a1c0cd8fb68167000c3ae405d81f2000c02e405fa10a3bc40b58fa2809f0d740504045a75e0e5401fc045007e0a2c06983dd038100fe022803f0112039ca76874b02ae0014288850f009e0fec0dc837500bd013e022803f009e02cc0aa80890e961444073815706ce4504ae88485032e08aa059c08901ce1d2c28881571a5e196c0ae404f8112039c0ab832521c1011601f93af127e0224073896b00be055a01fc2d704ea15f40014001a75e243c145815d0002011428880d280034ebc48780890516071c0ae829901660b04000803f03fa008c0cc804f02f902ce9d7890f01120a2c0e3853f0a81011614c8367275e1f8446a808904f20d4c13b8c45246206140e78045023e243405989e280470584a938022838f002c2868160832f006c112839f06e608b20c5c0c12446062a0c4cc0726760f8a01ec03d0099008611f8243004105b643a821b031105a60b48f4e82a30544728819f1d0105460d3819d1f4501765d2805d02d904960928f711cc606748094125965a0a8a081d2d3256207949ea85eb070a08f4081822e81eb070428d40e38c9a057201ad055006a550c6f9409b8a7e4cca03ac28b2c2101a692780ff249900f604d80f4803b29fc071803d003a258c576403d95e62bc40e3835101c60074576862d0a7e30c200ecaf3007a2bc4071801d106500f63858aeb01c600f44d986350d3a1b2c164403d862a038c34e86cb144200f457886270c920074034403d838e288417f80e30d96154403a89b321e6065c415876b0fca04943bf86db0e8607342e584d502a2545c01e820d15e101d6510807515e2537c41c87e50efe1b6c10684d5007901d63208a210392054435b81d900ea20e4a6f41d994420d0c07141c981c61b2c5188ae90dc20f7409341c78e162baa0d1c1a3043d071696c818a83034a948b58bc0804f02f40c08f9a80431b8401081e2800f001c013415d800e0572087c007021d059600381648383001c4a841bf800e1282045c007011506e600382d2836f001c18f41b5800e117a0d9c007187106ae0038c028333001c4524197800e284a0cac00711dd05f600388b282ef001c5db4145800e2b7209ec00717f504e60038b1a8263001c53d4123800e2b3a090c007164904760038ae28237001c5e64113800e2b82083c00717d103f60038a1e81f7001c52f40f9800e14c207bc00716ed03d60038aa081d7001c51d40e3800e2bd206ec0070c89034e003852c817f0ae400d405392ba014c48740b9800e473c18f8291050502b60038820814b46a423890e4814739cc31b80ac812f0a2c7db405b89b2016a043c003067501360268097014626b429e89a2809b001c02689a71342028c4d689b100c6021c4d240a3809a1c2c4d3404d8a7e013404bc8370e32268400389b1257226ba026c097134601344d291db1a6226aa026c0071362028c41292a50ea214dc04b89a3134201348bf89ad23b659544d540a3800e1eac4d84097892e001c4d880970d3a26ba04bc0071362268c29d86c921ce03ec4d74095812a025c6f1824d1b9d025e1298251203902568189055049e37ca042c8671879001e384800681031514526406787ba019a008c0110b8501fe154834f063501f600581b11fed01d63f2876b0efe569c092406586a60782031c28b21f5012e032804b010a394a02ec199033a38ea023c47106a9005e3329545062630ba009c0070e1900360ff801a800f003400b805d148614fc0d8801d267620f438e800702a21d942ae4007802e003402e8a43036214fc003800b008e004c45a815a8027294c0098120808f007445a92e9024100761a8834f14fd004e1ae8202801b005c0038013001a00744c3834f2ace0a843c18abb0f9a)))) (q (q (ReplayFast.packedGroup 6 0xec7e3893e804f152403180a5019a01d407190f90d2e116c01390e11eb9009e2a4942f0b0a21e2002c15b00090096ae985c9031a06446b2401f804e007a001c03f009e0094015828b0005013e002803f009e0324000404f800a01161b1829e807f0d74002c025007e00140228124807f011401285750249009605380d3007e009496c83a5275e0492012c03f004a0d740644025807e013c08f813500de2ad400083650232045401280ef264e08041408357053d013e053804b81a6016a01fc03f00ba473c00080a706ba0d8c01580cb05ae350417180d3239100fe0228354804f009c0458e3103223c6a018c0310002032c03881190056036406b80730a9e0a04a1e803f00cd00ae015804a807f153c28581d5081204ac10085c1073e0082018c0710232032c49a80d9048a1d74195832d0d061a2c34b82b90c3e091c06f801b08120db407480f8803f00c424a401d84fa03fc95a400da27e0e7c006401592e2013a000c00106ba005200bc16902e63a1c0d08f5e802b000400f800106ca007426c8015036e0abc00a81b700020d9498740158002007413e800106c600741b2801705162ad42d484d9002a276c8438055275e0a0c0f380950156074200ac001003a0d9400b828b156a056c1ee85a909b227fcb4c80850a7e000455a8365003a16a40a48081002a06ca00bc15b07ba145c22d8f5d109e055a000c01d000200fc0ad801706ce450402080ad01c643e200bc01d0002014c00b8291036d014e029801d02b6143402c829100750166000801d02b614340738f5d0389014e00e815b0a1a00041b3914118e2045c9d7818a807f00b401f404fa82e3c6201fc001003a136400b81b701ee05bc0968141246203340be8037836214fc8018541275e2f8a00bc1551eba2e7c9d780e7006d000600b8000805b03340054017803a056c289850d21f2002a000c35b003a056c26c8001022e4ebc49b81b710f21444a9e81790599000600b835b000200b401f890f01c60432000c01d09b2000201fc35b003a056c016890f0a22102a016c01d0b5250cc7e3893700ee06dcb3c8140802f0d6c00e85a909b2005c02781b7007e014c02c8261122200b47e381dd00ee21940f5405987ea045c06180b7111205c445b4053803a54f401f801700a60074a198fc7284621e403c8071000a0372029c04f121e1504145853f02f900fe02781b7002e0d6c00e85a909b24ebc01f890f122200b414583fb019e01ec042404f802e00740278f5d275e039c071890e809f005c00e89372866045c016801d0b5224dca19804102b603b404e857900b244ca00bc35b003a13640279433173e48c408b924f0122023c2a0815f02ba03340db8017272a01b42a98986809f0d6c00e815b09b2011c0db80f70282013c05b817502e2574ca9e942e809f03dc0c38112808f136449b80019eba0d6407380008083056c26c86810d12143c029403185da2f8a013c08b0326069c713401d8062018400e80272866011c0278041275e027a030c533008d013e0188395006250cc00e80bd008f00c400e80472866009c0b693af009e24fa023c031003a2574145807d0062011c0a5800b0589013e145800a80630d7400f801d009e3e6c84380a1033650cc0188e7a809f0074027819d034e0d747c8404f803e00740308135009d018600e807f1c8e032c9d7835d037a0184145943311f501fe00e819f06ba018473b9433275e257a018d3af16650076018801d003f15c4005401d806206dc00e816f019a007c0be80c701aa14e46598107024d00c600e80cd02fa14fc0058031018e0b1200ec09700fe03540638543016a0d246038837233e437c00e40b5812e01fc06380d50a860b1405a817d022224fc4ae93af0395025e0db81af06ca025c0be80eb0dc203ec00e841712ee14cc324933306924c3c9d780b881f7025c005811e81d7025c0be80d5016b1cfc00e409783760d940db8571012e03ac59880b481d7244405a4097818e03542a1809681ab035450580fa81ab0d0c19a8138818f052c0a681650686288a05ac28b0a3501fe01885490015007600e833d066a03aa023c07f024100c64bb80d5016a06d40bb8031008d02d606a804385162572020c0bd101650cc018d3af0729005600a807f0362054c2d4804306c6276c1b28ab5001641748398eeb042600c40948081015a02d43758825105e1d1438e804122ea1574063825e81030924a8f81e709cd010e7fb850d1fe9010602180410351005603f80150102288c354853f0dd6209486790c715090206406807f80fe02043548183055227fcb584183a366431c543408195f6289203fc17d002a020403f8a2514aa052c1a78d3114c61b1c32591a715de438a03fc01500fe2c442208aba80ff02040be92c500fe20948678d3114da27fc8d3407f82964b14412911f00fd02060be8081258a209488f8545160e0d2c5584015829a150c00a914320be1f34863882f258a28420a9c00b1f35041e0a989108023041c0084181830604c2009c61b0025040e0818012802f005c009417b830a004a079c0f30025053e0a78012803f007c009416f8532004a046c08d002505ae609801282c7569400941618972004a0afc1cf002505765fb8012828f19340ca413d83ae004a09bd68b002504c64858012824f049c009411baa92004a089d5450025033e32680ce821b) (ReplayFast.packedGroup 5 0x5ec01140058002001c022802b000e09a4056808d02de000c00285a901da48c45cf844d013a01ac047817b02be046a003c02b04d20004003800f0006056caf3844d06ba02b41ac816f003a011c1fa8101027a06aa007c007015a0d7404640078582007c1b280ad02c606ac01984df000e003a019c3631a8604344ff8c5a801f27fc04a8038800f02b41b28ab5000e003c1b282c104d2000408185a3035627fc8408a42800f02b400080af0226003c09b85a5000d003e0f485a9001d007e0198003003e3d749d780e713fe1cd2019c0ad011900ae370804a8047028c444401d8046020c04489f480330d4c004401786c608ca006c35d0013002400680ad02dd0036963800c8023023400f400d802e00548dd800d011250a41b3824104f64384028942d05720042006c017001246ec1b3924f0019005e00a92c7001200b402c4015815a002614591bb001200f4142836505220a5ca8e87ed00690036005801e8013002496383490dc600340b78365052243848e786830d2e006400e853300664b24286954300560544054803b027e122c1c280bf02fe005c00a4033801a05bc056801d239e438415c8349285215b4019935304e500ce00e92c7001a0a4400c836502de002420280150212183200ec349001a473c8708365003a02a40b780e312d50066006816f003202b200ec083011200ca00cc00d25b20a441b2828b0075005e1a48351009a00641a080e501610036120834921c2473c15c803f001a009c145815901060224019801d002d003601f90e105721a2c1a49429239e4b1c12086e300a6006c0ac83e100b20d9c02a809b00d203c40064059a39e438415c86e3048250a4029815900360f84345801d156a46f4056800d84f6057c20382370019014e044827e807f0d24062803da1c20ae48e78241007e09fa004c05300b600f402c92c700c20d2404c854b00ba000c19f91970011014e87080530692016401e805b2b024b1c12086e30006443c122833126a20444341868b0d2e0ae41d28093080a100c082812f00360dd40668079070a051a029c05904820d24029806500ba0164963806123520cfc00a405b8692016401e91cf258e018404c919700ba0cfc0628009a1c200240aa405980b600f601e805880c30d4407e405d86a2013202dc36521c209748e7405986a20472019c01f25b200ca01ec03d00ab009c056403d86920d440b7809904824b1c0b0827b275e070c01e80fd009a015402c801903a600b40138dd90a7e048a02cc0f50301015604c804d258e03f4120816f04f607c40a28055003203d4095405582165a0a029c3312ce60302027c32703b900fe01393528057)) (q (ReplayFast.packedGroup 4 0x2400180f7001604cc0ae400d8dc60004348801b001a0122001c00d002a0e541ae80030012004c088802101ea007c28580d280270054005801325ae00340114021801a00541ca8013156a0d8c3a9401f8016003c01580da802b00240b7801501a24d441ae800902d5004e00180090059002e00f80030016004c00a820f001a0d8c1ae84190042008e47d805f06a2043a010c01f0006002c006801506c600241ae801302de2ad43a98021037a059c0658131113a0a02010c01506c6003400f80030016004c55a80f901a60b8c34582df028603a40148020803f007c00ac009019a006a009c61d0c3e0024093400d802a0a2c00a80090006053c00a835d29060024018800300ae003409d84af06ca00ac07c8013002a12140008101015e000c47f80e10566541c140401f8ae2000a00dc009011a000a00ad2d9010e0d74059400f819a0026056800f002a0024056828b25b2021a00ac0550032056a004c0ad0012003e2b8835d002a006a004c01f015a003c00f8009015a0a2c04c951d121d007e02180ac801302b40dd80ad0516243c056828b01a2257400f800901320c944ea401f801e02b200dc003001f009c0ad400780020af4056800502de02340d883670006013c26c95e70b520fd40738f5d25b2006c01288ad017621e4048802f23ca) (q (ReplayFast.packedGroup 2 0x404780891949000600195e70002055c0738016800b003c00c800500160d64003400b8032000c00280e71eba4b640078009002100160078009011a0064002800b0002000c26c804106b20072002c019001e001401b800b80060064918808f226601dc08b924f000200240ae80f280070024066800d0036) (ReplayFast.packedGroup 0 0x320014001800902de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34195 : (runProg 6 (evenMask 217) (s34195,get4 s34195 0) p34195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h63 h64 h78 h79 h87 h91 h94 h96 h102 h103 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s34195 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R Z7457 u46 46),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),(R Z5180 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2016 103),(R Z5854 u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2726 53),(R Z6852 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4294,(R Z7735 u94 94),(R u65 Z202 65)⟩,⟨(R (R u87 Z1180 87) u119 119),(R Z5421 u91 91),(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z2177,Z6186,Z2177,Z2177⟩,⟨(R u121 Z2933 121),(R Z7005 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z476,Z4570,Z476,Z476⟩,⟨Z1403,(R Z5548 u124 124),Z1403,Z1403⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6478 u46 46),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7176,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4702,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1736,Z5757,Z1736,Z1736⟩,⟨Z2498,Z6740,Z2498,Z2498⟩,⟨Z3594,Z7338,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7508 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z5328 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2053 u39 39),Z5982,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R u117 Z2752 117) u119 119),Z6894,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4338 u91 91),(R (R Z7764 u46 46) u94 94),(R Z275 u78 78)⟩,⟨(R u96 Z1223 96),(R (R Z5452 u91 91) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2210,(R Z6254 u94 94),Z2210,Z2210⟩,⟨(R u57 Z2949 57),Z7062,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4604,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1473 u61 61),Z5568,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2375,(R Z6549 u94 94),Z2375,Z2375⟩,⟨Z3351,Z7196,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5090 u91 91) u102 102),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1805,Z5779,Z1805,Z1805⟩,⟨Z2601,Z6768,Z2601,Z2601⟩,⟨Z3671,Z7365,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3915 u91 91),(R Z7561 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5375,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u57 Z2097 57),Z6046,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2786 117),Z6917,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4382,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1290,(R Z5484 u91 91),Z1290,Z1290⟩,⟨Z2236,Z6314,Z2236,Z2236⟩,⟨(R u57 Z3001 57),(R Z7085 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4637 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1518,(R Z5668 u102 102),Z1518,Z1518⟩,⟨(R u63 Z2413 63),Z6618,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3456,Z7246,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z819 1),Z5113,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1853 68),Z5803,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2659,Z6787,Z2659,Z2659⟩,⟨Z3730,(R Z7401 u94 94),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4170,(R Z7663 u46 46),(R u68 Z160 68)⟩,⟨(R Z1123 u94 94),Z5397,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2140,Z6114,Z2140,Z2140⟩,⟨Z2904,Z6941,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z392 1),(R Z4490 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1336 u94 94),(R Z5504 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2264,Z6382,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7128 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4666,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5689 u102 102),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6702,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3546,Z7290,Z3546,Z3546⟩⟩,⟨⟨Z899,Z5157,Z899,Z899⟩,⟨(R u117 Z1914 117),Z5828,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2683,(R Z6819 u94 94),Z2683,Z2683⟩,⟨Z3775,(R Z7434 u94 94),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3835,(R Z7470 u46 46),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z5185,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z5860 u124 124),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u53 Z2732 53),Z6861,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4303 u124 124),(R Z7739 u94 94),(R u65 Z212 65)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5425 u91 91),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2182,Z6206,Z2182,Z2182⟩,⟨(R u121 Z2937 121),Z7034,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4579 u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1420 u32 32),Z5554,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2322,Z6501,Z2322,Z2322⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7180,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4716,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1761 u102 102),Z5764,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6746,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3603,Z7344,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,Z7513,(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z5337 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2064 103),Z5994,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2756 53),Z6904,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,(R Z4344 u91 91),Z7803,Z281⟩,⟨(R u57 Z1242 57),(R Z5469 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,Z6270,Z2216,Z2216⟩,⟨(R u57 Z2953 57),Z7068,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4610 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1495 u94 94),(R Z5574 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6558 u94 94),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3357,Z7200,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),(R Z5096 u91 91),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u4 Z1822 4),(R Z5786 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2608,Z6773,Z2608,Z2608⟩,⟨Z3690,(R Z7373 u46 46),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4134,Z7586,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z5380,Z1076,Z1076⟩,⟨Z2105,(R Z6062 u94 94),Z2105,Z2105⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6923,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u68 Z361 68),Z4394,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,(R Z5489 u91 91),Z1300,Z1300⟩,⟨Z2240,Z6330,Z2240,Z2240⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7107,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨Z599,Z4643,Z599,Z599⟩,⟨Z1553,(R Z5673 u102 102),Z1553,Z1553⟩,⟨(R u103 Z2429 103),Z6642,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3467,(R Z7255 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z851 65),(R Z5131 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z5808 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2665 u119 119),Z6791,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3737,(R Z7413 u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4178 u124 124),(R Z7688 u94 94),(R u68 Z164 68)⟩,⟨(R Z1127 u94 94),Z5401,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2158 u46 46),(R Z6130 u94 94),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2917 57),Z6952,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4498 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),(R Z5524 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2269,Z6402,Z2269,Z2269⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7133 u46 46) u94 94),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4674,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1663 1),(R Z5694 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6716,Z2485,Z2485⟩,⟨Z3563,Z7298,Z3563,Z3563⟩⟩,⟨⟨Z913,Z5163,Z913,Z913⟩,⟨(R Z1945 u46 46),Z5833,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2693,(R Z6825 u46 46),Z2693,Z2693⟩,⟨Z3784,Z7441,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,Z7480,(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R Z5313 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2030,(R Z5869 u124 124),Z2030,Z2030⟩,⟨(R u117 Z2739 117),Z6876,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4321 u91 91) u102 102),(R Z7746 u94 94),(R u65 Z219 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5429 u91 91),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2186,Z6222,Z2186,Z2186⟩,⟨(R u121 Z2941 121),Z7044,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z517,Z4590,Z517,Z517⟩,⟨Z1447,Z5559,Z1447,Z1447⟩,⟨Z2330,Z6514,Z2330,Z2330⟩,⟨Z3319,Z7185,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z714 15),Z5074,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1765,Z5769,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6754 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3633,(R Z7353 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R Z7522 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5355 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2076,Z6010,Z2076,Z2076⟩,⟨(R u53 Z2760 53),Z6908,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u103 (R u87 Z323 87) 103),(R Z4354 u91 91),(R Z7833 u46 46),(R u103 (R u87 Z323 87) 103)⟩,⟨(R u121 Z1268 121),(R Z5474 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z6282,Z2223,Z2223⟩,⟨(R u121 Z2977 121),Z7073,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4624,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,Z5579,Z1499,Z1499⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6585 u46 46),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3388,Z7219,Z3388,Z3388⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5100 u91 91),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1831 4),(R Z5793 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2613,Z6777,Z2613,Z2613⟩,⟨Z3707,Z7385,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4158,Z7634,(R u4 Z148 4)⟩,⟨Z1090,(R Z5387 u124 124),Z1090,Z1090⟩,⟨(R u121 Z2119 121),Z6082,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2880 u64 64),(R Z6928 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4409 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1311,(R Z5494 u91 91),Z1311,Z1311⟩,⟨Z2245,Z6342,Z2245,Z2245⟩,⟨(R u121 Z3039 121),Z7115,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4654,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5677 u102 102) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z6662,Z2454,Z2454⟩,⟨Z3495,Z7262,Z3495,Z3495⟩⟩,⟨⟨Z877,(R Z5136 u102 102),Z877,Z877⟩,⟨Z1871,Z5817,Z1871,Z1871⟩,⟨Z2671,Z6798,Z2671,Z2671⟩,⟨Z3756,(R Z7424 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4258,(R (R Z7693 u46 46) u94 94),(R u68 Z168 68)⟩,⟨(R u87 Z1163 87),Z5406,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2162 u46 46),Z6150,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2922 57),Z6985,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4505 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,(R Z5528 u102 102),Z1353,Z1353⟩,⟨Z2275,(R Z6434 u46 46),Z2275,Z2275⟩,⟨(R u128 Z3195 128),(R Z7141 u46 46),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4682 u124 124),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u65 Z1694 65),(R (R Z5699 u102 102) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2490 128),Z6725,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3574,(R Z7303 u46 46),Z3574,Z3574⟩⟩,⟨⟨Z917,(R Z5169 u124 124),Z917,Z917⟩,⟨(R Z1950 u46 46),(R Z5840 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2715,Z6834,Z2715,Z2715⟩,⟨Z3799,(R Z7447 u94 94),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,Z7501,(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R Z5321 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2045,Z5966,Z2045,Z2045⟩,⟨(R u117 Z2748 117),Z6884,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z244,(R Z4330 u91 91),(R Z7756 u94 94),Z244⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z5447 u91 91) u102 102),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2194,Z6238,Z2194,Z2194⟩,⟨(R u121 Z2945 121),Z7056,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4598,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1469 u61 61),(R Z5563 u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2344,(R Z6534 u94 94),Z2344,Z2344⟩,⟨Z3331,(R Z7192 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z718 15),Z5084,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1790 u39 39),Z5774,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2581,(R Z6760 u46 46),Z2581,Z2581⟩,⟨Z3645,(R (R Z7358 u46 46) u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R (R Z7527 u46 46) u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5360 u102 102) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),Z6030,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2780 117),Z6912,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4359 u91 91) u124 124),(R Z7843 u46 46),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R Z5479 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,Z6298,Z2228,Z2228⟩,⟨(R u121 Z2981 121),Z7079,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4633,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1508 14),(R Z5663 u102 102),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u15 Z2405 15),Z6602,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3430,Z7235,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z773 14),Z5107,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u4 Z1837 4),Z5798,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2639,Z6782,Z2639,Z2639⟩,⟨Z3716,(R Z7393 u46 46),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4163,(R Z7647 u94 94),(R u4 Z152 4)⟩,⟨Z1105,Z5392,Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z6094,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2899 128),(R Z6936 u94 94),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4482 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R Z5499 u91 91),Z1328,Z1328⟩,⟨Z2256,(R Z6362 u94 94),Z2256,Z2256⟩,⟨(R Z3074 u64 64),Z7122,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4659,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5683 u102 102),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2472,Z6682,Z2472,Z2472⟩,⟨Z3506,Z7280,Z3506,Z3506⟩⟩,⟨⟨Z888,Z5152,Z888,Z888⟩,⟨(R u53 Z1891 53),Z5823,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2678,Z6803,Z2678,Z2678⟩,⟨Z3761,Z7429,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4282,(R Z7719 u46 46),(R u68 Z172 68)⟩,⟨(R u87 Z1172 87),(R Z5412 u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2171,Z6162,Z2171,Z2171⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z6997 u46 46) u94 94),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z440,Z4561,Z440,Z440⟩,⟨Z1365,Z5544,Z1365,Z1365⟩,⟨(R Z2293 u124 124),Z6462,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u63 Z3231 63),(R Z7163 u46 46),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4694,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1718,(R (R Z5705 u102 102) u124 124),Z1718,Z1718⟩,⟨(R u128 Z2494 128),Z6736,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3586,(R Z7328 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R Z938 u23 23),Z5174,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u103 Z2008 103),(R Z5847 u124 124),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2721 53),(R Z6843 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3809,(R Z7451 u94 94),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z7458,(R u1 Z5 1)⟩,⟨Z970,Z5181,Z970,Z970⟩,⟨(R u103 Z2018 103),Z5855,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2728 53),Z6853,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4298,(R Z7736 u94 94),(R u65 Z206 65)⟩,⟨(R (R u87 Z1181 87) u119 119),(R Z5422 u91 91),(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z2178,Z6190,Z2178,Z2178⟩,⟨(R u121 Z2934 121),Z7006,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z482,Z4574,Z482,Z482⟩,⟨Z1404,Z5549,Z1404,Z1404⟩,⟨(R (R Z2319 u46 46) u61 61),Z6482,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7177,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4710 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1741,(R Z5758 u124 124),Z1741,Z1741⟩,⟨(R u128 Z2499 128),Z6742,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3595,(R Z7339 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,Z7509,(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z5332,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2055 u39 39),Z5985,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2753,Z6898,Z2753,Z2753⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4341 u91 91),(R Z7766 u94 94),(R (R Z276 u78 78) u102 102)⟩,⟨Z1224,(R Z5465 u91 91),Z1224,Z1224⟩,⟨Z2212,Z6260,Z2212,Z2212⟩,⟨(R u57 Z2950 57),(R Z7064 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4606,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1484,(R Z5569 u124 124),Z1484,Z1484⟩,⟨Z2377,(R Z6550 u94 94),Z2377,Z2377⟩,⟨Z3352,Z7197,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z723 15),(R Z5093 u91 91),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 Z1808 103),(R Z5780 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2602,(R Z6769 u94 94),Z2602,Z2602⟩,⟨Z3674,(R Z7366 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3959,Z7564,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5376,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u57 Z2099 57),Z6050,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2788 117),Z6920,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4386,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1291,(R (R Z5485 u91 91) u124 124),Z1291,Z1291⟩,⟨Z2237,Z6318,Z2237,Z2237⟩,⟨(R u57 Z3002 57),Z7086,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4638 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1519 14),(R (R Z5669 u102 102) u124 124),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6622,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3458,(R Z7248 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R Z5128 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R Z5804 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2660 u119 119),Z6788,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3732,Z7402,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4171,(R Z7674 u46 46),(R u68 Z161 68)⟩,⟨(R Z1124 u94 94),Z5398,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2145,Z6118,Z2145,Z2145⟩,⟨(R u128 Z2905 128),(R Z6942 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4493 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1337 u94 94),(R (R Z5506 u91 91) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2266,(R Z6386 u46 46),Z2266,Z2266⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7129 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4667,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5690 u102 102) u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2481,Z6713,Z2481,Z2481⟩,⟨Z3547,Z7295,Z3547,Z3547⟩⟩,⟨⟨Z901,Z5158,Z901,Z901⟩,⟨(R u117 Z1917 117),(R Z5829 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2684,Z6820,Z2684,Z2684⟩,⟨Z3776,Z7435,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3837,(R Z7475 u46 46),(R u1 Z10 1)⟩,⟨(R u4 Z980 4),(R Z5187 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u103 Z2027 103) u119 119),(R Z5863 u124 124),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u53 Z2735 53),(R Z6870 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4304 u124 124),(R Z7742 u94 94),(R u65 Z213 65)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5426 u91 91),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2183,Z6210,Z2183,Z2183⟩,⟨(R u121 Z2938 121),Z7038,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4581,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1431 96),Z5555,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2323,Z6502,Z2323,Z2323⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7182,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4721 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1762,(R Z5765 u124 124),Z1762,Z1762⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6748,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3613,Z7347,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7514,(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z5338,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2065 103),Z5998,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2757 53),Z6905,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z304 u23 23) u39 39),(R Z4346 u91 91),Z7806,(R (R Z304 u23 23) u39 39)⟩,⟨(R u57 Z1245 57),(R (R Z5470 u91 91) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2220,Z6274,Z2220,Z2220⟩,⟨(R u57 Z2954 57),Z7070,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4612 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1496 u94 94),Z5575,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2397 u78 78),(R Z6562 u94 94),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3359,Z7202,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),(R Z5097 u91 91),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1825 4),Z5789,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2609,Z6774,Z2609,Z2609⟩,⟨Z3691,(R Z7379 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4142 u102 102),Z7600,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1081,Z5382,Z1081,Z1081⟩,⟨(R u121 Z2112 121),Z6070,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6924,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u68 Z365 68),Z4395,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R Z5490 u91 91),Z1302,Z1302⟩,⟨Z2241,(R Z6334 u46 46),Z2241,Z2241⟩,⟨(R u63 (R u57 Z3012 57) 63),(R Z7108 u94 94),(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4650,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u15 Z1565 15),(R Z5674 u102 102),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u103 Z2432 103),Z6646,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3488,Z7259,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z854 65),(R Z5132 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),(R Z5811 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2666,Z6795,Z2666,Z2666⟩,⟨Z3738,Z7414,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4181,(R Z7689 u94 94),(R u68 Z165 68)⟩,⟨(R Z1128 u94 94),Z5403,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2159 u46 46),Z6138,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2918 57),Z6976,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4499 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1343,(R Z5525 u102 102),Z1343,Z1343⟩,⟨Z2270,Z6406,Z2270,Z2270⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z7134 u94 94),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z658 14),Z4676,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u1 Z1668 1),(R (R Z5695 u102 102) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u128 Z2486 128),Z6719,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3566,Z7299,Z3566,Z3566⟩⟩,⟨⟨Z914,Z5165,Z914,Z914⟩,⟨(R Z1946 u46 46),(R Z5835 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2704,Z6826,Z2704,Z2704⟩,⟨Z3786,Z7442,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7483 u46 46),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z5317 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2041,Z5954,Z2041,Z2041⟩,⟨(R u117 Z2740 117),(R Z6878 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,(R (R Z4322 u91 91) u102 102),(R (R Z7750 u46 46) u94 94),Z225⟩,⟨(R u87 Z1212 87),(R (R Z5444 u91 91) u102 102),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2187,Z6224,Z2187,Z2187⟩,⟨(R u121 Z2942 121),Z7047,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z523,Z4592,Z523,Z523⟩,⟨Z1449,Z5560,Z1449,Z1449⟩,⟨Z2334,(R Z6518 u46 46),Z2334,Z2334⟩,⟨Z3321,Z7186,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z715 15),(R Z5076 u102 102),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1787 u39 39),Z5770,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6755,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,(R Z7354 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R Z7523 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5356 u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2082 u102 102),(R Z6014 u46 46),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 Z2761 53),Z6909,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,(R Z4355 u91 91),Z7835,Z334⟩,⟨(R u121 Z1270 121),(R Z5475 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z6284,Z2224,Z2224⟩,⟨(R u121 Z2978 121),Z7076,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4626,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R Z5581 u124 124),Z1505,Z1505⟩,⟨Z2401,(R Z6588 u46 46),Z2401,Z2401⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z765 15),(R Z5103 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1833 4),Z5794,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,Z6779,Z2623,Z2623⟩,⟨Z3710,(R Z7388 u46 46),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4159,Z7641,(R u4 Z149 4)⟩,⟨Z1093,Z5388,Z1093,Z1093⟩,⟨(R u121 Z2121 121),(R Z6086 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2881 u64 64),Z6929,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4410 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1312,(R Z5495 u91 91),Z1312,Z1312⟩,⟨Z2247,Z6350,Z2247,Z2247⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z7118 u94 94),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z644,Z4656,Z644,Z644⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5678 u102 102),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2459,Z6666,Z2459,Z2459⟩,⟨Z3496,Z7269,Z3496,Z3496⟩⟩,⟨⟨Z882,Z5148,Z882,Z882⟩,⟨(R u53 Z1877 53),Z5819,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2672,Z6800,Z2672,Z2672⟩,⟨Z3758,Z7425,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4266 u102 102),(R Z7694 u94 94),(R u68 Z169 68)⟩,⟨(R u87 Z1166 87),Z5408,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2166,(R Z6153 u46 46),Z2166,Z2166⟩,⟨(R u57 Z2926 57),Z6989,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4506 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R (R Z5529 u102 102) u124 124),Z1358,Z1358⟩,⟨(R Z2289 u124 124),Z6442,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u128 Z3196 128),Z7142,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4683 u124 124),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u65 Z1700 65),(R Z5700 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,Z6728,Z2491,Z2491⟩,⟨Z3575,Z7304,Z3575,Z3575⟩⟩,⟨⟨Z919,Z5170,Z919,Z919⟩,⟨(R u103 Z2004 103),Z5841,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2716 u124 124),(R Z6839 u94 94),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3801,(R Z7448 u94 94),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R Z7502 u94 94),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z5323 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2046,Z5970,Z2046,Z2046⟩,⟨(R u117 Z2749 117),Z6886,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4331 u91 91),(R (R Z7759 u46 46) u94 94),(R u14 Z248 14)⟩,⟨(R u96 Z1219 96),(R (R Z5448 u91 91) u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2196,Z6242,Z2196,Z2196⟩,⟨Z2946,Z7057,Z2946,Z2946⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4600,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1470 u61 61),Z5564,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2345,(R Z6538 u94 94),Z2345,Z2345⟩,⟨Z3333,Z7193,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z719 15),(R Z5085 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u103 Z1796 103),Z5775,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2582,Z6761,Z2582,Z2582⟩,⟨Z3647,(R Z7359 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R Z7528 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5361 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2091 57),Z6034,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2781 117),(R Z6913 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4362 u91 91),(R Z7844 u46 46),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),(R Z5481 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2232,Z6302,Z2232,Z2232⟩,⟨(R u121 Z2982 121),Z7080,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4634,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1509,(R Z5665 u102 102),Z1509,Z1509⟩,⟨(R u63 Z2407 63),Z6606,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3451,Z7239,Z3451,Z3451⟩⟩,⟨⟨(R u96 Z804 96),Z5108,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1838 4),(R Z5799 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2647,(R Z6783 u94 94),Z2647,Z2647⟩,⟨Z3719,Z7395,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4166,(R (R Z7648 u46 46) u94 94),(R u4 Z153 4)⟩,⟨Z1108,Z5393,Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z6102,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2900 128),Z6937,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4483 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,(R (R Z5500 u91 91) u124 124),Z1330,Z1330⟩,⟨Z2258,Z6366,Z2258,Z2258⟩,⟨(R Z3075 u64 64),Z7123,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4662 u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5684 u102 102) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6689 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3527,(R Z7283 u46 46),Z3527,Z3527⟩⟩,⟨⟨Z890,Z5153,Z890,Z890⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5824,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2679,Z6804,Z2679,Z2679⟩,⟨Z3762,(R Z7430 u46 46),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4286,Z7720,(R u68 Z173 68)⟩,⟨(R (R u87 Z1177 87) u119 119),Z5413,(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2173,Z6170,Z2173,Z2173⟩,⟨(R u121 Z2930 121),(R Z6998 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4563,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1367,Z5545,Z1367,Z1367⟩,⟨(R Z2294 u124 124),Z6466,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7167 u46 46),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z4697 u124 124),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1729,Z5754,Z1729,Z1729⟩,⟨Z2495,Z6737,Z2495,Z2495⟩,⟨Z3589,(R Z7333 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R Z940 u23 23),(R Z5175 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u103 Z2010 103),Z5848,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2722 53),(R (R Z6844 u46 46) u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3823,Z7453,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7459,(R u1 Z6 1)⟩,⟨(R u4 Z973 4),Z5183,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2021 103),(R Z5857 u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2729 53),Z6858,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4301 u124 124),(R (R Z7737 u46 46) u94 94),(R u65 Z207 65)⟩,⟨Z1182,(R Z5423 u91 91),Z1182,Z1182⟩,⟨Z2180,(R Z6194 u94 94),Z2180,Z2180⟩,⟨(R u121 Z2935 121),Z7028,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4577 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1415 u32 32),Z5551,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6486,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u128 Z3304 128),(R Z7178 u94 94),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4712 u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1746,Z5761,Z1746,Z1746⟩,⟨(R u128 Z2500 128),(R Z6744 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3596,Z7340,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,Z7510,(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z5333,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2061 103),Z5986,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2754 53),Z6901,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4342 u91 91),(R Z7787 u46 46),(R (R Z279 u78 78) u102 102)⟩,⟨Z1235,(R Z5466 u91 91),Z1235,Z1235⟩,⟨Z2213,Z6262,Z2213,Z2213⟩,⟨(R u57 Z2951 57),Z7065,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4608,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,Z5570,Z1485,Z1485⟩,⟨Z2380,(R (R Z6554 u46 46) u94 94),Z2380,Z2380⟩,⟨Z3353,(R Z7198 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z724 15),(R Z5094 u91 91),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1815,(R Z5783 u124 124),Z1815,Z1815⟩,⟨Z2605,Z6770,Z2605,Z2605⟩,⟨Z3675,Z7367,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4126,Z7567,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z5378,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2100 57),Z6054,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2805 u102 102),Z6921,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u4 Z352 4),Z4390,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1294,(R Z5486 u91 91),Z1294,Z1294⟩,⟨Z2238,Z6322,Z2238,Z2238⟩,⟨(R u57 Z3003 57),Z7089,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4641,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u14 Z1520 14),(R Z5670 u102 102),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6634,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3460,(R (R Z7253 u46 46) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z843 65),(R Z5129 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),Z5805,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2661 u119 119),(R Z6789 u46 46),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3733,(R Z7407 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4174,(R Z7678 u46 46),(R u68 Z162 68)⟩,⟨Z1125,Z5399,Z1125,Z1125⟩,⟨Z2151,Z6122,Z2151,Z2151⟩,⟨(R Z2908 u119 119),Z6943,(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4494 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z5522 u102 102),Z1338,Z1338⟩,⟨Z2267,Z6390,Z2267,Z2267⟩,⟨Z3158,(R Z7131 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z654 14),Z4668,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5691 u102 102),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2483 128),Z6714,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3548,Z7296,Z3548,Z3548⟩⟩,⟨⟨Z908,Z5161,Z908,Z908⟩,⟨Z1925,Z5830,Z1925,Z1925⟩,⟨Z2691,Z6823,Z2691,Z2691⟩,⟨Z3778,Z7436,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,Z7476,(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z5188,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u103 Z2028 103) u119 119),Z5864,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6872,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z214 65),Z4306,(R Z7743 u94 94),(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R Z5427 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2184,Z6214,Z2184,Z2184⟩,⟨(R u121 Z2939 121),Z7042,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨(R u96 Z1432 96),(R Z5556 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2325,Z6506,Z2325,Z2325⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),Z7183,(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4722 u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1763 u102 102),Z5766,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6749,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R Z7349 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z7516,Z35⟩,⟨Z1018,(R Z5353 u102 102),Z1018,Z1018⟩,⟨(R u103 Z2066 103),Z6002,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2758 53),Z6906,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u87 Z310 87),(R Z4349 u91 91),Z7810,(R u87 Z310 87)⟩,⟨(R u57 Z1248 57),(R Z5471 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,(R Z6278 u46 46),Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z7071,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4614,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1497 u94 94),Z5577,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6578,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3373,Z7204,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z729 15),(R Z5098 u91 91),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1827 4),Z5790,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2610,(R Z6775 u46 46),Z2610,Z2610⟩,⟨Z3692,Z7383,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4150,Z7606,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,Z5383,Z1087,Z1087⟩,⟨(R u121 Z2115 121),Z6074,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2859,Z6926,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z366 68),Z4398,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,(R (R Z5491 u91 91) u124 124),Z1305,Z1305⟩,⟨Z2242,(R Z6336 u46 46),Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z7112,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4652,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u63 Z1566 63),(R Z5675 u102 102),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u103 Z2438 103),Z6654,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3489,Z7260,Z3489,Z3489⟩⟩,⟨⟨Z864,(R Z5134 u102 102),Z864,Z864⟩,⟨(R u68 Z1863 68),Z5812,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2667,(R Z6796 u94 94),Z2667,Z2667⟩,⟨Z3739,(R Z7419 u46 46),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4182,(R Z7691 u94 94),(R u68 Z166 68)⟩,⟨(R u87 Z1158 87),Z5404,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2160,Z6142,Z2160,Z2160⟩,⟨(R u57 Z2920 57),Z6979,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4501 u102 102) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,(R Z5526 u102 102),Z1346,Z1346⟩,⟨Z2272,Z6422,Z2272,Z2272⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7135 u94 94),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z660 14),Z4678,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u65 Z1689 65),(R Z5696 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2488 128),(R Z6721 u94 94),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3568,Z7301,Z3568,Z3568⟩⟩,⟨⟨Z915,Z5167,Z915,Z915⟩,⟨(R Z1948 u46 46),Z5838,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2713 u124 124),(R Z6829 u94 94),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3787,(R Z7444 u94 94),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R Z7484 u46 46),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R Z5319 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2042,Z5958,Z2042,Z2042⟩,⟨(R u117 Z2741 117),(R Z6879 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,(R (R Z4323 u91 91) u102 102),(R Z7754 u94 94),Z228⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z5445 u91 91) u102 102),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2188,Z6226,Z2188,Z2188⟩,⟨(R u121 Z2943 121),Z7050,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4594,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1453,Z5561,Z1453,Z1453⟩,⟨Z2336,Z6522,Z2336,Z2336⟩,⟨Z3325,Z7190,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z716 15),Z5080,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1788 u39 39),(R Z5771 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2560,Z6756,Z2560,Z2560⟩,⟨Z3642,(R Z7356 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R Z7525 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5357 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2083,Z6018,Z2083,Z2083⟩,⟨(R u53 Z2762 53),Z6910,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4356 u91 91),(R Z7837 u46 46),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5477 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z6286,Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z7077,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4629,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u14 Z1506 14),Z5582,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2402,Z6590,Z2402,Z2402⟩,⟨Z3422,Z7221,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z767 15),Z5105,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1834 4),Z5796,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,Z6780,Z2634,Z2634⟩,⟨Z3712,Z7390,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4161,(R Z7643 u94 94),(R u4 Z150 4)⟩,⟨Z1100,Z5390,Z1100,Z1100⟩,⟨(R u121 Z2123 121),(R Z6088 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2883 u64 64),Z6934,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4414,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1317,(R (R Z5496 u91 91) u124 124),Z1317,Z1317⟩,⟨Z2248,Z6354,Z2248,Z2248⟩,⟨Z3072,Z7119,Z3072,Z3072⟩⟩,⟨⟨Z645,Z4657,Z645,Z645⟩,⟨(R u96 Z1637 96),(R Z5680 u102 102),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2461,(R Z6674 u46 46),Z2461,Z2461⟩,⟨Z3498,(R Z7274 u46 46),Z3498,Z3498⟩⟩,⟨⟨Z885,Z5149,Z885,Z885⟩,⟨(R u53 Z1879 53),(R Z5820 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2673,Z6801,Z2673,Z2673⟩,⟨Z3759,Z7426,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4274,Z7702,(R u68 Z170 68)⟩,⟨(R u87 Z1167 87),(R Z5409 u124 124),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2167,(R Z6154 u46 46),Z2167,Z2167⟩,⟨(R u57 Z2927 57),Z6990,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4507 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R Z5530 u102 102),Z1363,Z1363⟩,⟨Z2290,Z6450,Z2290,Z2290⟩,⟨(R u128 Z3198 128),Z7158,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4686,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1706,(R (R Z5702 u102 102) u124 124),Z1706,Z1706⟩,⟨(R u128 Z2492 128),Z6732,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3583,Z7305,Z3583,Z3583⟩⟩,⟨⟨Z926,Z5172,Z926,Z926⟩,⟨(R u103 Z2005 103),Z5843,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R Z2717 u124 124),(R Z6840 u94 94),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3803,(R (R Z7449 u46 46) u94 94),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,Z7503,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R (R Z5324 u91 91) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2047,Z5974,Z2047,Z2047⟩,⟨(R u117 Z2750 117),(R Z6891 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z251,(R Z4334 u91 91),(R Z7760 u94 94),Z251⟩,⟨Z1221,(R (R Z5450 u91 91) u102 102),Z1221,Z1221⟩,⟨Z2198,Z6246,Z2198,Z2198⟩,⟨(R u57 Z2947 57),(R Z7058 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,Z4601,Z546,Z546⟩,⟨(R Z1471 u61 61),Z5566,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2346,(R Z6542 u94 94),Z2346,Z2346⟩,⟨Z3337,Z7194,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z720 15),Z5086,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z1802 103),(R Z5776 u124 124),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2585,Z6764,Z2585,Z2585⟩,⟨Z3649,(R Z7360 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,Z7537,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z5373,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2093 57),Z6038,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2783 117),Z6914,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4363 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R Z5482 u91 91),Z1288,Z1288⟩,⟨Z2233,Z6306,Z2233,Z2233⟩,⟨Z2999,Z7083,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z586 68),Z4635,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1510 14),(R Z5666 u102 102),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u15 Z2408 15),Z6610,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3452,(R Z7244 u46 46),Z3452,Z3452⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5111,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1848 68),Z5800,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,Z6784,Z2648,Z2648⟩,⟨Z3725,Z7399,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4167,(R Z7649 u94 94),(R u4 Z154 4)⟩,⟨Z1114,(R Z5394 u124 124),Z1114,Z1114⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨(R u128 Z2902 128),Z6938,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z384,(R Z4484 u102 102),Z384,Z384⟩,⟨Z1334,(R Z5501 u91 91),Z1334,Z1334⟩,⟨Z2259,Z6370,Z2259,Z2259⟩,⟨(R Z3078 u64 64),(R Z7124 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4664 u124 124),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5687 u102 102),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6690 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3530,Z7284,Z3530,Z3530⟩⟩,⟨⟨Z895,(R Z5154 u124 124),Z895,Z895⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5825 u124 124),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2680,(R Z6808 u94 94),Z2680,Z2680⟩,⟨Z3763,Z7431,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4290,(R Z7723 u46 46),(R u68 Z174 68)⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z5415 u124 124),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z2174,Z6174,Z2174,Z2174⟩,⟨(R u121 Z2931 121),Z7003,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z459 14),Z4566,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1394,Z5546,Z1394,Z1394⟩,⟨Z2295,Z6470,Z2295,Z2295⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7170,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4699 u124 124),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1734,Z5755,Z1734,Z1734⟩,⟨(R u128 Z2496 128),(R Z6738 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3591,Z7334,Z3591,Z3591⟩⟩,⟨⟨Z941,Z5176,Z941,Z941⟩,⟨(R u103 Z2012 103),(R Z5850 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2724 53),(R Z6845 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3826,Z7454,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z7465,(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R Z5184 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u103 Z2024 103) u119 119),Z5858,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u53 Z2731 53),Z6860,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4302 u124 124),(R Z7738 u94 94),(R u65 Z208 65)⟩,⟨Z1198,(R Z5424 u91 91),Z1198,Z1198⟩,⟨Z2181,Z6202,Z2181,Z2181⟩,⟨(R u121 Z2936 121),(R Z7031 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4578 u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1419 u32 32),Z5552,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2321 u61 61),(R Z6494 u94 94),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7179,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4714,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1760 u102 102),Z5762,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2502,Z6745,Z2502,Z2502⟩,⟨Z3601,(R Z7343 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7512 u94 94),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z5336,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2062 103),(R Z5990 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2755 53),Z6902,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4343 u91 91),(R Z7791 u46 46),(R (R Z280 u78 78) u102 102)⟩,⟨(R u57 Z1239 57),(R Z5467 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2215,Z6266,Z2215,Z2215⟩,⟨(R u57 Z2952 57),Z7066,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4609 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1487,Z5573,Z1487,Z1487⟩,⟨Z2386,(R (R Z6556 u46 46) u94 94),Z2386,Z2386⟩,⟨Z3355,Z7199,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z725 15),(R Z5095 u91 91),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1818,Z5784,Z1818,Z1818⟩,⟨Z2607,Z6771,Z2607,Z2607⟩,⟨Z3689,Z7368,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4130 u91 91),Z7576,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5379 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2102 57),Z6058,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),(R Z6922 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4393,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,(R Z5488 u91 91),Z1299,Z1299⟩,⟨Z2239,Z6326,Z2239,Z2239⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z7097 u94 94),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z595,Z4642,Z595,Z595⟩,⟨(R Z1522 u32 32),(R Z5672 u102 102),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2428,(R Z6638 u46 46),Z2428,Z2428⟩,⟨Z3465,(R Z7254 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z845 65),(R Z5130 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),Z5807,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2662 u119 119),Z6790,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3735,Z7408,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4175,(R Z7683 u46 46),(R u68 Z163 68)⟩,⟨(R Z1126 u94 94),(R Z5400 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2157 u46 46),Z6126,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2914 57),Z6944,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4497 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),(R Z5523 u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2268,Z6394,Z2268,Z2268⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7132 u94 94),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z655 14),Z4673,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5693 u102 102),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2484,Z6715,Z2484,Z2484⟩,⟨Z3550,(R Z7297 u94 94),Z3550,Z3550⟩⟩,⟨⟨Z911,(R Z5162 u124 124),Z911,Z911⟩,⟨Z1937,(R Z5832 u124 124),Z1937,Z1937⟩,⟨Z2692,Z6824,Z2692,Z2692⟩,⟨Z3780,Z7439,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R Z7479 u46 46),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R Z5190 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u103 Z2029 103) u119 119),(R Z5866 u124 124),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u117 Z2738 117),(R Z6874 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4314 u91 91),(R (R Z7744 u46 46) u94 94),(R u65 Z218 65)⟩,⟨(R u87 Z1209 87),(R (R Z5428 u91 91) u124 124),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2185,(R Z6218 u46 46),Z2185,Z2185⟩,⟨(R u121 Z2940 121),(R Z7043 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4583,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5557,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2328,Z6510,Z2328,Z2328⟩,⟨Z3317,(R Z7184 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z713 15),(R Z4723 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1764 u102 102),Z5768,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6751,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3632,Z7350,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,Z7520,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z5354 u102 102),Z1023,Z1023⟩,⟨Z2073,Z6006,Z2073,Z2073⟩,⟨(R u53 Z2759 53),(R Z6907 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u103 (R u87 Z317 87) 103),(R Z4350 u91 91),(R Z7823 u46 46),(R u103 (R u87 Z317 87) 103)⟩,⟨(R u57 Z1254 57),(R Z5473 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2222,(R Z6280 u46 46),Z2222,Z2222⟩,⟨(R u57 Z2956 57),(R Z7072 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4622,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1498 u94 94),(R Z5578 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6581,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3375,Z7212,Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z5099 u91 91) u124 124),Z758,Z758⟩,⟨(R u4 Z1828 4),Z5792,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2611,Z6776,Z2611,Z2611⟩,⟨Z3706,(R Z7384 u46 46),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4154,(R Z7633 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,Z5386,Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6078,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,Z6927,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),Z4406,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1310,(R Z5492 u91 91),Z1310,Z1310⟩,⟨Z2243,Z6338,Z2243,Z2243⟩,⟨(R u57 Z3015 57),Z7113,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4653,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5676 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6658 u46 46),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3491,(R Z7261 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z871,(R (R Z5135 u102 102) u124 124),Z871,Z871⟩,⟨(R u68 Z1864 68),(R Z5814 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2668,Z6797,Z2668,Z2668⟩,⟨Z3741,Z7423,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4254 u91 91),(R Z7692 u94 94),(R u68 Z167 68)⟩,⟨(R u87 Z1161 87),(R Z5405 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2161 u46 46),Z6146,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2921 57),Z6983,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4502 u102 102) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z5527 u102 102),Z1349,Z1349⟩,⟨Z2273,Z6426,Z2273,Z2273⟩,⟨(R (R Z3183 u46 46) u61 61),Z7139,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4681 u124 124),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1692 65),(R Z5698 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z6722,Z2489,Z2489⟩,⟨Z3570,Z7302,Z3570,Z3570⟩⟩,⟨⟨Z916,Z5168,Z916,Z916⟩,⟨(R Z1949 u46 46),Z5839,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2714 u124 124),Z6831,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3789,(R Z7445 u94 94),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,Z7486,(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R Z5320 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2044,Z5962,Z2044,Z2044⟩,⟨(R u117 Z2747 117),Z6881,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4329 u91 91),(R (R Z7755 u46 46) u94 94),(R u14 Z243 14)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z5446 u91 91) u102 102),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2189,Z6234,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z7053,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4596,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1455,Z5562,Z1455,Z1455⟩,⟨Z2342,Z6526,Z2342,Z2342⟩,⟨Z3327,Z7191,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z717 15),Z5081,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1789,Z5772,Z1789,Z1789⟩,⟨Z2576,Z6759,Z2576,Z2576⟩,⟨Z3644,(R Z7357 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R Z7526 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5359 u102 102),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u57 Z2086 57),Z6022,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2763 53),Z6911,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4358 u91 91) u124 124),(R Z7838 u46 46),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R (R Z5478 u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z6294,Z2226,Z2226⟩,⟨(R u121 Z2980 121),(R Z7078 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4630,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R Z5584 u124 124),Z1507,Z1507⟩,⟨(R u63 Z2404 63),Z6594,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3427,Z7224,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z771 14),Z5106,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u4 Z1836 4),Z5797,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2635,Z6781,Z2635,Z2635⟩,⟨Z3713,(R Z7392 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4162,(R Z7644 u94 94),(R u4 Z151 4)⟩,⟨Z1101,Z5391,Z1101,Z1101⟩,⟨(R u121 Z2125 121),Z6090,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2896 128),Z6935,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4478 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1322,(R Z5497 u91 91),Z1322,Z1322⟩,⟨Z2254,Z6358,Z2254,Z2254⟩,⟨(R Z3073 u64 64),Z7120,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4658,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),(R Z5681 u102 102),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2463,Z6678,Z2463,Z2463⟩,⟨Z3505,Z7275,Z3505,Z3505⟩⟩,⟨⟨Z887,Z5150,Z887,Z887⟩,⟨(R u53 Z1881 53),Z5821,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2677,(R Z6802 u46 46),Z2677,Z2677⟩,⟨Z3760,Z7428,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4278,(R Z7708 u46 46),(R u68 Z171 68)⟩,⟨(R u87 Z1169 87),Z5410,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2169,(R Z6156 u46 46),Z2169,Z2169⟩,⟨(R u57 Z2928 57),(R Z6992 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z436,Z4554,Z436,Z436⟩,⟨Z1364,Z5543,Z1364,Z1364⟩,⟨(R Z2291 u124 124),(R Z6454 u94 94),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3209 u94 94),Z7160,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z4693,(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨Z1712,(R Z5703 u102 102),Z1712,Z1712⟩,⟨Z2493,Z6733,Z2493,Z2493⟩,⟨Z3585,(R Z7310 u94 94),Z3585,Z3585⟩⟩,⟨⟨Z932,Z5173,Z932,Z932⟩,⟨(R u103 Z2007 103),Z5845,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2718 u124 124),(R Z6842 u94 94),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3806,(R Z7450 u94 94),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,Z7507,(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5325 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2052 u39 39),Z5978,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2751 117),Z6892,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z257,(R Z4337 u91 91),(R (R Z7763 u46 46) u94 94),Z257⟩,⟨(R u96 Z1222 96),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2207,Z6250,Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z7059,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4602,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1472 u61 61),Z5567,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2347,(R Z6546 u94 94),Z2347,Z2347⟩,⟨Z3341,Z7195,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z721 15),(R Z5088 u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u103 Z1803 103),Z5777,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2599,Z6767,Z2599,Z2599⟩,⟨Z3651,Z7364,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z7554,Z88⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5374,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u57 Z2095 57),Z6042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2784 117),Z6915,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4374 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1289,(R Z5483 u91 91),Z1289,Z1289⟩,⟨Z2234,(R Z6310 u94 94),Z2234,Z2234⟩,⟨(R u63 (R u57 Z3000 57) 63),Z7084,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u68 Z587 68),Z4636,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1517 14),(R Z5667 u102 102),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6614 u46 46),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3455,Z7245,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z814 1),(R Z5112 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),Z5802,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z6786,Z2649,Z2649⟩,⟨Z3729,Z7400,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4169,Z7657,(R u4 Z158 4)⟩,⟨Z1121,Z5395,Z1121,Z1121⟩,⟨Z2138,Z6110,Z2138,Z2138⟩,⟨(R u128 Z2903 128),Z6940,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4486 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1335 u94 94),(R (R Z5503 u91 91) u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2261,Z6378,Z2261,Z2261⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7125,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4665,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1649 96),(R Z5688 u102 102),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6694 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3531,(R Z7287 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z897,Z5155,Z897,Z897⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5826,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2681,Z6813,Z2681,Z2681⟩,⟨Z3764,Z7432,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4293,(R Z7733 u94 94),(R u1 Z176 1)⟩,⟨(R (R u87 Z1179 87) u119 119),(R (R Z5419 u91 91) u102 102),(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z2175,Z6182,Z2175,Z2175⟩,⟨(R u121 Z2932 121),Z7004,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z464,Z4569,Z464,Z464⟩,⟨Z1398,Z5547,Z1398,Z1398⟩,⟨(R (R Z2316 u46 46) u61 61),Z6474,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7173,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4701,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1735,Z5756,Z1735,Z1735⟩,⟨(R u128 Z2497 128),Z6739,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3593,Z7337,Z3593,Z3593⟩⟩,⟨⟨(R u87 Z956 87),Z5179,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u103 Z2014 103),Z5853,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2725 53),(R Z6846 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3827,Z7456,Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34195 ok34195)
