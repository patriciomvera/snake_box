import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35106 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227961) (lf 122060555403284) (lf 90117)) (node (lf 15637881001) (lf 1008923973335646294) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 95664222945326) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056429) (lf 127558583844896) (lf 2056429) (lf 2056429))) (node (node (lf 1384601) (lf 3359079) (lf 1044936278954934298) (lf 1384601)) (node (lf 62125695688749) (lf 1035926877187244060) (lf 62125695688749) (lf 62125695688749)) (node (lf 12470404365078690807826) (lf 9298276004821570879540) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 132506789224625) (lf 138003474939984) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 136348502523932) (lf 990888686185218086) (lf 1204243)) (node (lf 94300641405253634983526424) (lf 117659421818926) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12691900407449987383320) (lf 8855446079352376918102) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130745) (lf 8191147079233580695564) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537319477261) (lf 1135001673023848492) (lf 122060555403324) (lf 33537319477261)) (node (lf 13356277955) (lf 139652607492186) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 1022435872199081998) (lf 123710025212121) (lf 123710025212121)) (node (lf 3383707) (lf 127552878772238) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335429) (lf 3424579) (lf 7969741119849947774998) (lf 1335429)) (node (lf 12550758563) (lf 126452763508836) (lf 12550758563) (lf 12550758563)) (node (lf 14966989003) (lf 963865984480493614) (lf 14966989003) (lf 14966989003)) (node (lf 7584194637) (lf 96763667513392) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 3539313) (lf 990883188224344096) (lf 13624270987)) (node (lf 132503030833297) (lf 112156897542172) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443482309) (lf 1080981565829988406) (lf 16443482309) (lf 16443482309)) (node (lf 2007219) (lf 693631310173995020) (lf 2007219) (lf 2007219))) (node (node (lf 10256632912558071889926) (lf 1105974) (lf 990910676418101286) (lf 10256632912558071889926)) (node (lf 94905178124557991190806554) (lf 126455917625396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844703002698) (lf 1144034160576069722) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2072827) (lf 8191291194421656813580) (lf 2072827) (lf 2072827))) (node (node (lf 11476967587) (lf 1135002771930857479) (lf 999920077514719312) (lf 11476967587)) (node (lf 14430052551) (lf 136355548954736) (lf 14430052551) (lf 14430052551)) (node (lf 123709622460577) (lf 124809065988116) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178773) (lf 84666422083604) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3490125) (lf 7231979443291280621590) (lf 1155205)) (node (lf 130304007577765) (lf 442396) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065159822) (lf 1116988373153382446) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584211047) (lf 1130525564609478712) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 127554086731808) (lf 7527046280383705464964)) (node (lf 31339638579221) (lf 1080987063388209180) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641470487) (lf 1135043453861691446) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389566517) (lf 8191029985643268849676) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825475609) (lf 819207) (lf 990906279042613296) (lf 3825475609)) (node (lf 33538661785629) (lf 112162668904506) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305051) (lf 9372026979807314968678) (lf 15101305051) (lf 15101305051)) (node (lf 14093884496544902529118) (lf 120955808677902) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 810740302977712260) (lf 1144013270325116980) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564270279) (lf 1144008871808253996) (lf 14564270279) (lf 14564270279)) (node (lf 13208400242012121219110) (lf 127558583762966) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211553) (lf 90163980304404) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598033) (lf 3490139) (lf 6789122479731647971354) (lf 598033)) (node (lf 91277957943850287122169894) (lf 1008900880973791260) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461164236816) (lf 8043618184630142189620) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 127558584090686) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 94566925828124) (lf 7010555471708161441828) (lf 2214731789)) (node (lf 31339772796967) (lf 11543167020) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068439) (lf 9298276008120105762874) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 1044923083875680268) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868947) (lf 17046741118) (lf 127558114279480) (lf 120409073868947)) (node (lf 139650796044462) (lf 138552156323916) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101321435) (lf 1022424876948422668) (lf 15101321435) (lf 15101321435)) (node (lf 16980582641) (lf 7305649321597894688782) (lf 16980582641) (lf 16980582641))) (node (node (lf 1384489) (lf 981886982274367546) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 9150666052579047833768) (lf 1130500274231050272) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522861) (lf 972878680487821332) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 6125039690877872898070) (lf 155655)) (node (lf 3959791659) (lf 1135024762768031830) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 1144009971319881774) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056431) (lf 1022424878559035428) (lf 2056431) (lf 2056431))) (node (node (lf 1006739467) (lf 3539303) (lf 972862187813437466) (lf 1006739467)) (node (lf 62125695672337) (lf 1144013269854748700) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728659) (lf 1116994970222805046) (lf 1728659) (lf 1728659)) (node (lf 958547) (lf 1022439175700070488) (lf 958547) (lf 958547))) (node (node (lf 5570256915) (lf 138547525812252) (lf 1044936279760240678) (lf 5570256915)) (node (lf 12416622745) (lf 126455514972206) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 1144031961552814166) (lf 14564384921) (lf 14564384921)) (node (lf 16712114361) (lf 1044936278015410188) (lf 16712114361) (lf 16712114361))) (node (node (lf 53328528777241) (lf 95661135872007) (lf 1044943977952362558) (lf 53328528777241)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 124804904730644) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260681) (lf 990906276760911886) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3260741) (lf 7969786155846221561878) (lf 1204363)) (node (lf 33538393350181) (lf 139646903238756) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845521) (lf 9371909855430677545006) (lf 16040845521) (lf 16040845521)) (node (lf 7315693613) (lf 1022425978875985968) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 3473779) (lf 7969786161343779700768) (lf 1155085)) (node (lf 1466419) (lf 1135019264605519900) (lf 1466419) (lf 1466419)) (node (lf 134154915823812) (lf 119853479051318) (lf 134154915823812) (lf 134154915823812)) (node (lf 2023603) (lf 792710503452540940) (lf 2023603) (lf 2023603))) (node (node (lf 83573018345606) (lf 13691297868) (lf 1044936280431329328) (lf 83573018345606)) (node (lf 102816351084699) (lf 139650057355316) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 9372063002007264231514) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 999920072951316492) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 98964972421172) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 139654620758136) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859683) (lf 15571116052) (lf 1859683) (lf 1859683)) (node (lf 3293461) (lf 127553683800084) (lf 3293461) (lf 3293461)))) (node (node (node (lf 188423) (lf 3342673) (lf 1044939577221431318) (lf 188423)) (node (lf 1062946280693907620) (lf 14630469660) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 9298194936729743179822) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927727) (lf 138002668585020) (lf 7449927727) (lf 7449927727))) (node (node (lf 1215980696489771014) (lf 3539325) (lf 7674737335355692335136) (lf 1215980696489771014)) (node (lf 31339638464533) (lf 131948912345116) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110882003) (lf 8265060181606887161914) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072821) (lf 693631312455745548) (lf 2072821) (lf 2072821))) (node (node (lf 12416393367) (lf 15436144742) (lf 855785088431390776) (lf 12416393367)) (node (lf 11658617006051033448476) (lf 12483067962) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 139103053766861) (lf 1022395190134030348) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457101795695841518534718) (lf 7969669057857863204878) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 56628540153895) (lf 119852807667717) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012101) (lf 8265060173910305767468) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288167) (lf 137999044542490) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178789) (lf 120957285203988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014184452) (lf 3375457) (lf 8191075029336124031002) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 918829986595848220) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432081) (lf 9371783757939645825076) (lf 14027432081) (lf 14027432081)) (node (lf 1657386792661942320) (lf 1022435875822960708) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 98959536390151) (lf 7010591500505180471332) (lf 5436088337)) (node (lf 31339772698647) (lf 119858310889516) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 8265123241897275113548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 7674584201973245181964) (lf 16712130775) (lf 16712130775))) (node (node (lf 119859250946194) (lf 810742499852582956) (lf 127556100014140) (lf 119859250946194)) (node (lf 12819243169) (lf 14362116182) (lf 12819243169) (lf 12819243169)) (node (lf 140202699612375) (lf 124809334849548) (lf 140202699612375) (lf 140202699612375)) (node (lf 16712081633) (lf 990883187016384526) (lf 16712081633) (lf 16712081633))) (node (node (lf 3288670245) (lf 1135009369605242938) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 810743594062610478) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 1022421579755667488) (lf 893003) (lf 893003)) (node (lf 3211569) (lf 114354578489364) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 990879889018322966) (lf 286731)) (node (lf 3959775243) (lf 1117012563281772634) (lf 3959775243) (lf 3959775243)) (node (lf 130305886822541) (lf 837765194913890350) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859755) (lf 1022418281623388198) (lf 1859755) (lf 1859755))) (node (node (lf 2885902347) (lf 3539307) (lf 990910675612794906) (lf 2885902347)) (node (lf 11879702701) (lf 139646432886812) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1008918473160097846) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 15571116252) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 11677319173) (lf 120957419618342) (lf 12013756563)) (node (lf 1116994424494424216) (lf 139649654702126) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 9372026971011221946454) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712016057) (lf 120955674787852) (lf 16712016057) (lf 16712016057))) (node (node (lf 1297089471455625232) (lf 963865986695086126) (lf 1044957172092092478) (lf 1297089471455625232)) (node (lf 11953940559313576148996) (lf 16107044964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101321377) (lf 124805710135316) (lf 15101321377) (lf 15101321377)) (node (lf 3244301) (lf 720658405899026452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3227975) (lf 7969822184643240591382) (lf 1597587)) (node (lf 59926403915789) (lf 1135039056419192944) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966939791) (lf 9150566940944269787182) (lf 14966939791) (lf 14966939791)) (node (lf 16980517101) (lf 1022439173015715888) (lf 16980517101) (lf 16980517101))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 7969822190140798730272) (lf 80999653353768227677749252)) (node (lf 12550840499) (lf 117654455762972) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721043) (lf 123152013983798) (lf 52232775721043) (lf 52232775721043)) (node (lf 1859763) (lf 882782497342128140) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 14362001415) (lf 936845484885508144) (lf 1253401)) (node (lf 1126002723126591642) (lf 14630469686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 121510733439131) (lf 1135030259721994336) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711436586065690684) (lf 747675606019375118) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 55528894341157) (lf 981883683739484212) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 6862999537914772619308) (lf 4899528773) (lf 4899528773)) (node (lf 1859779) (lf 1022424877619511318) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 87964957016084) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3211609) (lf 990906277297782806) (lf 1237127)) (node (lf 1062946280693858444) (lf 16107044892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418129) (lf 9298276001523035996206) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974511) (lf 15235514428) (lf 1974511) (lf 1974511))) (node (node (lf 11745239183) (lf 3441023) (lf 990906277968871456) (lf 11745239183)) (node (lf 101716973740197) (lf 1144040757645852700) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 9371927876426256826426) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 1044919785340747788) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139161) (lf 16644087928) (lf 127555697344568) (lf 14564139161)) (node (lf 34638576148527) (lf 138550948364346) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 1022405085738827788) (lf 16980353229) (lf 16980353229)) (node (lf 17114718431) (lf 693632411967373326) (lf 17114718431) (lf 17114718431))) (node (node (lf 88859811120682653817520134) (lf 126452763508790) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8265105209906579554348) (lf 1663051) (lf 1663051)) (node (lf 9076843046387410583718) (lf 1130517866014703642) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309861) (lf 855775192826560532) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3490145) (lf 7010510430214329516058) (lf 1646727)) (node (lf 105015105872015) (lf 1135002771930857500) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353741) (lf 1008905279289163828) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194289) (lf 1130517868967493702) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456911) (lf 112155286536199) (lf 120957285400612) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 131952938975276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 9371954907919625748556) (lf 1777753) (lf 1777753)) (node (lf 1144050661371723990) (lf 7010510422517748121612) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 18143888236565) (lf 918828887084204039) (lf 127556636950588) (lf 18143888236565)) (node (lf 1515697) (lf 138552827412566) (lf 1515697) (lf 1515697)) (node (lf 1843297) (lf 1022405085873045518) (lf 1843297) (lf 1843297)) (node (lf 1144052860462170336) (lf 990888684574605326) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 11879653543) (lf 1008918475643289676) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 810743597149618222) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 1130512368859136032) (lf 909387) (lf 909387)) (node (lf 3424565) (lf 15569747988) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3277117) (lf 7010501420816051503126) (lf 548899)) (node (lf 11611234443) (lf 123152013983751) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 8043699246124900122670) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023323630321834) (lf 1022425978204897318) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476770955) (lf 3441009) (lf 738678303845810208) (lf 11476770955)) (node (lf 16174686383) (lf 1135009369000722460) (lf 16174686383) (lf 16174686383)) (node (lf 14832787653) (lf 1144026463994478646) (lf 14832787653) (lf 14832787653)) (node (lf 2023669) (lf 639588116927201292) (lf 2023669) (lf 2023669))) (node (node (lf 10182728842672787832836) (lf 12080701492) (lf 7969930279830390702118) (lf 10182728842672787832836)) (node (lf 94905178124558541550665770) (lf 117659824472116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843141784) (lf 8486511200076538052698) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1024123) (lf 8191210129628363997196) (lf 1024123) (lf 1024123))) (node (node (lf 123156108083344) (lf 1080959577006932014) (lf 990906280519008326) (lf 123156108083344)) (node (lf 1630279) (lf 131956831289446) (lf 1630279) (lf 1630279)) (node (lf 15101305041) (lf 124807723646996) (lf 15101305041) (lf 15101305041)) (node (lf 3211535) (lf 936831191234035732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106501) (lf 3375437) (lf 972859988790181910) (lf 106501)) (node (lf 97318390292645) (lf 1144052852743716988) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845455) (lf 8486511175887282241582) (lf 16040845455) (lf 16040845455)) (node (lf 16980484269) (lf 1022424879901212728) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552835723) (lf 3187075) (lf 936836688792485920) (lf 112711552835723)) (node (lf 12550824083) (lf 119853479051292) (lf 12550824083) (lf 12550824083)) (node (lf 65427317923927) (lf 1117019159478976566) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389599349) (lf 6051207673089068548108) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893719) (lf 15033475168) (lf 127555160473648) (lf 5972893719)) (node (lf 68723570860085) (lf 16107044918) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675210) (lf 1144040757645852772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054703836) (lf 855761998686879758) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517413499043) (lf 1035926879268028468) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 810742497637990444) (lf 5973286981) (lf 5973286981)) (node (lf 13134604257418382426148) (lf 1022435872735952918) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162395) (lf 120957016735764) (lf 3162395) (lf 3162395)))) (node (node (node (lf 139271) (lf 3359067) (lf 1044953870872805398) (lf 139271)) (node (lf 34637904994343) (lf 810742494416699420) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396644407632368042000) (lf 981883680853508148) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040911023) (lf 1022424880303865918) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 119855693643783) (lf 127558114082848) (lf 1140973581)) (node (lf 134152768102578) (lf 1144050653250650140) (lf 134152768102578) (lf 134152768102578)) (node (lf 122609976631447) (lf 9371954898024021098554) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800679) (lf 7010483400919983849484) (lf 8523800679) (lf 8523800679))) (node (node (lf 32437539397643) (lf 16912523388) (lf 8191291218610912624696) (lf 32437539397643)) (node (lf 12819325103) (lf 123158993305676) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701915) (lf 76972458213388) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089213) (lf 7674566188674247294990) (lf 2089213) (lf 2089213))) (node (node (lf 8486285992611741450374) (lf 139646903238710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679563) (lf 9298122878036193493036) (lf 1679563) (lf 1679563)) (node (lf 1117024664621465800) (lf 127558583795738) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375405) (lf 120958090608660) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3424613) (lf 7674638252865355120666) (lf 1646725)) (node (lf 8781505959783715651726) (lf 918833285130780700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 9371954894725486215220) (lf 6107619411) (lf 6107619411)) (node (lf 16175177937) (lf 127558584156230) (lf 16175177937) (lf 16175177937))) (node (node (lf 14026940557) (lf 9060515868) (lf 999920074561929252) (lf 14026940557)) (node (lf 66524279136309) (lf 98967723868206) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882073) (lf 9150621000632472748108) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466033208) (lf 7010555458514021908492) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537051025429) (lf 1035922481221517356) (lf 127557308121148) (lf 33537051025429)) (node (lf 4765294659) (lf 126458467762266) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 1022421578547707918) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260675) (lf 7674674275065304383502) (lf 3260675) (lf 3260675))) (node (node (lf 12416524453) (lf 1117004866700378188) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 837765192095285294) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 1130522264463933472) (lf 614443) (lf 614443)) (node (lf 3473719) (lf 127556100014100) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 15571058708) (lf 155653)) (node (lf 1400875) (lf 117656670470230) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1080959575597170734) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941707) (lf 1022408385884373028) (lf 1941707) (lf 1941707))) (node (node (lf 1646745) (lf 3408231) (lf 855768595756974106) (lf 1646745)) (node (lf 62125695688745) (lf 1080962874132037660) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761491) (lf 9372080995515052818484) (lf 1761491) (lf 1761491)) (node (lf 16174948529) (lf 1022439175163199568) (lf 16174948529) (lf 16174948529))) (node (node (lf 1543675923) (lf 138546786828293) (lf 1044931881713664038) (lf 1543675923)) (node (lf 11511308765289750265880) (lf 119858445107246) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272279) (lf 9371954913417183887446) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456473) (lf 1044931879968833548) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537050976269) (lf 1144008872278605868) (lf 15571058748) (lf 33537050976269)) (node (lf 13624713411) (lf 15033204832) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 124809334865934) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178761) (lf 7674701296663068655630) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3178821) (lf 990883187553255446) (lf 1138823)) (node (lf 12550758539) (lf 131950321729636) (lf 12550758539) (lf 12550758539)) (node (lf 14027415695) (lf 8855401021365870575662) (lf 14027415695) (lf 14027415695)) (node (lf 7584194605) (lf 124806381404208) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476885643) (lf 3359091) (lf 6789194540624220913696) (lf 11476885643)) (node (lf 16174686377) (lf 1035940071326973980) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854691524) (lf 1117010363385823286) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056439) (lf 720652908340871180) (lf 2056439) (lf 2056439))) (node (node (lf 10256777027746147745798) (lf 12483338298) (lf 8191327237512327004198) (lf 10256777027746147745798)) (node (lf 105015911276715) (lf 131953475846196) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002650) (lf 9150621008329054142554) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089211) (lf 1044949472155140108) (lf 2089211) (lf 2089211))) (node (node (lf 12013838499) (lf 1144009971790233646) (lf 127558114476112) (lf 12013838499)) (node (lf 15503794375) (lf 138554572243056) (lf 15503794375) (lf 15503794375)) (node (lf 15101272225) (lf 15235514388) (lf 15101272225) (lf 15101272225)) (node (lf 3195157) (lf 936833390257324052) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3539277) (lf 7674701301061115166742) (lf 1351813)) (node (lf 130304007577741) (lf 12482723868) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065127054) (lf 1135002771931299886) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523751535) (lf 127558584041528) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828891447050372) (lf 3441021) (lf 990896382364074016) (lf 918828891447050372)) (node (lf 33538661834773) (lf 1135030259721961500) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232641372183) (lf 1144050653250650166) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 5903651734897633214476) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972959257) (lf 1106020) (lf 1044949474571059248) (lf 5972959257)) (node (lf 68723570810925) (lf 117660227125306) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890977997) (lf 9372063008604333998182) (lf 123709890977997) (lf 123709890977997)) (node (lf 14093884496544902529086) (lf 6124994650483552600078) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 810742502000967812) (lf 102263507337270) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15638012103) (lf 9297996777246626889772) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 1022405086678351898) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 855774093314916372) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335897) (lf 3539291) (lf 720660606801412122) (lf 335897)) (node (lf 91277957943850287122169870) (lf 1080958476085461020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432137) (lf 8855274923874838855732) (lf 14027432137) (lf 14027432137)) (node (lf 1657386792662171728) (lf 1022425980218163268) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3288473613) (lf 95666437472284) (lf 8191147092427720228900) (lf 3288473613)) (node (lf 31339772796951) (lf 102266124582956) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 9372062984415078187066) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 6789140486433576091660) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868939) (lf 17046683655) (lf 1044957171689439288) (lf 120409073868939)) (node (lf 12819308721) (lf 139651667968076) (lf 12819308721) (lf 12819308721)) (node (lf 15101321431) (lf 1022425976460066828) (lf 15101321431) (lf 15101321431)) (node (lf 2072825) (lf 7674584203072756809742) (lf 2072825) (lf 2072825))) (node (node (lf 2751782949) (lf 102263507681338) (lf 2751782949) (lf 2751782949)) (node (lf 1794251) (lf 9371954890327439704108) (lf 1794251) (lf 1794251)) (node (lf 1117024664621220008) (lf 1022418281220735008) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3440943) (lf 120958627545108) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 6789122477532624715798) (lf 286727)) (node (lf 3020251147) (lf 1008926172224684122) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323533) (lf 7896044228741662457902) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958091) (lf 1022431475628900388) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 3359083) (lf 120956614311962) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 112155286749212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 1135009369000722486) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 127558584303704) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 11543085061) (lf 855775192826740774) (lf 10403111059)) (node (lf 16711622837) (lf 131953073193006) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509769) (lf 9150621006130030886998) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238745) (lf 855760899175579660) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 53328528777233) (lf 837765197128482862) (lf 990910678028714046) (lf 53328528777233)) (node (lf 55530505150531) (lf 138553498501216) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321433) (lf 124805307432980) (lf 15101321433) (lf 15101321433)) (node (lf 3293449) (lf 1044949472289357838) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3342661) (lf 8191147084731138834454) (lf 1335435)) (node (lf 26941055082509) (lf 139647037456484) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966988943) (lf 8265123225404600696878) (lf 14966988943) (lf 14966988943)) (node (lf 8389501005) (lf 1022431476434206768) (lf 8389501005) (lf 8389501005))) (node (node (lf 24740957921293) (lf 3506547) (lf 990888685782564896) (lf 24740957921293)) (node (lf 3691421747) (lf 1144026463994478620) (lf 3691421747) (lf 3691421747)) (node (lf 134155184259268) (lf 1035947767908483126) (lf 134155184259268) (lf 134155184259268)) (node (lf 2056403) (lf 828739301008375820) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 13691314252) (lf 855780690384879664) (lf 963853893275631750)) (node (lf 1126004372998078634) (lf 12482723894) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610379350227) (lf 9372081016405773746266) (lf 122610379350227) (lf 122610379350227)) (node (lf 1711436586065756268) (lf 127558113918988) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 55528357404707) (lf 837768495663366196) (lf 55528357404707) (lf 55528357404707)) (node (lf 15503909063) (lf 139654889193596) (lf 15503909063) (lf 15503909063)) (node (lf 827491) (lf 1022405086409916438) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 738678302235164692) (lf 3326229) (lf 3326229)))) (node (node (node (lf 319495) (lf 3162451) (lf 7305793441184017317910) (lf 319495)) (node (lf 8707655931444491223180) (lf 15033171996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 9371981913024715604014) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735087) (lf 124809065988156) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961448974183116652550) (lf 3359103) (lf 7969885240535582031904) (lf 9961448974183116652550)) (node (lf 33538661720085) (lf 136347495727132) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 8855355991966666555450) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 7674539165976971395084) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877015) (lf 16107217008) (lf 936849882932019256) (lf 14563877015)) (node (lf 11658900734477227950124) (lf 126456320278586) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15101305037) (lf 124803965157388) (lf 15101305037) (lf 15101305037)) (node (lf 17114783983) (lf 8191029986742780477454) (lf 17114783983) (lf 17114783983))) (node (node (lf 56628540137507) (lf 119855693643830) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564335817) (lf 8855355984270085161004) (lf 14564335817) (lf 14564335817)) (node (lf 128108608413863) (lf 855768598240018458) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195173) (lf 127554354970644) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187975) (lf 3408225) (lf 1044923084815204378) (lf 1187975)) (node (lf 131403519221903) (lf 981880382318559260) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948553) (lf 918833286741590068) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792527724592) (lf 124809335308356) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 5436219409) (lf 98965106622492) (lf 1044936279626022948) (lf 5436219409)) (node (lf 34638307680295) (lf 123156845821996) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076770979996205891734) (lf 981896875664425036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 8191093036038052151308) (lf 17114783975) (lf 17114783975))) (node (node (lf 119859250946186) (lf 94566925910060) (lf 120959432949820) (lf 119859250946186)) (node (lf 1564849) (lf 126458199326806) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 1022439170599796748) (lf 17114587355) (lf 17114587355)) (node (lf 2040049) (lf 792711603769704462) (lf 2040049) (lf 2040049))) (node (node (lf 3825541157) (lf 963882479369502796) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 6862999539014284247086) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 1022424878290599968) (lf 892971) (lf 892971)) (node (lf 3244337) (lf 118753161871380) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3178813) (lf 1044923084546768918) (lf 548875)) (node (lf 11745468587) (lf 1135026961791287386) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629901) (lf 9150422825756193669166) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056395) (lf 124805710315558) (lf 2056395) (lf 2056395))) (node (node (lf 5033385995) (lf 3285391) (lf 999920073890840602) (lf 5033385995)) (node (lf 132503030849709) (lf 1008908577555300380) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 112156897542198) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 127558584352862) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 11678031918) (lf 999890383050080294) (lf 14161240211)) (node (lf 1531963) (lf 12080037940) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 9298276023513268551766) (lf 16711950553) (lf 16711950553)) (node (lf 16711884985) (lf 999876089398919180) (lf 16711884985) (lf 16711884985))) (node (node (lf 10625756950164750401552) (lf 981880385204600878) (lf 1044943978355015748) (lf 10625756950164750401552)) (node (lf 13758931139) (lf 16643981412) (lf 13758931139) (lf 13758931139)) (node (lf 123709890961617) (lf 124806381305876) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260685) (lf 828744798566531092) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3260743) (lf 990893083158052886) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 1144046255673950320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845511) (lf 9298140893534214635566) (lf 16040845511) (lf 16040845511)) (node (lf 16175177933) (lf 1130525564072607792) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 990893083829141536) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 1035945568885194780) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587207) (lf 1135030259721961526) (lf 48934106587207) (lf 48934106587207)) (node (lf 1728691) (lf 120955674460172) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 14362402902) (lf 972874282441343024) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 15033172022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 1144037459110953056) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020088513050675347516) (lf 792711602964168718) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88253503491431971867082756) (lf 1008905281503756340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 7527082324569524437036) (lf 5436416071) (lf 5436416071)) (node (lf 1859747) (lf 1022425977131155478) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 855771894291628052) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3227993) (lf 8191291199919214952470) (lf 1368199)) (node (lf 1433647) (lf 16643981340) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 9372062977818008420398) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 16846127164) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 3473791) (lf 1044949473497317408) (lf 11745222795)) (node (lf 134702591025317) (lf 1135039055815114780) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 1008908577824047162) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 6493974566855176880140) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320454294) (lf 16643981319) (lf 7674701319752812838968) (lf 972878685320454294)) (node (lf 69823216705591) (lf 139650460008506) (lf 69823216705591) (lf 69823216705591)) (node (lf 1135030266232520908) (lf 1022407284762116108) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114587327) (lf 7010456380421731205134) (lf 17114587327) (lf 17114587327))) (node (node (lf 127005338443943) (lf 131950321729590) (lf 127005338443943) (lf 127005338443943)) (node (lf 5167996995) (lf 8486466138791496826924) (lf 5167996995) (lf 5167996995)) (node (lf 9076870067985174806694) (lf 124809334964250) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326245) (lf 96761050169364) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1187973) (lf 3514795) (lf 6789194537325686030362) (lf 1187973)) (node (lf 7010555477762724118670) (lf 1144009971319816220) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579089) (lf 8486511179185817124916) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177961) (lf 1022435875957178438) (lf 16175177961) (lf 16175177961))) (node (node (lf 14026940559) (lf 112159246352412) (lf 999889283538452516) (lf 14026940559)) (node (lf 93696104730988573316399126) (lf 136350985551916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348809) (lf 1035940071327170636) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 7969741114352389636108) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 981879285692973100) (lf 972891874627551292) (lf 18143888236557)) (node (lf 1515681) (lf 139652339056726) (lf 1515681) (lf 1515681)) (node (lf 53332690018385) (lf 1022408384407977998) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162371) (lf 8191147080333092323342) (lf 3162371) (lf 3162371))) (node (node (lf 12416524455) (lf 112159112331340) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 9150395804158429397038) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909355) (lf 1022431475360464928) (lf 909355) (lf 909355)) (node (lf 3473717) (lf 936853181466918932) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309885) (lf 8191093041535610290198) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 1080987064797626464) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 918829988206706734) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1022431475763118118) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3457393) (lf 6789149504627947126816) (lf 13624254603)) (node (lf 11879686313) (lf 1144016568389681180) (lf 11879686313) (lf 11879686313)) (node (lf 14832836805) (lf 981902372551442486) (lf 14832836805) (lf 14832836805)) (node (lf 2056437) (lf 7010402336126691033100) (lf 2056437) (lf 2056437))) (node (node (lf 10182836929063844724740) (lf 442373) (lf 990906278371524646) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 119858847760436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 8855446081551400173658) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 1044939576550342668) (lf 1040507) (lf 1040507))) (node (node (lf 2617548835) (lf 1116988374025961518) (lf 1044949476047454278) (lf 2617548835)) (node (lf 12027664485213765386246) (lf 136354877866086) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709890896033) (lf 124807857881108) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244303) (lf 720660604922314772) (lf 3244303) (lf 3244303)))) (node (node (node (lf 172037) (lf 3391821) (lf 120956345876502) (lf 172037)) (node (lf 97318390292621) (lf 11543085084) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065159878) (lf 9298167915131978907694) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906480301) (lf 1022431476971077688) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 3219847) (lf 972865486348320800) (lf 112711552868493)) (node (lf 837768498751226002) (lf 1080983764853276700) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232775720983) (lf 1135033558256894006) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131109) (lf 675616913946230796) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797333) (lf 15033491552) (lf 990896383437815856) (lf 2214797333)) (node (lf 33539064438813) (lf 16643981366) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029675162) (lf 1144046255204073572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 882783596853755918) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 1080962875541815348) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 9297969755648862617644) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076771388835266596) (lf 124809334931478) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490077) (lf 999887084514967572) (lf 3490077) (lf 3490077)))) (node (node (node (lf 204807) (lf 3391835) (lf 999920073622405142) (lf 204807)) (node (lf 26941189316623) (lf 94561624227868) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716465226405969936) (lf 1008905279020384308) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2089199) (lf 1022431477373730878) (lf 2089199) (lf 2089199))) (node (node (lf 2214731791) (lf 131950321729543) (lf 7010510435711887654948) (lf 2214731791)) (node (lf 1098979476296319140) (lf 1144052852273938460) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 118211661586583) (lf 1144016568390025274) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 7674566187574735667212) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738724379) (lf 16912449543) (lf 990910677626060856) (lf 50031738724379)) (node (lf 17114325179) (lf 126457528238156) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701911) (lf 124803965485068) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089209) (lf 7969714093854136991758) (lf 2089209) (lf 2089209))) (node (node (lf 1035920284480454790) (lf 139647037456438) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 8265123224305089069100) (lf 13758980291) (lf 13758980291)) (node (lf 1117024664621465768) (lf 1022407286104293408) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391789) (lf 101159096746004) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253521) (lf 3457381) (lf 990888685379911706) (lf 1253521)) (node (lf 8781505959783715618958) (lf 981883680853491740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151171) (lf 9298194940028278063156) (lf 5839151171) (lf 5839151171)) (node (lf 16175177905) (lf 1022435876628267088) (lf 16175177905) (lf 16175177905))) (node (node (lf 11879587985) (lf 126452897726492) (lf 1044957170347261988) (lf 11879587985)) (node (lf 66524279136297) (lf 11677384750) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769417) (lf 9372026965513663807564) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466033208) (lf 7674638245168773726220) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537051025421) (lf 1035922479140667399) (lf 120960775290940) (lf 33537051025421)) (node (lf 5570601027) (lf 131956025983066) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457315920) (lf 1022424877082640398) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326211) (lf 936826793187835918) (lf 3326211) (lf 3326211))) (node (node (lf 15637749925) (lf 1135019265209892940) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849541) (lf 918829986595913774) (lf 121509793849541) (lf 121509793849541)) (node (lf 109412288176133264657432618) (lf 124809335013408) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3522871) (lf 891820483057057812) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 693636810013884438) (lf 548869)) (node (lf 3154485291) (lf 1080981567239487574) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 1116988373153005614) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941675) (lf 1022418281489170468) (lf 1941675) (lf 1941675))) (node (node (lf 1646761) (lf 3424615) (lf 882790193923850266) (lf 1646761)) (node (lf 62125695688721) (lf 1116991671687872540) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794259) (lf 981886979388424246) (lf 1794259) (lf 1794259)) (node (lf 8892402629997261095088) (lf 1130525566220091472) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812111379) (lf 138547391594524) (lf 828753594928267302) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 123156980039726) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384969) (lf 1080981565830103126) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456441) (lf 828739301277106188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478020867438799962124) (lf 810743599364210734) (lf 127558247759932) (lf 10478020867438799962124)) (node (lf 14161600707) (lf 126458870415456) (lf 14161600707) (lf 14161600707)) (node (lf 15101321437) (lf 127558583697422) (lf 15101321437) (lf 15101321437)) (node (lf 3211529) (lf 990896381156114446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3195205) (lf 8191102048734865047574) (lf 1204359)) (node (lf 6862972516324592599178) (lf 136348368306276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966988999) (lf 9150548926545760272430) (lf 14966988999) (lf 14966988999)) (node (lf 8389501029) (lf 138000520937520) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624369291) (lf 3391859) (lf 792721499374354464) (lf 13624369291)) (node (lf 16174686353) (lf 1080976068271767580) (lf 16174686353) (lf 16174686353)) (node (lf 120960776290500) (lf 1135024762163740726) (lf 120960776290500) (lf 120960776290500)) (node (lf 2023651) (lf 738667307118788620) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 12483354682) (lf 1044957170481479718) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 136351522422836) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844702937114) (lf 9371981937213971415130) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056411) (lf 990910674673270796) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 1144009971319816199) (lf 999920078051590232) (lf 11476983971)) (node (lf 14430036163) (lf 139654083887216) (lf 14430036163) (lf 14430036163)) (node (lf 15101206689) (lf 16846127124) (lf 15101206689) (lf 15101206689)) (node (lf 3227925) (lf 120956614033428) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1613957) (lf 3244369) (lf 7969849206241004863510) (lf 1613957)) (node (lf 130303739076749) (lf 13690830876) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770662473870) (lf 1144009971320258606) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584210991) (lf 124807723647036) (lf 7584210991) (lf 7584210991))) (node (node (lf 918828891648401540) (lf 3473789) (lf 1044939577892519968) (lf 918828891648401540)) (node (lf 33538930286629) (lf 1144037459110920220) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151174) (lf 1144052852273938486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040053) (lf 6493947545257412608012) (lf 2040053) (lf 2040053))) (node (node (lf 5973155865) (lf 15436128358) (lf 990910677089189936) (lf 5973155865)) (node (lf 68723570810909) (lf 119859250413626) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832853197) (lf 9372081023002843512934) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902398014) (lf 675618013457858574) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 810742502202318980) (lf 112159112134710) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14027399365) (lf 9371783753541599313964) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777063) (lf 1022413882771505178) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277089) (lf 882795691481792532) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598041) (lf 3277151) (lf 7674566195271317061658) (lf 598041)) (node (lf 97318524510351) (lf 1116987273641295900) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206733) (lf 9150422829054728552500) (lf 15101206733) (lf 15101206733)) (node (lf 1657386792662171696) (lf 1022431477776384068) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5435957261) (lf 95666571690012) (lf 1044931881579446308) (lf 5435957261)) (node (lf 34638441930791) (lf 112161729380396) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 9372080998813587701818) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 738667308729532428) (lf 17114800375) (lf 17114800375))) (node (node (lf 102264984453258) (lf 17046757502) (lf 120959030247484) (lf 102264984453258)) (node (lf 12819308705) (lf 119861129461846) (lf 12819308705) (lf 12819308705)) (node (lf 17114603743) (lf 1022431474018287628) (lf 17114603743) (lf 17114603743)) (node (lf 2072817) (lf 747675607495917582) (lf 2072817) (lf 2072817))) (node (node (lf 3288670247) (lf 1080966174076698682) (lf 3288670247) (lf 3288670247)) (node (lf 1663115) (lf 9371981911925203976236) (lf 1663115) (lf 1663115)) (node (lf 909421) (lf 124805307662368) (lf 909421) (lf 909421)) (node (lf 3457327) (lf 127555697311764) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 720658407778156566) (lf 548871)) (node (lf 3959808043) (lf 119855693725786) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629957) (lf 8043618181331607306286) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958059) (lf 124809335046180) (lf 1958059) (lf 1958059))) (node (node (lf 1812062219) (lf 3391851) (lf 999883785980313626) (lf 1812062219)) (node (lf 11216124826914795094032) (lf 123151745204252) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 1144016568389681206) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 124809469722718) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 11543814188) (lf 936839987327369254) (lf 12013723795)) (node (lf 16711622825) (lf 136351119769646) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930391) (lf 9298194958719975735382) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238713) (lf 936825693676208140) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1297054836503805968) (lf 837765192095219719) (lf 8191327250706466537534) (lf 1297054836503805968)) (node (lf 55530505183301) (lf 139653010145376) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321425) (lf 137999446966292) (lf 15101321425) (lf 15101321425)) (node (lf 3326217) (lf 990910674807488526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3162439) (lf 828744798835245078) (lf 1597579)) (node (lf 33538393350157) (lf 1135033558861054054) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966939847) (lf 981880382990008366) (lf 14966939847) (lf 14966939847)) (node (lf 8389500973) (lf 1022435874480783408) (lf 8389500973) (lf 8389500973))) (node (node (lf 42333143965709) (lf 3252619) (lf 828750296393383968) (lf 42333143965709)) (node (lf 3959857203) (lf 981902372551442460) (lf 3959857203) (lf 3959857203)) (node (lf 134155184308420) (lf 1117012562409111606) (lf 134155184308420) (lf 134155184308420)) (node (lf 2056371) (lf 76969840640012) (lf 2056371) (lf 2056371))) (node (node (lf 117657945956486) (lf 14362001413) (lf 882802288551755824) (lf 117657945956486)) (node (lf 1126004372998078618) (lf 13690830902) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610379350219) (lf 1035951066443448416) (lf 122610379350219) (lf 122610379350219)) (node (lf 14020088513050675347516) (lf 1044957168736649228) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 55528357437477) (lf 918833288956182580) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 7895990184446622285868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 1130491477466808342) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 792721498568917012) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3359063) (lf 8191237156723686408214) (lf 581639)) (node (lf 1062946280693907596) (lf 819228) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 9298239972726016966702) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 138003205521468) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215997189231337478) (lf 3383707) (lf 1044943975939096608) (lf 1215997189231337478)) (node (lf 93091568025198314593337380) (lf 138546787418140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653084887) (lf 9371864826031473524794) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007221) (lf 990876589812301836) (lf 2007221) (lf 2007221))) (node (node (lf 12416458905) (lf 16107233392) (lf 972878680487854136) (lf 12416458905)) (node (lf 11658900734476825231388) (lf 131953878499386) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 16980386013) (lf 1022399588180606988) (lf 16980386013) (lf 16980386013)) (node (lf 17114783967) (lf 6125012664882062114830) (lf 17114783967) (lf 17114783967))) (node (node (lf 56628540203047) (lf 123154228576310) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 9150503889449974857772) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394310) (lf 1022424877887946778) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227941) (lf 792724797103849492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253511) (lf 3440993) (lf 6789140494130157486106) (lf 1253511)) (node (lf 96218744414351) (lf 95664222879772) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948497) (lf 9298122882434240004148) (lf 16174948497) (lf 16174948497)) (node (lf 16175194345) (lf 127558584139844) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 102263507337244) (lf 855774093315112996) (lf 9731956877)) (node (lf 34638307680279) (lf 11543543852) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002144061472918) (lf 9150566957436944203852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 1044925282898968588) (lf 17114783959) (lf 17114783959))) (node (node (lf 981886983751221386) (lf 837764097616855084) (lf 127556502716476) (lf 981886983751221386)) (node (lf 1564833) (lf 131955757547606) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 1130525561656688652) (lf 17114587351) (lf 17114587351)) (node (lf 2040033) (lf 7674638246268285353998) (lf 2040033) (lf 2040033))) (node (node (lf 3825606697) (lf 981896877879017548) (lf 3825606697) (lf 3825606697)) (node (lf 44535388921925) (lf 8043591159733843034158) (lf 44535388921925) (lf 44535388921925)) (node (lf 909411) (lf 1130511269347491872) (lf 909411) (lf 909411)) (node (lf 3260721) (lf 14764441620) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286739) (lf 3195197) (lf 6789140491931134230550) (lf 286739)) (node (lf 11611234467) (lf 123152013983749) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 9297996778346138517550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056363) (lf 1022421580158320678) (lf 2056363) (lf 2056363))) (node (node (lf 9597722763) (lf 3375473) (lf 6493992592248802672672) (lf 9597722763)) (node (lf 11879702697) (lf 102261292744732) (lf 11879702697) (lf 11879702697)) (node (lf 14832836819) (lf 1080976068271767606) (lf 14832836819) (lf 14832836819)) (node (lf 679987) (lf 138004280361054) (lf 679987) (lf 679987))) (node (node (lf 945853788618670227) (lf 11678048302) (lf 7674701309857208188966) (lf 945853788618670227)) (node (lf 34638710399003) (lf 102266661453876) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272217) (lf 9372062999808240975958) (lf 15101272217) (lf 15101272217)) (node (lf 136904835801273) (lf 127552744554508) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813465) (lf 1008901982968873006) (lf 1044949475913236548) (lf 15100813465)) (node (lf 13758963909) (lf 16912449636) (lf 13758963909) (lf 13758963909)) (node (lf 15101305049) (lf 124806918242324) (lf 15101305049) (lf 15101305049)) (node (lf 3293453) (lf 82467398795284) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 855766396733718550) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 1135043454465704056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966907023) (lf 9371927869829187059758) (lf 14966907023) (lf 14966907023)) (node (lf 16175177901) (lf 127558583975984) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 8191183119025716002848) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 1144031961552699420) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 1144037459110920246) (lf 48934106587159) (lf 48934106587159)) (node (lf 9224480056518695862450) (lf 999876089398591500) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 14630821978) (lf 120958090706992) (lf 2214797335)) (node (lf 33539064504365) (lf 819254) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245066907) (lf 9372026976508780085344) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980549853) (lf 828740400520003598) (lf 16980549853) (lf 16980549853))) (node (node (lf 88255274414891845003001860) (lf 1008905279020367879) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 7896017206044386557996) (lf 5973286983) (lf 5973286983)) (node (lf 64328208785445) (lf 1022431474689376278) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293463) (lf 936836688792256532) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3277145) (lf 990910675344359446) (lf 1630343)) (node (lf 26941189349415) (lf 16912449564) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192721) (lf 9372080992216517935150) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 138003608223804) (lf 17114718439) (lf 17114718439))) (node (node (lf 783705509597364358) (lf 3506559) (lf 990910676015448096) (lf 783705509597364358)) (node (lf 101167217918116) (lf 1144046255204073500) (lf 101167217918116) (lf 101167217918116)) (node (lf 135804250415255) (lf 8855446063959214129210) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 6789122472035066576908) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 16644104312) (lf 7969930289725995352120) (lf 1269787)) (node (lf 69823216705583) (lf 117661435084876) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 1022413881831981068) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 990876589946519566) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005338427555) (lf 136348368306230) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 8855401020266358947884) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803303) (lf 138003474497562) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 855780690384781332) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3375461) (lf 792718200839471130) (lf 1253509)) (node (lf 8781505959783715651750) (lf 98959670804508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609772716176) (lf 8855446060660679245876) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856721) (lf 124809335324742) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805715085) (lf 117656804573212) (lf 127554355167268) (lf 10805715085)) (node (lf 1515577) (lf 138550008840236) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1117004865827799116) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583256) (lf 6789194529629104635916) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 33537319477275) (lf 981879282806915079) (lf 120960238354492) (lf 33537319477275)) (node (lf 1450145) (lf 123159932829786) (lf 1450145) (lf 1450145)) (node (lf 53332690018337) (lf 1022413881966198798) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195139) (lf 1044931880103051278) (lf 3195139) (lf 3195139))) (node (node (lf 15637749927) (lf 1035940073407561804) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386380) (lf 9297969756748374245422) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 1130517866417356832) (lf 811083) (lf 811083)) (node (lf 3522869) (lf 120959030247444) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 747680005542428694) (lf 1138821)) (node (lf 12550791339) (lf 1135030260326170720) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 9150503890549486485550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 1022435873809694758) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403045515) (lf 3482023) (lf 747685503100567584) (lf 10403045515)) (node (lf 11879686289) (lf 963882476215304220) (lf 11879686289) (lf 11879686289)) (node (lf 16443482329) (lf 1008923970718318646) (lf 16443482329) (lf 16443482329)) (node (lf 2007267) (lf 7969633027961332547596) (lf 2007267) (lf 2007267))) (node (node (lf 10182836931263069331460) (lf 1089590) (lf 8191291208715307974694) (lf 10182836931263069331460)) (node (lf 94905178124558541550600218) (lf 123157382692916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909905947) (lf 9371954915616207143002) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007707) (lf 7969885229540465754124) (lf 1007707) (lf 1007707))) (node (node (lf 2886000675) (lf 1135002771930857477) (lf 990910679236673616) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 138553901154406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101304993) (lf 124808529051668) (lf 15101304993) (lf 15101304993)) (node (lf 3260687) (lf 792718200033984532) (lf 3260687) (lf 3260687)))) (node (node (node (lf 303109) (lf 3440973) (lf 999881586957058070) (lf 303109)) (node (lf 95119232770189) (lf 11677319196) (lf 95119232770189) (lf 95119232770189)) (node (lf 999913480043151502) (lf 9371954891426951331886) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1135039063399170220) (lf 1022435875017654328) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 774698310208405636) (lf 3375485) (lf 120957016965152) (lf 774698310208405636)) (node (lf 1482805) (lf 1144034160575987740) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1144040757645852726) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 7010438364923710062604) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410069) (lf 819205) (lf 1044939578966261808) (lf 3825410069)) (node (lf 68723570860077) (lf 16912449590) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224362949183415074970) (lf 1144050653250650212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69826975096895) (lf 891790796242714638) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6641602578041397330052) (lf 1116991672560844852) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 9371756731943835041836) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1022439171270885398) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 127554086502420) (lf 3522845) (lf 3522845)))) (node (node (node (lf 204817) (lf 3440987) (lf 1044957169407737878) (lf 204817)) (node (lf 34637904994319) (lf 837764092583575580) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716473473078755344) (lf 1116991671687888948) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 17114718383) (lf 1022435875420307518) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 229381) (lf 6789194542823244169252) (lf 3288473615)) (node (lf 134152566751396) (lf 95669054717996) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804653068487) (lf 9298239979323086733370) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800631) (lf 990879888347234316) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404369013426366930962) (lf 16912539772) (lf 8191327247407931654200) (lf 10404369013426366930962)) (node (lf 17114325167) (lf 131955086458956) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451415) (lf 76974068826124) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089201) (lf 990879888481452046) (lf 2089201) (lf 2089201))) (node (node (lf 1035923583082487942) (lf 918836587491065914) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698520779) (lf 9150566939844758159404) (lf 14698520779) (lf 14698520779)) (node (lf 1080992019110232232) (lf 1022408385615937568) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3440941) (lf 855785088431357972) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3506533) (lf 828746997858500634) (lf 1384593)) (node (lf 8781505959233624260750) (lf 1008905279020367900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586627) (lf 9371981916323250487348) (lf 6107586627) (lf 6107586627)) (node (lf 16175145169) (lf 1130522267685158992) (lf 16175145169) (lf 16175145169))) (node (node (lf 14027071633) (lf 131950321729564) (lf 792724797909237798) (lf 14027071633)) (node (lf 66524279136281) (lf 102266258800686) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691792317210438467608) (lf 9372062994310682837068) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712130793) (lf 7969786150348663422988) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143888187405) (lf 1080958477495304236) (lf 999917870841004092) (lf 18143888187405)) (node (lf 5033746499) (lf 136354072559706) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 1022425976594284558) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3416479) (lf 972855590743670798) (lf 3416479) (lf 3416479))) (node (node (lf 12416589993) (lf 981902375437156438) (lf 12416589993) (lf 12416589993)) (node (lf 112713566560397) (lf 981880382318624814) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 138003474546720) (lf 1958125) (lf 1958125)) (node (lf 3178809) (lf 120960238354452) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 1044919786011836438) (lf 90119)) (node (lf 3020251171) (lf 1117010364258517078) (lf 3020251171) (lf 3020251171)) (node (lf 130306960662733) (lf 1135002771930923054) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958115) (lf 124805576097828) (lf 1958115) (lf 1958115))) (node (node (lf 7379454317793767374980) (lf 3457383) (lf 936833390257602586) (lf 7379454317793767374980)) (node (lf 62125695672361) (lf 1135006070465789980) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728707) (lf 1008908577555300406) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 127558584238160) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 138546786828295) (lf 7674674288259443916838) (lf 1812127763)) (node (lf 12416622761) (lf 11677761582) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 1117010363385938006) (lf 16711885015) (lf 16711885015)) (node (lf 16712114409) (lf 7969822179145682452492) (lf 16712114409) (lf 16712114409))) (node (node (lf 1318945) (lf 95666437537838) (lf 8191246185913173721150) (lf 1318945)) (node (lf 8338874188302428700867) (lf 131956428636256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 124804636262420) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227913) (lf 1044939576684560398) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3227973) (lf 792716001816215574) (lf 1335431)) (node (lf 1417261) (lf 138547391594596) (lf 1417261) (lf 1417261)) (node (lf 14027382927) (lf 9298122879135705120814) (lf 14027382927) (lf 14027382927)) (node (lf 7315693645) (lf 1022424879364341808) (lf 7315693645) (lf 7315693645))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 7674638256163890004000) (lf 7453250302387237781643)) (node (lf 8855234388183685070992) (lf 1117004865827602460) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134155184308434) (lf 1008926169741606966) (lf 134155184308434) (lf 134155184308434)) (node (lf 2023635) (lf 747674506507747340) (lf 2023635) (lf 2023635))) (node (node (lf 118207768879251) (lf 13690830853) (lf 828759092486406192) (lf 118207768879251)) (node (lf 105015911211163) (lf 138550545711156) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 9372026973210245202010) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056379) (lf 1044953870201716748) (lf 2056379) (lf 2056379))) (node (node (lf 12013854883) (lf 1144009971924451374) (lf 127558114541656) (lf 12013854883)) (node (lf 15503777987) (lf 138555109113976) (lf 15503777987) (lf 15503777987)) (node (lf 8302034753247350751392) (lf 138003608223764) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3277077) (lf 999883785980035092) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122887) (lf 3260753) (lf 8191210135125922136086) (lf 122887)) (node (lf 792728653582860428) (lf 14362001436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 8855473078959908634670) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 124808529051708) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 3506557) (lf 1044942876427452448) (lf 1171471)) (node (lf 33538930286613) (lf 126450683117596) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 8043699252721969889338) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114357) (lf 6789095450437302304780) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780631) (lf 15435874311) (lf 999920075367235632) (lf 10805780631)) (node (lf 68723570745373) (lf 123157785346106) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353243) (lf 15571116155) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544365527102) (lf 7674521152677973508110) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1368103) (lf 117656670355510) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 8043699245025388494892) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288199) (lf 124804905009178) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326241) (lf 936838887815544852) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598057) (lf 3318163) (lf 990879889286758426) (lf 598057)) (node (lf 97318524477583) (lf 1144008871808172060) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948557) (lf 9297996781644673400884) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510795824) (lf 1130517868833275972) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288604689) (lf 98964972404764) (lf 828752495416639524) (lf 3288604689)) (node (lf 34638441930775) (lf 117659287601196) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 9150548943038434689100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 7010501415318493364236) (lf 16712130791) (lf 16712130791))) (node (node (lf 119857170497674) (lf 783720902088310828) (lf 999903577189630012) (lf 119857170497674)) (node (lf 1564857) (lf 123159664394326) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 1022435872064864268) (lf 14967070935) (lf 14967070935)) (node (lf 2072801) (lf 7969741115451901263886) (lf 2072801) (lf 2072801))) (node (node (lf 3825541159) (lf 1116994971095728186) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 9372080991117006307372) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 137999447195680) (lf 893027) (lf 893027)) (node (lf 3178801) (lf 104457765879828) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 7969714098252183502870) (lf 155659)) (node (lf 3959775267) (lf 1080983766262743130) (lf 3959775267) (lf 3959775267)) (node (lf 121509793800333) (lf 8264979110216524578862) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 127558583877668) (lf 1859787) (lf 1859787))) (node (node (lf 5033287691) (lf 3457387) (lf 127553684078618) (lf 5033287691)) (node (lf 11216124826914660876304) (lf 138546787041308) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 981896874993221686) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 138003609256030) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 11543830572) (lf 972868784883204134) (lf 14161207443)) (node (lf 16711622809) (lf 138550143057966) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 9298239994716249522262) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712016089) (lf 972854491232043020) (lf 16712016089) (lf 16712016089))) (node (node (lf 10625756950164750401552) (lf 918829990421299246) (lf 999920076306759742) (lf 10625756950164750401552)) (node (lf 11953832472922519257092) (lf 15435874404) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025113761) (lf 124805575901204) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195149) (lf 127558113935374) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3211591) (lf 7674674279463350894614) (lf 1335443)) (node (lf 33538124849165) (lf 1144040758250029158) (lf 33538124849165) (lf 33538124849165)) (node (lf 13624729743) (lf 8855419035764380090414) (lf 13624729743) (lf 13624729743)) (node (lf 7315497005) (lf 124809335144496) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 3375481) (lf 7674674284960909033504) (lf 42334217805837)) (node (lf 3959873587) (lf 1008923970718318620) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1144034160575987766) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 855760899175251980) (lf 1859795) (lf 1859795))) (node (node (lf 117657878806662) (lf 14362386518) (lf 891809487940714544) (lf 117657878806662)) (node (lf 1126004372998013082) (lf 14362001462) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610379350171) (lf 1080987063388242016) (lf 122610379350171) (lf 122610379350171)) (node (lf 1711436586065756220) (lf 738668406630416398) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 55528894308389) (lf 963869285229969460) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 9297942734051098345516) (lf 1646665) (lf 1646665)) (node (lf 1892579) (lf 1022413882503069718) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 828750296124751892) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171591) (lf 3424599) (lf 8191246163922941165590) (lf 1171591)) (node (lf 1062944631225090188) (lf 15435874332) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 9372026949020989390894) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114734831) (lf 14764761148) (lf 17114734831) (lf 17114734831))) (node (node (lf 96216999387275) (lf 3408255) (lf 7969930276531855818784) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 139646433263644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 8265123232001670463546) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 8191048000041778364428) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 16643981317) (lf 120958627577912) (lf 14563942553)) (node (lf 1564735) (lf 136351925076026) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 1022401787203895308) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114783935) (lf 6789095451536813932558) (lf 17114783935) (lf 17114783935))) (node (node (lf 88858040197222780681601030) (lf 8926298166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 9298077842039919706156) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394278) (lf 1022431474957811738) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260709) (lf 91263491948564) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3473761) (lf 747682204565684250) (lf 1384583)) (node (lf 105015105904783) (lf 1080959575597105180) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178579145) (lf 9298140896832749518900) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194321) (lf 1022431477910601798) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805715087) (lf 112159112134684) (lf 936838887815741476) (lf 10805715087)) (node (lf 34638307581975) (lf 126455380754476) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1008918473428697164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 747674507984289804) (lf 16577781975) (lf 16577781975))) (node (node (lf 981886983751221386) (lf 918828890909671468) (lf 120959567183932) (lf 981886983751221386)) (node (lf 12416589985) (lf 136353804124246) (lf 12416589985) (lf 12416589985)) (node (lf 1144037465621479638) (lf 127558583681036) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1974497) (lf 7969786151448175050766) (lf 1974497) (lf 1974497))) (node (node (lf 11342766245) (lf 981896874993221639) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 8264952088618760306734) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007727) (lf 1022425977802244128) (lf 1007727) (lf 1007727)) (node (lf 3309873) (lf 122052099407892) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3244349) (lf 738672806287671318) (lf 548883)) (node (lf 12550774955) (lf 123154228609120) (lf 12550774955) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 9371783754641110941742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 1022424878693253158) (lf 1663147) (lf 1663147))) (node (node (lf 10403029131) (lf 3408241) (lf 6789140497428692369440) (lf 10403029131)) (node (lf 11879702673) (lf 1080966172666970140) (lf 11879702673) (lf 11879702673)) (node (lf 14564352197) (lf 1117004865827602486) (lf 14564352197) (lf 14564352197)) (node (lf 111830139851395718072385586) (lf 6124958620587021942796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83417800140907063963435012) (lf 12080685108) (lf 990896382766727206) (lf 83417800140907063963435012)) (node (lf 34638576115739) (lf 112162266251316) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885001) (lf 1008926170010091610) (lf 16711885001) (lf 16711885001)) (node (lf 9187586568371679461560) (lf 990896381021896716) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15100813457) (lf 95666437914670) (lf 1044953873959813188) (lf 15100813457)) (node (lf 918844288368394372) (lf 17046683748) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961569) (lf 15234203668) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162383) (lf 855766396733407252) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3342667) (lf 936831191234347030) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 1144050653720461432) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040648847) (lf 1008901980754280494) (lf 16040648847) (lf 16040648847)) (node (lf 16980484301) (lf 124806918275128) (lf 16980484301) (lf 16980484301))) (node (node (lf 112709673787531) (lf 3473785) (lf 855771894291857440) (lf 112709673787531)) (node (lf 12550824099) (lf 1008926169741606940) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 139646433263670) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007157) (lf 127552744226828) (lf 2007157) (lf 2007157))) (node (node (lf 3825410071) (lf 14630838362) (lf 999895880608219184) (lf 3825410071)) (node (lf 33539064504349) (lf 15435874358) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610245001371) (lf 9372081019704308629600) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980484317) (lf 78069352267790) (lf 16980484317) (lf 16980484317))) (node (node (lf 95119098552483) (lf 98964972798004) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436416069) (lf 8264952087519248678956) (lf 5436416069) (lf 5436416069)) (node (lf 13134604257418382426180) (lf 1130517865746268182) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326231) (lf 972865486348091412) (lf 3326231) (lf 3326231)))) (node (node (node (lf 57349) (lf 3342681) (lf 8191327228716233981974) (lf 57349)) (node (lf 34637904994347) (lf 17046683676) (lf 34637904994347) (lf 34637904994347)) (node (lf 12396716473473078755400) (lf 837768490630168628) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1958119) (lf 15571116092) (lf 1958119) (lf 1958119))) (node (node (lf 1187857) (lf 3539327) (lf 999920074293493792) (lf 1187857)) (node (lf 1098979476296319140) (lf 1135043453861691420) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122609976631495) (lf 9298167921729048674362) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147447) (lf 720652910220017676) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437539397651) (lf 16912449541) (lf 990906279579484216) (lf 32437539397651)) (node (lf 69823216672815) (lf 119860458373196) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034775) (lf 1022418279878557708) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114833137) (lf 6493974567954688507918) (lf 17114833137) (lf 17114833137))) (node (node (lf 783718705347707014) (lf 138547391594550) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12175256454401242972170) (lf 9150548925446248644652) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 132506789404841) (lf 1130525562596212762) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227943) (lf 936845484885409812) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384581) (lf 3391845) (lf 7010555466210603302938) (lf 1384581)) (node (lf 8781442908838841073806) (lf 837768490630152220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 9298167918430513791028) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 1022439174492110918) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879456909) (lf 8926298140) (lf 8191210142822503530532) (lf 11879456909)) (node (lf 31339772813353) (lf 139649520484396) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882121) (lf 1144026463994675276) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988264583224) (lf 792710504258076684) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 15944730714125) (lf 94566926286892) (lf 999913472794427452) (lf 15944730714125)) (node (lf 104465954111648) (lf 14630551642) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332689952801) (lf 1022418280012775438) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227907) (lf 7305739393590442262542) (lf 3227907) (lf 3227907))) (node (node (lf 11879653541) (lf 1080976069681348684) (lf 11879653541) (lf 11879653541)) (node (lf 12249124496039062568972) (lf 9371756733043346669614) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 1022435873407041568) (lf 811051) (lf 811051)) (node (lf 3424567) (lf 999903577189629972) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7674593214670058078230) (lf 1204357)) (node (lf 11745452171) (lf 1144037459715145824) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 9371864819434403758126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 127558583894054) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476787339) (lf 3506545) (lf 7969741125347505913888) (lf 11476787339)) (node (lf 16174686381) (lf 981896874993221660) (lf 16174686381) (lf 16174686381)) (node (lf 16443449541) (lf 1035945568885194806) (lf 16443449541) (lf 16443449541)) (node (lf 2007251) (lf 990869992742436876) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 442375) (lf 1044949473899970598) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 12080414772) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 50033349713947) (lf 1135026961187111002) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007675) (lf 990906276626694156) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 1135002772535476270) (lf 1044953874765119568) (lf 11208532131)) (node (lf 12027736550504451858438) (lf 139653412798566) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15101272273) (lf 138002668584980) (lf 15101272273) (lf 15101272273)) (node (lf 3293455) (lf 828746997589819412) (lf 3293455) (lf 3293455)))) (node (node (node (lf 565253) (lf 3457357) (lf 127553415643158) (lf 565253)) (node (lf 97318390243469) (lf 12080021532) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074081079438) (lf 1080959575597547566) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1957999) (lf 124809335210040) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 3391869) (lf 999887084515196960) (lf 918813498284261508)) (node (lf 33538930286643) (lf 123152013983772) (lf 33538930286643) (lf 33538930286643)) (node (lf 52232641470535) (lf 1144046255204073526) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566565) (lf 7969669056758351577100) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893717) (lf 1089636) (lf 7969876242132420296752) (lf 5972893717)) (node (lf 68723570860061) (lf 17046683702) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956382669815962) (lf 1144052852273938532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69826438225983) (lf 936826793187508238) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 774711505958748292) (lf 1135006071070359604) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14027399367) (lf 918828887084285996) (lf 14027399367) (lf 14027399367)) (node (lf 13208400242012121219142) (lf 1130525562327777302) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178785) (lf 828752495148040212) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335889) (lf 3473755) (lf 6493974574551758274586) (lf 335889)) (node (lf 34637770711055) (lf 918828887084204060) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716473473078722576) (lf 1144013269854765108) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958063) (lf 1130525565012131902) (lf 1958063) (lf 1958063))) (node (node (lf 5435957263) (lf 1105948) (lf 792723698397610020) (lf 5435957263)) (node (lf 134152768102564) (lf 98967589650476) (lf 134152768102564) (lf 134152768102564)) (node (lf 122609976533143) (lf 9372026955618059157562) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 8191075021639542636556) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404369013426366930954) (lf 17046683653) (lf 999920075904106552) (lf 10404369013426366930954)) (node (lf 140200551866543) (lf 136353133035596) (lf 140200551866543) (lf 140200551866543)) (node (lf 1576329145255452758) (lf 137998105018380) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 2089185) (lf 7010501416418004992014) (lf 2089185) (lf 2089185))) (node (node (lf 1035923583015338118) (lf 963872583764852794) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 8855446056262632734764) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 1022413883174158368) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3457325) (lf 936849882931986452) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3539301) (lf 990893083426488346) (lf 1646737)) (node (lf 1450033) (lf 98962757812252) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 9298239976024551850036) (lf 6107586579) (lf 6107586579)) (node (lf 16175145137) (lf 124809335406672) (lf 16175145137) (lf 16175145137))) (node (node (lf 14027202705) (lf 136348368306204) (lf 7969786164642314584102) (lf 14027202705)) (node (lf 11511025036863824265240) (lf 112161863598126) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691900403601495359512) (lf 1008923970986836054) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130777) (lf 990888684440387596) (lf 16712130777) (lf 16712130777))) (node (node (lf 33537319477269) (lf 1116987274514333740) (lf 127557845057596) (lf 33537319477269)) (node (lf 97322144410151951708749891) (lf 138553095848026) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457250336) (lf 1022431474152505358) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3514795) (lf 120955809005582) (lf 3514795) (lf 3514795))) (node (node (lf 15637815465) (lf 1008923973201428566) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849485) (lf 1008901980485500974) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 1130525562998865952) (lf 1941731) (lf 1941731)) (node (lf 3211577) (lf 120960775290900) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p35106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ba61a88cc48f1f22ec3c752e7829e03ec04352e586a64b8e1aa8c06a5c303f404352df8f961e12280c5010f1301a43c4885488c30eec0a185790a02118496ec853115a21123e6c8ad0f9928ae5148a2b010d05ae0a8808682d305ac0148168a5b70a941518086a5b30a4c96bc65304f112b60f481b2894b129434f84aca5ab1c9432d83e30eaa1a9c29c4493a57e14f430c84930922086410a8034a5a70ae415b83daa5a31c7c1a98870a4a7082410781b2909f22d442745db890a176a445c5fb0cc6494c44552cf81fe021a8f6c71f02b647b2966c81f10214b2e1488274a5930a4413c4887913a221a91fc5fb247e203291dc71f06a648ea465c3ab0b991d0e46588070e361d0c3478318a58f47a445e52c588f2155c29052c3a4ba1862960c6d90c8e1d0295fc60f0d5e14f295ec3e30c31497e395925ea577197c30c52b988ce10fa95bc3d908294ad61e48086a5670f7424285450a7946b639391ab066246b415b82b924d51ee645c87b8a5631f14957c78900d146ae39386170442088c8d552ad8f8620064568800900b219c40252ab88f2131a94dc50325354aa62e585de8f031e043ec52a78c862162952c85b0e814a8e3218740911f223c2fd52a18c6a499e1f19282a47b194c13a48bf8e4e1acc15b82b924ce14fa3bec77d117d216e38e88cb119e1e043be88bd10b648f42f48730a49f1c741ea862b249d4a7e393821d06b20cba94ec21d0c31216638e872b10b2497a94dc48309d14a6635086b3094d48c6393821d06be197419586a90ea9216642c87410f021a1c9185297919a216292fc71d0a4a148c2f8925ea3c71c9c0b183e923c64a5a3a3c71b0e8d4a5e393822302c60cc294ac07f010606628ecc72723b14a4e328921890e31b743a2472b8e32232c46787810efa22f442d872a8eff1dfc438522780d2489c182472b8a4a148c2f486890e554a46085812ea51f190c36e8740a51b1cec3b8528b8d92129a93ac62d24ea1d02944c487091200d2943c72706b61d52276c0c70881139e27686a709cd4a16325871b0dba0d5c3a152838ca21862940c3e507c200d293fc71b0e56491493ec71b0db2191c3a1527b83fe177a2e1c5ad0b8549e62d7865707561bbc2e9527787b2494293ad2450e6149ce2d785b303b149c63c0888b0bf549be2fd88bd119a222a430c77f10c149b6460885aa4d70fa49335269814a0584933c3e700690f6e1ef83db006947968f2885aa4cb00c40b352638c720922930c88511a1497e3468740a4bb16c42d98034a4b7231441fc89d107d49663329257917e230444b5255a3622252929c8cd1129494631d9218a49f233c3be885b11961e0445e872b0d121482926c64324971c6c3a15249834e077a923c0c7087d491691688ca8fc71f8c442c8b51109490e102828104c149063068609065548fe44e888ea47b1c7429086890e5d48ee1578318a47308341578320a46f052c09452358c3e48ce38c872a8e831c6c3a05231917a1caa917c859245b233445e47e5913a1f92915c1d70cb2076a914c05303ae19648fa522790061e26449878885bf010c0f7819f03810b5616a86a105bd057e3d188bb0f8105760af800f02b94896070818ca19f0ac419540bd8ca6031405e86330136087c30c42c18d521acc27242bf857e0b04161914c857f3fac15f8fe0a197132426686b4a193432486583b3219d43261da83bb2191481e2e583c3240d488e0cf81bea4431b3416c521f8b620e5a90ed2190c321c940b750cd83e207bc1244def9bde0ecc6f950c7a19a0ec4863521b877a0efc20a52198e4e085c30c52178cae0f6430c520780a6481a90ac1ed05fd484e0b28167064e484629b8618a41f1c948fc80bf241b084c31d920b87ba18628fbd1f70515482603f807d00d6481e0ed80330759135e26e84d70d69481633e8474a40701541e18086a40312140b351ff8b5e1c8c37586b4a3fb47e405f863b049147ee1e687110cfa17828fcc041017947de3f487cb91761f2a8fac1ef23e900060088001036618a40da51f580a6067c0ed51f380a607c40ee51f18026001c000806907361e0c416c8b910591cce3c088bd0e6547be38c8807101e1e043bf88bd10c2148c29286890bd21cca8f6c31f0d2a149a187c217049e0924198809701ee02fa186c30d061e021a8f5c3cd010d473624285410e4a15848e651e9919a201a8f3c71b055e1b7419091c70e8547468e8857aa3cb1df446751e38d6614fa8d4d1a90a7d47861d28034a3bf1c9c10b832e90131c6c404880f0efa1dfc46788610e8217c429251c18c5e47028eec639049916ee2d586c30c5216ea8edc2b105b94766196832f0d42181439c51d78e4a0f7429e51d58e4218dc1ee87390d3e14f28e9c30b05b147468d88868a39f1c942458567239b0f8c29c51cb8e4a122c2b383e30a7d4726360862d06861cb28e1c71b23861e0445e872f0d0e1a2c3a2831b238f233c8e2c8c11011470e38d880711960c6c3478744a38302bc11b51bf855a0c622ddc1b10b7546f61e485e0a3771c6c42c885b0f021df445e88cf0e5617943a051b98e361d14467877d10b60f5431791b70d2214828dbc71b0c9608143a1888d8bf6233c460888ca36b0abc18f51b3856e076a8d8c8cd119546be3648738a35b14f43598330a35714f48d4c491092600d22edc5470a7117662ec80850bb5) (ReplayFast.packedGroup 6 0x1fbe3f78784a6bf0874195535d855a0c6a9adc7850fde0a329acc62d0e594d5e0858164a6ab11941ec843aa6a70a5c14a8086a6a30f54440534f8a8a4d362428538a69718ac9195317841a4c5a99ec62b258a4c9e9179232a62f0cfc3969313a58e0c72982c0fd03314bbe2658518a5db1dfc2bd52c588f249d61ea85208a87150c29c525383ee0712921c1ff0bb948e614e829b010d48b60858128a41f0f5429251fd8f0a1fbc14751ed89ce13942478128a3cf13d437a51bf841a0c8221ec60b087946d61c083ac89271c9424951a98e3249d2187c727061d027e027809e919b008c97648c187aa47b205ec041017922ee39291a89173010490748b5808247f2230c0e908c122ce1a991e6915b16b499e48ab8e4a4c9a454c17f2609228e38f91be913b012497748498b5a212244dc635262d224e31a931291231c6c916488f807a494a440c71d258912b601e84ac90f31914921487786a248e2438c71b10e10c7638f831c8b6f16ac2db41178076045a2dfc5ad0b7d06d601e81b4836700f40d9438f807e0e3a1c8c03f072102d601c80b4816300e405840b3807202ca092c0490249048e024812282430124090411b8076046a065c0470195033602380cc83a3012c0e841cf8096073a08ec03b0239046601d811890e71c7c8da439d809a0e721cdc04d07350e7e026839e8e8b1c6c3a247db91821f6a41dc8c11075219e46088768f1723343c5484d919a2202423c8cd10991de644987789053224c41447cf91261f3a3c9c8930f251fb644987ec8f3b224c3ce48339126211a418c89310651dde4568776904f22b441347d7915a1f5a3d8c8ad0f611e9645687a4903f22b441847fb903e1fea3fac81f0fe91f8640f87e08f7b207c3de484190e621023ddc8730f75215e44e888e9097227444d437f916a0dfa41bc8b511651fc645a87f0903b22d443c43d7903a0f5a415c81d105520d640e8856904b207441a481b90ce206a3f7c8670fdd1f4643387d08eeb22ec3ba48219176209240ac8bb1029120645c8480814322e405047d591721f5234bc8ab0d2d1e3645486968f17228c34b45fb912217ea240c84b09010f5e41b83d686ff20841bf40698f1a01a23c2c78b00d11e0e3c280688ef71e0c034401b8ef6006a3bcc77900351dde3bb801a8eeb1dd400d48119022207c46b8748a65f19042e0c5ad0b810c6638f831886431c7c190431b8e3e0c6a18fc71f063d1cc638c87308e931c6c3a445258e3a1492294c71d0a51148638e85208a471c7429145278e3a149a2dcc5ab0b714cae2d8932ea46f014491b52fd8b5e4bf2981c467265511c63198470a5b3084c96c52d58ad64b52924c053249148a60f79228a457014c91551af8e4246ba931c21724c54a460289290a19f1c9c867522383de488a903c1f5240d47ee10091fa83af014c0eb41d980a607620edc05303b5077e02981de875b01541d647558e461d520eec05303b906fe02181bea367014c8d9453b8e4a14ea199c727066514fe392853e8a731c9429c453d8e4a14f22edc7250bb547562a491d48187010406140bf808202fa1c3c5b1070d174e2d785d282570144095412f80a204ba096c0510259035602780d48183010406040c580820312094c051025117462d785d08b9f16bc2e745cd8b5e17320dec0430379071602181c48383010c0e041c38086070a1cbc045072d0cae393832a865b1c9c196432f8e4e0cba198c7270661472638c91c88e731c8439c4d2b8e3234aa959c7252565009e0218026a57f18d498152738e4a4afa90fc05324e51dce022921e81431dcc00d409f81aa027c0508618a69314bc0b44385875a16c41c286b4a68f1ad408a9340a68b184411182210d6a4d0e246848f00694d06308860f014e497299fd0fd224e0ba4813533d8c8e170299dc04f00a609da99cc629036208ca99bcb8b0ab22dfa695c71d0e3634aa465c6e90ca216bc2ea88caa66b015427353338b6618440e0824a9893192c3238c48a5db00b41f292eca663120c25452f58d8a4bd2997c3c1078e0e1a996c17102fa3b32995c65126530f6422053278d8a4c9624286b4804f01bc01381c0a647008c0128166a6430c2c16a47338e321cca98fd2c1263b46c443a53198b5a19243709318a6371afc106931186aa4c4298cc1cd0b814c5e14f8250a623192c3a1c7190e85201e02293108f031e0440347e38fc6098298ac6bf0c4a1cb638c872ca61316bc9845313853e085c12547df913a1f7a988c513094911c6020804508e2107a987c1771b854c36021930b8d8e476a397c7190e5d46fe10691bea613175437392fca45b11e42ae85228e871cb49168742a60f15743a04ed7a60a3b5c0bb9062a60b05c40be8ec88e671ccc403487b8e3e08341a883188fe70b3443d889d0fe54c0e02080430526084c12553018362381a97fc1e31c3d4bc69788068a5fb19342e752fb808a12a4278857aa5f3141c27252f7913a21ea97ac5130951032602380c89093191c2df445f88be064442388930f891e1e456878700d11f1e424818f103a1f1a96fc06925be06ca979c879116a230a3d6c8b90f59229646088a50d2d1e8e45d87a2978b2ef419c8bc4a5e31e3c3c2479f8fde219c3cf52ef8206048a976c3ad08894b8e64592e319891fde45a87f6a5d71b0c453c8b5114e1a5a3cbc8b90f2d214e42988ad0f85)) (q (ReplayFast.packedGroup 6 0x18842268662aa3f082418c551d8c861b44444924aaa370924127829d017d4ebe35994e1275e0cc295bc465256d4dbe46988d125ee20dc2dc86f703524dbaa8cc61f0e61545ea8188d2aa2b1aa41984bf18c3e2fc491986b90d7e3102a89c867112d51dea3b88d0aa2316e4a8686f6aa1f120c28c550d90ce22c2a85d2f7285554268d8924a91431f84450550784a209340dc82190069541619f8730aa07212c33255018d4e1c5aa7fd1b10e8153f636083390e59495692a8740a9f3187c360923297e353e430f92330d7e1b048e98bf0a9f711342bd51d38d8a0ac48e954f98c3e1cc491986bf14da53de19f8c109113495433147fb91121fec17954f588ea53ce0798444a8c7043408787038e161c0c35a4127805e00a40939462a9e3036c0c654ef859206caa76d217075953ae087810d0d6953a604a80ed23f202fc06a94b987b2197ca5c481f81be02cc3c8881f0735539e32c8274a9cb00bc9e3441f8206046a20bc41f0c06105aa71c41307fe18623e3c0e90f8e1162a70c2b704420cc2a6fc8050f5152de1d88379023252dc1c754dd908a1162a6dc7d5039e094c06a54d9807203943bd54d78792108c30c8403072d53562e384d10759534e07080390092040c3c187a3299d534630286170835533e0be8118a99b04140b88118a09f1c541e785de835f06bc1c8444386f20e3a21ec43d088526960268049209d263632a8754931326944c683531311532e2f094c981021462a63c0ff08e9531603d8518a987102423a54c187f211d2a5fc121002a073a9a7c3dd269d4ca632d9328a97b1a6435384a6a97717f4305841aa97318eca0d54b790561eaaa5ac14f0a3152ce0859236a4b3187c92c54b1860e0dda205c6cb0e710fe61fc840b0c3152be09f8103097a0492a56c497093e1ad2a51c13302060464a5180c8a957167c23a54a9856a0c42a53c59f0a3152961c08396a9471e943cd54a182221ad2a4fc1030231527635a949b83460702a4cc1ef03ad1e56032806100ce06cc3e887a90f2a525608b800f01610046032806100220054a4a54978e2a0c42a4ac0b128820462a49c401072d524604b80bea91f028c0b3548d8112032aa45d24b2913471c18c54878132521607c80bea90707dc0e05259a4b248caa40d281289551fe0fc81be8e571564395547d8f361ec4091547b8336074495ac5bd0bbd209602292b4802f4abc03487b3104a049400b839aa8f3122c2745477906e1bdaa3ac55d276d45ce8be91730aee42eaa39c6cd251212a2a38c5e5249551be3c588aea8db4bcc2db546b81ba036c8535469811a03227abc0e901be3d5a89fc3bb076e44fa22ec03b007e00f47e2445788ae018422e5467a15651968a285792281518e9a184e8a4c31b6493e9261109146d61de91b4a8c3085430c545f906e2342a2ec19b0365516e11f81bea8b336a41658e0ea8af056c98b54558d7e49faa29c34728a318b4398544fa48a1cc2a26c0f50189512e32b8618a89302740b3544781da0312a22c64b0e910b3e3f882cea8871ae439754418f261e9aa1fc3d507ed50f663a8d2f03622f7aa1dc6d10e8950e63158730a86f042c09554358d1a17c429054338e8e1d142f28687246550c63689412a85f1b3435a542d8dba2ce2a15c1a90b7150a632b86ef07561732a13c3cf0bc550960d886c30b71508e19c88a2a8431b4c453541f84260932a0ec21304f1506e1098618a83306c41664bcb8c562f2aa0bc65d06be1d52a0ad2810c31504e91992450e8950461ec93a98cae4ea2a07c5f50a41503632d8754a817025401a53c58cba4f12a04c62d2465501e27a86f8988f192c623540586b24fd29bdc6c126f5500e15586c127f946ee8dd925e979718b45e55401a4c24c629ffc6ef0b9d4ff62d686e1114d4fee158832c8e571cac3a253f984460cba9fbc4810ef54fd610e90cea7e70d149f8c6c10e5d4fbe109829104994fb640b87a5022d4fae0979291021a0cb29f4c78b11794f9e17186f8a5634ac40c653e58d724d2a9f1c61704994f86157831a99bb052c0964c7f81ea1062631cc6318fe0cdc66e4c63868a0cfc63153df83e607729eec07d010206629edc14d033201f418852c382c6058419392c2a7b317b43a053d7877a0e5a9eac39709494f4e9178524a7a30dac19553cb890a4f2a9e7c07b08e94f3615882d8a7970f8c29c53c986d61d529e3c14702514f161ae8754a7871e8c3c153c186b64eca9dfc34723514ef610b832aa7770ac435a53b990c223543a253b78da21ae49cc53b58c4a1afc91953b3842e433a9d8c221275f088c94453ad813247e29d5c1b90491150e1ee8542a7530eac21d53a786b24d7a9ccd1bb0a4217a42f89398a74b49143a053a390d621a43be91b1274348cc9cfc5e50e814e768d885210be21d029cdc8610a454e663a09397919e1df4919539589e21bd29c9c48509454e46922872ca71f19642e6538d834606f29c5d2ed118d4e2639692c706354e1e32a86eb07820f3c2e653858caa1bac2e985cd03ea178a067c21f019e09e29c1c12909d54e060fa81d6a6ff49b4290537d873210ea9bdc3450e594de61c7882b00d14dde35d85b6a6eb027c21f53738dea4dc642688aea6df0bd416b469790c21a5a9b6c09d01a94dae3be88b0a6d304a42745367840217729b2c6bb0ded4d8e10085e0a6c309e413d821b03b5) (ReplayFast.packedGroup 6 0x15e472d55f59d1615d474955f3813a4972af1c6112bc557c6aeb8e051c6e0b2c6ca4d7f81b635faaf2c3af29864bfaaf1c24f2bbe0932aeec2c7027a045aa78c13329bb040c09052ff9cda0edc7434e89a5fe383a4c4c2cb28b9206633f85d8902b050c09d8da08fdb4abc3d381188ee7089c3948e890ee657444c494dd2bba579472181411cae38d40f680e72bc60d3440c88150fda1f0414594f104a63614af7c0ed2bdb025406a55e3858e36a2aeec9892ba21dccaf28e8913125744721829b2bb953764c495d10ee65374af195e19b8e05cc6ad54dd8c721844127824d03ee2624ae88e892bc1262630886391312537412781f70499537631c898900fa1a7439c855129214fb63c394dc931318e434e8739131201ac9f694910a924c8a9f6c025004618e434e87390c221ac4126854727a205b24c4c6391d12579cae887730c2257a4394898927da395c0bf8da8931318e4744869d0c221ac42d98989049d57ae0c08d6eabd3010c020824ea7db089c11f809724ba040472b8da91c8604ecaeb93ed0699579e30886b10b661a744c48248abcb395caf1c1751bb1578672195ddaba21dcc74482270e521ac430883310b66395c6ec95dd0382383c1628a7706d60c5473055dd9cae1ac42d9869d057a0b5c1a6945b103235bc3c995d981c249ee04580b08ee716bcaee877324f657643b955df8b66520a3b9c6390d3a1ce43b985950d623a2416c86110b660924ad281c100fa02040cc8e00abbb1dcc1e780850c721a7474486110d6216cc16c81c1049257661ba8e00aaff15441cb498985b207023b9c6390d3a1ce474489890ee61d941ba95da8ee7184435885b30d3a0934124840f0ee60b6404281c093131d943ac95d906ea0db43588611065618e4124824d0b5e1764744869d0e7216cc16c81c105be02140f094c31312390c2d785d91b5216bc2ec82c71cad26262d785d91d1657142d785d91c86184430382750b5e17640a28e6d1c6a398470f8e87077209644c482e501d655faaecc5af0eca5762aedc5af2bb3176470055d7abae365c1628d8eabaf0b1c1648e06abab384c1638d90aba7378c6f282c71b15530e2cc94c29c97391c2bc8e4a9d133a24ae8c5af0eca1762ae7c409017d4b7e0cd92deab9b57340bf81751b1157366cb81711b8d3a261b987651d1156eeadd8782ab9703840748d648f231e1c3c18791292b1e8ca4a55bb8f460472744c6390c223a241b882489d1318e434e87390d5e3a242cc95bb2b935664a6183cb0951571e3c3879b0191571601d803f1b3156ee308837104993a261b88e88ab1f563c6ad817d1b2d563e0bf95ba9d1356c415e81f92b1e16bc2d9822703b61ca470095bf1d0e387c6d4804b027600ec0748e791d120ecc40d8784ab73008c03580beab53181c307843aab1f18e434e87392b72015430885af0b6216641df83ad2986093c126804303f203fcac795a9010d570e02580471ae556e631c86110b5e16ccadc90cd03b556e61b895b8ab7706046a5552daa5a1992adcc6390c22089c394824d049256c415e95b911ce56f4add55c19d0e15e474555bd9d0e0eec74555bbab7656fc70095bd1d0d56fe71a81e51c3d56f60748da9007604ec3c388171d133a2472b55bb8096387a473c3c111cd56e6303860f0c221104076809506ce09d406a4e8982fe0d32741ce891cf615d47414e898af215dc74455b79b4215e46ce551d8c3a5472ac2c0732b09032e3cb80caab6b1efcad9c7ad024156c62d9958cab5f00a405f55ad826a048aad5c04d009236caad4c1492b4f1a9435784eb084a13a2ad2c5b32b4707ec0e055a182b623ae2ab84790a45239e2d785b109960eb2472c8e711d6021a471c8e311ca021aacfc4012b3b0f141cb559b9c1e36a41648e42ab330f1407c840508e9565e6fd95959ad205f46d154c381f2530aac9c7ef0515563e0a8808703fa563aac8c2df04e9563e0fc824aab1b07e40e0558b9bc6376c1648d8a9cef39dc74484bd1b795626313838b07a60fdaac3c5af010602042ee558580fa03ec07a9332ab07218c966831aab03190c368924aa5530f0c95447898f1213f2abfc785100a4852abec7a302354aa60fa92a889c70f8c22044db89b6138c35a557b83e6076aabcc19f037955de07b91f8aaeb0adc110832aaae7174c9c085cca1e7151487955718c76093aab7c16327f143ce35986a1072612aa384cf1321e608ac89b470186ee1c0438486b498ff03f463f556d8c6611cc07a841aaad71a0c1bb556981de4db245fc6b3117d559e30b8221044622eaab2c6dd249553fea7f88aea85f16bc377942eaac712a420784a6a85f120ca1755618db611e49cc482ba7221d0200dc82b0035557e9178526aabb1b5427a955ba46655669b586f4aaaf16fc37a839909e21392aaac3ab2852550c27785d3246e07d4aa9c02f03ad55461cc84470875553e0a4812caa9b213445e554b918a212c331554980f604a2aa3c6ed0ad24a1e32d9286917f14fc1f488beaa8b122c272554387561bbc27253078db64c1aaa0c535235954fe16285b8aa7b15448d7553b812e0cbaa9cc547235d485e2d7921691af4b3446b924aaa6f54342dc55358f2202c2a99d50d0de954c692585f3063154be37b952d906e2262a95d2710fb121f6420887caa530aac3c5552787920e5aa92c861118e1cc2a91c6432a43))) (q (q (ReplayFast.packedGroup 6 0x44cc1e4912d078644bc1bc83cd22620ebc25e8705105a58c22e2c03b00ce00a47118e25021641d40bb8ef729d202fc7b583eb2c7906be7e9803b00ce00a40128e231c4a1714813810b20ea1c34b2890a5028e58ec0d781771dee44d4b0480f529d202fc204870107863dac1f59131225a44bcb1ec0df2c3906be7e985c5204e58ecb249651214a051c3868067020200a4012801f035e1fb489680d7010e480c1e6912f226252dc07283eb2c7958ee7118e25027e04f4899912728c658ecb29c4d52b6959260179648835f17148139651214a051c3868fd300ce04040128e231c4a06bc412912f01ae01343f656519fa61714813810b20ea05c409d870d00ce04040178e231c4a59243f680e101b60bde17b8ef6ac930134025912f2c9e43f2386ce231c4a1c34b2445c59c4638942e29649835e44bab1cc14f01fa588aa6ec14f214a0544903c101023e56b409084af240e4cfaa6cc07b2c1203f477b83f1226151ce85280e901b65372411c029004a007c0179472835f0f0c0148025003e00bc94481c1056a1b3491081af0d6917167e98133009200ec03381010052009400f802f00621c3441191330b8a44b41e483972512070415e86cd0236129cab187a708023bdc95792b581ca44c22e2c133005e0de42e28853897a1e84416839a904700bc41181c08f8f047c012801f005e035c0438151029e449c99f90a505ce075c06d87c68e1b0ed41d891330e1a44b2428c7b310620e6a411c2b5079e00a4012801f005e388c71292890d9a1c0c16c96532b691c3601781c1056a594491045c58b8a107a382c1330092019c01483cd079244c489694d910463bda2e2c2bd03810e7e0a7960880cf019c1cf82b524410e7e0178067224e07ac86f81e103810b462e281d90ca61782033d139004a007c0178029251207847118e251fa6019c89783c32c9e43f40f190df03820b440d7c5c70e0a177a033c025003e00bc0149289073e409c0f09639057a0e7489984bd00ce44b4254870d03820c4486f8083256a06ba033c1e1073a44cc012801f005e00a4944806700c6017c0808e231c4a214c37986c50e0a13fc25386b510a204443d190750232533438090a490a70f241ce9133062201ec0a690a510a615e42b89131226a19f42008474ac730e7c813806700c60784080811b0f42592489696512c7244cab28c3c91c4a054438a96512b69594ea1785deac930e7c81381e11c4a592489981510e2a56d41e79651873a177ca54942eac9312f4031841f0f4220b4b244193832652543e05497881e44d2410c36722550e760a89496835f0de403384bd073a20bc3d18821035d593e2e581da90a7214c0c8564d8af215d48988425226d592e0eb90fcac93019c1bc839a835f019c03181af083d591e0bb9636ac8b0f0c1d655b582a20f3cabec15f0a311c060bb8ef701ea103c05f45c9ab6a06321cfc10d021e07842e4912702920e7c18883731c4638941b387008d8f03d405f45c983c200bc7118e2503ce07ac87e90df2272076c2e494eb0d9a0b7a1cfc1490d8e043c7118e25073e43f40f190df05a21bbc09647c78f8e3daa1cfc14922721b1c2e5912f0b7a0af47e9806700c6040409684af073e55f4417563f81ea47e2363d139057a3f4c033806303c204040148e231c4a5914a7586c72c7e177ab22c2bd1fa6042c83a810d02021a6416c964506e64292b22c06300be05c4b21c1172c831e8c3e0818cac7f01fc1e183cd079244bc898912d02361e9c414844307d60fc4b1ec0bf1ded58ee087802f05a20702b1cc1e10f5a20b4080802f097a04941cf85bd0392076c87e5637811602cab1ac6ed0ada5032b19c373224d58c61d9839aac5f121429e562d87e258a689a849b22591ed640287b4a9bb44c42138f6aa55b022406c80c88f8f09c48954515831a4ab418145138f82064a17bd4e91ed5057eb1485a3214a144c28185150ae244d42c9849b0a963f4c898912d01d20edc3e38ef705ee409ca1b907502e204140af42f7a14a040c0af817120ea524408180490076429403e962d02360af40c887bf0f861eb43c394dd05ee0c44893562d8f461f040c8562b812a58aa3e3c3b707e205f43e3562b81da02fab14c5a3214a04ec7e9562792ca25840435625812e22d2b11c01f004a021a169c01d0046021a168c2d305a21ad2a4ac78f2929537ea6f811cac430124958438387060e5ab0fc6e90dce0eb2b0ec04d06f24de2902c3cd0b324812b0dc2d10381586610085deac2f195c2e754cd82765332b0ac09901361862b06c4cf2c19584e01d81930f821f0c3d1878700120462abcc1ef2af15846040812c8fdb00ec3f6560f807604fc1dd87ec952b2a5453f8339159958360a59436ac1703b48fc5609808203d404354ab879652aaaf6c3b106f20e6c1c78821105d10be32f95ec84d710bc21b861884cb0994135861890470ebc03f882308860fac05f5607897a048ab02c1050592045ab01c3c90bc5214e42984fcac03052c267812aabff1e14afec80505fd57ee0f582e705fd578601580d4836b078c0cd81b4831f120c28386c50951001641892af000a0e6a0afc18f02be04628f5c0ff23d53a8601f83b9255d22a64548ea102ea3ab23b9c7630ee5353eaf0818102ea353aafcc6110b66578c05f807d01ee57de0e08248910712f46e048678b72219c4414e5d9cba) (ReplayFast.packedGroup 6 0x20bc41687750ef60de406f80d9225a171689882511ded13fe7e98065027a171489341af835e04cc7e941af8e1a449c27f84af00ca021404081af226655f4379811f00ce040489c81f503f64cfc86f8fd305920c04ad987fc8e1b13fc2578065010a02040d791330e2655f2385d61707591c1e08994a0835f13fc024806500ce040425e84bb225e44dc118842522620eec7e9803b255e1ecc090870703e606bc87e470789fe12ec89b84bd225e019421291310776019c02482311fa600ec95787b3023e0404090933f0e0b07d489c47018b4a4f7403244ff89fe04dc89385c780ca1716100913889ff13fc7e9458f847a186227fc065020222743d787a3227207ec10090df224e0b2408d44db8592517411391f888f70fe405f44438782021a1cfc3af076644e41cf912e883f04d4b10439f9c4638941db83bb225a44cc24f94d50d690196032913885ef163c0cc4251880a02fa0afce231c4a03940af4231884a10d489880df1ed5074607c95ce835f0bbc410415f81be0bda055c597033101967e9802500ca02ac09d813f214a057c89940ab80ca592405581af21be3f4c01d80670202009400f823103a244cc1e78251010e55f406b80ed01f212bc7b59131073e2274813810b09a641d4897808d0766571a1cfc7af0f460462128c3cf00ce0404017814b02a2409c89382c9022e1e843d487970faa2014afd912b04a20e7c3e381d704a609c40668f6a873f040408b95b30f41094687e933f28f5074611880652c9202ac7e980670202007c08c87a10f4e1f544148251073e0faca4b912d07723a84221838f225e00641e192032552177c87e85bd03a251cc0a3814d267d0e7e7e980ab2c920194ad7825180ce040406b80f92c1e44c2118c6f3015606bc86f8fd300ce040408c87a9100a08c48998715224e0b24182423184a244b41e480652c9202ac7e98067020200c4118960f22620dfe202839684631c1c278823100c909467e980ab0202046438384f10f4e0194b2480671d4208c606b8029004a007c01780bf2512558a032c2310e0e3f4c05596491dee08c40329133027e0e7c08081190f4e019c018837f04a2583c75085c484a3588c899813f00c2038407280d9214a44c41288f6a873f019c08083af079a4ad43f6437f820204fc08c87a72c92019c01880d72c1e3a84898912d0bc611cc1cb4065ac92019c0808025003e0f3c385849f225a0194813813302321e843d6837f010e55f406b84af0fda0edc89896392b5a42921bfc13300ce053ca6e90a5225e0ec4a694065879e59240338101004a007c0a5808701ae01943f683b1225e0b46269957c80cb042c83a808b003e0f3c012814b010e019409d813d214a449cb1c94d901de56d48988f6b095e134c8978379103d08c67e98e231c4a08c4099813f027a409c899912728c6594ca7542319dee02ac7e98101004a007c08c823101ae018407080e501b242948988f6b079a58e4043913304a3051c0a6839f204e0f343d588350f421eb4014802f0062388c71284bd295e094427f933f06f21bcc06a82d104da535c89642319dee02ac0808fd302321e9c3c987a10f5a59240d790df0076019c0148025003e00bc0188e211c4638943f683af083e1c04b0783b9076a44c4897928909b653ac35a9027022241d4b27808b21fa02c40cd82310ef20f4c1f9883d06fe11ec09144db9c46389435485c7075a136c21390271ed60224a5147019fa602acb24810100ce1fb408c87a10f5a44ccb1483af020200c47118e2507620edc897913129aa58e4a7590a5204e481cad68715095e56d21c6c3eb075e0e341cb912c883f592408080670fda0ebc08c87a70f2600c47118e250166004c045808920ea3dac08581130222409c35a841f22661c0ca6a912f296e0ecc2e2d12d2262178c2338396883f040403381192c1e0944898839f884e44ba0afc3cf073d02ae7e9803b00ce040401485c50e0a409c09980ab214a05c40be90751dee44d4089811102be44cc20f912f0e021c341dd83b9226244b420094848e1b04cc024803b00ce4abc3e2964d03211c0606b80e929221024898441f80920ed425e96070f661edc9578835031613f20afd0a50266012401d8067020200a47118e250e06126c896841f225e0ec438080bf00f6035c957815f0f66146425795ac8e030ec41f584092c3a03a4898441f9c46389401894d5093a1ad2055cfd30b8a1c148138133035e437c01d80671c46389420f9075022604443808ef7226a02acb1180d701fa44c438691330e06165c28c849d2c5a126c35a912d09a20edcb0e912e8e1b03f489880d70266012401d806702020eec95787a702360b24b1940ab9fa606bc2e28705204e1c0477b91350266012486f803b00ce0404017814f029a44cc89382c902361e9c3e780ab0366517400c90fd04a2593c8974251876a214a055c067006202ac9578ea1077644b4a499130848f091c30282508e0304cc86f8067020200a4012802f2c1203d48fc814d116a089c89382130592046c3d387cf28ba592a20fc705204e04cc0338029004a05dc77b91352c1203d48fc80bf08121c040a7814d044e0fac898912d224e44fc164841f0f4e1f3c41481b300320e3a382c025021641d40b88177214a3bdc0a396088b8b01fc1d783c3079a0f3c1e4912f226244cc896813f0e0a17148134705879e)) (q (ReplayFast.packedGroup 6 0x2cf40e68b0e9fb33f6483d81771dfd0ff61fe84110c31544630e9510accb05fc0c08eb6acc70f542935661ac2a02fab2fc17f03023aaab2ed51b012e093ab2dc61d29465966a898664acaf03dc06256558bfa182c20a47018e020cc2b29c6450cc9594637385ceac9b59348525265805a4992b27d05f02f63b4ab26cef702e641d21d4c055075200d2b25c0f902bd21364268894a6eb1834308861726e9592605280970835591e126962b04e558f6126962b283958ee160923709dd58e615b960506654dc636986410b824dc437b5633aace22fc19945fb87aa17ec42b92cd10be23029bfd30708f215749bf88ceac632184292550b812e030a3fcc6bb0c3a545cac0827f11a6542c1244261841a0abc0e682f104c21f943fc53ab842a4eaab16d2f7109616e41148664ac53553c16c562383525872b10c5f32495587631286bf0b7149ae35982b524d614fa248c49107ce14e29e9c3d527a64ed2b0dc6352c27085c1245611ac0a5382b07d4772b011f8e0e687e32631582e10085e2aa2f190c30e95172b014ce61029338ac13084c31a8618ac0f1b0cada52938c6a0f8c94954838c7655c4a41824cac0b00ac0178166aa570a04102952b046954bea978664abfb00ac10a951aabf718a436195b52a1a5092772c0af06823b92a9dc0c3013254ea433c61d10ce4c62afcc3572bcf56d4af1d45f2b0157661a182050502472499c87e18fc223229c8d3912495573ea7e92c72845547e15683352a3d56d617c95b38dae1bdaad7c13b2c25530607c94c0a90316bca4040038092000a961c7272585223638d888ca72f187c9cb547b8c3e51ea414c483105156160f595fcaafb0ec4b0e55658bfe579a9a2c72726890e1602a838491af1b7446b5541826a57ea087c6d1021d54f62ff95f8824f01d4093504f8402413aa65c3cf299553be2959540a66717fc9995493855e524aa42c655290953763219564a04f0f3c81347d180a21f42a6cc13d2c0951a606f9468871b0f9c1c6498983c62622a67c13b299d535e0f594eea9ab1b4c9b243df83f6005a053c3df014d534e0fc961aa98b07ecb01439d84020e72a2ec1e328b952be2ff9584a94718749bb54a18bfe578aa4fc1732bb1523606c948ca8b707dca2d546b81be51aa7abc0eb1ead2f2e30f8bca915b1b64456489d82662272424c6d9109121de38f88768197037414680cb0fcd10be076842ea9330254b05498d8dd62632a4bc6372a7948a60cf9228a447010c91148d786a6235c91d549384120d4c18c54858dd655ca446c5ad111a49f29cbd3972ac9388e15a8e22a8f74e44ab2547382fa3f6aa31d2cd11921cba9ebc15b0a494eee29291e50e914cfe2f285eb291505ae0fe816aa5c307fc2f152b5877603ac3bd45d181f2031200bc3c90bbd001637785d08007005c00280030f660492938c02f0255481e32886852407180c22051eb8cbe10fa413c6350d090e3e01f88270f0e00341c7513f81ee057a89bc0f126d91e563068617088900460088794a25f03e42049490a25b4e142ec50fd8bfa183412450278cfa1c3c2f14f6b83fe47aa750c0a501461862712c0fd08e9094607c82509c470acc01a4e21833e5262429c65107b218cc30c4829a97a12949eb84ea904322ec40fc16100690fce31583d507e51f460a392e08f8f1c9c9dd47b785660ad494047af81e2027a3d5d2570ccd1c369bd82ab27d11c163cb87ad0192003c090427b80fe5312139c27b0c1a09ca131c64504c51c0e2d6864124e11b2e86786cb0e03181439c45c78cba0d7410e837504f1019e03384148b8b1bcc3b844ffa4ba1b141c086b5056e00d226dc61d0b6d0e7e14c92d6871b00b4018849102ca14f2168c337063508c61ba8684835f03d40afc09723f1043e35c882a814f02e410c80a68183083445940678c7647e420b40658266527a00cc065003212bc0d79611204d006627f8fd30076019404280670202006489780c1227207d40fd820102be43f486f91272266012c164811b0f4e1eac9578835046213f489b8573226244d433e94c31dee109c06c8f6a818344e401881af204e043c086839f2262018427f8fd3021641d4032807d00ce040401481f503f6080487e90df224e0b240af913302361e9c3c987cf28ba06d4113838d2c8e0ee477b912d080a03020afc1af204e04340878065010202147118e250e060b4200cc1af204e04340878065010202147118e2500320ed41d89133225a44e4381849f2afa1354a75401980ca006438290fc8033019400c90df03f644e200cc0191ed601342e284db085644c42e3912709fe3f4c03381010592045c3d3815f000917160d790271fa6042c83a8e231c4a171226dc5c7224e00647b584ff035e409c7e9810b20ea01947118e25227207ec86f84db2c0a17160bb94e91ded136e032913903f6437c0cd85c7224e00647b5807d0052035432f82530732021403380311c4638943d0882d0faa0e6c0e7837905ca44b4895839704de0f64a6b843a8033013427f8fd30076019c26d8019073620b43bd80db01be4294380913089b7013427f81af204e3f4c01d810b20ea019403e806700521c341cd8379227244b40fd820121be449c2e292af0f0a1e9c3e8960509b605dc77b45c580ca01f401480df01b21712386c1af204e042c83a808d009a13fc7e9803b00ca01f403381010052) (q (ReplayFast.packedGroup 6 0xd4ca4b94610c86560446992f710961f4c44788a52a3a528c226803f11e20dea452d5211541223e3b387d3149520d60dc95fc8fa727bc1a994612b02233c8e288d1106e234c97b86430dae0abc38f815b101222cc18d85eb0bee0cdc54f86bb2c1e5474bc988a505fa0bec2dc83bb08f2223c27e88350fa52a7e3b38b8293df0d4ca30958111a6212c3218767292e5e544f78ab72a422a7a4f7c35328c2560446992f7292e5e54674967f2a3a528c226803f13de0deab3fcce906a65184ac088d31096190ca4b97952a4233aa674c35328c2560446791c52e6a234c97b86430ece525cbca871f17b633a431c86211a2e16aca8e967f294551863b28a5128c21d9c3b283530dae0abc4048b86a8c35e543b28b7aa7775184b72451f8d22147c9bcc71f0412188c42b437b86a6560446992f711a21b5c157871f0b561aeca8b960f2a3a528c45380eb05fa0bec229837b26f120260ad855910124eeabcbc44b08a21e22bcac6d70eca1b242428547235e180c31c85db2e3a155410492d111a6234497b883715e22bb4251d4a32f260e2427884a2acff0fb4b3f87f8af271aec37a57578e425d5abc8d60906c15e3e35d962caf1b0f1c25553bb864217cc2fc93baaf170f942205789871212aabc3c6bb0c4e16e2bc2c21304915e0e41b97818d7a56d2bbfc65f28395df627a857aaef74b44b8dc55b0aaa0f8c242853f16e25c6c5ce57798426194c1498274aeef17c429457738dae5dcabbad3c302355dce35c923aaee3156493a576f89065db62819542aed71134a8e56cfad9e5da641b95b4aecf056cb31568582b65a129c8c3ab09dd48ee1578353267e1cb491d9390aecb084c13b4bf5866e2fd2120c07d00f60c4211cc23904821862b10d6210641030632580c0aec75b945845761a8522c22bafd42916955abe37a866309e25ababaed40516155d6e1a09759840a0a04b3953e182aa4f829c8d33f272148ee45e85f323d248ea961c53725855d5e32f941aaeab056c5ba5753867659cab8ac73b0b895b8e467877d2769542637796e2821b043409747338e660c622f3d7150bce17b4a849232a8f7190ca3d57518fe20b32964c65d25915d3ea079234ae9b15ac4c6574b860e06faba4c75917155d1e1409258ae8b01ec1535743a7ba0ddab38c3712ce14fa62d593e927695d063938852ae7f0e941c3573d85720584196414d829a0662b9dc04500821072167c2cf11855ce61ab96d4ae6f0be4b3457358676524a914c29124515c761a982af0a7214f42aa81552e3a1d12b99c20911ad5cc60178164ae5f1b5c44288372d3a0b9437b572d8916159cb8d91caa81f230c45e88a7252e503ab94c8c51186221c41b9728ae5753ac0975729ad2e0b94b4e572790220c82b92c6d52ab15c8e1a19390a72f190c9cb5721a3ea09d2b8fc2e90df554cea9994a2ae3b471c190571b8dde0eacaa194b3a96613bab8cc5f3064158f6329920d2c795c5e0e6969cae2b1c6445288a7119e230ca3857138da24a8a448c8912e234794983570f8c864c1ab86cea102d95b6638e874111a25b644674693867608243118692ae170a0471a5709812e1b1ab6dc6372db5522e1aa864b041a522ab83cea102c95c161409516ae074794291570190661162b7fc8a710ba1482b7ec61704f121d68f48874adf718341265471a8e248cab7cc63504995bde32385c2a6230cf4104862d26215bd62ae8b66a6274c4c39756cd86725b32b79c2ad27d253f2b78c61d10ad0fa630b83e707d257a401a56ef8186542c04d853caddb1bb435a56eb8aaa504ab74c04305b95b9e2b5940cadcb0eac37786572ae55b8e1d59572911b191c44656e18c964e42b6fc6a90ea958f6149963cadbb07342e156db8a921ce2b6cc8a724da503ab6bc65108ce1a12b6ac64b24955b4e23396b72ce95426a8488bcada31c94329920cad9f202c4689530ad9b518c45156098ca65822b65c633008a0104b6256c98e46197494e56c78a721a9c3aa56758c66119cb3a56c588ce0f6420c416f9d4205ba761c1831d855b0e1d49572ad830d7c9af55298dae54a2b5fc6550b99506e31c877328355af6077809eaa5b1914a9656bb87ba106aa10c5ad28415ae635586af10a55adea4c843ead6b585406156b38c1e1ad2b58c4650b4d1a4e349831ea4d70acc93556af888e169a25cc4b9114d540634f9500ad5b05dc76e56ab8cbe1102b54c6e70b995a9e35086a90e2d5a9602980550ba55a8e3208664ad430f541fa4bdd97ba348cb4fc1cd10f1067e0cf81d8ad3b190436985c0ad3717c41fa5699820a045ab4bc6d30ded1b7e2d686dead2b02bc7885693a1fa1a12b48c5270bf20c7295ec65f25795a3e32f843aad1b2284333568b810602042f156898c4606c4a8885b90d1e1fcab43d4a32a27544c33156858a4e17d4453564782b62e02914c2132c8e58f491482488dbf1b7c4535683823e13baa96c61d2a5a581ab40c6550dd6173ab3fc20310ad59f63018617049d599e1ec9666acf7010c0208246acf300b40188164acef1194b3ac3d9083505be383816e8d271a4c42b520b8c66482a97ec6ef25f959ce057862f046959c616a907783ee06fa7eacfd520ee05dc77c566f9fda3c440be90bcacdb060c85e506182f24182b35c21705620cc2b34c1cd26e1599e2328440aacf087419748bfaace22fc198507b973a) (ReplayFast.packedGroup 6 0x579e015802f02d952fe3728754a5bf078c96f47d78f621f5ca5f55b5825a04a437494ea81e30f1c022804f01e205aaab0c3d50c5e02bc1fa83b7287d543609f81052ee941ce0bc9072aa130f642338414a9a7030ca85822306611a5e38e935108f21a5aa4fc6712c2951c61a087f2a8df47241a181b12ea2230a95dc21d25755186b4d8662a85717e41fa54258136030aa0dc2e128415056b0e92f3a5e64ed29fbc3b907760fca9ddc15b07aa5a84292857703094bc6978949e890f12942438396a72b040c3f6539187aa215a3bac47d0ee94dbe0be966ca5a30884b1c520b8e4a482a95ec5592ac1049e0368126a41b158cbb74d1f8db25bda674c6332d8931be390941a989318a4a124bcf8346534a564c6bb26dd1c36360870c89ff015427f4ac781525a8255dc2912f092ae603e85e2837306e4a6a47f38c5250940d887f2955318e48d74a7b8c525094a8694d494db04ec3f64a6b8dd65afa431c351162117de42e8863114e4b342fb831e91e70cd45f348f1834a077a205c5490c6e102a440d26d110122ce1a88b0a914b0d74b1a487b90d615ea409d2c70959202e320866290130d445fb45e7a76a553498c44ad855e21ea240c5632d610fa62d5946f2f250f4e106831886f71bbc9c842fd8bb60b4630191ae83735434bc340c186f60b442b881b905fa03041f4438b8ca210fa1a6c44d0c42199a17ec37b03720d4c060927d2ef60b42060c37b119e471406081b915ea5cd452a42fb8c86198a084c621179d03060dc82d106f60d4c36b82af018229544048b7e818312b40dc82d106f60d4c36b87250182560492592d12e7218fc624855b189a0f8c2d78c270c6a4eea060c71f055e234417d86bb0dae16ac453847702120f7431d88d325ee12b40dc837b06a64acc2a281552e3a030410185eb0ff2313414f942a85f706e41bd8b948213229414f8635055e1b5c1a988d10fee23c446791c5106e234c97b851b095a089c0dc82d106f61c7c5ca85ab0d76229cada86f70dea0bf417d84fb09ea04245b086bb2f0e189c0d4803d0b6e0924123838b0406086419080bf02ae035c9fb4109855e29c4554948b0182202c1a6810907a6120440944ad83720b442b8837b0bce0fa415786d706a60dec16881b90bce23cc35d85ab05221c7c4688a6b106e22cc453847714da29ec9ca84ac91e7347c4048acc8bcf06e4168837b06a6179c968927d2e35179e168857106f61cec37985e714da23cc3b84aa58e4a16bc32c920c94db234c97b81b905a20dec55286350de61cec5364aa58522084c12481a916c25e1c5ca4a6d8ae21dc22f3c5e703720dec1a986d7055e1af452a83372d9d29ae35e9460916731bc4048a86911f1c9495e45e783720dec59343e9a66e4b420dcc88f03725dcc19f8a3a83735dcc19f86b906a61b5c15783e90372179c31596208bcf0f8c2f38477282648cc2aa88bd0a7e46c48f4941483730fa42a281b887d30abc1a986d70d7206e42f3847728e20fa4bb9833f05a215c41bd85530c7622cc55d829f275629ec535973911a6233c443877d276a2ae42ac956115624c64563864d2a1129ae53595e714d929ee31d86cd0426093420786f514df13c425448b386720cfc51f41b9aee60cfc35c83530dae0abc0dc862b11664d2ca0985e7117a155423b91b123d2492c2f9832102aa14ec52448f3853e18ec109824903762b22452c2d10ae20decb8a41b9aee60cfc53788ef11e60fa4552960f090a29ec36b8313154216ac31281b9114a29a20dcc635053e1b34242821324520e341b381b9056a0b62537d60f090a29ec1f49773067e1ae436b863b07ba4d3cb8e8555040617ac10692d111a64bdc537829f049206a40dd8ac90b7229b2564c63b053e0924b688ce906ce5592537c63b159229bc148942ba8560922b10c6251541583ebb9833f14925dcc19f86b905a20d4c36b89030c4a293255dcabb1592579e312890294f75dcc19c833f0d720b441a986d7055e29e4af38a7b07ba179c23b971d0a7217acb7555e7aee60ce419f86b906a61b5c481862514fd51c645888af0efa46c4a385415a4960554b8c51f782a20dda483c65128292296b9c88a511a5240e2ac941287d31ae41a9939685a30dec39d86f307d21984168877091e3012c02482f285a30d4c1f48a9f2bce23c41f4837b05a2241c4818acd06a65604468883711a64bdc36b82af0e3e16ac35d95172c1e5474a519793114e03ac17e82fb077211e43c444ad8d9a129a168c35306f6056c1579581119e471416880c1064217e410785eb044e49b446992f70dae149c3448b952a2e583ca8e85b901d60bec8fb84acabcf0d4c1f48a9f07d20dec52a83532b02233c8e2837b2e6a2bd2478c35307d22a7c1f488f106a65604468883711a64bdc1bd86d72bce2dfaafed62b0881579e36684850a82128c5ca48f191e21af41a995e691e30dec4785461aed22342168c15b05a12a7e35c939687d3518454f9773067e29420dcc249049a06e401a83e9012e14f2237c63308de0e5434283cf0949518654f876f2ee60cfc5254ce9842618d439297792c7a16bc8fa4a9f953e33a2405c5ab0c4e202a674c37b17452a7e1bd876f171527be0aa92b291e3473463748b3a8264d2c2f3851d117a46c48f49620914b083440583d12e39223e19e977290171c7c325820d10ad1f4eba8880a86f7))))) (q (q (q (ReplayFast.packedGroup 6 0x3622c13c1ff2fb541de2d99076978b609c5e258298c2217fc14f8248b04f0d0c19e8c68b04b16bc1008016b047558c1cb58218c0e17fc3888684b03f356c72283f11c8d60766a88ddf0456376a987d30f1b15606e0f8921eb02f17fc3088249302e38d2c0cc07f00fa5f6ac0bc69d0d620b5c7218e0f1cae0b141148bbcb02b010c30885ff049a06ec07c8086b02716bc2d884d3075960461a19300b01f152c1cb4e4b9c963792625c6450c82312ac06c0ed010d602e0fa921eb0131904bf4c6bf24b15d76357869d2d8b0f1c25352f19bd635846e680e102764bc2b54c00f299d57ce08595f2a6e71b4c35d93730b8158ee1e697da88e7151495983dd0c66105420e847302bd52fe28284eaa40717f49014905920a0d044df547586860d1c472540989064a2a167c2cf0e594f9e23c9474a64b18ac35c954b26954b5635c96c4a5730f8cbf452b78cb60f64222487b90f649b43be92750d124d2a904c65100aa013c1ec92b8a3c31b4c37a50ff8caa1bacb52505987820f2c21d47af8ca20f8c39286850f5e10fa820c5d52d5140a61a297d281ff03fc2aa83e30bb62e8a277c05100aa13ba07fd04101fe40a45a650458eda2e82814cba5129a472c0b1894b02c24974528848b0aaa2ce4822905920522c8c87f9119919e1df475e50ffa50a5d72814d3f3118620dc81450598dd222aa822c2b723c23d9a820c0ff174a47345b6855b170d40a6bc08ba09ecf1aa4b1d4f4988ca105a68fc63b256d0bce36c81cd250a0d5c46988d1110e1fdc1798d1e81ff2d341ad80fe9e3b497439286cd264903fe5a6963501fd3af69da8b9081ff60243af8555131a196ca0683e3297e1a9c29f8b3917422db427a8ebd1e920bbc26180ff208a4104a0686a707c614fc528865b0d4a1aa496a912f1ece111478e940926d93d9e1df934f08e903fe5d08b6d09ea0f8c2aa807f00fa09ec814846901e603fca7a936124122c2c7b3825d21fd40a61f1855509c610ec0779209213e15dc88c4f498aaa196ca5f8ba130121d7ca0686a707c614fc5b684f5131a4a447a4807f00fa09ec2f090589e933af42aa865b297e2e84c0492d5281a1a9c1f1853f16da13d4528898d17324a4459c86a50d5241049f3912f1d7e5024585936d039a3d24810825d23e640a2a04d6c9080e2d749de80af15e14f9e32d8555208b138c918936ca083503435383e30a7e1a94354865b25aa151c9a794ab277a138c9b6863d2d913af62aa865b297e2e84c04875f25aa503435383e30a7e2db427a929127ce411424d827b269e4104a4894ab16ba3af41f89042a7cf155432d94bf17426024a068b6d09ea26345cc8b390d9e1aa42608759277a2e8c57887190d725024461883727ce1b7ac04c75f170d601e353940cb00b02fc06286352c29110e02a8442b0071b5c3718b6eae77185c302973a880b0f642028381087d60061208376afff0f641c9973eaffb2cec1ab8b0caff72df42ac8ba8aff315243b84ff58c721ce278bd1651e2e060c7fa57f7880e1862bfac11102cd5fce1ec8465087d1fee3fd85c2afe3192c3a157ef8c5a0d1c39657ed868e4c528e1c33f23855fae0be8f0aa7f303549b693f8afd3196c22257e78be61d22bf2c8bd252e598abf1c6392a715a36310864505025a34b3957e184fe09cab59c7252d6614fabefc6d90e915bc62d596f0a4df16ac312926f26295f7645e8730afb716bc2ef57a5af4a22f2becd2f71891522696688c90e611d0e3a197d90d165222becd24b0d0e1d0abebc33d29255f561a994dcafa7187c39655318dba54c2be8c33d0c5a082440788c702b61cb4345831eaf9f1f7c4628730af9b547c96688c92391508e30f95ce8fa70ab4a1183390d821f4abe3c2132f8d5f2e0fd81beaf930adc1108332aeef46c494b84790aba5ddc983539988f215749cc537b8c564deabe3c65d25955f1604b8034a7734ee429254558c4a5152be1c6950d1a0d5440891bea58f4b1c39657c18d9a010c16d52c7a58e0c7a3bbc6d50de9016e3d2877700b6045abdfc35b2c695ef602592deaf770cfc39957b98d2a148abdbd67d08315ed69639314af6706a4a0a51e78daa479abd8c1a10449555e3699556a5e7189497985b6af5f0dc416a57ad8eba2ce2ba3c6452e8d578e36895e2af570e6442457a9ae5a2c02a6ac8c51186221c41b88ad05ca5352bd3c0c11661578eaf19792af4b46c494257a3adc64a12bd0c0eb01ca08d29ced29727395e7e1ea937e88bf050c074845eaf3b0d5c5204a8f81822a3abcdc0c11679517e368971328be5e4abb0d76116015e665a89405161d5e560ad855924bd48ee19e923aad070d543a35111a26a3dfc12d9110982705a4a48821704993016602835318250bce17983992d055dee3218746aeeb2bcc9e08b4eaee70414b21c13b2c855dbe1d39572aed315acb8d575186b65b9ab9cc6dd2475482e329920aae3b0554b8dc3e30a7d5c66a14867d2751555632b9554ae2b01340258d1eadef187c93f56eb910e16fab68c35b219e18343aa56cf8ca60a6434256c58da6187caad554d8c3e5a74aa69232ad7f2c3c1408af4a8ef1b44a3b9712ad63196c21d5357813a4d5ab4dc43b2cff0f041d6566d853e5be2993c62b0d1a1a1c9939274ac7b156cb1cc6db25454e6636d9398ac43157499e47f385561fca9d2d3a527c9583e241850709d1) (ReplayFast.packedGroup 6 0x45c3d488051b220c143c9ce111cd9022e1ba8e591c121fa46e6810503c638e409e8e5d022e1e9c3c98e2723f63584115808aa3f747ec2e884091cd547ee72c8e090fd2373408281e31c7204f472e81170f4e1f3c113945d1c2e2b447364e598fd2373408281e31c7204f472e81170f52201470982df1c4e385c90a82e506da3962045c08b01c602c272ec1e31c720b244d38e088fd3078c71c87e91c6f0b1c72247e983c61ac434e8e3705b61fa471c8e5d0ffa29d272ece091ac218442ff8e27049608ac52c4e37934e078c65e4d918b5e07840f68e6d1c4e1a041e685dc83c716bc71b81e290c7039c0c647e9a25e39aa1b7c075025107f6134936c83c71fa43e5803b2af6385c0258cc503c6389c0f283731bd604ec1b7825304b635ecaf7886306e655ec70b81e31c4e07940258d91007635840fe92f090c7078c713957b1c2e00ec02587e90f9633140f283731bd604ec1b7825b1af6013c12987a30b6616c49b6809d00e603b401a8d610202533a1b7d1fb1b224d6a0fec5b3044e08aca3f8e0883c739740fe8d7b06de358404487e90f9655ec70b8cc5009636443c7803b0276218c70481e32b8d0dbe2d9945b1c1255ec70b87e90f961e8c72282cb1312089cabb80971b9a04140bc8117027639720fec7e90f9655ec70b8cc50f46013c0fe8e0906de37ac09d927b0082025492e81011c8a0b2c0bf8116a4f755ec70b87e90f9633140fe8e091ac24b2c72241fd809e07f43f4878f0b66010cad881bf28b60af41138d611c8a060ca4a927b02663734af98db0a59708bc4c44cc59cca16cc07580df01ca389c6bd8d6128b633147228e09044e26226c8c3af1b211fa6abd87e89cbb0dbc6f5471584021c54b1d4d918b5e364473247e98fd2396472e83631c4d39763f48e592596039c72e52cb9c2e079496587111cd94b2e3f48e591c2e012c01d85af25961e0c1d796191cd94b2e09d8e5d86ca37aa6c8c3bb25fe39a438a96188fd3385c3f482591b211fa670b87e906e2389c0f28e5d1cca03ac14691fb8b5e198473687110bb139762d78e37a3f639b26c8ce271cda16bc38888188ffb36646c88e170d6216bc34e82f50ffa384c0e68e0905b60b2454047d786ea37aa3cdc0cd0fae1e6a3fec2f51c261ff4172836b1cb13856c098e629c271ac434e82d92bbd1ff66cc813d03ce38240cd82c9039e1f543fe82fe9c231bcc702c5af103137061d7982725fd331604a957693b70af44d3d5a51cd907fe0ff867f0bb9218e83b8e45044e060405842d781b6039c6ba41bb934e06ec16b8cc51b8256944ed8ad11c0a2e5c1a786070c222ca45a981b110c64b2c57b4dc183760d3c66282d71c0a2d4c4318dc11652269cacd4e058d6206ec1a786110655380e027805304f9370630386110b5e47d4aef8274998b269c65ec6b10d3a0b62625d1f505b52f9633292572fa52f0672182e51c3d276e7028e0f05ca2b4470142d7934e1ac434e89db18961dcc5e0907718fa0b5c5f28c8d066a317a625ccc513b631f46468c4b197e0a7c5e09077067a2f92625c9db18fa16bc65e8c4b1812192465b8cc50c4a09fc4d386b10d3a199444c8897103a1df4b0e931503520b5cc164c4b93b6269c358869d05222f0483b8c7d05ae60b45f2ccb7134e1ac434e82d71c29276e4ed8dc11989276e4ed81bb069e269c30386110b5e1dcc3b28bc1197e38d41408c0904ea47d4c0b49db8b5e370466287650ec617620ddc1bb17ca06ec708876b0eda32d46258cc513b2276c38795871b820dac1ba8f6b1cba37a2708c1bb189633142d78e11103237067098cb7134e184435885ff0d3a370270ad30118bd384ebd98cb69c2306ec5f2ccb718963314bd98be49897269c358869d05b2312a6e0c24905ae2f04c088c5e9b2316bc2d981f103b53516b238a56978b21d45f3473384121cca167c171059d2b462d785b303ea076a0ddc1bb134e1ac434e82d916520af44d38e372bae569472b41bb83762b443588c4b178a4e9c5fbca9b190631a419f8a8895372a6c1a2833719c92a6e56d833915352f1662a8bf7068a29ca479cbc519ca23cc6414be5934e2f92625c9a70b5e16cc3b9876503861d8c2ec8be59cc20dacc0b41bb95a206ec52b8be506762bda5f2cb110d624e9c5a941bb8d3a269c35882d7035206ecab287730b5e09fc148829f188a3154627862518965964b0e4ad195a216bc2d9825303be2f946a281cd1c2a0db46ee8d9119b6179c6724d919c26269c70895d51b8205fc6c84dc1934e1a749e68a889a8b16bc5cf4c7d8c221ac49e84be58b5e16cc12981df0ee61d943b185d91c3e39840e6836b17ca5c2c6a04ad1934e1ac42d7869d1a8a2b443b987650ec62f9463e8d410bb20b5c14090771c69351618985af0b66094c0ef81cd1b812b4615785af1a72351456897b507a531f62d78d3917ca21d463e4ad18b5e0cfc5684dc186c238524d3c6b10c220d9c195860706e255ec13a8373305616bc70f8e571c6a380473089a704b2305c60489a3062a0bbc6ec8dc10216497404b95eb14e5567e2d8959eaaf716bc2d9957a945f16bc2d8856707590a862ff86112bd2181c04382a1104e605412449a793b628bc0e689a6b0571c44c154809901231a2c16ccc518be0ce4646582b8b5e08042ef9825079e4c3e357869d095121d662488752a3d3626987817d02e6)) (q (ReplayFast.packedGroup 6 0x35dc6b78e8701d256f473c804d00721e0c3d188250f1236a425780c7299e0524080812a9aef39e402680b5002a3644acf8e8701d257040a195bd1b5200ec6bf4825802a3644acf95bd016a16c44128d791aee3a2c7438d6f2b8203a42078da9072e00ec1de8e79009a35fe3c48783018e1e8c4d394cd1bb135e60f085af0b66390c0f381db1c3d35de6bb80b501c200546c8959f2b7a35e4ad78da89af302d40be8da89aef02d400a8d912b3e57020f1c5af03c523d606388f49ae703a473f4c7f9ba605c46d14c0780aa10fa22cc3bb08b24b7427e44618b5e5f6c2ee86f30cc211825dcc0e701c23552441c04d00963862412c143028238f2388c1e1243e3a2217bc0e91afd0b6601d803d1b1d031e74588831cf102d605a80c705b203bc6c885a305ed0b6605a80c70e2216741b983750d621a7416c8bb92be220946d44bb98b66218e9ee81c0904b395c71a86110bfe09247079499045235bc0c18a58818f1c440638d848e23005406380b50e2220941e48c7f1aea092c6bb85b10c0e1abc308869d094e55fc1b68d7904f2602c6b9825905ca301c6dc8c00904b126c6c14711802a0f2463f85b1072e02d4303860f0c2217fc02780ef10c62ee424d814f0836209404a81f50e2203525dcc0b50d5e1a74253859d27ba00541e485af2fb61dac2ee4863802a1abc2d7869d2b3e19f42ec870f094d1c461b68274816b005470083c918fe092c6cc80b484971c44c1240b5802a031c6b88d8b1bc604f46f9803b0b6238041e4839707d616bc6ef80eb03da36acbed85dd0e1e1d846fb8863077635446d8824b1bb6569415e8ad11bba012c3c1878f0f4602d4007811a8497184435885ff0d3a06a416482db04962eec6dc8bb89b57378c6ef81ed1be603ac6c5813d007616c41e48397009e011430785ff0b6607d40fd8ddd1bb6562c0258e111bee126c20d8095006a040408d87a70f524abcac28def05d2604c6d54e118096377c0758d8b007613c41dd88631b624b7a6f4cde91bb6099c6ee819b020202540768d8b0c221ac434e8dab05de536c6f282dd06561e843e482cb1312045c19d8c569b6316cc11397cb3039365e2d883c9301d276e30e9686819718a419e931a81130224065468182664e5217bc2f7033109462d786812485049e35785b10d3a5b141cb40c7802a094409380c71bf6126c4318e00818f031c303860f1b2e37ea093c251018e0054303860f13b6049c6cbd59f1b6210fa6adcd9702f205dc6ad4d979a9605ec6cb4db1ab3e0114303860f0d5e1ac42d78055236a4d0422084df0229049e09382f7829e3642093c0c70c1e181c093843f01fa0bdc22241278c1e011435285ff0b5e16c402a83bd236a4d041cb841b08ca11a42128199029e049a4edc0c7002a181c30785b106fe276c1de8441072e239c2078d918d5e1a7425349db8c1e00541bf8607248d0dfe2d883c506fd094606380150c0e183c4ed8db11b22025c12884409c130db43aa4deb9d1a39d42618dba9b23005430786af0bfe16c434e8deb2eba0e5c253841b0b4236426f5c0c7002a181c307959f088136e635f92f29b6739dc6dc84b7097636ca6dcce73098636e26e6c147286d36c64ed80c7002a181c3078d990881269e028810b134d3666acf8dfa93b70054357869d13b6567c2538dfb0b1316246c8c0fd198b053c0cc49db802a276c66283bd145e05a46bdc6110d6235861b6832a998b031c65ec6070c1e10fa63fc5af03fd276e00a89db093637ea625c70f0bb1276e6f980df1b16031c00a86070c1e1abc2d785b10d3a37dc09f843f077a46d41cb84af09be558c6d58d5102060224a3e80c890c71abc2d8869d0792608a3fec60708811fa63ae81ba8faf1a94357805100aa13aa3e5c04f28151e4e34194c686df03d40cc430184ba032a0f1c67d0bb1049663f8198816310242e8408b81de066200acd990116005405881250b3a39aa092c1251ac203d4357869d033206ce0a784a8824b022c00a81831c8902c66f5817f1c89022e0f18e3903da07ac7138e131c1100560458e6503c638e409e80151b62040c09281170f4e02c43e78c4a824b078c71b8e388163040c0248e6503c638e409e803b0b5e16c43d087a70f5a4abc1d792ff0766398c1d684af024a0ba45688e16802b022c73281e31c7204f401d80510fd2218c40187a70fae0dbc6bd80470f061f2c0588e090592536408b8dcd020200540d989a71ac208ac71387fd0f260c024d3c5b30b620104be240b1811639943eb803b0fd2078c71c813d06de35ec02387830f1e218c3d380510b6616c402189a7057a045c080800f020a00d46e680971ac202c411397cb1cd90dbe43187a700a2078c71c813d06de382402195f31b9a04144ed811686df218c3d3836f1c4e022c73287d70fd201440f18e39027a00ec16494d9022e373400480152be61e0c02087cb1ac208ac0d9436f80a2078c71c813d1c26382416494d9022e3734080836f2be51f5e07580e90fae389a431c08b1cca1f3c4318c4b81d6037c6628e271af6385c133c1f104ce487a431c03b011639943f481e31c7204f4957804b1c2e078c71c886305be382416488e890c71ac42d7869d18951fa61d783bb07663854734408b83c632f43f48dcd020a078c71c813d1cba045c3d187c1011637ac6c888631c4d36460f187e91b9a041471c813d1cba) (q (ReplayFast.packedGroup 6 0xa2a063d22b283a075a059c1350b9102b611d93ac81570b247f840918ad64d3a02ec6430c4a1b4495188d3021e51dc97b953e802b017400a85a500ba035c6628060802b0054048800f0712183c2ff84152c5639fc06f8d828123017406b8063801e0e24357869d0952053c055405d802a000435786b100ba02446f980df1ae2045403140918002005405680010122005202ec001002a01740598df280bb0054000805d00be035c2d980df01d635c46ef806328b607f46f440b3a25e37ea048c0631ae2037404840ad805207446fd4063808216cc2d887ca80c3003c1c4930e802b005403080e5000237cc07183751c5501860078063002a038c06c8d75084e38a41bc8daf00c210ac71884c3073657b441780ad0f4601946c9406386ea005407180011bbe000403140919bbe018e05a8e00802b018c6b180011aa202446a480dd002902460008d51084e0242031cd4d1a96040c05984c3001e0de403140b3800235446b580c70166161c6b440c7801e0e24357869d036502ce0008d5101ae0662048cd6501d600561ba8d548003038400a80012b9602d46b74001802a03a406b86110d6216cc34e945b00020bdc705809504ce391c70d80910166373c19880c705ba367472d82cb062a2c52059c5b328b6382c6ce8989044e44fa048c0e9000216cc00a945b1c160bdc1338e1b0336013c020809524ba040402e805f01ae1f243e787a7016636d4a6d809105d2396c1b18e3a8167391c4d395cd1b3a0b2c08b409180be035c17794da80c7017403080b28003036c00a8001016a3612000c001225e013c4d38041012a497408080631b7500060278041012a4974080801504ce02d42d9945b00b20174030805f01ae003c01f86a50c0e16a421584271d2639e470f8dd91c1e351c1bc80c7033636a43aa8e6102e206ec39e873f01e2045c3d087a7105a1ee405087cf0736024c0488001036a12fc2ae88570b6a057418b878c81e336a42d9945b1c1e0b2c72b40c784d2035205ac3cd04a102ce428812280c7047c02e8061001e10ac2138deb1cea048c1bc8850802b039c07482d7177238ac04a81d11c5d003e00a80b501e2003c1e48bb8801f02d40ff813b002a003c24d811b00c656540c64063802a003c0ff80b506fe031c4d382d9299a1e9c03180b30f32126c1e398131cea01340a58051027600ec0228e7f076651a49578d8303c26032063c01506fe046405a81ff027600ec078800f0936031c3d38e7f1c5e36ec2bb80491d1a239c73a83b3255e07b4748824b1c7d031e0ff8015001e126c6dd80c700c9046e08c80b503fe04ec01d80f1002a003c24d85b30f821f143d180b32b2a018c1bf89a71cfe36ec2bb804902063a3408d88e7057a39d41d992af03c2070470681e91c5d02ce00a800f03fe02d43d194cd0936049c1f580b300ca064c16c89a71b750b6600a800f0936374a0c9c015001e126c6b44119816a0054007849b02320dfcaca80f1177207fc09d819305b2144c05a8015001e126caca80f1177207fc09d812707d61e8c059811d1aae0af416495a51aa50b6605a8015001e126c08c837f2b2a03c45dc81ff0276049c1f58d6f0166144a0c9c00f02321c540c940b38f1e1e8cb5480b2823304640c9c015001e126c7484119801e16bc6258015001e0f1c2d786610e1e177c0378015001e126c09383eb0232211422b8e7e823317fc00a800f0936049c307841b016a07fc09d80450c0e1e940c9843f012a497408080c70231064e2ff8015001e126c093860f08360f1c02286070b5e46d44739813095e110404a925d020236ec3d895ad016903c600a800f093603c41e385ff024e183c20d82511d2105ae07094cd288235e2078c0f7002a0dfc00783c7008a064c078816b04ef183c3038c06832702d40ff813b002a003c2d9945b05b2064c24d95f1023a1e9c13b84610a0215dc7068e3f1d1a07ac4738e75009a0ecc9574501802a003c1bf849b1cfd118600a83c986fe003c24d8d73016909de00a81ff032602d409d85b328b657c408e87a9100a03dc1bf827700be03a417b8e3b012a099c17f8e1b05ca03541348e5a84ef07fc0c980b5027616cca2d95f1023a1e8c28941ff802a003c24d8da283270054007849b1b46031e00a800f093602d40bf8e5080c70054007849b18fe02d2007c01500c60f242d781ff002a018c1e48d912b3e16bc007936730426092007c0c7016a00546c8959f0b62018c1e48397081e572c1f5957f1b2e181c30881931cf636846b38e3d1c3a38b401d817d03da012c2308e83001e0ecc73984351b0209dc12d8a3c88c32afc6dc8ac2832700546c8959f00c60f2405a85b1072e103cae588150a8a0facabf8d970326209456883bb08c207842808db9171514062d78a151a2e286469885010f121bcc9f387e90bb12b466b2817d1b3920962bc95b702fa35920c9c1931b7229320c9c0151b2216c403183c92afe2952063cad100c7031c031805f03c2209400a8d912b3e02d42d995c11b5235fcad881bf057a089c72b817f1b1e064c6b74d8f904a031c6bf85b328b655ecadf4d7faaf63a22063c0c71d15003e00a8d912b3e02d440a95b70f0605f43c780b3001e1fb26bcc1732c6d35deabd8882818f02d40a180151b22567c2d785b11d0e570407480c7077a46d41cb84af07d61162063c0b5028600546c8959f2b82) (ReplayFast.packedGroup 6 0x26c419e940513c107f608b87e9079225443688045118620dc37a86f709e20bd425486b32f8207f202cc3c90d721fcc3f486d10e7601d4039804500ee01e49a588c3106e1bd427884a908ee01649db47f3808a120c28184a88f931f243b781168fd30114242854109551f2608b87c9024647344b947cf890a150429e47c980ee01e42f1894b127e19dc1ea851b0f8a0f244a8873b00ea01cc03b80790c864dfc3e48a092dc60164b8947c9822e01141e4867712a21f143e484f10d76120c25486cd0f9e5c4ca3b924f03691f3e02283c9022e19dc4a887c50f9213c424184a90d3201d400f855502524a6a3e4c6430c4e1aec368804128be5e4ca99855d116e22c4425877d0cc64d2c1f88a090a063c9a3e2c767022d1cf6321979e8cef045c02080450e7a19dc4fc473d822e1cf438ac71513e51cf608b8041008a19dc35d85ab07921b442e584f10a061cf445797928e7b27ac1e4871b2362211c8e689ed032611e495587450f160bb44e245cb8d76011425285410a9a27b44fd93e70c4a48cc4f588c50906221c254920d0ac61a644fa97ab09c9045e2e5811712a224fc1e489c501822774a0289ad0e7a27ec31286bb2466230c41b96068e7b254408b85cb138a0f2406089dd280a26b417c893f0d7610dc0ae876528ee27da227c4a905ef12142a942bf85f20aac1664117857e0f2439d92bf022e1dc215fc2bf12a224fc1e482f712e6272c06089e1280a57ec4d842f780ea011403c8485086e113c17b86cd09525cb428c42f7886e16d422784850e7a24fc4a886bb05ee26044df890513ae06d43f942f787921b449f2878f11861a6424e883705ee479c37b89c705f226ba227c93f12a20f2436882bf0e7a113c3e787c50f9249f23e7c3c90d9a1e3c3e5c9d7018250144f447c98f8a1f249f28981036a29ec4df47c9918a535497b896b189226a23e2ca2d12f226e43d2c1b12829113e35d88d12dc620dc8f387a512e627f4241844e8f4b5b8c2428437089e260239ec2bf127e254435d83c90da201145058485086e28749a588c3106e1bd427884a90d9a26ccbc089cc857f0afc49c42f780ea007c39e42bf857e0d3c3e742bf8f4a01dc03c82bf05ee178c3b2895885ef1f141e4893f12a215643e487a50d761b443f49771273a218445788d525821f2c8f382f68fd30f244a886d1127e11dc23c82f7089e4b043e5c7cb1731113e46988d125ee20dc22747cf8f8a0f2449f89510ab21e94368874511a6234446792f7106e49b4bb88477089f1aec0228c490dea13c425486cd0d9226fa17bc3c92852277c06089c6857f1f141e4893f12a215643e485cb00e601dc03c82f70bc611d446d88fd015e0afc2ac86bb0da2010401b8043258223444678f231dda3adc41b926d0892113c90781b1035a543437a42bf879224fc4a885590f920bdc03b80790bc61aec36885ab00ea2e64a148519140a501434b84f506220afc4dd42f78f8a1e941e4893f12a21aec368804505ee1a8435982b1095213c437a88b725ee31243b289be85ef087428d82f68f971d9451647c58f4a0f2449f89510ab21f243e292bf12191f163e2897c8f93189c321844d11125c4a3e2c11714611e9649f83c90ab24f4c0aa862712a21b4435d89030a361e943dcc9230f4f030448e47a5869e1ca42e5821d06661a842a985c88f331a34951478f8da2011435c93e5118622f441b92970dea479c27884a908ee1214241977113f91e36226954a8e7b0eac9c147338ab25c4a2e5c3c90e76010402285cb19d21dc2093c555269e049a38ac041008a19de2a58f488ceb167c20b45c980ea011403c85c88b9701d4020804500f21b242a884a50956105c24194a68b931294a8784aa886f121402286c9086d16d603a804500f212948e785188b5316ac975451383623b921e4c3c912c1118611690e287931d6c4a8875f0792120c497893909ea1d643ae895912961ae4b929234879301141e4875f0eb60ef449c84a90d6e1b2449f89590c4a48cc461883708c224bc280c4f50daa5e4a230c075003e15b49b443c98eb61d7c03a807907910ef603a804500f21a641de445789ea1b5437c44378a8e12aa1e4c8a50a310ef635386ed0a3212a21bfc44d10f50de684b82cb21590d8e35984aa862f1a6435384aa85ef007c00e816706650b66ac1852285af3ee4b56906684db01d4039807700f2589a135cead1f6205cc7d0426982823f82133c6ed28f10946117896884971894316897683ff1ae4aae41fd939626c417c8a10836b275c4df82f9146906ce31687328337280c2ae8a0c832727ac2ae89ec82bb27c42ac89ec824f27044d985591361048e148967a8237011408cc5030949045e10986392bd1016e029804f0c2e182c13e4059ac4e015e49a855d125d002602589a5204a002402b863300b5015e4d280570236414c0259025022e002408c92232036016476083f112e208ac815867720b9046e00481190cea417208cc04b204a016c4d241178012012c812811713490166004804b204a269402c81178c6a016e82e81f50786172c2ee4059808e52647a54057a09a00361de94a48013011c7a5811701a2045c03e804b204a26940ee85cb20b9001e02b800d0016002400380590596060c02d9534822f26946df80471e96045c6de8437013d045e0238f4b009640944d28dbf1b7a09b413540f184b6)))) (q (q (ReplayFast.packedGroup 6 0x1dc208dc0cb0cc200dc394873b02361b143b8411b808a010420b8447006e032c30f85c9031e0bec0658661112e22543be91b1276a048a01bc041008a049c2528675008a049c25284f1006e046c3f487f30316201c06589f928be27ca093c11b0fd21fcc01b80cb0c3e190c2a588ef13da27ac0c988590db64a940ad834513ba21144d6411b806e1b1408d854b093a27e42e589f28237473436286cd006e032c0208043008a129408d84f1024e062c0cd89f9137a5cec8e4957112fd066ea2f8714831701040228f490325049e06588c3117a20dc8d881270da25e4c0cd9712824f032c3218a07260e284201bc0cb006e049c35b9234824f00dc06586430fd2049cbcf92350d7e2832093c7f3008a4d2c35c86c1140e26bc09396e8806f032c45e91b1006e1adc34386c10fe61fa4926825706aa0a0c4ef8845135d00de01b88bd2362062c3f987e904ae4a144e3828381964a14321880484af032c321801d13225e7c4c9418b917a46c4462884b25ee032c30f86430e36007436686c5130a26dc4de94a32b02199433183ed04ae5bc201bc57108e2062c8e688c3106e231442580cb0c3e190c00e80371326284446c83ef0da212bc33286630dea1bdc1418285089605143c4418b88e2062c45e91b1118620dc00e9285132e581c4cd418b8196190cbcf818b0d3e1a644628887138e140c906856309ca0e6442489d0831722f48d880cb0c8600743f9818a87df22f48d880cb0c8600741f74471917a46c40658643003a0114362818f03171fa40c583ef932627f49428804831722f48d880cb0c860074bcf810f93224a144e340cb821e062c4dd86c101964d2c45e91b107dd112636d884687df00744cc928513a5062e00e810f1332192c06586cd03161fcc3f48a052f3e283a0c5c10f03162e8436680cb0f1e286a0c5c6cd057a007408789990c96236c065862b008200dc0108043008a01dc0c781d713a62814942979f119e2354507877d0efe12143f484a9143623f4278855b0afa1cc497d817f0302062c0c4834708923a9496f8ea6824f1acc97a410f821e214400e8127130a259c3d28996824f2144087812712ee25a43e29315117a46c4942896a824f043c09389b7239222f48d89285139d049e03a807300ee01e4a3a82050c96032c38d807500e601dc03c931524de231497b8127015e0fbc2dd88e4824f4c5445e91b1250a23143ef80cb040a18ac11b81b11351043e428801d108a043c0938966821f214406588450c56192c087897713c6081419e8470821f211408786bf2622224c1a388ec91271afc9889315117a46c494289c290a30104021889a898b007402286d10db6266c0c789908197007402080430196131442896cb131e26b44b7892906aa224a494c9f30c4a00744c780410086573c449c89313b9248e326904090a3131406589f7137625f431d8a230c4a214400e899906ae274a428c01d1332573c4f28825842e57a2262c0cb021e13123a1c20d2fe1043e020804311360b54087896a898b032c02189d305aa043e18588248197007408780cb1332288c35f9311108a2792238c3550e85032e00e88450196049e4cb898b130e1afc26240cb8082011467489f301962772087c62d003a049c36e810f133226ec1ab864b0d825c8a087c76b003a2144238810f23920aac17c8343118622f43f891b1059a4a140d8899688e301040228ce913f1049e4e996cb1251043e316873b003a01d4039807700f226144de89ad0c9611c40939475021d11c62a5847090a31ae436089bc908f156c3a04845808620be36691da904b1b340208043104a03048ed896d11362792412c04100862e8444d897e902b0aac2d44681a54615369229234898b1b7491d43c98c86199217bc2e71d7104ae02193208247288cb1c8a0280b31534403401d803a24fa00fc0490d01007600e93b5003e256202bc6bf2695007e3b18058803b007402b8059117a46c448e83c90dba007c2aa87410c861dac4a5401f80b222f48d88045031e247426283c900ea007c095881507921b7402c88bd236221c43a082e70c86252c2ea905c80af1db402c401d80b201140c786c5123a007497a87e908ee0f2436e88bd00ae4e7449a405780ae0f2200ec3c9123a1b74091822700b201140c788bd2362007c00e84c50b5e0bdc4a586430e8215543b08485086e4d3c1f1863d0a7e223c10e8164898b0f242628815905a24ba3b0c82513fe15644fe44c587924b044a242f7923a048c02280590d8a010467484c509e21294254876105ed13161e486dd117a46c440a84c50e8220b62ad8938902b0164022818f125d131602c865320820e6498481c70dce16bc1e486dd1186213c40a8825098a11e449a48258ab61574505481587921b7402c88c3109e1fdc21b88ab05520bc41a9873f098a1a244ac892328de501448b48058db61d04983855b139647344e64123824624323e5d7d911891f2636696e88f8b0d1447047a78c86187c4154677868223fa08bc33b11fd016602c86cd0f9219dc0208043022e1e9c52189e30a2626aa3d3c9510f4e0f2208bc21d00b21a8408b83590666473400f801d02cd01663e2895100b21f2c4df86bd0f8a01644a887cb022e1fa450987f314120f242ae81b528ee1dbc51847cb8f960f220fec9e90182275a02cc1170fd21f244a886770d7201640fe91c92886) (ReplayFast.packedGroup 6 0x46a095c139026e456a065c01d0d521acc277973f006901e65c68b3306a62d1a03ac6cd056a0b72039c80f259a218446485270bd21cc202cc21d04e90116123824d008706840e0403786ce4ef2010c2e729e1007602c801d05521f2200ec0cb00421afc01b801d008a27644c3804300ea25aa021c1930085011602280cb00f20cf4039407980e6011402180cb067e064c47040778bfa18341274073808a00840659315117a47a403988c3106e010c17a86bf2b6501ce039801d133612b44ea4045808a032c9da8020808b01640fe89c300e6279c36b804305ea032c01086bf0b561c643668045118620dc453847714de1bea021c05900860b5203ac75d2e8e274a039c12b00b100860fe802113c5010635c92588043016401b801d00ea01cc0208021008601dc03c8251049628acb3d81d7139e0b5444d827f06a20bd4185960b14465a04322818b1441092e4bb824b01960cf412889cf291212b2128c01d1225092e12580ca83fb211402c41b5840a0cecb3987810959066e7ba913d04be440a0c9c04100860dc4123412385024ce202cc03704da0074489812300b209fc140967b1219048e091894a80b3048c4a5875b0196187c0c98917003a066c489861f069e1b04ae7864506b6270c17c805883370d3c00e899b2b9e0d6c4f341938ebe064c37283bc832750342aa96e72c6a032c3ad89170d821c64091894b123a24bc49a9803055611e4ba740cb819625620c5c6e104c1057623c8526824f4dacbc041238ed600dc091875d146d048e0208043113600dc091875d1306032c01b8a39068601d4039804300ee01e44ec831105f2439c0d88a2a824700dc3ae89c082371b0ca0c40cb8eb2032a087c6d50d2d032e01b8a290ec628dc35d87651466187400e89a30c8a01dc03c85e30196270408789832cf609fc1b88665022f226440e85b9015702ac8a882cb1fc9043e00e8073008601dc113828103620a9c87240cb806e28a43b18a370d761d94519861d003a268c3228043021e0b544c182f513b20a0402cc6d72a5d00de01b81230ec6046c08b89bd0c7257a410b89e700b20cdc47f405980b200dc0918763023618e4af4821713ce0d5451280cb17421874b3d827f022e26f432588a32a062032091c11b006e049c02c80cb024600dc08d82810ec62e82091c037022e046c09187631379048e08d80370246049e3b1897e8247032c01b811b024601cc00e8077054e010c0d887630cee437a091c7631449046e08b80cb00b2007403a80730082010c03b86f302460c4408d82a7024e288c4bb89b705020be489390dd045e3bd2093c0cb00b21aec093815d050257e44b4415d80ee01d437983110082010c4dd897d03620be4873822d1dc5049e0658059250a234441b83570da2545c4dd82f926c9046e09180c100b20d5c08b80370c7259ecaf4827f042e046ca8b89e2824700dc3dc81230c722092091c0590c96045c3688077019601e437985e3024601cc00e82a7024e273c02080430d761874872952f1e0644e41628250824f032c4e941238196274c13f967b00b20a044b5411b8da2032c02c89e51376048c19b88fc822f032c02c864b0086043c42282d505ea045c368811b13a6273c4b586bb0c3a0a04a97411b819601641ab80c113ca25b4b8289e2822f2114087812b00b2192c4bf89d513ce045cb994037806e2562065c76b0eca00dc093811b137e032c0ae81b1144d057601b8765024e046c03a804300ee0c440da90e6824f00dc3b280cb00861dac51a8127137e1b348ed81fc824f00dc15e890482470ab4a45411b80b2032c102864b006e21144eb88d713d1032e01b804100861d9444d898080b3032c02c410f80865ebcb3d40cb8d9a007402191db130e262c060812b1335016600e8037133e01643b2899880b300744c28037133e265c38d807500e601dc03c86430c3a01640d889670c72238c065801d00e601e403b807511c618e421b8993132e16aca4b95e9131e080c10b85fb1315032e00e83372bd2085c4c54059898a198401b801d133e01cc0208043008a01e40659497131e01647528fc507e23f1c7e4859908e9016600e9497131e10dc4c989970d8616ac02282c7058654444cd818f00b2264434b8994819700dc00e899f0cc2010c03b80790ec6178c87a40ab858a02aa02ec3550e8500de00e810f024622f48d88037131e4a144e24037824622f48d88037003a017408d899480bb01742a28127024622f48d880cb003a13144c985592545049e09188bd2362032cb1e9285138e01742a28123117a46c40658045031e272c39989d48247032c30f9235276a1ae43608a25136e23dc986950513c5043e01b80cb0cc21ca439d87710246032c32181272c7a0074022818f021d049e226861f003a234c467884b0efa199c02b827f2cf6265c1408976824700dc02281231712063c09388cf0efa4ed450b4127806e27fc36d80cb105a4a8a091c037003a265406586b9246a22f48d8811ba50a273202ec03701961984394873b0ee2017402284a509e200dc06586c5031e12ac2428761023658e44ff837f13f9046e46a924f0efe53ec505405d806e011408d89f100ba1b140c784ab13d61acc24289ed257a1b04b7489ac80bb00dc08d80cb0b9227e435b86cd135a27cc02e85b502b9046e01b80cb0cc21ca439d8045023615549a78761031e)) (q (ReplayFast.packedGroup 6 0x1ef631187590ece525c6998cf7089a0f5405789d12d42311441e883910864a7c41b92970f7a055437c8525030b15d40c24805938e1c7443f82bd0eb216ac0d894970eca201467e8ad917420f541a080af104a314c1ac95752a76070c77248058dae0be40d882ab0f02201456a49c78eb232dc43f87590c521d9c65a949719321d9454883d5197e02bc2268c4910fb21f41fa487f8eb22bda3facc4910fe1fd40c58cae8fc7272c3ac85470eca1d8c24297e3292e54e4301853d2a161f8c5678a6715b257ec54847e395ee0d04b4a8cf719fa0d044e38cfb19320be43f149d1840a5a324e7c7590ec62ea24e6c3592451272e4e583eb0eb21214bf187650a8e54e4301861b0a7a542c59487630eb2501415886cb06ce0dac16d81a9139a299c56c8acf14e62b5432282812cb25e1a4e6cb1115ee02bc77f82811749272e3ac8b630eb2102c59449c7868202bc2a38f10872318dc31c83910ba21cdc8ba43918e6e3c4200dc01b0721271604193ce938707ec10082da93831884226880a937f18aca9293508a9b1534b1e49bda73a22f22d4c2ad0b5126eebc684a69373191c3218c46901320241a9835717d526de08195dc88f703e411e961508f513f609c83b5097a13f24d9c33129c21ac415c8906936315fc0b996a08cef0ce433b49af828a07b4bcb45ed8be217b4b7f49ad863a15649cd49ab8ab20c743a2874710c250d23cdc1e50f3526961f191cf0ace44bcafe487186aa5112347c21d06b209e218ec55911aa1d142ac88d52ef61a3c18e942c8d1f2354463855928650c7618e89a50eca23542ac874510e21b6c347431d8eca156446a831d10e232ea4d2c76513490c86157815b064126962ac88d52876231c4d242d982b60b624d4cf19045e43da16cc8d5101e0c6c34a82d8934f1a5418d49a58e8a1d1c43886870bca48cc660468f9196329218ec6472fbd0b6616c831d0d1e5f9a37dc15b0df5268e1ea955f2695267e36484a8933718ac1a397cf238126661409652932f1c749c849958c3e513cb1e498b8c56262a4c9c647260d264604b8164931f0ae449c498b807200fca1f49898d2a0c7a090c13705ce04843da92148167039c059401d803a3c72221c01d0885261e00e9632920f00744834985803a5b0a45fc01d117d260e00e92c2875300741d44981803a49aa3e8c01d0fa11ede00e87b692ff00747114821803a208227fc01d09fd25f600e8f6a92f30074a834977803a4ec24b9c01d275d25c600e94ee92df0074a40496d803a4d0a4b5c01d26a525a600e934492cf00749994965803a4d1a4b0c01d2471256600e92e692a30074969494b803a46aa249c01d0925251600e92da927f00748d64939803a4a0249ac01d24d10f6e00e83da925f00749444929803a497245dc01d11750c3e00e830e806b007401a4087803a021a48ec7270e4a05a248bc22d04523ba2489c24d0432085c0b2490d980a0d5c1aa8c88915f1abcbc4800e8f1f5e043c788ae920b189435d93b529aa49fa47fc7232dd923f600e86ad05720adc10b890691ef09eca55469f8d5e1a9c355869f2e5523be00e83cb259d048609b812088bf0eec22f48ed8c525e3a412c64510490e6e0a7839a8167041c05948e58d663d9a471c03d2f792386360946e900b1b0ca3847ef8d7e20123f4c6510fdd185630a87e88443028c11048db8e4e4aea46cc1470331228e36090289137192cbe148938d725532262c1050989001e117800684cf15a4133448d891a5ffa42cc56b257121461ae97c68e870d743a148478d9a4f323e3c6cd0f8d0b7636682dc8b6b120c2da400980920022422c6cd2b4520c614f961a905b1b3456446938e3e1a4a412c6232a55207e30e962c8e1b1c6438648079d42484a402c71927d11fce38e940e8fdf0f64b6947e98c0a4dd23f1c6bd2d111f2632087e28f8b1b34b1447b98dde55523cec6bb2a651e4e36096cc8f1f1af4a9447818d7654423bdc6bd2bf11d8601f957c8e87084c9644715868e0d0c54446fb867e4c4a33bc77d238a0ab4a7e85eb063116eebd2934a8b6f013c02a843d12ca16ec2b78055009e0f8c21f86510c7e172c49d8933129a58f446992f7109654844958415071216dc4ae86770d6e5b6a33bc3e3009e01542e5843f0c7e19444a6963d11a6212ca90892b082a0e2497b84db128516de30f89430d7e16da2ddc965009e01542e5843d0aaa473c33b892b126e1c542dd895d264e1bea38ac93712561b4437d91af12b91bee92792c10e82252431f86978dde5a9233bc4830b6a0f6402a804f087e195c2e58415071248244b2843d0aaa250c4a6894912aa4c7ca514675ae264c74a5145fb8906141c16145cb8bfa180c21f40f183ca1fbc07845c9818224822ddc76312a916d602a80510a0e1ba4275442f88ca4d5421e842f2975088600e8221103d149e085954926d910c621c84310c3113160bc95dc85b71b3416d4149829204a409684e129d50c3600e830c87374a5428c40138f3a20c406480130735036601c80d90ef511c604b852f02cd10de24186e925f10fbe39382b1285d0ef603f807d0bc10dfe36886d91a450b0e36284a6850b0f2c3c94283876e464a136c25d04b6445a130cf711ed209647c2425789124802128c44d26a2155c94b88692ef9092e148977e83fb188c10282810465064e00e86ad25a64a720c5c2ab05f2) (q (ReplayFast.packedGroup 6 0x3022070c0e501c203a477d40e59da603948534c85828204d47c94c7f809e03b4043466ba8d63d5c7b646698cd617943344c618c3e1ae4630866a97cb187c35c8be498c3495c3964c479f9a097c7994c0f85660ad44bf83a9070d301e98a86bf28d930160f6813d29be0c125eec0dd1eb12b3e0ed91f505b92ab609d818c90670c2c3b847ad81e6289a3d0c25904ba3cc2309c9c50251134e07c847488b7137c097412186ee0d743b84107820e0482118c6332a11040e3098231020637fc6fa8dfd159e1c942b887211b1a134c6d6849b1bda0edc2a983eb0e462274af687b31be220cc02a83c113521c8c39085070a121dc4330894508b603ac6f04613820608c42b887251bfe1c8c30944d38462040c6ff87250ae21c8c2698613895e26a2269c231020637fc6fa8dfd159e1c942b88721093637b42a983eb0e4657b46f884d31351040e39287230e4215c45ee813b180a15d42bb86131cfa154c24d83eb1cce24746e88171020a5334a5b87a11ce21eb455e81031b6e134c556855915692af62ad8557157930165ee8e8501d21c943938c0502d2375a602c13b02e25904a664bdd9b4e15dc6cf4bb982961462309c5771d01145e1b0837685ff0f0c21d423184621c94355869b0e4215c41ba836d06e62ee472a8e8f0aa62474ab182fe8463184c2b88bb9046252d43878e9484631c8c30486010e42145c1e782310ee10bfe6b68e331c82375c6d38e5f045a0b1c09e82fe8c27184c35586a3028e053c27446138c2618245ee4bb98e4a1c8c35586a30c2618244f48bb909d2053c5eec4410ae2022a5dcc571028e022c309860908812b5639187250add2b462ff860f08312b3e6ff85731bf11ed632f836083cf079c3da81e522111ed689481e783ce07b488147a9858e0b2c87445838b06101c4e242ff82f25a6418a87a910360d22010c13305ce00843da82fe95930ae44724ab7965a0d5c57f4a91889a2d7a544ca53015e2bca507ca0f164529ce6568ba117ba30c2454c26b030222a2537c6ef09d528e6bbd97132ff90bc617c81cd05e128de32b8727065625bc35496a4946b02bca1f498f86b24e9c46d9575131d28ce0bc817b1d4509ae76b826a8f37096c3cd4a318ab22ab2516c393006928ae0e688929453187c0ff4a27878a11d2512c0db1ef5288e51e835114812886320955683271ac40c94a1da3d246c415783532a61235e104833d11ad286ea0092849433120c28284a8942f06840de413f827e050c0a28fae942b1824309843e9427027405182788f2300ec3c8416b872e0fac0b54103820656b2508c7192de5283e59c82f91741275e0409744857700ac15d41db834e076a1c2c38513ae0eb2506c15b1699282e6a28b5294132abc2ae8ab6940f1b7436c86db193d28161a883551931280e5259755168d26a64f489a9171927fe1ec8657087d0aee01482ba93fb014c0fa808685b3056c19b963105b127ee41f926d0efe22124f5c1a30385245e48b89ea93f3060c0c08fba912b3fdc8b38f19030622524fac0f326da0d640b449a9adea2dd2384c70908c31184114822f1e0111862308eea912b3fdc8b390f7135227d20dac28103691ef63de8ed9216e060c7d947bd912a05fc3de49f79e263fbc0be90be93eb0b2c52c49f380fe021415349f18dd2583a4f6cb3906ae2c2a4f5d0ef04563c324f4c9e91702155c5b949e98ab615645b249e78c0a17f470149e596260d5c57c49e393c6336465a83511879278e4f18c0f06ae321a4f1c35506a62ffa4f0c9dd1655277e1a98b1093bb0d541a88b3e838b55e40e2829504e927660c3857c85e31b7417849d590c21eec4ea49ad82b626b24ebc03100660aea4eac0af0c5e4eea4e9cc61055632124c4d1c524da056c9eb85230bf226224e8c6cd05621c024e5c5e90d1214824d8c6c106725ce244ad7eb1fcd22161ea8621089a26c42924843856606fa259c6d5110a20dca1085bf09661bd2087c7670eb2525c5b187650eb2043c5d247e38c925b72087c7590fc61d8c421810f280a0ac4b088ba9171a22544e3c037108d225631083d50e3a11341288b110c8a2bdc14082050cce2dcc44a96e50e062e7a087c10f0eb22ca2433c6bb103a20dc2dc86f703520bd416d48438eb21f8c5c04805842e47723faccbf1932113465a47bd9f66060475746f985f21b5c37c478183063b52313c621089a19aa087c763057a1f8c3ac87bd0c72043c6908d3d196e1af417c949719ee1d9c0dc8d330eca273416f8d3b188a0944b348d0924f234e2087c7bd057a1b0c08794970c4e1d945d046278eb218e467e89cd18a606e40d487671712189c66187e31a52085c226864510ce350c3c0883f10965a8433380a904fe47723c0c2df171233f442f935124f23452087c7bd0eb2043c3c08765197d1e060dc81a90eb21b0c31c861d0b72207444c8767292e32d44e68c99181211343228662821f1ef408781a90373498c31c82170371043e36b82f90f021ef43fa82f905561b0c31c8217057a043c93181b9a92e59741b591de821f0b7c2d587590ece525c3b28cfb1a6a043c0dc8d1124f235023fac6d705f21fd40d487e30eb21d9440247f58fc61d6441892631a4e09fc148952d18691ef63f1875910fe1ef46908d29157a0d043fa48058f02349a3dec87f0eb2271c4028d3d05f21b5c35e8759159e0d043de87651a75) (ReplayFast.packedGroup 6 0x22a41358a331d863e6a0fbc669144a0dc41b58c89100218ec512816b0b2a1d6c556849b03ee01440a58d4311de5eda0fbc66910024d3c0b585950eb62ab4512836b14520a442d18495093a227c0fb9571040605a413f88a914821fb451e87c9149d07dea5081f6913f2894148816b0b2a0dc48f994a11002198465a85a3092a12740fb837906d60dc46948b1283ef1c8c0fb874b113d20063348a2506d60dc44008c89a4421aa4a06480182d616543ac85530cc21d6c4008669144a0a4413d8495191201dcb3e853f26da1102645d6651e2a05f47f84c89a94205ac2ca87590aa6289424a849d0e4607dc3a583e3047128a610b93bd219e1aa4a4d8c88944b168c0b585950eb62ab43ac86690cc232d424a849d0e4613c46bc82471ad606a4512874f06b61ad467b82b5191618ec9a7970d197e22a45144cbf99f6505483590c11f7a05e452a4c8b8cc205ac2ca86690eb6168c512874f093d28966b58d6d06ee054482c851894470cdc1a28c8a8cd305ac24d8595092a127439187510eb225e41b88a230cd20b54709889f87b208e2334c63b052209fc3ac875b0e9a155439184f103ee59f420c844719f619a444f8a2492f305ac2ca875b155a1d643a68753092a12743918d791ada091c35a8bcf19ee0ad41bb94b500e24cac511863b12f132d638794ca955b0214a644a238b2a24a62b5855291ef003c6cd8d9502821d823f6ca2314851a9eb73855288f7431c6f187ed1b1510766c48d4f1aa10c5e2d8860f197d05ae3af841d02d6198423d86990d4e1bac18b89bb2b3246d469196b107b258aa23dc6610eb61c8c32d841d115e05ac2d1940d06ce0d6c1b58cdd29d223dc1ec863b269e4ca482c816908f6146416a80810bc635cc4948d35155a32d451f492985aa0de451f48f784f623dcbc580be883b05ac32d87230cc222bc3ad827b12520f6431d94b920b2107430c85190726086410a808100da178c01a95532d0246d404f92b692531d6c13d816b0cc223dc24f86990d4e1d3c3758317137646d469196b10c060f9491480d4893f23dc13d865b281a4f141b582471ada388482c84970882146406a8081005a178c38544978cb653d4b58416b8cc21d6c0b588af0ea6168c32d872329d2125c1ec863b0c3208ec1bb815108a624a421f449784f623dc05f83e52c2a10fc12191f708a505ae3ad856b0e9a168c32d87230cc236141ec863b1ac610741e58497093e0e4c28c88af198201b40a892770d6a18640b4821912fe355c86c8a53147e290417c816a956306a4514ca291562505456b4d858ad61d642aa85a309e236066b4887a84db09b4130487b9b0221ea6c1c8e719793606522844d149521ee5248a4b148a21ec52a45a38b461d6c1cd4d4d9fae05e483c4acd812e095a565c141244d2afe01581c0849f17fc308824e95673b6c0bd90649563353436a86d3156528a655f8acd156228a45654d7f8476090c30c4d798bfe1844126406780ce02fa6bacfe902e2421a6b9d0d9230605fc8014d71a44207026b6c60327c535ae2fe96fa9ad335ac6b48fb89ad759bc0c0817f1d6535a69b78edc990b43047de81831dc104ce642813282d73c24840816b1fc934a68628d292025355e6ab8fbd1dc205dc8354d67a95a105a6b2c98d0cba5c826b1c63b0835355e99690029aab06840e14d4d8c3a1aeca9b97929a9740b48a482ef2209163e122858e870b1c8c1c28d23256e52aa6a4cae306722bd26a3c035125e0e1a6a1c14b0a32021493881c086f30de47d58faf058a3ec23f6c13d0fd9042630f8623021114560a085149a8300ec01f80391d6133de0e0949b19ed20062cf88f681c3038440042838506466c1d891949a7b0ecc1db904a9a7707b40f48fbe826704cc7c881371f5d007e0f6801e99830f3c2f1912d0102114a65fc3ad2d6132de6609129198232fa64cc6612bb5318602580492011038607380e09003038407580e31db50f0621e83c11a451f0e04e844088a70f04977438f87b210fa141c3b30505045e67d861d031a045c334418d964a2b7c5938b15067a318208ec45d031a1f043e187a31002047465b838f08a63e647ef8fe91fe63f1c162954088a7114c1db8c98871f06343e192b1071e011c79d4d3995be2c9c58a833d218134d607380db1ee922be34e88ae9a6334c48a9904305d24452698cd31205e0b9480f4d3185ce0bbc8834d2985ce0bbc84d4cfb972a2e4c96a8b8e944b2c145c58b330bce2e1244fd2ed113d0d8e350836292530f2c67d444b82a20c440428cfa8597114c2258b5880bf0454494402180be03a406d8a251ef23e0c7b18f471e7e0b2c0104d2793e6275c28c4aad955a1f043d18065299a401a08ec065023932ee0248cba834f069c01a4d238cb6110421e83e1075919ae073866a944b03a45124d1597ba19aa64ccb8916ce1b545c4879d1705047664c811c990b04ec6424d1183d207b484b4bdd81d62f7267dd6350a3133060f481ed198243aa65fccc1197d27ae4f581c319ef16cc35a4cc185be079a65fc1eb21c9036606c879729190e06006838129d932ee02580471e8507deaef81f7293907c602981f1010d326664c9015059640b21bcc379058e0b2484c4cb79fca07ac7e54cb581563f2a64cc2c70592405a090c1212bdd322603b8754990f00ecadd4269827e09a2099c13d027604cc80540e593be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121429f45838f92436224ac00d070610fa221c2b70069100e0bf8ffc878306940eb4385964e2b7c19e8b1486f30f648f5405f809e53a404a805e862f05dc0bc8f1085773ea40c18ed084db18ec12642658cd6345212fd14104be03747c4426181ba1e6a12fc801228106360ba81711fe10476038806d0a31045e1e5847480eb09b4130825f2275008633080750eb61d7c13d85a300420f2c23a851902a204749a781170e9605a208bc11d0eb61d7c01083cb0a32054433085a3155a01d43a58117069e0634a4c826b089621d20c6c75b0ebe00845569027022e0d741a7866100ea1d6c3af85a3023a00841e5851902a21d2c13d8aad08960634b4081d7005647e41358874831b01d43ad80210ebe0f2c28c8151155a198413d844b022e1d3c1a785a3023a1d2c32d8385119a12748fc8d6910e9045e33080750eb61d7c2d1811d00420f2c28c81510e96111c3ac865b09e226343aa837729961aa413f9221022e33ea08ec75b0ebe00841e5851902a2198413d847507b2168c55680750ad61d4c08e816906ee0a9c63e96c9274e160c2018362823b008421287530eb61d7c1e5851902a2198413d84470b462ab43ac807509e20ddc13f82a72ace33045358cfb0896045e0c686c3022d008632d86610042047415d816924ca09941ad83d9131a5a6a15dc75f0eb609ec32d84e307c64db421d93c50dd659fc918967884cb1d7c3ad827b0eb205a42a9835b115e263491883c0823b01d4010889f0b461d7c3ad8aad04f6196c391866106f20f64994843b088605443a5826506ba1d3c06a811d08960aea132c75f0eb609ec55680210cb60de41ec843b0886054482c93290b4601d444f866104d61d64391898d06ee0c5c15388ef04c90f1e242971a86f31d7c3ac80750212168c010889f04d61d6c45440218b461d7c3ad827b0eb2196c03a87230cc215ac3a6802102be05a41bc83d9023a1ac419486190c36330438888a886f309ec0af855509e210b46c0411d823a127424a849b15a21ad208ec8af1acd00863af875b0cc2330433080750ebe1d6c13d8aad0b460f1c0a8875306ee0a9c94f814b026215ac3ac865b0e4613c443d849b0aa60fac2259253125210d44738379004204743e1826a92530f6432d892890f7198403a875f0eb609ec55685a3078e05443a98377054e4a7c0a581310ad61d6432d872309e222bc43d83eb07b2112c9298981086a25e49d683fd06f200846b9811c86f30de469c497992f2106a4c0c65b0e4610fca4c826512f309ac477487b84f61554278887a8f874eb4a7143c78eb61d7c28c83c704f62ab4221856b0b461d6432d807509e21f0c2a983d9125310fca4c826b083223be30d88a994a6292c52381ff14a91f0e3e1855510f70314135887a8f870f64b5b8416892f5814991816712721f0a1c2c44b07090f0632d87230782027c06a8603005a4164b3f849690eb290c51d8a3f10ea29323f6c8a90fda3aa40c08fd29153429476981831f59227ea4c865b08824ca4a12484389224992400d05122ae446c7c4816b826e05aa3f6c17d02fe3bda16bc2b129a5029e05382d68f93400c0be8f2a8f272ab432a474b86b648c469383768e23322c64246a7a11e3fc40bb8f148cd32a1c53b833d14b1127e570828115f5112e225922087b70f6c5168d468897210c16a425f84be4402216c52f0aa5017e35886af00bd07de10a88ba834705e4833416f92fe48820b6c6d50dae1b4c64f416b85d21e6a090c2b305b5029e9968fa502e63aca03ac66102d6165424e84950936029c3ad827b155a048404b94910a8a01d42d786b1196a579424f803702d101d60b585950eb609ec0538121292215141ff863b093a05bc1b380750e9607da03ac0970b2a1c8c90c858f02da01d4225416f8cb605ac2ca875b04f6029c09094910a8a0ffc31d849d0e46538c0b7823b0e9e10b2090c16b0b2a1d6c556827b0cc2127424a80a7093613c40d180b90c76154409085af0c2232d4af2849f06e60dc464c82492b9a2ac224fd5c50d4a18443588723244233dc45a95f106ea0dac148981b2bde1c44ae18da91c02390c730813b00022f04aff41218cb6127c0b581a30aa2029c1ff85950eb62ab4330849d092a572439194e30b1e08ec09086a90e9e0b74216865582a20c42090c6610eaa0db41b381212651127e0b580a703460ffc05c85950eb62ab413d849b092a1274391874d0ea21ad4a718215093e0544a548519088601c46a3449f814e08ec3a9842d8b460dda0d1c16b0b2a127424a80a70e4610b435287730aa615ac0d1442d814e05ac2ca875b04f602fc04d8495085a14fc334442d814e05ac2ca875b04f602fc04d82190e461d4430c8639125107de391865b02dd068eadc85530a7e5acc301861701362604a8d80bf00fa33da0b7d21902dd029e0b5849d0b2a1c8c33081f70b5e1bac3ad842d131a029c383836b034618ec48941a38dd6127a053c1f7085a26341a7816b0b2a4e1c3ad94b504f6125424e91ff0caa43fc37585af0e4609ac353863b0aa24f141ad836b013e091c05381a32ae60e9c4bf8a3d148628fc3c98a548d4f05ac0fb8595085a263424a87590aa60dac6b6853e885b19843ad816b03ee25e421685950dd61d643a986a6885b4e1c24a849d23fe126c31d8291085a10642129384885b59f421681a3290919a63ac855284d7) (ReplayFast.packedGroup 6 0x360c1b3836b13ea007c3cfc9e915b1007e6028a091792416c86b91a52002457c4c084fb003d118e05d856e861b19843b843039f1215e47ae41f18f3e4352095c67f1ace360c2338463061a1dc41b886f30256054c04381f112fa07848b090d918320c0c3ff87a317d215d480089b720b50c36233830d06ed30168a391450aea42aa600cf291e4a15d476e4be9a2b63ffc4db90549793451c8af9001058e301255ec355237d0b46168962e861b0c343b840bb81762af25e2c08306212ec63b18c8888d32f3c123430d88d2118c1864ad9a1ae05fc800467f8cfe463a2edc6372d7502ee05d83e30bb62b4e29a928a957328f4bce8a56956b53a46b442c393062e9205dc3e3269a02ec3b8853505852aaec168a2315560d545f44a9b953631a419f8c829557288c62b4a9d80662a660e08246952f0cfc1a28b14951f318c5418ad306722a5a533c0f92921281e03f8ab893072ce41a98b4c92e3113469848f3889a2ada382c7050f7d1ebe7838ebf05d23bca35bc6b701ce036c7b746b7a15203747ad467fa31615d486140e581ca2bf22e9c9e51012317a1e0c137201d08864dc8746817702ec949893f0e4a088405d893f2526542c6b480bb127e0f046b389710cfe4a4c6c087650ba6295233fd3a70d42129a2e9c76b02aa28f42e98a67156a2b6438a84f50d9a353c86a9393045a519433d867f001a1eba2e9cd670aaa1dac3258a45148e294c36d93a48783119c05d9293127e542c6b480bb279610ac1cf84250ed619442aa844711e60f042e9439f843a0d641cf45d395562ad456c84f527164f921e0c679147a192c49f85370aaa121439289830c3255ac17a83c1094e52f42e986b7140e1d0446888cf106e1df49a58aa7280e2a72479c76514a91fa6a4f95768f3f05fc7ff453b8c325854bd843c183e60f0205dc725090a02ec29d863323ae4d3c54796bb2c9236048fc807d0ed655dca74855502aa1d944c888530fd233dc0178111255208940df82dd04e60d3c54c88f30f3e470c1a28ad7868e2ec23cfc79f14852a666a18ce51a7e2f146414a8f88ce14ea3cfc8f3067a1e7a29dc0bb0a761214b778a8f1b02129c6b486cd1792290a547c0bb090a5bbc3b587651ad22a3a29dcc010a752a3e54c8a8f15ad30062358bf5acf24f525e4c339067a2b7a54ac6b92861175e6228c0118220304620446f8da253fc37b40bb853e18d424287650e4a0f8c6ab86510a7659e4b04970702160b0c25284a707122f24b3a846719ee11bca7480bb0c2a591495485d7010e054c1b38d810d9a01d45388db929ee2a52538ca7117ea30526a1cd43174d2f26a93959d0d0924a6a9e8097294122465ef8bdb17a21cf45e445a98c865c4429444738e3e16a21c9c64311210886239885307260882095c929025640426c1d17b217a15d48c04d81a2f642f42bc91749acf36046b385750aee46726c0d0d521ae15cc8684d67a34215e48d2453b890a2f0429d4d578e4a4a826a7cf252a16424268ac66f07f1335e68a8cd69a6b19bc69a4d478c6a4a0a6a1d79b16a10f7e1ef82da9a7331549748ce49a6f526406185d101361102669c553093633a21edc0b907b5331e66380c1191d2b6e6998cd3018232c2547ca8f15b5345668a8d36999b34e47dd8edf02ee41a2549c0c116652a365628a8d01822a4a60fcc1f178f2f1c12c825d1d2d2f1e5e38e9a983f1e840bb825b84b6096412e8f4c84b73d4c12d90708f431e847e8825b1e71281660f8a05199934e669c8fa702e63ad269cc17d02e23b3a5d9c2c904562eca659ccb305f231da69ac6790c31349e3168d269a530f3c1e586849a4f08249634d23801e0ec473c4d15818232ca688c0250046059c20e88de99f7013c02a843c87a70f4c18c820915b9272e39889cb0e5d33de31996d698b30abc1568c58811309740444ce380565cc2661c55916f50b4e282850905a5330630f92a68f57187c3d59518997f190c3208b9e996b4b0459b4c9f93be0d5c57e4c99875627fa079c0f3022d1ece49c968e8027227400987b299170f64b58494792c65c544a34c8994a6295c52180c1148123f635888fc88bf15e422f48ef8d9223ba454d3df115109a609d8268980f189460349df86a2277a4d2c9a5239526663118998990b360c3854bdd81ce2f72142c59f050931f6322950281e3012c07842cf8d820b3a629c62128c10fa635d83e894bb190499249858dde261227fc72709fd296e5248a570ab2292a3fec00d08751e7e5328a5d0182296a145c0dd019a1e7c145470b8c1e1ff20d2d4ed034a1c2a60cc2e705ca408a5e3c25b1de12f062b78abd87c658ba558c65f2dfa47aa53bd5130b7129ae38794269467344484a81eb214524364868a3319c60d446614a33921a314a518d5ef2c5652641ec9756945b16c42d7860f0c0e5a6a514d62b1a3e5262512cbc705023062504ca09158a2af455a4a0994122af4518498181ce036c7b94979a302424c0ba90d6834725e40d18fb902ea3e920d1c97902fe068a4bccfed217a05c48454929828204d481948efa92e3fd4a2348cd9ca605d46ea48a99c4204840ef489fa27e35a243dcafd13be2bea0d3c0552c2e0e9c0d3487581fa52aa400d2550ccd1f2630e862315d91f0e19f833b15e91e6e7a08e9f02ee3d523a7c02b034a22d23a5d1df275a0cba361c0f326d919ae4b095768b47)) (q (ReplayFast.packedGroup 6 0x1121fec3fd094912c625884b8846f06c43148236931326244674bfda33212f482846f989ea1be2440d1770af242fa0ffd1e703fe22c42f4888097e71d745d04beb835220c25e8c2810f5517de19b85f6977b2e8462e8bf3177a3192547c4790aae1fca511c345151e0cdc5388a2319c22f445a54bc38d7a1be25dec33f0f3f1e7c25649bd8da21ae434047bf8f7e11e44de4ad7867e2b5a2fbc479055a056c2fb4bb58c9646a256cca71068a0cfc5f547bf8f7e4a92569cbb515a52ad64fd8ab518cd27ee1a08337068a2f0a38ac8d3119e27ec46a44c395b21c541a28bbc896f12dc26190388bef17dc4754a778c3a29da5f8cde71b9239340b985791abe102472445a988f216a25f6c6a127792fa6b27817503023b125f3cf0528e642b25f1cbfd17da5e046184be1a4da598a5efc65129324c0c69b4bd18d7a5cda5e4cd1305f23292560c6db15812f06bf2937a97771ae491a4bb5868a0d1c5da4bb78d725fba56dd451288650e45e64ad999060d045f34ad398da0d045ec4ad18cb209e214ec29d3001173e0eb85ce958b4a5c8f488c0846b188c140820504692b0e348976695831b4436e8ca2957b4b9469c4ab5866e0cec5dd4aaf8d721bd24fbc6b90daa0ab44fb93f2951b233c3be944294230d4c36e82af067e27d2504c6b90b7527e6467877d17e127de45e929711861c6423c968493eb287499f97dc93d334646539319185525e68f4929712f2269e0ad89a72d21274e0ad85230bd214924c0c98111252136b8b884d133112ceb4b82e1096526de86789770f8d2606a0d96968a471cb445e929702b6149429185f90d2a4b1a4bec84d0cc525e661584ad194d1c7e371870c8bef1c7c2fb48dd88f25d9a466c6c114211fbe15787ee91231b0435f8c7090e3197402c4855a75a105606291f90256538c1fe8633013610523ffc6b92ab2510a0dcd3bd03724ecca4d47dd8fba05d40bc8fbc8fbb3ea40bf906a831b423c0c690c08f8357346f241d383a6539a3dfc5e50e611e8e43891c715791e7e96688c92a311e5e90495b88e2f27dc4fc8edf02fe3ad2382d34f292202fc04d85a282d703740b546b7a456033a055c0ab22d10bf62a382fc8d3b420c7f381771e1519fe7fc81831e350b462a382d0820f1afc9cc40aba11e454489c903f21ea02ac083460b9e0a3f6c0bb907c87bb1c94301860b07ba5982262c03b278613120d0c1a110890ce65bf8b4506722c6a294c6cd2e5513f6007838915a1121e243928a807300ec01c8eac89e71ac483b82dc896b559c9fc44a38e4235b46b5877318de027a234c2132b21118e34e86a50e2d0c06a7083230446045401a408d811a0c021c2c08f07090fe612c81e52b250e0e204810329c50cd614c913683ef35ac41341398c0a183434240c98e4a0f8c0fb8d46811f352419a834316a1007e6c8801f019226a200fc08f003e460456c8a4a81d304e4279838281b7085cb3640cd86b20a449d3846906ed03269e5808f811e033406d80c8819b007c047876317121d942aa8aa901d20b44a4b91af0d92033430d846319b234745f183f91589118e368889108c65c4c467926d08e6345c67f92c519dd11ce468883711a64bdc41686b30945118e5608cd51a360fe619d819182b6422a066caa90ec62e243b29497235e1b2430d819119b23474562815b019906460c880a9014e2a320c8c71b0da20644321971311a6234446792f7109620dc9368adb07f216ac35d94a30946198c23b83ed114e148462c89d2832333546808d1b18ea2f7c697943d08f20cd410484730fba08da074c08f01b72b4c2b740cd9a06336468e8c7919e234cc36a847907aa11cc42e8528819324fc2b7408f97824a4400f8463011e10d4a4c842b019245ec85e903b22ea3c448b783bb01d212f427e8aaf17a2215405797008193292c25a8b8a811f4a44231801f171a2e2c5258b6715d61c6c1a3917b217a393c81d8f7f0286036c25e819122de1efc212879722ea4ab406680c908be023c41244f382720d141a38bb6896b0d1c575446388c6007c48e8ab51495118e948801f0aaa15bc279929308c64ecc1a78b8d17162ccc5c38b830d7e4e5a231c56f252619fc8bd8e4f2076118c5c68b8b14962d9c58e8b870dba12d430f870c8cff2e2c5258345163913ce0aa801f00f22e345c58a4b23862d1a231d17b217a050c85e903b1efe036c3828190883f0a9c1bb43f9999233c40608c90878b0cfc02e438394fa0d0c530413997c22b0c1a08c76803f118c00f84a51ace1d941e29497235e11d400683830bfa53ca073c13901cd04ae07c812b0ba10416a2f8aec81cf051480540bb8d6e42a47ad90b1201e05ac84f40b3828204d4818401f8176007c23180b306d60dc433f8d8313d225e4849915f20020c541638a4327f628fa059c01f08c602ec059954f13d225e46c18c052126435c800915f01ce0414163964286070c0c7c640b3803e02ec059846306d60dc433f89e912f2416c8af82e7148104ae9d683f88167007c05d84631b0604ac33f89e912f2301484990d720b6295c18a80b314860d5cab38a3c8257118c00f80bb06ce30144f4897921ae469482d915f148e237407384f303da107a032c8cd1bf9007e94880bb08c6007c6b48c011412416c86b9001026a48943e087a300c9007e2318d671b0602ec53380f9003e1e7c095401f9ace) (q (ReplayFast.packedGroup 6 0x2bea165c4310946285c12dc2bb0155076660f84b91faa311c3d485d280271c8494a93dd095e28c407a88d9033201b4a4b944d138a02fc3b986392efe00ac01480992c2a25bc0ec8249086617840b4801304b6317a009c7f508be44f482491891ff23e1c07582cb0025096e6a68d3104b62c4a1f0c15306e60db41ba929527ba05a43b884dd07c2236426f87d101de0e2c1ec8d6d0aa627ec60043e1a7ba05a424180610d3621a42a9882919be30043da8f1707c227ecb04880890d333dc00b8ce88d370eac53744dd8ee219440a9837501ea236426e86790cfa569c2338bf90d56598226ec0f511b24a549ee84dd0d351ed66d28dd502f2394a34dc48317fe2fe20a9c16902a609aa181cb6316be0b665a080c11659054e0b481a302a61d9439081690e6e1544adc82d906e20c0c06280c300fe00ac014809912de4d8c0c643038aa21b2439087730606432c34d8bcf21f90c0e24184a906061a6e1209660860705a487e94c503190b660b481530eca154439b82d92cae0c0c32b84d38bb2063216cc1530eb21d9436484d30aa21cdc518855506ee1a6c265834f02d21f743da8657087e0f4416c469b8d92120c254869b018a030c03f802d072d0b663fa8869089a2e345a38b7505b22c72434cb6316ae2c5c16c8b408feb2e8459c8ba501822d323dacc4b03191a6e364848309521dcc51887210f6a598403f849488bf01e447987f482a705a413581690d36054c2b6877082a7054c1b88169034605a422f84830aa6102467b8c3909ba13ac1d083ab2c31054e0b481530d3715b4282850909961dc43288797128a21a407680f9087e0f6434d48698f2e021c0d186510aa60ffc204841319ee10fc0fd94992f0a57ba0a9c56d02a502b6056855282a705a42aa877102a61a0c33d80f7053e0a6406289fb10d236045f88e4b0fd1054e0b4877108be054c54d8c3903452ffe5ff84ea987303e4076807d00fe154c1ff838b17ff0eac2ef4a9b99ee1a6e2a981a288bf120c26f81a300c2154c1ff84092ac60e2c34d94e882a70ddc1a787710cc21944241816917f219f433984dd09d60e6421a83a107562a6c0a98d811406418c844845f210d054e1bb84830aa6103c1b081531a0627f4bb291f895372a6c9308b4b067e0cdc63d44dd8ca21a8c35284dd29d20e3cc024bf98f2e194467b80c5017e18d4413802b00520264ad38425120e1a8c275496992d20cca5e2cbff187630e461e8905186d2aae1008bc50bc5153e2a786372ced28665558c5893c7085c9d649799432352c81a82e9221505ae25c8bf918e605dc75d8e9902d63bba164c97905923d7c80c816b21b525e67cb8f3902d63f42434c9e3171221a445e91b112f250ec66c43038e421dcc07b830299af335c0bd81831f3d335e75581791d8d0aee15d817902f63ada50ccd4b05ce0b9480e4303815a598212fc25f06062862659c0891e2d19567f190b302fe453a1cec3731ad102268a791351efe3c440f680888607519c181857920aa44840b5915a83e70e7432a81f91965031e0f980c699734b649d692d6996718d4b494be786da029a3c0cbe72cbe1e02637c6d10dba32e25fccf951f9e3cdc0b58fd295572fe40bf90608f031e0485648699712510c66b474f93c621a42bf419f84b231ba09cc74f0272209c45a90cd0c9a067a486c7270f62584a404c90d10122aaa2f3cb890bce0d146594abd84e65de4a4c486990d2340448691b10d722af2681c06109521a6cb0a480985f2202262bc34514e122760a2813d1fd5037606e80eb1ef504de09e813687730ee48b64881a2e6315c440474fa70238843a747b1ab4a163a0beceef1f9e05f484e43b3851e47f43f583b3076e34f43d8889d1ff5340643588690efa46c43978abda5c62af469c9285182933fe12e935a826f04dc7ca4ce58c1e0f72335c66b06ed2b6603a8ad89453105cb2a8a292ccd30067888c012115337e8a78fe302f241fa65cc6d91971328e31c86372a15320e45790ca94333d748509011216605ac85544d38812134cacc8a1898cf525ca854c6598ca0ddc120874a84d309a4672919e95af319c82f47dd8fba328a134c3bb19fd04fe134813f1a012ad601d803d1f8127ee55a89fb15ad039e0a180e6940b320c80647f5940a278c3fa844d19be0d446274d01a16204f40a08fb699ff0edc8cb4cf1a9ae3d82672c3b923293206640913298c7318c85d4ce18092011c7a24cd5a1123c3c0bb8fea994735d485c4c6586ee0904632815e99233e5480281771d750a76a48829d2a15317e8a590372262317c7bd47818f023eba632cc652779320e7ca817d1d7532068a690391efa05ac8874c73a00a3d440b5906e97f33e7c0ba8fae84b70cdc710825b1a622fe23d4c2c720e5096e3d48e2104b605e43d047a998e609743d48fc3058a3f72639cc73058e0b147974c739e9e05e479a4c6f84ba3d92634d0871fd205dc7864c6782f23eb2559cc67156605d40c08eca98cf3c348438173217131965e7961298c73fac0be8f0e98bf05ac88647dd8fba05d40bf8fa28fbb41940bc8fb4831b1f740c64bbd977a320262ec04d008e3dda3c4c3bb0f11316683e8fdb02e242b262bc5750ae642e25f7d5752bcd179e6388bef18b631cc2f38c76983303740784c05a2fa12f481e40ad81ee02b4a714c0182ee3fb225ccfd31dee05dc83a40458c76) (ReplayFast.packedGroup 6 0x2fcb30802b2b1a43f204cc01300ce002c046818d0e4a0264120866d04025f6c04f4099810602141884067802615ac00580130a5e019c5558d7280cf0234005824102be0d9c14e809719c6004c29785370e4a1d9423380670712003ca749609018e07cc56c91651b0201e2046c00b00bf0dcc1ce934904d5002e009856b001500e63a983768017004c00593dd00be02648ea803901ea513405f8639011900e602f803905761a9a01cc00b00724a549ee85e2813300e43b8405f8072002c009852f00be06bc554877080bf004c01c800b00be14bc3b885db252a59e43928397013214bc3b885db17e9026694a94b506c6097202fc03900164a547128043a92e1dc201cc01301ba00e400580f5033201b404c852d00861c9446c805f252a19441c58a2f013f4accc0240998e4a49cc1ee853d0ca2601431996b909264eb2021c0f527ba010c05881d10c6a023601580992bed010e39292730ca2119cc0240398eca0374330800b0026076402189fb097200e40f6813918d203ac04680ef11b2331409b8cd50776027c129935b0092324204fc09f1ab6371a04fc6510e4a027c33986a6811b27ec25c8c6901d607640f680390cc205340468047113a33541dd8cff06da1a72046c9fb029a300425c8c6901d607640f680390cc24a54a5a84cf093604dc670836d0d3a33fc04683b72109053679b8e9902ee3d4209cc04301ba27ec33e86a68087002c9ee8247008659b206ec76502a6002c0d780130a6e4f74392956501ba08f46a340dd802614dc392800b02a606bc4c893dd2aca5824a74836f026203d446c80970a5e0db40d0806701ba0e2431a813900ea29c46dc85d681bb089c07a8cc50cc200646708ab501ba05348fe9175077645ea0d0c00b02a6119cb84415399c6004c297967900164a549ee81530eca27ec8a781bd034207dc1cb90f11fda44d4788916b22ea0fc45d941f78c665aea0d0c00b02a6004c297876513f610ac330836d1965054e00985350a5e14dcb3c863502a6106c0fb82472cda549c0d084aa82a7002c00985370e4a4f744b396092ad218d429781870aaa111c3b2891306da554c78b874f0ba601d462b400b8026002c2978d690026002c2978567132200940a9815f04f6007a0a9c0130016054c145d7e30ee1054e3288991004a025c297856706ee007c13d88af11720d82005c26b0016004c0a9872503461dc439b85492b72030c0158029013225bc26941538016004c1f187712eae145a005c0130ace1c9433086510516119c235842b08da10942e880bf300a089c31a802b00521abc007927302a6567c681803f155a1464b00963b038204c400a8cb71a46002a145c6510eca004c392828b13f64acc3e096b50ce60632145c01306ee194441383e30e4a1ec4c14979084bb1b24641940881cf039c56b817502fe3e72005c28f23fa1fac3e6804d008e002c62e8cf11e7905c651981ed1a7607a40b8906c81cf42947e9817120e902ce07380b3078242c20eec3af0bbe0ee20edc6510d0a177c03f83c30c2905360f681e921cd051e2d7872507c6512a076c3db0aa502260448b4e81ab2a245af40ad9faa0b2460f8af8812b2b8c57b8ae101822bca044c15b16f9011607a814c802705a4009856f0eb21d743a8875301124f7494a8375012a011407780ad048e11a455f80d4808b05a40448373012a004c2b787590eba1d4c1ba81d9252a4f7402280ad93f6178c3534045a7ba05a411380451e2e1e6c7ec825d03da0a2a022c0450aa502ae2f19182812b0224009839b0ade1d4456a809500c203d49d6944d29c60ff204ac08906ea4f7404a85b30bfe1844afb40958112004c07a837507364a542b787530ea21d7404a80ab1c4a03b400684a4815705a456a80f511b2017c1cd83d90172163c45a82150156101425240ab817203d40cc806d02d2045204ac08906ea004c2b787530ea205a456a80f511b2017c0a3819900da0dcc1cd875d0eb2154c1ff94e3081202e42c7821501da0454b4583a702d202ac5118339177a2c4c58f8b15164e2c6423c816d0fdd0226009856f0eba1d64044816904d60254009856f0ea21d6456a81690346018405641a5848603dc56a966107b235fa04ac0130ade1d743ac8095011300840448ba082a7364c6ef81711b8902265b68089174503b607694992c5657bc31d885103b65e12076cad5087e32f42e583d92cc102560b4826b002615bc3a9875102a6526404a80ed2bde11a410988b482a7004c2b7875306ee553c009856f0ea60ddc3a8874d0eba1d6456a816902a616bc87f81a30aa6104c20489ff2c2a0e8c1d381152c16069208ac92f006a558c350811482a705a4269408996462d344fb8b7a802715b40a98013198a03bc07e80f500d6133c26584cd09920dcc1b6837527ba05a40ee8a1501121dc43648965271a29ac12d40898cc21d9466989fb01124592009c56d0025076e2349578828f1d0c13c821f2c7d004e0a9929527ba0f84009814711b2138426f87d101de32f40ed41dd9ad635b421f41db8e4204a436494ea83b3335c305401382a60dd41b6837307c21d94009929527ba076407781db0bc650a20edc1690bc21c8403094090e6e0b2a0ecc15307c21d9494a837506da0dcca4b8e2500264f740b4876509061b24030869b0e4207640ed81dd09ae2ac20ecc27303b21fd457f8b0512e2)))) (q (q (ReplayFast.packedGroup 6 0xec00c800300161c9ca74877110a61e5c328846704620f644f1894b087e55b403e82a50ade0eac00b8a9a80770064001800b01320d6c01d4099a3be54ea01dc00b0032000c39387710ca2601407a81a28033000c04b800b0e4e00649ee80f52e1206bc4f1803b014a14bc23894e32c0a0ae404c9240814b3fd41b68bec813307041b488b48077002c0018019035e5c2431d80f513c60dbc036809700760d6c9de811112a21d4490e403b8ee2002c001801901ea278cba097088033000c00c8c670032002c3ac80030e4e085c31c803b0a5e11c439a92652c0a15bc15c811321964ef41b5824903820214abf899e80772aa400cc003001600ec3b8835b0ea2006489f980102bd00669de829d02220064928403b8006002c01d950b227e057c12080ab06ed00ee001800b0e4e085c01d842d0ca2538a01dc00b000618d414f8c6500161c9c0018217015a1d7431a80a529d20e7c4188e21053e089c1b380db2c1a042c22d809925fa03a46c081f1007615e4201403b827e099401d40e9971219545e285e72221036e1b3800b0e4e000c10b80ad0eba18d405294e9073e20c4710829f01d2133437780da8077432401d40e98006002c3938831053e085c056865101d100ee7dc90a11eba42ac01d80f081d318d44138807005e211438340db84be2ccc5c58b1d01b62c145c281cd068a4412056cd1514cd000e05686b10006002c3088330815b02b4001800b026e477cbe480e9252a4f740de929f065a4f6c07d82b9278e178c12d413786da03a2098cbe92c9903ee07d82a6815b1d7405640ef967613d459740db96662e2417c8b1c815b002c00194e10e4e036c94f876501d24f741b693db06ea075c0de832d065e0ae4302860d2d7a07649e380ad02d6130c4f2834506822bd2074c00304d50296933856e8147028c36b86dd1751028e59d86d1167d01d603a80a305f22b7c58f8b29164e18a435d941281472bec59f8b3d176a2b82046cd29177101d65868ba915e62ed45d34067ab1e35446f281831b150066052853702cd000e00580030d6218441958003001635ec00185af001e0e2400c80670bb2563c700406799d2028a00cc00306da565a001c06727b60dd403a852f001600643ac806727ba4a540a3808d0bc64994abf810f264632dc39a8737131e1544297960527ba075c94a85e30ade061c0aa8e25090612a4278960d198a132c06b856f285212bc2aa80e914720a0c46988cf11aa000c443926d0efe19fc2be8ab7241e27a2074cb391732286c5854019801601d42978067028e03a404693dd252a5814991842d27b6006407d8959033203bc4eb935f0d421acc0a6898e81df085ca4140e9827255a200cc06727ba01d40058147011a1dc43a880ef0e9a171c00c40d9868e2bb2001cff122a245c481f8979027a000a00cd3dd252a14bcb02842d0bc6002c0eb9681037a499499181550e4e15b41ec94b51b9a0eb421f8401026e523c4bb930502624f7494a85e32d020064074819b0f42060c5e34019a2d200640cf917f03ba0362046c52f2c0a499499187270ca2028c319875d1d4200d41ec898f057255a4046414786da019a09bc4292fed031e05580a280cf01d429796052646002c06380670eb215bc39b898f026d04e6a2482b926bd036667091511e2a3e0487a81eb01b1019e09c800b00ea031c3b887510a5e051c216932302a60a449af8295052e1a8435981110326019c0b3840d09520b4c01041538ee21d44216800b24ee27cc9708710829b1034254414780ea002c09c8377018e2aac3884139801601d4063835b0a5e0d64b02856f026f5b942ec8710818f14bcb02926526461c9c32880a30c663a8401a82b90216044c055832b0c2e02fc19a875d011b15bc2338ce9011a0e2a05fc52f06ee1d74674856f09360e5467b869b2c3102ae393832710a5028e3b2842c80eb35a405f837500160db49ee92950bc601d421a9569087208749af82750d524e3c8d9407580ea4a540519497090d028e94a8589296a132c2e591ae80eb002c1b6877100ea55a404e935f0ad65fd203ad3dd00160db43b8875101de1d342e380c727ba002caba877102aa4a64252832b0146095c0eb80ab252a01d407494d1092903a607493dd252a061c2aa84470fa210942bf84eb0ad621b44358ad3106e49b44758be281574a549ee80aa81df4ef4a4d8246818f1dc41b692952c6a52d205fcd6906ea027c6b493dd00161d7405f85b7018e194c1cf821d26be10d413a86a9131e46cc339938e81bb0d141a38ade818f55a4005875d06e655d43b280db0cc24f740eb8cb309863c5c03a89e506820d145d740bf801635a404f875d06e655d43b280db0cc24f740c38555088e10ac1cf8f171966130c07481d72ffa279436886bd1e2e01d42bf89e527460d045d7409f86da35a204cc66d0ce6201a046c4a109ad019e5918b9115e22e8c59c8a0f05562382009c02b004600a410c89068017002c1ba80130ad6004c005804500ce02340d180992ff2595a04cc01300160114033823b0486051c40c818c811b068c392829f2cae152431989fb0f821fa2033c00b00260114297913f00ce15a43a881a50b5e20646b94067853e0a2a022c26b0a5e35a2005c00b011a0114046800b0026019c12080992566031204cc0130ad6002c1208067011a004c39281a301321dc48ea87370ee6) (ReplayFast.packedGroup 6 0x9c30895b1048222d2079c33d0365009e01380f3029e04042d09304820303cc09580f3004e1dac38785970e26053c00783890c1e17fc09286b12442009c08a85b302a6218caf840f3827e044c23140d78b5e29fc5408a8730122a0a013c763027e009c70995f10d620b6c13f81150ed61d6c0dd85af14fe2a045438a830c8e5fa2023c1eb190d009e45786b1027e48840238027081201843878e01001e0e2409f8cb701c60fac2d785b10282063c3b0967f1cf1009e02383eb00c2045400783890d6216bc2d985b1026e13f40c7967f029204fc910870f196e035caf881c3004e0b7c1ed8883020211ec53688f681af0454379800f007e23a47218acb1c01011e030870f1d22018438986b12442051c1e585b3008e070c6bc876b2985011e007838900c21c3c38986b1244232dc2d785b1031e59fc0a3876d0ed6018438995f10e1e348c08a86f3001e00fca5580f301ae011c7008acb0282321c6ca414780c21c3c00783890bfe181c34281370e261db408a86b10b5e16cc2d89221196e063cb3f815f038207bc44186b12442003c1c492ff02a6574c007803f028d057e030870f0e261ac491085ff0c0e1a143b681152be2054e53c8a8314fa1134743414d845208b46a94149801e0ec41db8e6e826b04ec09a8d86828f4ac40a0c13b0282365209fc71300c1038e0008ddf01c6354209ec5b328fd04de0008df301d6377a026c24f001e0e2430785ff0832607c7038aa114f206c452f4047809a011c6be411580c21c4c358922100c20454387876d0c221ac4662876306da52bc19589fb1cad04ae3878e90822b045403380f1225e39446fd817f1b4504560308507022a28b4030411580c2019c28388af00c203c43b686b10a5e4d242b78c850ea64ef4a4c41138e1e018207bc60f0b6616c40b1882081e31f04ae68dc302f2362a076c3650655039e038806b08e9036e2c7853a819f328c39c40658006017c03280cf01b6044c94840cf8006019402f80cf01b71b343ab826b0c9e1c8c02881490346488435482b3056a14a4094845b0ad201ec0768854819f033c073406580be000c36680650e4e0524423406580be014400180f101ee045439086010e4a2b540328553099e137c233840f142a036c4119499275603b208ac05f01e2000c366814905aa488415a812900f604ac062823f022904ae00186cd00be052491082b508b603c407b81a329d2102409f411580be03c400186cd0292488415a812900f66014329851681ef042c4c840f184d6039e9a48d6880bf1d7402f40cf812e1c8c36680e702c902de57b8aef14362b8202fc0f100be000c36680b70e4e0ac4b35833129d2534c3068617256604ac2b784d7071502de02f8003027a02dc06787210e4a2b542a980db8d5603dc366829f054655dc1699562819f02dc0a3805e816f04f402f8003016e1c8435186ab0d5a1c9456a8553081233dc91083070612033c63f8435297d033e64c8a150742177a05bc05f29d204f4001814d090602dca5880db0ca62af465c936104f2033c029942f022a185c24d8c0e81b7017c09e80b7026e000c3b294e9029a52c42b3855301b618cc64c81da826f19bc0a940b780060534366876500be53a409e80f106c2194c0a9815f017a01ac0b58553016e0de4246813682d70d8405e807d2566030c01581bf06ce0b520afd609042614b406d415381f21024c02414d80061b3402f94e9027a03c42b7852d0a564acc328980501f209ec1c5800d0951051e07b829f275a194420a413d834603c609e80f0827f0ffc1c5413d800604e6417884703f20ac41b380372aea06fa078c05f012e000c366891d269205a40b296790a6a009415a816f094e26ec0a880f0826f25fc26b40c782d2523c86740bf86760d1c5a8405f800609ac6b48045018e2fbc02f829f2ce1017e6b4826b018e0ddc3b2842d008a247402f9323017e25dc06d40c7818e4d22021c6070bfe010a099c07100de5f6a090c2e9196103f607e88d9084a3314275411584e6014c36686ef15a2075410f896d14de1ad415a83a88227138426c87c681f70f549dc40f1a1961462074cd431755039e3a6870681b7214c2a940ab974213d45b640a5967222cc5a64099af620484112408d993e277c5a94043899e023200cc92f094d005e35681112e19002e39292108007002c00180170b5e17fc35886110c0e0cc4195801929a644fc0af964b00fe01f42ef86850ea6010a00cc0170c221ac4005832b0662181c30785ff00061dcc494875306d61dc44868cf6802f002c0018019002e026401d8765014a1cdc0c687270bb2281c06289e3242d02960d1836d23b102660058019042e0cc400b91df06da0dac931949b00eb07ec0c640178032000c005801706b6477c3a580a52a75005e00b8770807703d41b6874a802f005c03a80030032002c39394e929c210241ff872725660e2c90488530ade132c26f8223007501d600c800b253e538400b80030e4e53a42aa8553013214ac1a780ab29a602c4a2680c50186595c35082b904ca1f74073807f00fa01ec120802d037a075c0948a1902e204cc65d87710cc20e5c254827b08a612bc22e83b3014601d41a380ad86822c9a055c7710016085c00b85530a5a1c9c6a3403ba56604541d2856e802f0064001800b0076005c1ad874b014b01fc035807b016e03d4120866a802f)) (q (ReplayFast.packedGroup 6 0x4acb51972f093d05ae0988b6302e205ac505417187aa257c4b186b9246a22f48f49297095e268c292847f08fa05ac5a9833f1182083c108877910ca157a0b5c6b9246a230c41b88c5110e05ac0638b29167e581c5cb416b89060d645888b3f2e2e057eaa18b9e82a7120c3af8b5f1752550c5cd815f169e056c086815282bf120c5af954317361b642d6806707aa187c0af81550a3a05ac0638b250e1a2cea0b5c61f069e0d64b7b888d161a2cec34582032a2a0bca0afc5ad0c86253c4a98b5f0c3e054c1a780c7164a228c5e088c508fe11f497b883f132e006c57991df02665ff20a9c6d92dee49343448be1119d053e0a2878880370f5405795611892082c103801b07ed04c60a786b9246a231445e87df236204c4560924d27ce1ae491a88c3106e054c5a18353165d054e1a780c702a32c64597960716d104c694b814f0d722dcc5b1847911ba268c5a98155002a031c8ef8b2915ee5d6c94f8b10802b055430f836706d60d645888b3f02622ca40898345055600548564131acd603dc57b82810261053e5af8ba90e7a2dba09ecbab0c8604f20a6cb7d137a2e02063c823018e4fea0a4cb5d26f62c8a0a3c1c90b8105065248a4514aa291c52b855d00cd04fe5c08b6317822ca209ecb7f16e25e7c5b0413b8c8216fa09bca412e5e293a09ad7d52e5e2d2a015c0c52cae01f4015413386b2501414e80cc82572c845778b5b2eb62c22092c3e32d55045632194dd022a492a08ed44316bd045636d8b2e82272ca45d482f9167d00aeb1580c3018a09cc01586b6821b2d3c1a98b3a82035c4cb1c8c2481fb1b4437b40f7acd60b5a065c3e323c60adc06540f188ca28a2071c55d0b51035e67d87b280c30aac03040438676010a05ac10d0f8902c631a88fc80cf493c99392a2803b0ac400e40638d161dda013c0272db101861ab82f0809b55d451b40479aaa0712021c84113a900e639389b2804f17bc2f64015868a0b3a008c89f0345001e35481a6800322bc08a80070002003e036806b0331001e000806b0046001c3b9854723f23442003c001022a003c013813300aa014435286af09de04746d980071401003e00880010046003c0e880148023000401385af1212240447c88fb00221ae49da86d309e2556200ac001083a14bc99140118fae009c099805500a223d2007c001009e09da003d5f51c01000600083750002001c3b9800f002200e471a8e57029a1ac43b9803905ba0dccaf88ade8023010c003400f8ee61ac42d981af06e648840e180431c6a395c7078da91bb208a40bc80d6800f000430885ff000e093400780391c6a395c0a686b100720b7430880d71ac227ea007c12500c60002003c001002a045401386a50c0e17fc03081370d0a38243b84001802a0004003800f00ce00443b9907709e604d2008c00700ce0054000800f0d62004470992212be2093c53f8a59150e395c095941480230dc4000400f804e181c30780b505fe609a003c0010b66516c07e86b105ba009c0078389000e44fc05880f11b820dc4af888e9008d001e08a801500021dcc14f80270d4a181c9e48770800318442ff804d0002093403380e30072380471a8e57029a383c6d48d6f28b207a4003813b00221e4206bd45914b1000602686b10002488406b80390ee60b7c00a8115004e181c2ff80610d0a1dc4428811281af013470086110bfe092400a8115016238d47498e571d0e383c6d482290aee05fc5304001809a005408a86a50c0e17fc00080392b621dcc030868510660d9c3aa4001809a1ac470082dd0002035c0788e571b523764a2c977281af025c080406181f2035a026c02703c616bc2ec86110d6217fc2d98137049a019c27e97cb05ba01343b286b10b665f2c16e8067002a045430786af0b5e154c030853f209e03dcaf88668826f009c0f180150b5e04dc0fd85df078656a209bc0270b5e176400a86110bfe09245ef4125804e6062089d5ef0e15035e00a811508121c142a940479cae38047218e0f1b523764000814103d6131200ac01506ea044c00a8115024a011c06b877320ee13cc058813586e257c452c8e571c1e04ae1178d6e81af011c08a8015024a09fc358868306e2488470995f101ad011e08a80150226011c1b88e12808f003c1c492ff024a1ac416e83712be223a47008001028236a470780471c85049601386b10b66000c033945b05b9044e00a80fd804e3812021c0272ba1005600a81150ee61d9401385af0bb200e4095401580c2005408a80270d4a181c35785ff008634a4a5a811301fa1a12089c02727ba5f6a021c061002a045401385af0bb204ac01c8d7901ea331201cc6b10b66044c0e1401580c2239c0928d23022a009c30386b10bfe16cc09a9221007232dc34280432b5600540e181c11af22ab420485670aa504d608a8061024a239c69180270c0e17fc0a88d77026e34a4021957b2b7e005409e95b103f20a8200ac015004e003c01f86b105ba000c7008135256104de4738d771a46009c007803f0b5e1dc43a9812b027a56c40fc8227159e36a471a8e011cc2387c09d800107f104ae01386110d6217fc16e8249000638d472b8e0f28b208a452c412580c2045401386b10b5e0f3c2ec97db2c32270c0fd80032be2009c2d78a87150a29fc5408a750eba24140dd403980721dc208ac59500c1044e09e92208203) (q (ReplayFast.packedGroup 6 0x1a8400c41f18a9611941ec842f0882480c90d86090c1a07c4b2a4107981a304460a8c17020e302a129cc43189a3144a2f8c548487090c3b38b0e849f11941ec8d630a9e2eba126c5030901090e1218313239a152c0b481911479090e8e68b0283230cfc0c8423f8d72556a11ec5810029039607289dd16a507560aa93b881af123c0ea80d6847706ec21192d88473080c306861709da098a118c64517a100563b38014844b12dc602402dacf200b202cc3590cbe0162108c15b16a1002e43b880d101e265c4308ac28003000400540138002004a00bc001002d017e000805e80cb0004032420f800226da064c0010191082e0008382840f00049054201800234d20fcc0011a8d036e00080da83ef0004b8341f3800259820f8c001070107be000898e83d3000446d41e5800208e20f1c00111fd077600095b483b7000493b41d980023a820e8c0012d91072600094b8838b000444741bb800258220d9c001252506be0008852833f00043e3419b800258520bec0010e0d05e600094ea82ef0004a74416b800253020afc001115502f600080bc82a70004928414f8002135a0a6c001219504fe00088b8827b000430c413780021ad208ec141173d045658592851671042636682b112d103a619f8522802b152c00a401b906e5e4c5bb40158ebe150400a876d0ede29445248a55026e294a00ac75f0eda161400d854109320054074876f02120cfc5a68b41169e2d4c5a293e702f22d0a084c76f021215c408e88bd236204540a787f50146493408682d902f2054a08ac11d117a46c40b48115033d04ce5a180c1165d0456135962b0fea045430f834f049605da084c38902122dfc5b08af516a202bc31780bf041250fc5628838821315c43b7838903420474462883f117a46c40dd8109095e068408e88c5107e2f2c0a688bd23620254051924d021a0b6451a816b01822d12084cbcb029a190c0cd970f168a2ba446b8b30802b006c24c85410eda1614084813d002a1dbc099813f068a2c8c5928b291626279454f411da872047200ac13d0ae21dbc0998015027f2c3c5d18bab164e2e9c3bd8b3c802b04cc051813d027e22f48d88015029e057c5ae8b2317422ce458586bd0b75057e926834f277a0034160414f895e2e945b1895f175205040af40158266028c00a814f035d04ce099929e829f0d3c8ef81330366053a0a4c357165d04fea8c8148802b2e9409f8155002a477a09ec2b1138d042600d84990a821db42c2838902fa0424056c0dd015a2bd2084c5710ede04f40e28ba316fe2d8457a8b27174e2cf40848a352f0620f20e2cbcb15b62314461883f106e05340e28adb118620dc462883f095e550c0e48a35165a2d7c58b8b5b05f21ae4b4b41c995ca242c579814115dd05365ae8af1146a2dea09ec0a3037634ac09e8bcb15b6231446188bd107e20dc8d8819b029a05540d98359005633342ae81c596622df40ded781163506ce0d797fd27ce05c20d7c1152daa2c2a0cdcb6516aa28d4573414d97962b6c46288c3117a20fc41b977716f605345988b5715d22df458d82ab178602bc35c84b10bea0fda0bec01b093215043b6858502fa0fbc0d7950b05621dbc0d9871082fb0ac40be94d3108e1c5ca0283670f7a05fc0cd97fd02e20d1c9f38ae682ff05fc5d5417d800205f43e341bb96c62eac5c081a515ee18ac0dd417d8ede06bca0288472a161bc4948882f1c420dc41b38c630e2e28142de94c502fa1fb43de84bb04b25d8209ec13d174506ee057925b287d06ce4e191bc805b00b401983e7117506be07b826a834f0f8cb47416b995a272464d814102d506861a381a0834b510ca1c8cfc83430cfc571401b8ede006a01cc635042e00e20cfcb7317562ea45c08b6308f21ae450589a2827f2dcc5d58b8108f204fa0cdcb710aba2dfa0ccc15316f9064e6a28ec882ff0d1c57b417196620d5c581414f965e0d5c58041418d7248d44618837118a212c30f92d511262974b51969700960794228814e8037006c5d1801b0a822dec3af876d00362e8435c8b5d174a18ac9a593e716da120c2b1954317322ce45d086b9174a49fca6a8b9080371db400d8a550a8229242a08a530ebe04de35c9235117a46c44618a4514ae0504033958109061554aa18136826311fc3ba412b8d7248d446188370e3219042598892818f1b4c09d401b8eda15042c2875f018e2dfc695813d09062eac5b095431a862cf418986210c86255c4ad8ba7173a286c2d68b0f2f320d6459381712f021e3c9de88b708fe11f457a92f7107e006c4cb40c78ebe1db42a08131018e2df45c081530a821d7c5c0812b16f905aeaa18caa818f1d7c2a08b7d16ca2e0435c86d5246a230c45e8837236249341a780c702a75e9c5a240c7818e2c6c598960716ed04c62a0875f0b0a1db42b881310906054c35c9235118622f48d8816b0da249340bf954316b65cbc596417f89061d7c2c2812b02f3550c35c9235118a20fc4c583d50da222f48d8924d0c8647a446188371096221c30f8947026a2cdc59592d511262974b51969702b61a4c9fb8451028a0fe20bbcc9f16560f1457d412b8da21ae491a88bd236249341a785850a82031c0b893bd26be04aa0b3c17702cd04ae241812a82ef197c509412b8da21ae491a88bd23624934462884b0fbe230c30f9543025505c635093308257) (ReplayFast.packedGroup 6 0x1f40df82db000604ac51e81fd14a1054e3648701056e525c0a9416b82d6172a0a9c6c90e7218c48ec834f13a215542fd8003021e0d64b7282210256234c425815283fb2664a918a5e82a7294452289c1149d039607284d519b904ae599812b0aaa0a2c52581fd1712000c12f8b8d01825c4c5a388d30e4e0ac4a028887160a5c5c1ab8b85285e15bc1f18657051e5f8c0a98b8b14122d62147c28b15d60a04a8b8b8284bf292c09581fd00062e24599828b1276097c5a3835b278250141078aeb160a1bac4268b8484bf07f4ba48a4b02562e242aa828b0c3e1ae419f85230ad62dd20fec75b0ec62e2c599812b0aaa0a2c5258b8d0c861b743a088cf0efa07f45a3833f262a2e0a0fec76316662e3436e8a4b17160a2c321812b0aaa1d04467877d1146474c58e412b8516292c12f8b8b03fa2d1c19f812b160a1e7c599412b9496097c5c581fd168e0cfc145828f15d604ac5c686432e662cca095c25f17160a2c3ad93c506ba26345c48b330dda2e140958b66851f097c5c58b830d7e0a3c391835d05290a3e12f8b8b17061afc52581fd168e0cfc147828a852b0a441098a4b04be2e2c0fe8b47067e0a2c147824b040b35940bb824683fb1c9c0fe8205160a0d64a028291049655d40bb80cd04674f7454c420584be2e2c1028b8d16664a14467877d276a2e0a102cb3304be2e2c145835b24621d6c4c68b05171228ac5c241fd84be2e2c1458a4b15d60d1c0fe8b8d06b61d6c4c68b89170a19045f2889304fe0a040e38871160907f612f8b8b15d60a545c4829d160a07f41508b1c83fb0a2c140820504be2e2c5258347261606a40fe82330fb21a1c59991b106ae4932150c28b2bb22e0a14ec28b04be2e2c5258aeb280a2c7445188c525ee31245c142958516097c39d86610b89097e3b18b890eb22e3414a82fd2c22525c5ac8b33053a2bac12f9405163a57ec5c1425f96662dd41458b8d0da22c141ab884d2372097c5c2429d8ec6525c5c4828b0c72085c4e68b83160a0d5c3fc42958ec62e243ac829d17190a2e1458b8d0eba2e1a145cb870ed60a545c38b8905160a765498b4685172e0c599828b053a5e8c582429d94960a741a282a6853b2e2435d931511861fc4a028b1d05f20aac5f582cc852b2e1c5258aeb052a2d1c1508b890eca2e2c1a386b926b2230c3f88b83053a2c14599818b054f501458e429d95d6292c1a386b9053a4d62150c76b170d0a7645e91b1250a2cca14acaeb052a2e2c525833b1666524c96688c928a10a563b18a9317110a3e599807928f62e32071c3d501c50a2e3b28b8a85070eec0a2878484f3091c6b5846884ef15e48ae42738aee15d48aa4265850231f20dac64512fa5c5a0d2c15b135a0c74346869510c24f5c2fc85f12e4d065e1a986dd063a21849eb85f90be220441904195967607345864193832e0654043417f9696056c5274179a0a64564174911c81cb05e491b409ba53e4e9c148835914265fd2021cb8107aa1c74087876516a605a45058ba50c422cfcbab8b1106c2039443b8645041a372c91f403b82fe2bdc1f58ba90076513416b950b01862d4c04d820903262eac5db88bd252e47a44608b8100861f3c03285a2832700ec3b2804280772ea401d8af702fe18bc087940517562c4435c82050e5a23143ef91c1035220ba01dc0a3167e2bdc057817f16a60abc01d87650ece2e945c6844d072254e40b4819280772bdc10480af02fe35646ae862f17522eac35c872d1e22230c45e88c7114e47a43bf8477063e05546a28541171a1dc48e5971b16e6155401d84f513b1010e5d28b3f02fe2bdc1f582d72a162d4c0da8209055e2c44015834f0632203c96688c9008606945d5404385a21d9c5c08043171905fe57b817f0676043c5a9411b8686046a119c62d26b21f84119426380a24cd212fd6e5135109760bc812e84b74b04424855526f9095e22287ad0875094e3208be4849f071c13f887084871b444169580847300542d341f1867e47bc10497d1063e2184bdc41eb850208e20a1c3570dba5b82083c6e90d8a120c09b41018b56222a06fc6b3244100ee3b580648033090c8e6854b08ca0f643b780192cee358c20b854f071200ec3af876d0202041c2aa814301be28f20a1cc2d185e30d433a8c3081bf037c6dc8c4481bf037c56e41078eda47349018107147a029c9b68a070b05041e1b681972ad212d4083410188ca152c00c96770486158c281848124060db40cb9569096a2bf206fc34710b60404585403b88ca152c00c84170712153c3b783eb1886313412789a1133a15c43b6875f18a2315435d86d10f3a528c32192f713b6596c45b83bb050e0a2437b814527d900663b791cd08ca15c41f5876d0ebe1d9c00c95ef03e215542c8803b1886267461989a1189a31546138c5104a61874321970f0d7651dc27b84f911a64bdc42585b90cc619940f58bdd27d900ee00c8243147a1d9c3af95ef03e216448e6876f020e1db42a5803b13c6281c6b9403b803257bc0f8858b0a96129400c82430ae21d9c3af95ef03e2162c2c891cd0ede041c393876d0a9611941f583890822485c2ec803b1b7230b201dd0d91f1e468c8d38db90286037c22c8c4527ce310200cc2430ece47342a5846507b2158c2818cfb01e2169c1c484112bde11043068019182236e460a401986da00ecb08832b2c92))))) (q (q (q (ReplayFast.packedGroup 6 0x50e000896e827700044b640e7800225aa038c00112c101be000894480db000449f406b800224e202fc0011269016e00088ba806b000401a405584e609dc8ac405391d614941ea8b54804b00943ac8b3c804b1ca40298b2f0ada0092029c729004a1d6c59d86b90c3e48cc46188370aca01468f3812a804b290459e87191236247c32d8025166e013c0284025804a01463ad8b3a804b014457d898d069e2cf40128b310c3e1ae41ad94571655014637593c4809f1ae430f9233118620dc462884b110e16b4320889325aa1b4cb5196970046010c331814507a24ad442b87d504aa06740e740258eb60f8c2b5934d078e055459e861f16761ae491988c3106e2314443856b0a620094376972d14422cda012cb3d0c3e2cec35c9233118a212c44383e30ad6196c59786d500462cdc4c6834f06b60d74595931715f5008e320813b2aa2198a007c15f0aa5001631182648003013c02a8001087a008c3ac8023001e001400085b70a8e15ba011c95d004a008c46f8005001e04ac499805f129a01b4035806f00e2589c2b789950a5e0cfc1a2834705b62492012c055009e1d4442c8023001e000415a855280470014007812b00be253449980010b6e00841498751089a0ad4495400f800201b4035806f00e2003c15d9626801f1554002800100be0154027894d1266190c36d81d1126e1d04bcf88d312564bdcbf9854b2caa0e244a184db0d7e1d9c4ae4005800a000416040058b6a0004002856d19f5001602f806d00d60154029806f00e2003c4aa96270b9224944908023069e0d64ac0891511a6221cb8b80051291008e4aa806d00de01ac03896270b92249449088df00aa00940118949143624549fa935f00062392011c05f00aa014c0378071000b178c002400180461d9c000402380be0004a4b80e680030144007806d00de01ac03880232c4e190c000893708ca24acbcf8263126501468e6800080471d7c000400f80be2532000c05f129a01ac038800f0046000422388df00da014c027806f12ba589c492861f0c860cfc02e87ab2fc22452011c05f11be0154027823d10b215b44a6812b12ba249449b89330c3e56849179504801f017c073844711be003c02d865b129a257448a81db0192243a007c05f00d60004037800f00464ecca028833083d008e02f88df00da01ac029804f00a201bc0388919129a2574b1389210d820d1430f897902860dc404589148003017c16580e703464c8c9a7805f129a0b2c036806f00d601c402a804f11be068c99188592c4e00940118165064e2474073834f0aaa10a4bbd80010462233c31b890f0efa2574bf689428597068c8e6932283470db40d141f182b607c20d1c8df04d6068c20495b885931d6c001429380aa01445fe919c80bf1dbc00782932646017c02a804f0ca20f8c222405f8ede0a4c16482d300aa237c028805f12461554012802302ca25240d986d90c8e4efc48742c98eba01b4035806f00e2589a149c75d05260b243b78a1e8527248416988df009e0a4c487834728a622f48d88a1d250a24941cf891485270b4c1498915250a233c3be93b512850b263ae82d311be01b4035806f00e20b24165834f0ed6589c490895524fa1ae406088cf24fe24943be862d27e60b6e487966b12310b2e3b5804f00a22484036806f00d601c43ae96270ae2237c02a805f12aa030449282cb15921e5419942cb92aa15c4036805300a201c449985190ab613d4165905705de448a164c2d30eba01b4035805500de01c4b1389491242248c32686970dba25544a189330c4a0b22169c76512b90b3e321880084c7167c2c68262859b47443a0429384260a4c329933a859701540289187208e12f48c6405b86be016a164c4f5047d0b062b18cfa83a3158467d405b80b6279c0e842bb8aca33ea15ac055009e0e3a159d38b0e610a9e3b58a50854352f4252800d09c90a7637087e2852b0444221816485175afc5d1414b8ede0a2a043d429079e49e40fa86ef0cae5a94241837b0296021c14a843d01a21ee214ac48306f6052ca1482950dde195cb5283cf24f207d4043846d284d0a563879428851f5a2ca14428ba85249e40fa850d284d095e8da82568133211c04c425f90261cba0e6c649039908c61ec8230842b18ec10a813c847b013c02a8cfb256e039a118c63b0279088619f88132a0907f63718a8e839b1b840e687fa83db53f49b58bc281930d1c11840138c6a1c9400980c883330abc36e87a282d7161c11e414d8ab2217c46987990a41022e32f868e808707b4332403b8ece1d940458551029a15548e5816b0eb21d8c001812b0fea0c0c22687630146155431081991702282c01d920f00864a5c21081fd10722b1a0fecd6d06ea2aca0ccd2a30e2a06620b5c12b0ec61d645288a4514a6295cb89815391a6029e425952281171b2439c94970c625024265850502a6029c43a808a82a71b2439c86310c0a17f439088ef02d5029ea048759029a029a0a7d2792852281c4fe40a7814e141c644408b8d921ce42fe8603087e1424045414d8eb2053415881530aa215543b18765021e4a7c0018ab9025628f4528977b11a6212ca918aa715161dec53c414d82a615442aa84830d921c8409b8107029a053c36786ef066253841968217043a1d94087834f13720d9c3a488d3109607f430a8a27095107f608787650aa2) (ReplayFast.packedGroup 6 0x26e4278876318de1d9c01d805300ea05c492588d30fca29ccaf18b7680771d8c0878765001a009c35493a7137231bca4b87410076233c1a78171156e49b419683d502aa149201dc7210d92039401384cd0d521344284850509061b2401d804d0e020cc424d8617070e08f2026c03b00d60134b08809880d7525c31c830f006e01c4b0881b8809b1d943b1800d0bb2525c3b3810f2c22070ca85836b06da1c5c8c2846101be2bb201dd4972aea04b41958099044635540618894804f1c8436484f1001a1d8c0878c6f0906525c3b28767026e067c15b82b9004e23942aa8003007601ac192812d289204ac528864325460b344698447089a1f94443884b23d62adc534829b1545009e013800d09061b243908137064a1d943b185d906da063412a40278e421b242418137057214242828027253e039c0b34027874a003439086c9090604dc15b819f025a27ac26582b909e21d943b185d90ece043c3ac803504460cbc04b8027009a296c029817122d2176433f40538ab204aa026c7630e12041444a40278ec617641ba804d0e22296a006c7650ec6009c042800c809b1c5c55c9190801b053c013804d0e421b2424186ef026e0ae4a4b87650ec60dac09693310dde003402984eb13ae04a20a7c0270eca1d8c2828509029d013601381650e421b2424186ef009a04da082c9ed020a5ff2026c2b7009a4a7cb72404d85720c94194804c810b0214040814e82cb1c8436484830dde04dc15c82b7292e1d943b185fd0c0a1cdc4dd816506c60034ab9835903a5059637785e327fe17340eb83a906b2284c94f4053801a580c9c740278d921d943b387630eb2009c0b291af0bfa014c38094e123b24a7c354836d003e2ab453585ce80a705543ac87670ade26a43648ff50ec6043c56094970eca033cb0881c3050207643218741119e49b415a812b00a62df45748b1b2bf62dda15acac10c861d0446a877f119e49b4468883711a620fc15a8393194e32a42808cac856b32745aa88851935076687c91811e5208bc5784165ac22076415a81d902ca009cb0887370d921c84178813706460ae40a141d9804e1cdc364872124ca076417c834f06d60bc4192813702fa2b3448982ec83b34e9c32c81d900010be63ac8767292e04b4a9d89a905f10ad61969567065e1aa415c8223056a00d217cd611025a070ca4b87650ece043c3ac81550ec615bc44a8171156e27b490791e514710bc635496110e6e525c1a7836b06ce0bb410b830f03720cc2176c7590ece15bc4d49611292e1d9408787630386534c3848aed02562bcc578976b15c9037e3b1812b14be2994bb58a62804f1b2439080df0ece04aca4b8765021e1d8c013961100ea026615892212e9620ba013d40505621b3c2ac802700a60554b3593fb06620d9c1118098804f156442e8861109e235418e87412546192c5d08c3f1806308c35d84f508f2009c17692aa81bf0ac409b820f06ce037a14dc29b179a5a7c64b429bae2e26645df41c18ece04aa03ad4970c7204b4b088a4906d60db41b39613037259ac03a81c083730c94609807d1ae104b631c94970372477c03e829b1825020eac088d325ee1b442d5861d0d76545ca8e94a30b7209fc0d492630ece525c512844d07da30ac8db8bda80633374097812d094a00c40418396851f1bbc2b683ab010e0a3c8f642ef8a8a473a174c9f92c790b760b1819c85b72c540608b1285a70cdc9ae42cb8426071215ac6572edd086610c83e502790a9e310861d19d50406322820d02010a56346852084f33ed42b98fba80ab015485890af0ae642d213bc50d0471021e1d5808684ab095452b829514a20a0452a8279147609dc45e91e9118a212c97b8999147a2904beb8a43280a28fc6248a4c84e7156c139429584aa295c14a8a3d0502295413b88bd23620ad214ac27914760a0452a8277117a47a412a8a5714825f5c52188c30fe2501451f8a4d0ed60d0c0c58a5284f30a0452a8277117a46c412a8a57148209e49428a3c84f30a0452a8a4104aa295c13b88bd236209e4521835329ba294431a8c89054e084c3b4829484f31c9c1408a5504ee22f48d8825514ae29049428a3d04970d64a028291049605dc13c42bb8c965a0a15ad28514810a9e15a8a530502295412a8a5704ee22f48d88a41251e0a9a15ac28114aa095452b8277117a46c437986d12e261d04528863f0c9618d451e8c8903b62732140c25514ae0aec51e8281147e1d8c5298a410ef60ad214ac25505290aee15d825517610aee15d8a3b058308741ac829123ba28c412542bb850228fc3b18a53149a57ec52042b58eca294214ac1c514b50a061408a3b0c72095452b87650ec629445298c89280a085c5268ab90ff10a4e2c285990b3a165411c428184aa295c3b2876314a2294c6449405147a2ae41409517149909de9da8a4c84e71db40954265a566058c879800084c71b3423942558eb229543ae875b14a2294c30f86b9246629344618837118a221c3af812b0eb6294c2808a470ada229451e8a412632120c3dc8a4e83ff1ae40ff400180020a52009c0010025064e0008192805b00040164039800200e2084c0010211083e000820e847b0004180401f8002007a0b7c00102dd07be00081ee81630004058401d800200720e8c001130d073e00088be834700043db419d800220820b2c00112e5)) (q (ReplayFast.packedGroup 6 0x1fe592873b00a6000c03f8ba70d820d149f9939910b64b0445e8b6f1736021c23b80a3273901fe28d8729001a05a4044807b82f60cdc84640558906078a025c6fb04a901260018254806f230c46893a08067525c1cb400f842e003c00480f5042e58940198081036e0dbc0049709012e03d410b803724ca00046b0403799ca06742a14033801203d410b962506da4ecca4d93bc801f0db4197400985360024007821704da20143b68552801f0a0c025826106da55d411940099ada4d3414d876d039e09841238009064a526c5e797428013002414d8217100a09b437f800e8013091c01b803305361c9c02a8049064a0db40048107252101261239575276601249de4055848e085ca70966b0662012654c81fb2d4d00ce14d82170066012402a96a71ac10156123821700922f3c076404980660a6c10b96f904da09c4a8096a70662012437484e902161db43094049853635ac019824704e254040249651042e5a9c19896f904da35b40258261019a1b0c22283bf075a098c23a404b8eda0a6a024c2df23ea1b9c0cf4037979e00da019c24703f60f3410b96f90bba0a6c105826d100a35b4130949b065600cc0c98e2480671db4373800f00f6007a004c377064a0a6c3b6820b042e5be413688051ada091c00481fb0dfa003c00f84e707864ea42ee400985360334123826105be35acb289501001200cc05d825480670a6c6b68d6b26da01fc03e843b153200ccb0f84e90759002614d876d0256085cb7c820b0536091c13082df0eda35ac1138d6d100a09b400480491102015416382788093079c07086f30256220402a85750af23c840bc81810a2900263b682df0166012c0248c61136a00242ba902081670b7c0f380e106ee02cc3b6834f0de60c4c3fe8d4104d21e1c957881710060c1402a878118f231d463b889118b60d24a3d4261a3a60a6a05dc0b3017632040c087af1dfa3afc74e82611de5097612e8b62833b478c0ce853109210a6e6b582172df20a6c105880506da477c9de87710502210c08885a502ce125a14dc2172df2082c4028281050735a412a428185261dc2138c217048e2f3c1b3832a84c701f454e420b9ad60d6c090d6df277901be8e7801e80230dd414f8011053e0a8c3b5837502d61d743b2820b02420dc43b786830e2e112c05689a902562204284850500dd04861ba876b02d60a6409091370ce21a0c27141218242082e152829f275a595c1ba876b02d61dbc338820b025505ae0b5806484bb2d542ae8b56847b1b44131971284230d4c15786dd13e907de36d87be83eb09940af41e58ebe04aa0efc91d03ed076635e82be83a71aec8f0405f80be0b720d2c5590349065e2ac8196828f1b840a341c382d610b201fc727007d021e0439542802b164c00a407ba85249e40fa83ab010e195c222827103ae1bbc8f6807b2bc106e619f89d2831b07942344183967a2cac19e8ae082f72d3c3b18b5082cf4ef48ef956f000102fe05f8af482cb2a5c12a414f8da20d5454696d4829b5b3c3b8412d825a1ed40bb413784222dfa096c12d18020c5c0bd8eb2825b3e9476680a903063002090c37504d5041633089c481cb120c15040df90ee28f204cc35b041d021615d889b2e05020e22784a480eb05542d140718cb6076a035c61d105900562cd801480b32ca43d28af68087158cbb6403f89120ae409b403b87b207a2013c0a70299003601d8763021e1d9c3218027001a525c02c803f1712010c30e8a910c8601ac6738cf91112264a035c64307aa4dfc0a68d0b1096202a021cd072f3e33d201fc10f0ece190c013875913525c4c469884b007e010c3e486628087009c3ac87671352043cb8988d3109620fc0069497025a0d3c1b5951d100a020c0548c5319dd00feb088763021e1d9c01387590ade26a43b2800d0bb2525c36487290e4200fc31c82c1042e04b437881df069e0d9c12e91250ff2458c82e8083024100fe8c2971311a220dc469884b0da2190c18987c9079203ac01f8aed045208b487d8f2d05ae070a01fc84b110e4bdc35d937726ca5e4c47685b9007e0edc0218145058a0d2c47188172d3a25ec3c340598ec6043c3b38643004e1d642b789a90eca00342ec949706261ca403a837f054e1d0446988d125ee212c41b8b7d00e21aec9bb93652f2616e48c283c90cc600fc021881f058a0d2c075897510360a0a013c00d0ec6043c63794970ece1d6401d8643004e2e24bfd874111a6221c4258b930c3a2e2463795230792325c67c827f14364cbc60e81c700b1009e3b1810f0ece00ec321800d18de009c035874111a623444438837010634b465897172f0230dca028c7081071d8c0878c6f0c861d04468883711a6212ca4b9523192633cc50d978118365014635407199d6548c68b406b80a62dda013c03b004e120ca4b87650ece043c038855500a601ac9d3929f0cbe1aa415c84970c2613a2038c03b021e009c364867507124cc2035c10f02e2020a01dc00d0ec6043c637876500761d9c0268b9900d650145d086bb0c8e283c237406b8eca043c3238b3913da1d24469888726322c2a01dc7651721009e0068763021e31bc3b285d90d921d9c39084f101ca009c35484cd274e26e401d8ba117322ce44f6804d0e92234c4688887106e2e4435d88ad2e3e4172026c0531986346a01dc765021e003401386a9274e) (q (ReplayFast.packedGroup 6 0x46c4b899581118620dc0398077280a01bc0a8407780ee01bc0a4407780de2c02039c03d0e520c3202fc255008a1ae430f9233117a46c4b8985552b02230c46288870e32017c039972d128e04d448d8b2b166e0cfc0a7804f00eb197c57d4073808a04cc037c55b239a04aa02fcb452faa2cc2022c04504aa017c001806f0e9a1d4c039820f169d01ce0398af300f62e9c12a805f00de1d4c3a6855503e201d2039c07b174e011412a805f000601bc0399519117a4a5c3a9874d0aaa4ecc5a78b930d7e06e403ad6e716f901be022807b0619017e03d8ba700de01d45d480a300be1a0203ac07b174e095403b8af328a6231444387df068e187c59d8075161a0324bac8221088e2d7c5a78c8b06b60e644c6829d173501d659d807b174e095403b8af328a622f48f488c5068e01bc9e286eb173616b43208079164a50145a7820903e24de44398b7d07a201d203cc07b174e095403b8af328a6231497b8c49172501de391806f04aa01ec5d3861f00ee0d7414887430426081203bcb3b161a08845a793c106b64ef4592898d24920d145cd8195222501be0378ba904aa2cec03b8079169e0d6c03e865b024101f60378ba904aa2cec03b8079169e0d6cb1a8b3b00f62e9c38c8077164a0aac12a88a311861b040378ba900f22d3c1ad898d17364ff423b85ad008a2e245b780210aae12c42608b7d0cb65c6c1f196c702c6151494880c301aa3afa03cc07b174e2c9445188c5110e230c15586c10c3e1c641108b0d278a1b3c37586ed17362dbc32086df097e16fa03bc07b174e09540378ba900e6546446288871676187c03b8b4f04422c349e286cf0dd61bb45cd8b6f004202d432082250b7d01de03d8ba700e601145c493c1280a0d6cb688af3161a263437680c9173622a40108573032a443a039c347067e5dd2037c07b008a19849464045808a1d9c5d34045808a017e35f8b92808b01143af8ba91676017ca0297fd272d017e3af804501462cec12a861f05262ea43218b2500fe0d145be947b105601b41a785552aea210c02f404584aa1d7c5d48b4f067e5ce459d403d8526473a019c72f0e621a2434585eb00e60c7a018c0e50061005e0058770801b1c4c910400b802e003403d800b292e0b6200bc25500f6003400b800b00660304095873b0ec6000c3b287f5007a0bf45a24033806604ac12a80170ec6000c03d800b007a0bf459840338eca2ce2006c00d0ec6005c0698254802f005c12a800d0d9a151c16886cb019e027a00bc00b0eca1d8c03d8255292e00cc060812b00de325403b8bbf0c46005c02280cc80ef01ec00580c1292e095431c97e3191e15640ad81a5010a0d3c9148bfa80df01ec00580c10eca2ce403d800b01820954310803d166201162a382fd0aaa08f459a403d81121cca019d497001601ec3688033007a332466783d50e76280c03c8053277100ce12a86cd0ec6151ca9c82d105fa328c037838d008a151c94a839b00664e4a037c547239d00f6a4b825500161d9403d803d168a283466583d50ab21b444c193b8807b2d14a4b8255001601ec39980891681005e19d855913121cca005c25503821d943ac8ba50016036c3ac807b089a02bc00b80f5172d005e06d844d001602bc11385710eb20fac00b803d0a8e01dc78f8eff050a0dd403740778ba2595c8a0403d802e036c226800b0452036c00580af072254e200bc10f01b61d64005803d089a02bc1f587630452089c00b80c50ba2281c8bc403d889a02bc3178627112e20ec3ed96a107ea33442fc9752802f06a411489171e223c5450392048017036c2b8875907d6043c03d87630e42038422680ed10fe18e441a97e30016040408581a9007a2aec00b962b00ee43f4124819b03e6521c363807d04f6281c869919f1f16450c0eb818909f6306488f407781b602a422686210eb209fc313889710765a845c040178c722aecbf180772cfa091c1ba8371002d042e35d844d01ea29dcbc380a90c8a207497b8899116e189c280827f283e30a2080cd2104a2342207ac62101e9002ebf1863901b611343108759021e01ec0058abb0522507c0d480a9172e03d635d8a772f0e17c443e400b8c4203d46908cdb166a31140ad820d0c8a002a07ac44d0c4204046468caf01ea3022080c3eb106a113431096e5162206d46928b4b01eb1c741ea810081db03843ac8af70c721d6406d810f00f61d8ca9c8aa9141605a45a98b810ae2000c22683eb04a22ca45b983370906421c043908f077a4812070c7591749036e3ac949716c501ee03d82548113156438a407b80f602244e787630eca2e843b38b890eb22d7c0518153249901ee3b1807b164a273c08694052ff902264e7876300f62c943b38b89081600345be8b4f032e2cea00bc72105aa488406d801704d501ee3b1876717121d6439482bd00060384006808902d25fec03d40e18ece1d8c15e80d380060bf2066ccc719d902ee4828b4a8167158c1d5814b2dca139ca728238812f19b4339813c810318bc8db407f80fe1d9c592807f01022d3c28d8169174e0a4c0c840818a3600345d393f3117a46c4360939916de23141a2851b16764a14586835925a2025c3238080812f1b049cc8b6f0ac6025c13f837505322e843d584470472142c28780e6812f197c10e8359110e2dbc045827501a6071c09d8087115a2e6a040d20d1735) (ReplayFast.packedGroup 6 0x1ae437693c5014a1c94278849d00aa00a4154800103be027430d84412466111c45e88c723d21dfc2bd80ff27120cfc06f40cb85721ba4245856711ca478c27f80ca830f2e9407a9405223204520bac56d010905ce0dc82548023004412a413782ee35a4149819b00220ddc0ba8173030e0c9c09b41878022145a0bac533018a0fec674417380220ddc0bb826f026f025c3884123811a278443d410f97322e9496088cf0efa4c545c840d382762cfc4ca8b2e809b01345d240d1825600145b681ff16f502ce5888b0105d20522045c005021d01c619e8d2680430a5c068808a800b01c4443875d01ea00840a4813b0166034c3af812b00e2212c3ae80f500420524322898d0eb60d6c1b5810b000a04849a7952101ad00160108149041a01c43ae80f5000a033c09980c900e2212c97b875d01ea00840a486450b56187435d89970cc616e406b844703524ca4af7824681a704ec3af812b00e2212c3ae80f500420524322875b0ad615b40998121029e1b5c27a871d08f2032430e83e90cca0aa4157819501a6042a059c1012e2e0842038c1e501661d7407a8071089a035c406812304aa042c1ec865b004205243918191042a18ec10c813b10ee055409b856b00b5048e0108149021612b409d40b390be095406d865b0ae20d6c05996352dce05540a788eb024102ce06d87550eb64fec00140858906021a041c1c724f20212038c0710aaa203412a80830166042c0108149027621dc0aa83c68167042c01080b30291020e03881510242155cbdf814e80e3020c08580db2ea2048438e8083021621bc42f857f00e2035c1ea9275241e1a440aa802102921d7407a825502e605d41ad91df104a033a038c0830216036c12a835b041e01c4070875d01ea00840a4864502f6033c05686230192199c45081228107020c189880d0042052412a80b3826e21dc09d408390de15fc0c3875b02665df40a78569269e095432d89a50e2d008645280b301ae19743ae80f5029e00841ae875f02561d6c0998251024215ac1f196e7131a1a6412b808281671d7c05988a5029d02ce0598091024102ce11380b3282e08941648254844f042c11280e102561d6c09986d50d7a17dc12a422582560954a02810b2b42217441b875b0266140406442118eb604ca018c5030ac627c401882770b3a17ea018c465002a00c2105c6e703e908163b6805e83f74ed45cb41f78e4e1b34158810700aa017a0f9ca1104a902fe05f825483e34b040f3c8cf0efa4fcc12a415b8e5e1cc4343939e8067056cbca922f0065040eb15817708ce040a0ebc55d03ed075642588870cc2196c2b6828f1696008e369802283871e349a541c1874a23920a8c56b02a106f61ad80db000650320c4c56b300e5da20a8c0db250d052e936877d139504d6074825481df581c06440ed808a2e8206ec33f04a9036e3af80b38256036c05986eb0dca2cec09d8b3725aa5eb206dc0b30dca1bb407740b386b61d7435480d301b602cc37586e50dda4e9c19593eb11e204e406e837312f202b412a40dd84aa039406e89790f2609049d68c6281cb13d402280aa81b71d7435480d32d821bac37280f502660404067884d0291034e1ad93bc8167079406986eb0dca1bb4354835b277a1d740598ae117ae2f4c5ea8a2b2d822eb2059c6eb0dda2dac069825528a6231442586ed0d9e036c0728641133227040598c2081cb036c06982550eba514c46288870dda328498c8c2281b71aa4b6040d38dca1bb4354813506b64ef406981bd01b61af40c480ed0eba0392076c6eb0dda03b40a886e5026a1b3c32086232cd24dc4a97824f029506f637686a906b64ef406986eb01da05443728135280a052c3ae884d01c9015e4e0925700ad02ce9da8db9118a57b4b754043808602ca05dd72d017506de2ac8680836b1ae491a9729272d0696be49567065e0cb43068223057226120d0c22104a902fe0d080be833b4ed491a8d04829b1c64a01400b801605320cdc00b050102b600580ac8107002c0414137801604da0c1c00b030502fe00580be832b002c145419180161f0a0c4c00b17910606005833882ff002c1c2417d8016350a0bdc00b2d7d05e600581c2811f002c047417180165e620b4c00b266d05460058ca4829f002c5b8414b8016309a0a4c00b161d04ee0058b3c826b002c689413380162e9a090c00b16fd043e0058baa8217002c5a8410180162e7207ac00b174503b60058d0c81cb002c68740e180162c9a06dc00b18d9035e0058b6081a7002c5ec40cf80162bd2066c00b0c7903260058b94818b002c2a940c3a50a2caa01ac2b9006903060058bf6816b05fc5bc409f80160c32049c04517e50226948869f2e350216005907a80ff4ed45bb4043808649e41d5856301ad01a641b884b110e18b410492c70e32190436982530e06508406396970dea2704143828906fa024c28f83b5028a0f5c034407d80162dfc5c08b4504222cc203dc07b00fa3be41148ee680fb08bc11690e080f743b4895822b1e15002e3b3800a80f30f440ea401f81124a3a006c2b1001a007a03bc0871735001e00385cc805f1c6c8d893d90f1500a6017802902fa016a02fc7290cc2017c5c091cd0ee101cea028b1080df0d1412a405f808a1ae430f9233117a46c4ac088c3106e017c0378171166250140de406f808a1ae430f9233117a)))) (q (q (ReplayFast.packedGroup 6 0x7c00e80e1004e022c0b4928f11a220dc46992f70e4e123406496070266041c15b8035005231240674029844602e4a414027829e022c09d801f02d24a3c468801d01c21c6c36e812108f22054064401d811604ec00f8169251e234c443800501ae1c9c189940502e2007410b863b2632485c080401f800a035c00f8555269d007e045864302761b743a088d3000a035c00f801d04ca4e9a00fc08b0c8604ec36e874111a6221c00280d70e4e085c02a863b242e052409d9319020100760a4884b1332033a002c005003a073c2aa85610256022c014813b02a64a3a00ec029011604841ea801d004e04aa00ec121011600a43218103000a4a7c045813b02920d5c36e96d511a61f9400280290ac6020c43c80cf042e538419896e505521aa435982f30201001612a802901160554002812107d604ecb02801d280a0d6402a80ad0056033c0578039025605a400f403985263c4200ec08b0242038c0a7813b0dba05241ab96d500f2234c44396e502025c5c0188132800b00a4310808b02761b740b08163000a01540a483572daa234c443803901c20ac400e80c92632090c0ca4039811604ec0a483570dba5b54469884b005200e43b69523025500e6045813b06ae1b74b6a88d1106e00360778132800b00a4002800d239a027a006c255019e02bc1f5950b02c200a4002808b0eda04ac226800d02f200e40568f0d1e2604142ad812913e2053a01cc029089a1884393808b02761b741589405020e05ec0a7855b059d003612a8f1f1e22041405691cf260a0032014c08b027602c40a48357012200e4067802901be00441f5806529c201b4a2693dd06da06fc03d406581620524045813b06ae00e40678255015e0fac032950b1e1604e40564029811604840b4802880db01b40e7816b04a901961b68367011604ec058814906ae1b7404880df00221c9c0028155064e01e41f18255012e05440328137021101e6045812102d203ea01cc08b027602c40a483570dba02443938217022a00e40a1812102d201e2058c19b01624e9a0cdc255019e0d6410e80cb002209d4a02957902e60faca2380e10a2603220cac1010dce04ca081d79f029d006633080188003040c00041918cc20672072c66101c9025e04b800082d705ac0004013802600020c3d23d00010046008800082fb08ec000403980720002032c065000105ce1cf800082bf081c0004151840200020a1c1f90001045e3308116816302c4000414190620002092d7190001047e0dd8000822b06cc000410f835e0002084d207000103fe465800081eb4b6400040bd817a0002076c5d50001037e3b5800081b719ec00040d18cf20002066c6730001032e32980008157194400040a58c6a000204ec6330001026e3ae8000813319842ec40918ede0002040c661019900f635c86c1164900660008081012200f40a48019013215542418087025615549a78b0915fe015c583409980c230aa01ec0010102024400c803d160500662ac8053122205242578019241a2bfc0188b0902820112040c017162205245808273002e026428d80811352006412e40998002005c02f4091802e2c42040c51b010226a435c804c81032c44b108b0080c315645814035856e00d200bc25500c2005a003c6a9000d0156393824a809b1dbc076404b8a960932016c17d011500a61ea864b0e8e233c93685210d221a3404040178ebe1d6c0de4001802e1d7c00b876d174200b45a68ba50002146c59c804b16da48345cc804d1646283c0148b0b0cbe026c5788a7b1721013601681871699012e07a80170eda2e8435c8ba52732000201fc55927e2052c45e88cf252e0a543a04017802e000428d803f009a58d41a785550dda03d49e2835b0eb62c2c5a68ba1041a1ae4025403f81ea000409580550296233c00b803f0e5e22f494b8091174a26ac960925f069e2e640aa82c3002e1bbc07a810923be2c8c57887a51721024604897bf1699024607a80010e5e22f494b817280ab04ac00b8091117a01545d280f5013203745a6409981ea01840378b2281233af407a405581ea000494b91b124be26ac9608155062a0d3c5cc81a5169900fe01f80f4802f03d4000812b16da005c5d292bd007f1afc5c840178002146c3ad80d11741000600b8b7b090a03d401f8ba10d72000459c80910132095402a9233118622f441b91e916da2d340558457055e0cfc11097690ad62c2c0aa93c510e60c6c37585f305ca2e649b98b908133024401f87f48123005c07a803f17421ae40008b3900aa024491988c3117a20dc8d88b6d174a1be408a9405164502460a88b7a80ab0154095401781ea18ac5ae8055007e005c0488b7a80c3036c04c4055a39a2dea01fcb7b00aa2ce407a84850eb62e9401f9405033e2c2c3738357173251545c8403f964603d412a83450eb62e94362831301fe1c9408793f30dce082c45e803f02be46c415b8115043a092c066814280ab1d6c5a6802d974a2ce40f980f480534a1446887f700c24112000cb7b1672159c00080290fea000401482c3007a5cb45cc91cb269e1c9437486c502be27c421b81dd0552047c9ab8399138a07340929261189d00a6000803d002e1ba4065815e8003473c01e8569269e1bb49e283e32396196c0008267245a149c4e284408003551c01e875b1742472c0aa865b07c603d40958569005a) (ReplayFast.packedGroup 6 0xf8cb96811f16862bf432584488067029c462402d8032001400386c1004e1cbc45e91b100422a940618afc804f0014037800680430064013817f0042001400386c10e761cbc45e91b124fa048c0958021000a001c3608019004e05fc39788bd23624b0401683e30e4a155432384490db216b432f8035027a186c0198b4315ce0ab4466807108ee5c72019c12b000a001c00c8021004e05fc32386c10e5e22f48d88449258200b401a83e30e4a49f41a78555118a221c00e873b239600e40d380330dd2017c0a840398cbe1b64323873b07320e842e181c704ea09f4008837501ce109c04f8511110100d61f180050d821cbc45e91b124fa4b042aa91e9118a221c36c86470406086c10f805b02aa00345718b43006a0e642e18b2b05ca0bac4708b48806b0014360872f117a46c4960855507c6086c10f805b165600cc3748b4f120a2d22019c48b29665512016c019004e05fc00e873b00f9009e00e8019000a001c0138b4513622cc2013c021000a001c0f880210db216b400c8007025600142aa855b07c6009c00991cb0a7e187c5a184771199009e0aa812b07c6156c392802100320014003873b04aa4fcc45e91b124fa009c5a191cf006615140168b408067047c091402d800a015c5a44027800a001c12a93f3117a47a44628019152e0f8c2aa872513620ab418f820302864d3c09580a71659008600c8005000e2d2c4d88b36803b04ac0038019000a1b04029801d246622f48d889ab004e04340028053276e11dc09580070032014c0138021000a1b0400e9233117a46c4960929724be4af428d8255016a00cc00180871685007e00f8004804f00840028027005300cc12a4027800a1b0400e9233117a46c496092bd16862d2c07f928f165500860378004803f26f4022401d800a17942f4806f007d006600c8005000e1b04095873b04aa4fcc46188bd106e4a5c8d8801f250a00744d4928f00422d9437c80df16f900860958005257a497c5808155253d00760958005000e09549f988bd2362007c94286dd252e231497b8019003a1c9c36080270042014c92f89ab036e05541a797c92ec608740b9810f018a04b2013c005000e09549f988bd2362231497b8019003a4b04029802195d231245bb401f800a001c12a93f3118a4bdc010801d8032001400386c1025600745988053257a2cbc12a961100aa0d1442d96e51969007636e821700321c9c00280070d82007412a83450f4e037c0878003018a460200ec019000a001c095805500c2079c9424019800a001c360812b04aa0d149f988bd2362007402a801f0dba4a1408a80190f4d007e02a8afb0c961124597801f24fa4b041a7855502ce4ef4b9e81c0803b0014003825527e6231497b801d00432b846248b34803f5cb459b401d800a001c12a93f3117a46c41a286c10dba4a1400e80290f4e4b043a0863f069e001409593f311861fc4393801f043a00840af8047017a00d401382b902c20cca013c15f005a159c01340358556001409593f3118620dc36086f9006a00e447080df172500e606f8af2806b12bc17380df000603540448ec0803f00149f988c3106e1b0400f86f9006900a6002800704aa4fcc45e91b1250a230c3f8834500522b7400c8b07031600d606f8b0c805304ac1f1801d069e155439f8005000e09549f988bd23621b7446188c5110e08740f48035029a11dc29c80290022061c0e385c3073203440d340298cbe0f8c0148080806b00841a7855503a2058c32f813f07c607a410e81610ab600149f988c30fe200b49a78080805b0d3c00283450022057c0c39579004e5cb45c78aef0316122c06f8076804f0aac0028b55025e2b9c5b480af023606c417b401d82560014003825527e622f48d892850dba0d143608745272e49f42aa855b07c6007200fd7a916110076393801d043a0d6404b9168803b2c240928b00800f00140038af916264a14467877d276a2c7a003c007000a0594003825500aa02b2003c005163e1afc0038b152e722c4a003c12b000a2c7c98a88bd2362001c592801f004e2c6c00e821d118a221c32f81c501be0f8cb1e808116325cb48e78b210053101c12d4027800a04ac58f9315117a46c435f8007164a014c95e92c116322c8407f928f1625007e57c800516264a14467877d262a2c7a003c2db16260014a2188bd23624a1457c865f06b21bcc39d81ef013e4e9c94f80cd01b60ae45098007163e2414590401d80aa2c4c9428af8801b0ab4047831e800b022c09d86dd000a00b406f810b06a64934469884b0eda04ac0068255003a0384045813b0dba001401680df02160d4c92688cf238a1db4095819705a627bc090401d811604ec36e8005005a037c0858353249a233c8e2876d02560c2c12a9735032e033c090801d0c764d3c959855502aa59e40cc816f029202e49f7401d800a042c045813b0dba00b406f8353249a234c425876d02560036a9180d6800b032400e800d01c20c4c0b8813b000a035c00f88d1106e234c44380df02661aec98c810107de053c0488050801b04ec00280d7003a007c468883701be003200fc09d01164a1401d8148803b001406b87270276022c00e876d0266007c0708027250a05240e480cf2bf60322013c0e111a220dc077401f803a1db40998313011604ec36e82b102e20d5cb6a806b0191007609d800501ae)) (q (ReplayFast.packedGroup 6 0x2ca400294f9118e1dfc45e9297118a212c443883f042e09541a2805516220024005c2310cae4c645cf4009800e0154588864502562e045b180c5110a11341a6855522ea09fc00780091b0603e408b400180260034003800501be2ea405186b90022230c41b800b000e004c000884716a500460fd800480170bd437b4001800a001c009800d01be2ea435c831301462cfc15780110256095419f944304be22f4588929723d200640058b81141606e44d3831f00e215541a7820315ee03d4914800104d9002e095800504aa001c06f8ba9067e510c45e91e90d720c4c392801b0016111c00e81552566472c5b18b730c5613d41598555078d0076002831b00e20d3c0be8af680371c94065812b000a001c5d49443118620dc35c87ff0dee479c27882f516e6472c0ef8111104650bc1ef4019800a037c5d48255067e510c46287df107e2cfc35c825f16220abc4af89630c36029404e80d115ee2d8c5cb820900e203cc057899b2b1259cc0ac8157069e06a40d681ab014200ac48b87e72f420a32009c09b001b0064012801d001a011400d816d00320014095801f01ca2eec00280450026230a00fc045002e1c8c00286b90c3e2d0c496893116d60abc3208a2b04aa2c040e1833f2a0a2d5446288c3117a07240348ae68037007400c8017000a003402286b90256187c00f9235003600844c680250aaa008c09a8b428043006400f801b000a003402286b9246a0074095835d04aa22f494b801700422cacad08b2e8043005c002861f004600845a14023808a1b5c4618837000a1ae40728063151d00861108b00803f006400e800d02560954ba68025002e0114002861f1776230c45e883723d2007c1108b430a022d2200fc56b06ba0d3c00b800515fa0f1c19f93e080370074002800d008a1ae4095923516622d9446186d701ca006a00ec019002e001400680450d721c6491a88c3106e0074452802502ea2604002861f161206845a5401d803205d4366801908ee078c002800d008a1ae491a88c5004a212c4438017008a001430f865b0ada22940d181d5004606845844019800a003402286b90256187c0038719167e258c4af805f01462eec46288c3110e212c41b8019095e00745cf8cbf11265a5c96a80c7028e198c0e5814505c213ec22a91f1284204c43c1401d801a001c59f800500be028c00c804517761ae430f86ef003a007c3f98477033e04d45a9401f801a001c59f800500be028c00c8555010900760068007167e001402f80a300320abc1f78b528033011409580051776230c41b884f0a361ae40038b731352039423c8a8f08ae0b8c263400d800e1d6c18582d503520014a0a8b96800f001c00280dd000a006430f8007001a04ac00e825514225414462884b2a460bbc596401d825600140038019132a001412a8a11165d006600c8007001a04ac00e80df16761cec1898005166a1afc00f809503064d6446188bd118e20dc8d887bb239e5cb48e58545166e055412a8b2d03a64b040578184803f007c002401d8032001c0068005003a007e05280dd000a2cd4312805d05962bea00ec12b000e0c4c00c80df000a2cbc0c18b3b166a4c5435c88c3106e479a00cc00703e60012003c00d000e04ac002801904aa007400f8021250a233c3be93b528a6045457640218256001c0068019003a12140cf86cf280a0ac40028b070c4a4ed446180df10ce2c3200fc01d090a067c367800501be2cec59a82b10c4a4ed443388c2803b146c00281f7003a2cbc2a686bf1669007639d94050a3600140fb80b3090a067c02f86e7000a0d5c9cb86bf14362e3a00cc00d0256001459586dd0032187c3218b490d7e1a040e18555269e2d0200cc0df001a2cac5a78019000a02ec5a44019969e04ac5a184f50ab6001435c8b2b0dba00dc009c837155d003600c8013000e1b340958005003a014c0eb814b001a233c45e89ab25824a5c1a7925f02aa4fec5958b4316961b74947975f01da2d245a78c070ffe0e242789330803b00145a28b31280a2c0c94288cf0efa4c545bb4019800a00640f98b308033004c09580290009004e00280dd025600140098019003a2cac36e8b490d7e06dc06f401d800e004c00c80530256001406f8cc102aa4fecb35834f1356233c3be93b5000a036412a4019800e00640024013800e00140098019968a2cc4a028b03250a233c3be807e8027001c095800500a6004c09c8b4f27ce2d0a009c73b0146001400980192cd64ecc0aa834f0e550066002873b01460fbc00c86bf0d722e4a00cd405000a1cec8dd815527f60d3c481862d016e2b72009c005003e1cec0518b2b169e1ae401b881d017e001439d80a51692189454a808d2c462aea006c0530296233c0ad40078e76006400e8007030201f2003c12b000e00640108027005a0014360872f118620dc0068b2b2e5a2d0c37c80df169d003600382ad000a04ac4d880190042009c009802d0d821cbc45e91e923620f8cb968b2f0db6156c224802f0be611dc00681550a7e095406f8002805b001439d89952e5a2d0c4d880d280270014003812b004e008439d802d1362004cb9680d280270084b968005000e00b44d88b2f01be04ac0028007005a0ab436080270e5e22f48f491b1089217cc18f81550092004a016c005000e1b0409580270e5e22f48d88725004200640168b410066) (q (ReplayFast.packedGroup 5 0xc45ad8007009900260008003000a1db402f80010eda013436880050d72000c321861f00ce4d2c2aa88c51186212c41b96af000a00042b880030eda013435c934b118a221c2d2800b0086251c004400b80060014000804d0d7258842b8893100131ae49a588c5107e262c461883710965884368861f07920bec11f89af01f9001e3688005177622f48d8924d118a212c443861f0e325c540da969d2d46013c12c807480070244000c00700021d6c0494001800e005c000800302fe04ac00286b900122c4c58a8adf055e4d641048071117a05548f48319095a0d3c57c88a503122c640fe8b1a8013001435c812b0006001c00b80010012002c5958ae1055a472403881552c6a2cbc36a8a8f03122cc2005c001000e000c0958009002e05fc007800b2c6a0032005c00b000a0d4456e862d03da13d4b1a8b00801f001435c8007002e0004001817f0e5e04ac0038003114a001435c88c3106e1be457387cb16d1003600286b9001d002e00286b9002e002c452800d001f2b8c5a191c926d61be2006c0050d7219dc45886f92f9a2b9a005c2ab000a1ae4005946307a5002e00b800515c6049c8e44009802e05fc04d834f000a1ae400b97d3118622f441b91e92f022caca8f8ae08007001c00b8001000a002401e8255152e000c04d8045001601140028bbb118620dc01297810089002e0028bbb118a221c00b8b13162a097c57c835d10a226340e3969d164100263ad80078002001c0048b9700b20012004c009000e2cfc0008b29001a1c9415580050d82001c0958255068a4fcc462883f00162d4c12f8b1105222aec12390fd0c36029431d80a902ee50745b1834f089a50acbdd400b800a09549f988c5110e1b04003800b0282001c02a8b110c8a001430f80130255002e02a8b11042e1c94005400d801200040038b29167e001436081a9001a2c4400781150022027c00c81f50a8a1bfca5e40198c8a04ac00280070027070c5b14011800a18945cb400f800e2c440008b29000a2d4c09194230fa6037c089400d842606a4392800716520aac00286c104aa015454b93f316a6230c3f881d91752037c30f81c507c6197c122818d069e0db49c4815504d50026002800700022ca459f82ab0012037c5d48113001a2bdc4708b96801b00140038b290d8200345b180ab03b62d4c060825f001e2c42006c005024e4f92004c12b000a001c5c08b3f00022ca4a7c809f118a22f441f91e900122d4c06084ad162200340078b63137e11345b983f30712063a007c1c9123a282c6e4400d800e0004594800529f22bdc59487cb172d0026003800915ee001c59480050f4a2e5a004c727000e) (ReplayFast.packedGroup 4 0x875f00020244003800300122e5a001c005000e000c5b1895f000215c42578031241a04740264009800a1afc12a800700062d8c0fd88bd252e23143f2800116e647345c083d5267a23740ae855516a60554005940505624fecb35800916220cc41a78af7002a07aa005c00704aa000c5b18b73000a00048e68b8108f216ac3158b290e3e2cfa004c25500064fec07b8be6800709540038001000a152c001861f001a2dcc8e68b8108ca11e45cb81fb0d7e231445e87df252e002c2aa80e90a422d4c2fc80090712347c20b8af701520d1c11b823500e62ca2004c003000a001c00081fb118a4bdc0048b968017000c0028007000207ec46292f7172e152c00580f0801b000c000854b000e00145cb81fb118a4bdc08c800b87120026a51876d1751001e0018643000a187c0008571000e0fac2a58465001600242b19411009610bc3b683730742013404c80f103261b441c481e1008208fc8d191611b7203ac1dd8145128224f49f6400b800a0004102800280130004001800500125c3c467877d276a4f9c3b68b928013000c0028b690d7e06445b48001000e152c0018009117a46c446292f729465c4c1c4855501e1001e00082930002001c004c76d0099001e0028009000e2d5400091cd27ce2d5a003c009124e00040018563241a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35106 : (runProg 6 (evenMask 217) (s35106,get4 s35106 0) p35106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5991 := (m.poolC false [5, 29] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h46 h52 h64 h74 h78 h79 h91 h94 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35106 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3583,(R (R Z7167 u46 46) u74 74),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),Z4596,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1961,(R (R Z5216 u91 91) u114 114),Z1961,Z1961⟩,⟨(R u117 Z2739 117),(R Z6342 u52 52),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3784,(R Z7351 u52 52),(R u68 Z171 68)⟩,⟨Z1186,(R Z4794 u78 78),Z1186,Z1186⟩,⟨(R Z2105 u42 42),Z5415,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2904,(R Z6660 u46 46),Z2904,Z2904⟩⟩,⟨⟨Z387,(R Z4040 u78 78),(R Z7574 u46 46),Z387⟩,⟨Z1418,(R (R Z4928 u15 15) u79 79),Z1418,Z1418⟩,⟨(R Z2268 u42 42),Z5798,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u128 Z3085 128),Z6826,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z666,Z4182,(R (R Z7763 u46 46) u94 94),Z666⟩,⟨(R u65 Z1689 65),(R (R Z5035 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,Z6082,Z2481,Z2481⟩,⟨Z3341,(R (R Z6999 u52 52) u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3625,Z7222,(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R Z4674 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2005 103),(R Z5279 u114 114),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2756 53),(R Z6453 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3832,(R Z7419 u46 46),(R u65 Z214 65)⟩,⟨Z1224,(R (R Z4843 u78 78) u114 114),Z1224,Z1224⟩,⟨(R u106 Z2179 106),(R Z5477 u91 91),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2934 121),(R Z6732 u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4064 u15 15) u79 79) u91 91),(R Z7623 u46 46),(R Z514 u15 15)⟩,⟨Z1473,(R (R Z4947 u15 15) u79 79),Z1473,Z1473⟩,⟨(R Z2316 u46 46),(R Z5827 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6871,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4247,(R Z7837 u46 46),(R u65 Z843 65)⟩,⟨(R u103 Z1796 103),(R (R Z5051 u15 15) u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2498,(R Z6150 u74 74),Z2498,Z2498⟩,⟨Z3412,(R (R Z7058 u74 74) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3677,Z7257,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1115,(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),Z1115,Z1115⟩,⟨(R u103 Z2027 103),(R Z5300 u114 114),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2807 53),Z6524,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,Z3875,(R (R Z7451 u52 52) u94 94),Z277⟩,⟨Z1291,(R Z4885 u78 78),Z1291,Z1291⟩,⟨Z2202,(R Z5506 u91 91),Z2202,Z2202⟩,⟨(R u57 Z2953 57),Z6761,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4099 u15 15) u79 79) u114 114),(R Z7674 u46 46),(R u4 Z563 4)⟩,⟨Z1517,(R (R Z4967 u15 15) u79 79),Z1517,Z1517⟩,⟨(R u106 Z2375 106),Z5865,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3232 u64 64),(R (R Z6897 u46 46) u74 74),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z914 u114 114),Z4310,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1853 68),(R Z5101 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2635 u52 52),(R Z6226 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3470,(R (R Z7085 u74 74) u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,Z7296,(R u4 Z154 4)⟩,⟨Z1151,(R Z4761 u78 78),Z1151,Z1151⟩,⟨Z2056,Z5332,Z2056,Z2056⟩,⟨Z2859,(R Z6594 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),(R Z3978 u78 78),Z7503,(R u4 Z345 4)⟩,⟨Z1343,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1343,Z1343⟩,⟨Z2234,Z5584,Z2234,Z2234⟩,⟨(R u57 Z3014 57),(R Z6791 u52 52),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z644,(R (R Z4118 u15 15) u79 79),(R (R Z7728 u46 46) u52 52),Z644⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5000 u15 15) u79 79),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u103 Z2429 103),Z5998,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u128 Z3301 128),Z6952,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z970,Z4390,Z970,Z970⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5176,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2717,Z6304,Z2717,Z2717⟩,⟨Z3534,(R Z7123 u74 74),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7189,(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),Z4614,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1965,(R Z5221 u91 91),Z1965,Z1965⟩,⟨(R u117 Z2743 117),Z6370,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3792,(R Z7357 u94 94),(R u1 Z176 1)⟩,⟨Z1198,(R Z4798 u78 78),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5428 u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2917 57),Z6678,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4044 u78 78),(R Z7586 u52 52),(R u1 Z405 1)⟩,⟨(R u96 Z1432 96),(R (R Z4932 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2272 106),(R Z5806 u114 114),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 Z3091 128),(R Z6837 u52 52),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z771,(R Z4195 u91 91),(R Z7780 u52 52),Z771⟩,⟨Z1712,(R (R Z5039 u15 15) u79 79),Z1712,Z1712⟩,⟨Z2485,(R Z6106 u74 74),Z2485,Z2485⟩,⟨Z3355,(R Z7023 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,Z7233,(R u65 Z28 65)⟩,⟨Z1087,(R Z4690 u114 114),Z1087,Z1087⟩,⟨(R u103 Z2011 103),Z5284,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2760 53),Z6466,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z228,Z3839,Z7429,Z228⟩,⟨Z1235,(R Z4847 u78 78),Z1235,Z1235⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z5482 u91 91) u114 114),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z2938 121),(R Z6736 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4074 u15 15) u79 79),(R Z7641 u52 52),(R (R Z540 u79 79) u91 91)⟩,⟨Z1490,(R (R Z4951 u15 15) u79 79),Z1490,Z1490⟩,⟨Z2321,Z5836,Z2321,Z2321⟩,⟨Z3158,(R Z6878 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z864,(R Z4254 u91 91),Z864,Z864⟩,⟨Z1805,(R (R Z5055 u15 15) u79 79),Z1805,Z1805⟩,⟨Z2507,(R (R Z6162 u52 52) u74 74),Z2507,Z2507⟩,⟨Z3418,(R (R Z7066 u52 52) u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,(R Z7263 u52 52),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1124 u94 94),(R (R (R Z4743 u15 15) u78 78) u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2041,Z5305,Z2041,Z2041⟩,⟨(R u53 Z2819 53),(R Z6548 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3879,Z7468,(R (R Z303 u15 15) u39 39)⟩,⟨Z1302,(R (R Z4890 u78 78) u114 114),Z1302,Z1302⟩,⟨Z2216,Z5525,Z2216,Z2216⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6769 u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4104 u15 15) u79 79),(R Z7688 u94 94),(R u68 Z580 68)⟩,⟨(R Z1521 u32 32),(R (R (R Z4973 u15 15) u79 79) u114 114),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2382,Z5954,Z2382,Z2382⟩,⟨Z3237,Z6912,Z3237,Z3237⟩⟩,⟨⟨Z926,(R Z4337 u91 91),Z926,Z926⟩,⟨(R u68 Z1860 68),Z5131,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2648,(R Z6256 u94 94),Z2648,Z2648⟩,⟨Z3488,(R (R Z7091 u46 46) u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3758,Z7304,(R u4 Z158 4)⟩,⟨Z1163,(R Z4772 u78 78),Z1163,Z1163⟩,⟨(R u103 Z2060 103),Z5339,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z2884 u52 52) u64 64),Z6610,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3987 u78 78),Z7513,(R u4 Z352 4)⟩,⟨Z1349,(R (R Z4913 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2238,Z5680,Z2238,Z2238⟩,⟨(R u121 Z3028 121),Z6800,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4126,(R (R Z7739 u52 52) u94 94),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1640 96),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2439,(R Z6014 u46 46),Z2439,Z2439⟩,⟨(R u128 Z3307 128),(R Z6967 u46 46),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u4 Z982 4),Z4414,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),(R Z5193 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),Z6314,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3546,(R (R Z7131 u74 74) u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R Z7198 u46 46),(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),Z4638,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1969,(R Z5229 u114 114),Z1969,Z1969⟩,⟨(R u117 Z2748 117),Z6406,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3809,(R Z7388 u46 46),(R u1 Z192 1)⟩,⟨(R u96 Z1210 96),(R (R Z4812 u78 78) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2126 121),(R Z5447 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),(R (R Z6694 u46 46) u52 52),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4053 u15 15) u79 79),(R (R Z7593 u46 46) u94 94),(R u65 Z430 65)⟩,⟨(R Z1444 u91 91),(R (R Z4936 u15 15) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2278,Z5813,Z2278,Z2278⟩,⟨(R u128 Z3096 128),(R (R Z6844 u46 46) u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4218,(R Z7794 u52 52),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1736 u42 42),(R (R (R Z5043 u15 15) u79 79) u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u128 Z2490 128),(R Z6118 u74 74),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3375,(R Z7038 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z7243,(R u65 Z32 65)⟩,⟨Z1095,Z4714,Z1095,Z1095⟩,⟨(R u103 Z2018 103),Z5289,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2781 117),Z6482,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z249,Z3859,Z7439,Z249⟩,⟨(R u121 Z1268 121),(R (R Z4870 u78 78) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2190,(R (R Z5488 u91 91) u114 114),Z2190,Z2190⟩,⟨(R u121 Z2943 121),(R Z6740 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,(R (R Z4087 u15 15) u79 79),(R Z7646 u94 94),Z546⟩,⟨(R Z1498 u94 94),(R (R (R Z4958 u15 15) u79 79) u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2328,(R Z5841 u114 114),Z2328,Z2328⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6888 u74 74),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z882,Z4282,Z882,Z882⟩,⟨(R u4 Z1822 4),Z5074,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6202,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,(R (R Z7072 u74 74) u94 94),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R Z7279 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1128 u94 94),(R (R (R Z4747 u15 15) u78 78) u79 79),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2046,Z5310,Z2046,Z2046⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6554 u46 46) u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u103 Z317 103),Z3883,(R Z7475 u46 46),(R u103 Z317 103)⟩,⟨Z1316,(R Z4897 u78 78),Z1316,Z1316⟩,⟨Z2223,Z5565,Z2223,Z2223⟩,⟨(R u57 Z3000 57),(R Z6777 u52 52),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4110 u15 15) u79 79),(R (R Z7695 u52 52) u94 94),(R u68 Z592 68)⟩,⟨Z1564,(R (R Z4977 u15 15) u79 79),Z1564,Z1564⟩,⟨(R u106 Z2391 106),Z5970,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u128 Z3245 128),(R Z6922 u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z941,(R Z4350 u91 91),Z941,Z941⟩,⟨Z1871,Z5158,Z1871,Z1871⟩,⟨Z2663,Z6272,Z2663,Z2663⟩,⟨Z3495,(R Z7098 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3762,Z7323,(R u68 Z163 68)⟩,⟨Z1172,(R Z4782 u78 78),Z1172,Z1172⟩,⟨Z2070,(R Z5397 u114 114),Z2070,Z2070⟩,⟨(R u128 Z2894 128),Z6632,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4003 u78 78),(R (R Z7527 u46 46) u94 94),(R u68 Z366 68)⟩,⟨Z1363,(R (R Z4917 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2242,Z5692,Z2242,Z2242⟩,⟨(R Z3050 u91 91),Z6809,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z653,Z4143,(R (R Z7752 u52 52) u94 94),Z653⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5027 u15 15) u79 79),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2454,Z6042,Z2454,Z2454⟩,⟨(R u128 Z3311 128),(R Z6978 u46 46),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨(R u68 Z1002 68),Z4486,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,(R Z5202 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2728 53),Z6324,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3566,(R (R (R Z7135 u52 52) u74 74) u94 94),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3602,Z7206,(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),(R Z4651 u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1973,Z5250,Z1973,Z1973⟩,⟨(R u117 Z2752 117),Z6422,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3828,(R Z7401 u94 94),(R u65 Z207 65)⟩,⟨(R u96 Z1217 96),(R Z4824 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2167 106),(R Z5453 u91 91),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2930 121),(R Z6721 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4060 u15 15) u79 79),Z7618,(R Z462 u42 42)⟩,⟨Z1469,(R (R Z4943 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2293,Z5818,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6853,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4238,(R Z7819 u46 46),(R (R Z806 u78 78) u79 79)⟩,⟨Z1765,(R (R Z5047 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u128 Z2494 128),(R Z6138 u74 74),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3384,(R Z7047 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3671,(R Z7252 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1103,Z4730,Z1103,Z1103⟩,⟨(R u103 Z2023 103),Z5293,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2788 117),Z6502,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z264,Z3866,(R Z7447 u94 94),Z264⟩,⟨(R u121 Z1280 121),(R (R Z4877 u78 78) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2195,(R Z5500 u91 91),Z2195,Z2195⟩,⟨(R u57 Z2947 57),Z6750,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4094 u15 15) u79 79),(R (R Z7650 u52 52) u94 94),(R u4 Z555 4)⟩,⟨Z1507,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1507,Z1507⟩,⟨Z2342,(R Z5856 u114 114),Z2342,Z2342⟩,⟨(R Z3209 u94 94),(R Z6892 u74 74),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z895,Z4294,Z895,Z895⟩,⟨(R u4 Z1833 4),(R Z5082 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2582 u52 52),Z6214,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3441,(R (R Z7078 u46 46) u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3733,(R Z7285 u52 52),(R u4 Z144 4)⟩,⟨Z1134,(R Z4752 u78 78),Z1134,Z1134⟩,⟨(R Z2052 u39 39),(R Z5319 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2845 117),Z6570,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3943,(R (R Z7484 u46 46) u52 52),(R u4 Z335 4)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z4902 u78 78),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2228,Z5571,Z2228,Z2228⟩,⟨(R u57 Z3010 57),Z6784,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z607,(R (R Z4114 u15 15) u79 79),Z7720,Z607⟩,⟨(R u96 Z1581 96),(R (R Z4995 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2404,(R Z5989 u94 94),Z2404,Z2404⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6940,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z966,(R Z4366 u91 91),Z966,Z966⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5163,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2713 u114 114),(R Z6286 u52 52),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3527,(R (R Z7114 u46 46) u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,Z7337,(R u68 Z167 68)⟩,⟨Z1179,(R Z4787 u78 78),Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z5402,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2899 128),(R Z6646 u52 52),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4028 u78 78) u114 114),(R Z7561 u46 46),(R u68 Z373 68)⟩,⟨Z1398,(R (R Z4921 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2252,Z5699,Z2252,Z2252⟩,⟨(R Z3075 u64 64),Z6820,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z658,Z4170,(R (R Z7757 u52 52) u94 94),Z658⟩,⟨(R u1 Z1663 1),(R (R Z5031 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6066,Z2472,Z2472⟩,⟨Z3323,Z6986,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z1010 68),Z4502,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1954,(R Z5208 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2735 53),Z6332,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3577,(R (R Z7143 u52 52) u74 74),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R (R (R Z7168 u46 46) u52 52) u74 74),(R u1 Z5 1)⟩,⟨Z1023,(R Z4598 u114 114),Z1023,Z1023⟩,⟨Z1962,(R Z5218 u91 91),Z1962,Z1962⟩,⟨(R u117 Z2740 117),Z6350,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3786,(R Z7353 u94 94),(R u68 Z172 68)⟩,⟨Z1189,(R Z4795 u78 78),Z1189,Z1189⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5417,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u128 Z2905 128),Z6662,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4041 u78 78),(R Z7576 u52 52),(R u1 Z389 1)⟩,⟨(R Z1419 u32 32),(R (R Z4929 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2269 106),Z5801,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3086,(R Z6827 u52 52),Z3086,Z3086⟩⟩,⟨⟨Z669,Z4186,(R (R (R Z7764 u46 46) u52 52) u94 94),Z669⟩,⟨(R u65 Z1692 65),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,(R Z6086 u46 46),Z2482,Z2482⟩,⟨Z3351,Z7003,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7223 u46 46),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R Z4678 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2007 103),Z5281,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2757 53),(R Z6454 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3833,Z7423,(R u65 Z218 65)⟩,⟨(R u96 Z1226 96),(R Z4844 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2183 106),(R Z5478 u91 91),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2935 121),(R Z6733 u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4066 u15 15) u79 79),Z7624,(R Z515 u15 15)⟩,⟨Z1484,(R (R Z4948 u15 15) u79 79),Z1484,Z1484⟩,⟨(R Z2318 u46 46),Z5829,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6872 u52 52),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4250,(R (R Z7838 u46 46) u52 52),(R u65 Z845 65)⟩,⟨(R u103 Z1797 103),(R (R Z5052 u15 15) u79 79),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u128 Z2499 128),(R (R Z6154 u46 46) u74 74),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3413,(R Z7062 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3679,Z7259,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1118,Z1118⟩,⟨(R u103 Z2028 103),(R Z5301 u114 114),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2808 53),(R Z6526 u52 52),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3876,(R Z7457 u46 46),(R Z279 u78 78)⟩,⟨Z1294,(R Z4887 u78 78),Z1294,Z1294⟩,⟨Z2207,(R Z5507 u91 91),Z2207,Z2207⟩,⟨(R u57 Z2955 57),Z6764,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z7676 u52 52),(R u4 Z564 4)⟩,⟨Z1518,(R (R Z4970 u15 15) u79 79),Z1518,Z1518⟩,⟨Z2376,Z5867,Z2376,Z2376⟩,⟨(R Z3233 u64 64),Z6904,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z915 u114 114),(R Z4314 u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1854 68),Z5113,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,Z6234,Z2639,Z2639⟩,⟨Z3471,(R Z7086 u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3741,(R Z7297 u94 94),(R u4 Z155 4)⟩,⟨Z1153,(R Z4764 u78 78),Z1153,Z1153⟩,⟨(R u103 Z2057 103),Z5336,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z2880 u52 52) u64 64),Z6602,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3982 u78 78),Z7509,(R u4 Z346 4)⟩,⟨Z1344,(R (R Z4907 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2235,Z5585,Z2235,Z2235⟩,⟨(R u57 Z3015 57),Z6795,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z645,(R (R Z4119 u15 15) u79 79),(R Z7730 u52 52),Z645⟩,⟨(R u96 Z1637 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u103 Z2432 103),Z6002,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z6953,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4398 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5177,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2718 u114 114),Z6306,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3539,(R (R Z7124 u46 46) u74 74),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,Z7191,(R u1 Z10 1)⟩,⟨(R u53 Z1033 53),Z4622,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1966,Z5226,Z1966,Z1966⟩,⟨(R u117 Z2744 117),Z6378,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3801,(R (R Z7358 u46 46) u94 94),(R u1 Z180 1)⟩,⟨(R Z1203 u32 32),(R (R Z4801 u78 78) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),(R Z5429 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),(R Z6682 u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4049 u15 15) u79 79),(R Z7588 u94 94),(R u65 Z424 65)⟩,⟨(R u96 Z1433 96),(R (R Z4933 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2273,Z5808,Z2273,Z2273⟩,⟨Z3092,(R Z6839 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z773,Z4198,(R Z7787 u46 46),Z773⟩,⟨Z1718,(R (R Z5040 u15 15) u79 79),Z1718,Z1718⟩,⟨(R u128 Z2486 128),(R Z6110 u74 74),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3357,(R Z7025 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,Z7235,(R u65 Z29 65)⟩,⟨Z1088,(R Z4692 u114 114),Z1088,Z1088⟩,⟨(R u103 Z2012 103),Z5285,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2761 53),Z6470,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z242,Z3840,(R Z7430 u46 46),Z242⟩,⟨(R u57 Z1239 57),(R Z4848 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5483 u91 91),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 Z2940 121),(R Z6737 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4076 u15 15) u79 79),(R Z7643 u94 94),(R Z543 u91 91)⟩,⟨(R Z1495 u94 94),(R (R (R Z4952 u15 15) u79 79) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2322,Z5837,Z2322,Z2322⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6879 u46 46) u52 52),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z871,Z4258,Z871,Z871⟩,⟨(R u103 Z1808 103),(R (R Z5056 u15 15) u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6174,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,(R Z7068 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3697,Z7265,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1125,Z1125⟩,⟨Z2042,Z5306,Z2042,Z2042⟩,⟨(R u53 Z2821 53),(R Z6550 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3880,Z7469,(R Z304 u39 39)⟩,⟨Z1305,(R (R Z4891 u78 78) u114 114),Z1305,Z1305⟩,⟨Z2220,Z5528,Z2220,Z2220⟩,⟨(R u121 Z2979 121),Z6773,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4106 u15 15) u79 79),(R Z7691 u94 94),(R u68 Z581 68)⟩,⟨(R Z1522 u32 32),(R (R Z4974 u15 15) u79 79),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u106 Z2385 106),(R Z5958 u74 74),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u128 Z3242 128),Z6914,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z932,(R Z4338 u91 91),Z932,Z932⟩,⟨(R u68 Z1862 68),Z5134,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2649,Z6257,Z2649,Z2649⟩,⟨Z3489,(R (R Z7093 u52 52) u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3759,(R Z7305 u52 52),(R u68 Z160 68)⟩,⟨Z1165,(R Z4776 u78 78),Z1165,Z1165⟩,⟨(R u103 Z2062 103),(R Z5357 u114 114),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z6614 u46 46),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3988 u78 78),(R Z7520 u52 52),(R u4 Z353 4)⟩,⟨Z1352,(R (R Z4914 u15 15) u79 79),Z1352,Z1352⟩,⟨Z2239,(R Z5681 u114 114),Z2239,Z2239⟩,⟨(R u121 Z3036 121),Z6803,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4130 u91 91),(R (R Z7744 u46 46) u94 94),(R (R Z649 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5024 u15 15) u79 79),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u103 Z2441 103),Z6018,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z6972 u94 94),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u4 Z984 4),Z4478,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z5194,Z1924,Z1924⟩,⟨(R u53 Z2725 53),Z6318,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3547,(R (R Z7132 u74 74) u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3598,(R Z7200 u52 52),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),Z4642,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1970,Z5232,Z1970,Z1970⟩,⟨(R u117 Z2749 117),(R Z6410 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3823,(R Z7392 u46 46),(R u1 Z193 1)⟩,⟨Z1212,(R Z4819 u78 78),Z1212,Z1212⟩,⟨(R u121 Z2128 121),(R (R Z5448 u91 91) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),(R Z6702 u52 52),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4054 u15 15) u79 79),(R Z7594 u94 94),(R u65 Z431 65)⟩,⟨Z1447,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1447,Z1447⟩,⟨(R u106 Z2280 106),Z5814,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u128 Z3097 128),(R Z6845 u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4222,(R Z7801 u52 52),(R Z784 u32 32)⟩,⟨(R u106 Z1743 106),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2491,(R Z6122 u74 74),Z2491,Z2491⟩,⟨Z3376,(R Z7042 u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R Z7244 u46 46),(R u65 Z33 65)⟩,⟨Z1098,Z4718,Z1098,Z1098⟩,⟨(R u103 Z2020 103),Z5290,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2782 117),Z6484,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z250,Z3860,(R Z7440 u46 46),Z250⟩,⟨(R u121 Z1270 121),(R Z4871 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2191,(R Z5492 u91 91),Z2191,Z2191⟩,⟨(R u121 Z2944 121),(R (R Z6744 u46 46) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4088 u15 15) u79 79),(R Z7647 u94 94),(R u4 Z548 4)⟩,⟨Z1499,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1499,Z1499⟩,⟨Z2330,(R Z5842 u114 114),Z2330,Z2330⟩,⟨(R Z3183 u46 46),(R Z6889 u74 74),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z885,Z4286,Z885,Z885⟩,⟨(R u4 Z1825 4),Z5076,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6206,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,(R Z7073 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,Z7280,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1129,Z1129⟩,⟨Z2047,Z5311,Z2047,Z2047⟩,⟨(R u117 Z2836 117),(R (R Z6556 u46 46) u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3884,(R Z7477 u52 52),(R u103 Z323 103)⟩,⟨Z1329,(R Z4899 u78 78),Z1329,Z1329⟩,⟨Z2224,(R Z5566 u114 114),Z2224,Z2224⟩,⟨(R u57 Z3001 57),Z6781,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z595 u74 74),(R (R Z4111 u15 15) u79 79),Z7699,(R Z595 u74 74)⟩,⟨Z1566,(R (R Z4978 u15 15) u79 79),Z1566,Z1566⟩,⟨(R Z2398 u78 78),Z5974,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u128 Z3247 128),Z6923,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z950,(R Z4354 u91 91),Z950,Z950⟩,⟨(R u53 Z1877 53),Z5160,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2665,(R Z6278 u46 46),Z2665,Z2665⟩,⟨Z3496,(R (R Z7108 u74 74) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,Z7332,(R u68 Z164 68)⟩,⟨Z1176,(R Z4783 u78 78),Z1176,Z1176⟩,⟨Z2072,Z5398,Z2072,Z2072⟩,⟨(R u128 Z2896 128),Z6634,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4004 u78 78),(R Z7528 u94 94),(R u68 Z367 68)⟩,⟨Z1367,(R (R Z4918 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2247,(R Z5693 u114 114),Z2247,Z2247⟩,⟨Z3052,Z6813,Z3052,Z3052⟩⟩,⟨⟨Z654,Z4158,(R Z7754 u94 94),Z654⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5028 u15 15) u79 79),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2459,Z6050,Z2459,Z2459⟩,⟨Z3317,Z6979,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4490 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1945 u46 46),Z5205,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2729 53),Z6326,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3568,(R Z7139 u74 74),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3603,Z7212,(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),Z4658,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,(R Z5252 u114 114),Z1974,Z1974⟩,⟨Z2753,Z6426,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z208 65),Z3829,Z7412,(R u65 Z208 65)⟩,⟨(R u96 Z1219 96),(R Z4825 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2173 106),(R Z5473 u91 91),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2931 121),Z6722,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z7619 u46 46),(R Z464 u42 42)⟩,⟨Z1470,(R (R Z4944 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2295,Z5819,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6854 u52 52),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4242,(R Z7821 u52 52),(R u1 Z814 1)⟩,⟨(R Z1787 u39 39),(R (R Z5048 u15 15) u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2495,(R Z6142 u74 74),Z2495,Z2495⟩,⟨Z3385,(R Z7053 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3672,(R (R Z7253 u46 46) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,(R (R (R Z4733 u15 15) u78 78) u79 79),Z1105,Z1105⟩,⟨(R u103 Z2024 103),Z5296,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2789 117),Z6510,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z270,Z3868,(R Z7448 u94 94),Z270⟩,⟨(R Z1282 u91 91),(R Z4879 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2196,(R Z5501 u91 91),Z2196,Z2196⟩,⟨(R u57 Z2948 57),(R Z6754 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4096 u15 15) u79 79),(R Z7656 u46 46),(R u4 Z557 4)⟩,⟨Z1508,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1508,Z1508⟩,⟨Z2344,(R Z5859 u114 114),Z2344,Z2344⟩,⟨Z3211,(R Z6893 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z901,Z4298,Z901,Z901⟩,⟨(R u4 Z1836 4),Z5086,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2585,(R Z6218 u46 46),Z2585,Z2585⟩,⟨Z3456,(R Z7079 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3735,(R Z7287 u46 46),(R u4 Z145 4)⟩,⟨Z1135,(R (R Z4753 u78 78) u91 91),Z1135,Z1135⟩,⟨(R Z2053 u39 39),(R Z5320 u91 91),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6578,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3959,Z7492,(R u4 Z339 4)⟩,⟨(R Z1338 u74 74),(R Z4903 u78 78),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2230,(R Z5576 u114 114),Z2230,Z2230⟩,⟨(R u57 Z3011 57),Z6787,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z609,(R (R Z4115 u15 15) u79 79),(R Z7723 u46 46),Z609⟩,⟨(R u96 Z1583 96),(R (R Z4997 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2407,(R Z5990 u94 94),Z2407,Z2407⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6941,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4368 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1903 117),Z5165,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2714 u114 114),Z6294,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3528,(R (R Z7118 u74 74) u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,(R Z7339 u46 46),(R u68 Z168 68)⟩,⟨Z1180,(R Z4791 u78 78),Z1180,Z1180⟩,⟨(R u57 Z2097 57),Z5410,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 Z2900 128),Z6654,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4032 u78 78),(R Z7564 u52 52),(R u68 Z377 68)⟩,⟨Z1403,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1403,Z1403⟩,⟨Z2259,Z5704,Z2259,Z2259⟩,⟨(R Z3076 u52 52),Z6823,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z660,Z4171,(R (R Z7759 u46 46) u94 94),Z660⟩,⟨(R u1 Z1668 1),(R (R Z5032 u15 15) u79 79),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6070,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3327,(R Z6995 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z1012 68),Z4506,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1955,(R Z5210 u91 91),Z1955,Z1955⟩,⟨(R u53 Z2736 53),(R Z6334 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3579,(R Z7145 u74 74),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,(R Z7178 u94 94),(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),Z4606,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,(R Z5219 u91 91),Z1963,Z1963⟩,⟨(R u117 Z2741 117),Z6358,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3787,(R Z7354 u94 94),(R u68 Z173 68)⟩,⟨Z1192,(R Z4796 u78 78),Z1192,Z1192⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5423 u91 91),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2908,Z6664,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z392 1),(R Z4042 u78 78),(R Z7578 u94 94),(R u1 Z392 1)⟩,⟨(R Z1420 u32 32),(R (R Z4930 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2270 106),(R Z5803 u114 114),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3087,(R Z6829 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R Z676 u46 46),Z4190,(R (R Z7766 u52 52) u94 94),(R Z676 u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5037 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2483 128),(R Z6094 u52 52),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3352,(R Z7005 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,Z7224,(R u65 Z25 65)⟩,⟨Z1070,(R Z4682 u114 114),Z1070,Z1070⟩,⟨(R u103 Z2008 103),Z5282,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2758 53),(R Z6456 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3835,(R Z7424 u94 94),(R u65 Z219 65)⟩,⟨(R u96 Z1228 96),(R Z4845 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z5479 u91 91),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2936 121),(R Z6734 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z517,(R (R Z4068 u15 15) u79 79),(R Z7630 u52 52),Z517⟩,⟨Z1485,(R (R Z4949 u15 15) u79 79),Z1485,Z1485⟩,⟨(R Z2319 u46 46),Z5831,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6874 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4251,(R Z7843 u46 46),(R u65 Z849 65)⟩,⟨(R u103 Z1802 103),(R (R Z5053 u15 15) u79 79),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u128 Z2500 128),(R (R Z6156 u46 46) u74 74),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3415,(R (R Z7064 u46 46) u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,Z7260,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1121,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1121,Z1121⟩,⟨(R u103 Z2029 103),(R Z5302 u114 114),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2810 53),(R Z6538 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3877,(R Z7459 u52 52),(R Z280 u78 78)⟩,⟨Z1299,(R Z4888 u78 78),Z1299,Z1299⟩,⟨Z2210,(R Z5508 u91 91),Z2210,Z2210⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6767,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4102 u15 15) u79 79),(R Z7678 u46 46),(R u4 Z566 4)⟩,⟨Z1519,(R (R Z4971 u15 15) u79 79),Z1519,Z1519⟩,⟨(R u106 Z2379 106),Z5868,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3234 u64 64),(R Z6907 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z916 u114 114),(R Z4322 u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1857 68),Z5114,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2646,Z6246,Z2646,Z2646⟩,⟨Z3472,(R Z7087 u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3754,Z7301,(R u4 Z156 4)⟩,⟨Z1158,(R Z4765 u78 78),Z1158,Z1158⟩,⟨(R u103 Z2058 103),Z5337,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6606,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3984 u78 78),(R Z7510 u52 52),(R u4 Z347 4)⟩,⟨Z1346,(R (R Z4909 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2236,Z5586,Z2236,Z2236⟩,⟨(R u121 Z3026 121),(R Z6796 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4120 u15 15) u79 79),(R (R Z7737 u46 46) u94 94),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),(R (R Z5021 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u103 Z2435 103),Z6006,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6961 u94 94),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u4 Z976 4),Z4406,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5186,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2721 53),(R Z6310 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3540,(R (R Z7126 u52 52) u74 74),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R Z7192 u94 94),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),(R Z4626 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1967,Z5227,Z1967,Z1967⟩,⟨(R u117 Z2745 117),(R Z6386 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3803,(R Z7359 u94 94),(R u1 Z186 1)⟩,⟨(R Z1207 u32 32),(R (R Z4806 u78 78) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),(R Z5430 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R Z6690 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4050 u15 15) u79 79),(R Z7591 u94 94),(R u65 Z427 65)⟩,⟨(R u96 Z1438 96),(R (R Z4934 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2274,Z5809,Z2274,Z2274⟩,⟨Z3093,(R Z6842 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4199,Z7788,(R (R Z779 u15 15) u32 32)⟩,⟨Z1724,(R (R Z5041 u15 15) u79 79),Z1724,Z1724⟩,⟨(R u128 Z2488 128),(R Z6112 u74 74),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3359,(R Z7027 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7238 u94 94),(R u65 Z30 65)⟩,⟨Z1090,Z4702,Z1090,Z1090⟩,⟨(R u103 Z2014 103),(R Z5286 u114 114),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2762 53),Z6474,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z243,Z3854,(R Z7434 u94 94),Z243⟩,⟨(R u57 Z1242 57),(R Z4868 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z5485 u91 91),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u121 Z2941 121),(R (R Z6738 u74 74) u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4085 u15 15) u79 79),(R Z7644 u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1496 u94 94),(R (R (R Z4954 u15 15) u79 79) u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2323,(R Z5838 u114 114),Z2323,Z2323⟩,⟨(R Z3180 u64 64),(R Z6881 u52 52),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z877,Z4266,Z877,Z877⟩,⟨Z1815,Z5064,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6176,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,(R Z7070 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3716,Z7269,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,Z5308,Z2044,Z2044⟩,⟨(R u117 Z2833 117),(R Z6552 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3881,(R Z7472 u52 52),(R (R Z306 u15 15) u39 39)⟩,⟨Z1310,(R (R Z4892 u78 78) u114 114),Z1310,Z1310⟩,⟨Z2221,Z5531,Z2221,Z2221⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6775 u46 46),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4108 u15 15) u79 79),(R Z7692 u94 94),(R u68 Z589 68)⟩,⟨(R Z1526 u32 32),(R (R Z4975 u15 15) u79 79),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u106 Z2386 106),Z5962,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u128 Z3243 128),Z6919,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z935,(R Z4342 u91 91),Z935,Z935⟩,⟨(R u68 Z1863 68),Z5135,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2660,Z6262,Z2660,Z2660⟩,⟨Z3491,(R Z7095 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3760,Z7309,(R u68 Z161 68)⟩,⟨Z1167,(R (R Z4778 u78 78) u114 114),Z1167,Z1167⟩,⟨(R u103 Z2066 103),Z5388,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u128 Z2890 128),(R Z6622 u52 52),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3994 u78 78),(R Z7522 u94 94),(R u68 Z361 68)⟩,⟨Z1353,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1353,Z1353⟩,⟨Z2240,Z5684,Z2240,Z2240⟩,⟨(R u121 Z3037 121),(R Z6804 u52 52),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4134,(R (R Z7746 u52 52) u94 94),(R Z650 u78 78)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5025 u15 15) u79 79),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u103 Z2444 103),Z6020,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z6976,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u4 Z987 4),Z4482,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1925,Z5200,Z1925,Z1925⟩,⟨(R u53 Z2726 53),Z6320,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3548,(R (R (R Z7133 u46 46) u74 74) u94 94),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3599,Z7204,(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R Z4649 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1971,Z5233,Z1971,Z1971⟩,⟨(R u117 Z2750 117),Z6414,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3826,Z7399,(R u65 Z202 65)⟩,⟨(R u96 Z1213 96),(R (R Z4820 u78 78) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2163 106),(R Z5450 u91 91),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2928 57),(R Z6704 u52 52),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4056 u15 15) u79 79),Z7599,(R Z436 u74 74)⟩,⟨Z1450,(R (R Z4938 u15 15) u79 79),Z1450,Z1450⟩,⟨(R u106 Z2281 106),Z5815,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3098,(R (R Z6846 u52 52) u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u96 Z803 96),Z4226,(R Z7806 u52 52),(R u96 Z803 96)⟩,⟨(R u106 Z1749 106),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u128 Z2492 128),(R Z6126 u74 74),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3378,(R (R Z7043 u74 74) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7248 u94 94),(R u65 Z34 65)⟩,⟨Z1100,Z4722,Z1100,Z1100⟩,⟨(R u103 Z2021 103),Z5291,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2783 117),(R Z6486 u52 52),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z251,Z3861,Z7441,Z251⟩,⟨(R u121 Z1271 121),(R Z4875 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,(R Z5493 u91 91),Z2193,Z2193⟩,⟨(R u121 Z2945 121),(R Z6745 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4090 u15 15) u79 79),(R (R Z7648 u46 46) u94 94),(R u4 Z551 4)⟩,⟨Z1505,(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),Z1505,Z1505⟩,⟨Z2334,Z5849,Z2334,Z2334⟩,⟨(R u128 Z3196 128),(R Z6890 u74 74),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z888,Z4287,Z888,Z888⟩,⟨(R u4 Z1827 4),Z5079,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2580,Z6210,Z2580,Z2580⟩,⟨Z3428,(R Z7076 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R Z7283 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1130,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1130,Z1130⟩,⟨Z2050,Z5312,Z2050,Z2050⟩,⟨(R u117 Z2843 117),(R Z6560 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3885,(R Z7479 u46 46),(R Z328 u79 79)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z4900 u78 78),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2225,Z5568,Z2225,Z2225⟩,⟨(R u57 Z3002 57),Z6782,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z599,(R (R Z4112 u15 15) u79 79),Z7718,Z599⟩,⟨Z1568,(R (R Z4993 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2401,Z5982,Z2401,Z2401⟩,⟨Z3263,(R Z6928 u46 46),Z3263,Z3263⟩⟩,⟨⟨Z956,(R Z4358 u91 91),Z956,Z956⟩,⟨(R u53 Z1879 53),Z5161,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2697,(R Z6280 u46 46),Z2697,Z2697⟩,⟨Z3498,(R Z7109 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R Z7333 u94 94),(R u68 Z165 68)⟩,⟨Z1177,(R (R Z4784 u78 78) u91 91),Z1177,Z1177⟩,⟨Z2082,Z5399,Z2082,Z2082⟩,⟨Z2897,(R Z6638 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z371 68),(R Z4016 u78 78),(R (R Z7529 u52 52) u94 94),(R u68 Z371 68)⟩,⟨Z1394,(R (R Z4919 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2248,(R Z5695 u114 114),Z2248,Z2248⟩,⟨(R (R Z3073 u52 52) u64 64),Z6818,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z655,Z4159,(R (R Z7755 u46 46) u94 94),Z655⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5029 u15 15) u79 79),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2461,Z6054,Z2461,Z2461⟩,⟨Z3319,(R Z6980 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z1006 68),Z4494,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1948 u46 46),Z5206,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),Z6328,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3570,(R (R Z7141 u46 46) u74 74),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7217 u94 94),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),Z4666,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,Z5255,Z1975,Z1975⟩,⟨(R u53 Z2754 53),Z6430,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3830,(R Z7413 u94 94),(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),(R Z4840 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2174 106),(R Z5474 u91 91),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2932 121),Z6726,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4062 u15 15) u79 79) u91 91),Z7620,(R Z466 u42 42)⟩,⟨Z1471,(R (R Z4945 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2308,Z5822,Z2308,Z2308⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6864,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4245,(R Z7833 u46 46),(R u1 Z823 1)⟩,⟨Z1789,(R (R Z5049 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u128 Z2496 128),(R Z6146 u74 74),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3386,(R Z7056 u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3674,(R Z7254 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1108,Z1108⟩,⟨(R u103 Z2025 103),Z5297,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2805 u114 114),Z6514,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3873,(R (R Z7449 u46 46) u94 94),(R Z275 u78 78)⟩,⟨Z1288,(R Z4882 u78 78),Z1288,Z1288⟩,⟨Z2198,(R Z5502 u91 91),Z2198,Z2198⟩,⟨(R u57 Z2950 57),Z6755,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4097 u15 15) u79 79) u114 114),(R Z7658 u52 52),(R u4 Z560 4)⟩,⟨Z1509,(R (R (R Z4964 u15 15) u79 79) u91 91),Z1509,Z1509⟩,⟨Z2346,(R Z5861 u114 114),Z2346,Z2346⟩,⟨Z3230,(R Z6894 u74 74),Z3230,Z3230⟩⟩,⟨⟨Z911,Z4302,Z911,Z911⟩,⟨(R u68 Z1848 68),Z5087,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,Z6222,Z2613,Z2613⟩,⟨Z3458,(R (R Z7080 u52 52) u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,(R Z7290 u52 52),(R u4 Z152 4)⟩,⟨Z1137,(R Z4754 u78 78),Z1137,Z1137⟩,⟨(R Z2054 u39 39),(R Z5324 u91 91),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2847 117),Z6582,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3973 u15 15) u78 78) u79 79),Z7501,(R u4 Z340 4)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z4904 u15 15) u79 79),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2232,Z5582,Z2232,Z2232⟩,⟨(R u57 Z3012 57),(R Z6789 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z622 u15 15),(R (R Z4116 u15 15) u79 79),Z7724,(R Z622 u15 15)⟩,⟨(R u96 Z1588 96),(R (R Z4998 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2413,(R Z5991 u94 94),Z2413,Z2413⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6942 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R Z968 u91 91),Z4374,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1905 117),Z5169,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2715 u114 114),Z6298,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3530,(R Z7119 u74 74),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3782,(R Z7343 u94 94),(R u68 Z169 68)⟩,⟨Z1181,(R Z4792 u78 78),Z1181,Z1181⟩,⟨(R u57 Z2100 57),Z5411,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z2902 128),Z6656,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4034 u78 78),(R Z7568 u94 94),(R u68 Z378 68)⟩,⟨Z1404,(R (R Z4923 u15 15) u79 79),Z1404,Z1404⟩,⟨(R Z2264 u42 42),Z5706,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u128 Z3083 128),Z6824,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z663,Z4174,(R Z7760 u94 94),Z663⟩,⟨(R u1 Z1672 1),(R (R Z5033 u15 15) u79 79),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6074,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3331,(R Z6996 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z1013 68),Z4590,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1957,(R Z5214 u91 91),Z1957,Z1957⟩,⟨(R u117 Z2737 117),(R Z6336 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3581,(R (R Z7159 u46 46) u74 74),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z7186 u52 52),(R u1 Z8 1)⟩,⟨(R u53 Z1030 53),Z4610,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1964,(R Z5220 u91 91),Z1964,Z1964⟩,⟨(R u117 Z2742 117),(R Z6362 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3789,(R Z7356 u94 94),(R u68 Z174 68)⟩,⟨Z1195,(R Z4797 u78 78),Z1195,Z1195⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5424 u91 91),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2914 57),(R Z6666 u52 52),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4043 u78 78),Z7582,(R u1 Z398 1)⟩,⟨(R u96 Z1431 96),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2271 106),(R Z5804 u114 114),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u128 Z3089 128),Z6834,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z758,(R Z4194 u91 91),Z7779,Z758⟩,⟨Z1706,(R (R Z5038 u15 15) u79 79),Z1706,Z1706⟩,⟨Z2484,(R Z6102 u74 74),Z2484,Z2484⟩,⟨Z3353,(R Z7007 u52 52),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7228 u94 94),(R u65 Z26 65)⟩,⟨Z1076,(R Z4686 u114 114),Z1076,Z1076⟩,⟨(R u103 Z2010 103),Z5283,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2759 53),Z6462,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z225,Z3837,Z7428,Z225⟩,⟨Z1231,(R Z4846 u78 78),Z1231,Z1231⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z5481 u91 91),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 Z2937 121),(R Z6735 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z523,(R (R Z4073 u15 15) u79 79),(R Z7633 u94 94),Z523⟩,⟨Z1487,(R (R Z4950 u15 15) u79 79),Z1487,Z1487⟩,⟨(R Z2320 u46 46),Z5834,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6876 u52 52),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4252,(R (R Z7844 u46 46) u52 52),(R u65 Z851 65)⟩,⟨(R u103 Z1803 103),(R (R Z5054 u15 15) u79 79),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2502,(R Z6160 u74 74),Z2502,Z2502⟩,⟨Z3417,(R Z7065 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,Z7262,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1123 u94 94),(R (R (R Z4742 u15 15) u78 78) u79 79),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z5303,Z2030,Z2030⟩,⟨(R u53 Z2817 53),(R Z6546 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,Z3878,(R Z7466 u52 52),Z281⟩,⟨Z1300,(R (R Z4889 u78 78) u114 114),Z1300,Z1300⟩,⟨Z2212,Z5524,Z2212,Z2212⟩,⟨(R u121 Z2976 121),Z6768,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4103 u15 15) u79 79),(R Z7682 u46 46),(R u68 Z577 68)⟩,⟨Z1520,(R (R Z4972 u15 15) u79 79),Z1520,Z1520⟩,⟨(R u106 Z2380 106),(R Z5947 u52 52),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3235 u64 64),Z6911,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z917,(R Z4334 u91 91),Z917,Z917⟩,⟨(R u68 Z1859 68),Z5130,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,(R Z6254 u94 94),Z2647,Z2647⟩,⟨Z3475,(R Z7089 u74 74),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,(R Z7303 u46 46),(R u4 Z157 4)⟩,⟨Z1161,(R Z4767 u78 78),Z1161,Z1161⟩,⟨(R u103 Z2059 103),Z5338,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2883 u64 64),Z6608,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3986 u78 78),(R Z7512 u94 94),(R u4 Z351 4)⟩,⟨Z1347,(R (R Z4912 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2237,Z5677,Z2237,Z2237⟩,⟨(R u121 Z3027 121),Z6797,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4122,(R Z7738 u94 94),(R (R Z647 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5022 u15 15) u79 79),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u103 Z2438 103),Z6010,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6966,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u4 Z978 4),Z4410,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),Z5192,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),(R Z6312 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3545,(R (R Z7128 u74 74) u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7197,(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),Z4634,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1968,Z5228,Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R Z6394 u52 52),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z188 1),Z3806,(R (R Z7360 u52 52) u94 94),(R u1 Z188 1)⟩,⟨(R Z1208 u32 32),(R (R Z4811 u78 78) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),(R Z5446 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R Z6692 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4052 u15 15) u79 79),(R Z7592 u94 94),(R u65 Z428 65)⟩,⟨(R u96 Z1439 96),(R (R Z4935 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2275,Z5812,Z2275,Z2275⟩,⟨(R u128 Z3095 128),(R Z6843 u94 94),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z780 u15 15),Z4206,(R Z7791 u46 46),(R Z780 u15 15)⟩,⟨(R Z1734 u42 42),(R (R (R Z5042 u15 15) u79 79) u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2489,(R Z6114 u74 74),Z2489,Z2489⟩,⟨Z3373,(R (R Z7032 u46 46) u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7242,(R u65 Z31 65)⟩,⟨Z1093,Z4708,Z1093,Z1093⟩,⟨(R u103 Z2016 103),Z5288,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2763 53),(R Z6478 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z248,Z3858,Z7438,Z248⟩,⟨(R u57 Z1248 57),(R Z4869 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z5487 u91 91),Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R Z6739 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4086 u15 15) u79 79),(R Z7645 u94 94),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1497 u94 94),(R (R (R Z4957 u15 15) u79 79) u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2325,(R Z5839 u114 114),Z2325,Z2325⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6887 u74 74),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z879,Z4278,Z879,Z879⟩,⟨Z1818,Z5071,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6186,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R Z7071 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,Z7275,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1127 u94 94),(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2045,Z5309,Z2045,Z2045⟩,⟨(R u117 Z2834 117),(R (R Z6553 u46 46) u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z310,Z3882,Z7474,Z310⟩,⟨Z1311,(R (R Z4893 u78 78) u114 114),Z1311,Z1311⟩,⟨Z2222,Z5559,Z2222,Z2222⟩,⟨Z2999,Z6776,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4109 u15 15) u79 79),(R (R Z7693 u46 46) u94 94),(R u68 Z590 68)⟩,⟨Z1553,(R (R Z4976 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2388,Z5966,Z2388,Z2388⟩,⟨(R u128 Z3244 128),Z6921,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z938,(R (R Z4346 u91 91) u114 114),Z938,Z938⟩,⟨(R u68 Z1864 68),Z5136,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2661,Z6270,Z2661,Z2661⟩,⟨Z3493,(R (R Z7097 u74 74) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3761,(R Z7322 u94 94),(R u68 Z162 68)⟩,⟨Z1169,(R Z4780 u78 78),Z1169,Z1169⟩,⟨Z2068,Z5395,Z2068,Z2068⟩,⟨(R u128 Z2893 128),Z6630,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4002 u78 78),(R Z7525 u94 94),(R u68 Z365 68)⟩,⟨Z1358,(R (R Z4916 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2241,(R Z5687 u114 114),Z2241,Z2241⟩,⟨(R u121 Z3039 121),(R Z6808 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4142,(R (R Z7750 u46 46) u94 94),(R Z651 u79 79)⟩,⟨(R u96 Z1649 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2450 u79 79),(R Z6022 u52 52),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6977,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u68 Z999 68),Z4483,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,Z5201,Z1931,Z1931⟩,⟨(R u53 Z2727 53),Z6322,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3550,(R (R Z7134 u74 74) u94 94),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3601,(R Z7205 u94 94),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),(R Z4650 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1972,Z5234,Z1972,Z1972⟩,⟨(R u117 Z2751 117),Z6418,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3827,Z7400,(R u65 Z206 65)⟩,⟨(R u96 Z1216 96),(R Z4822 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2164 106),(R Z5451 u91 91),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2929 57),Z6718,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z461,(R (R Z4058 u15 15) u79 79),(R Z7601 u46 46),Z461⟩,⟨Z1459,(R (R Z4940 u15 15) u79 79),Z1459,Z1459⟩,⟨(R u106 Z2282 106),(R Z5817 u114 114),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3102,(R Z6852 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R u96 Z804 96),(R Z4230 u114 114),(R Z7810 u52 52),(R u96 Z804 96)⟩,⟨(R Z1761 u114 114),(R (R (R Z5046 u15 15) u79 79) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2493,(R (R Z6130 u74 74) u94 94),Z2493,Z2493⟩,⟨Z3382,(R Z7044 u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7251 u94 94),Z35⟩,⟨Z1101,Z4726,Z1101,Z1101⟩,⟨(R u103 Z2022 103),(R Z5292 u114 114),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2787 117),(R Z6494 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z258,Z3862,(R Z7444 u94 94),Z258⟩,⟨(R u121 Z1279 121),(R Z4876 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R (R Z5498 u91 91) u114 114),Z2194,Z2194⟩,⟨Z2946,(R (R Z6746 u52 52) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4092 u15 15) u79 79),(R Z7649 u94 94),(R u4 Z554 4)⟩,⟨Z1506,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1506,Z1506⟩,⟨Z2336,Z5852,Z2336,Z2336⟩,⟨(R u128 Z3198 128),(R (R Z6891 u74 74) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z891,(R Z4290 u114 114),Z891,Z891⟩,⟨(R u4 Z1831 4),Z5081,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2581 u52 52),Z6212,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3430,(R Z7077 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3732,Z7284,(R u4 Z143 4)⟩,⟨Z1131,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1131,Z1131⟩,⟨(R Z2051 u39 39),(R Z5313 u91 91),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6562 u52 52) u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z334,Z3886,(R Z7483 u46 46),Z334⟩,⟨(R Z1336 u94 94),(R Z4901 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2226,Z5570,Z2226,Z2226⟩,⟨(R u57 Z3003 57),(R Z6783 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z605,(R (R Z4113 u15 15) u79 79),(R Z7719 u46 46),Z605⟩,⟨Z1571,(R (R Z4994 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2402,Z5986,Z2402,Z2402⟩,⟨(R u128 Z3292 128),Z6934,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4362 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1893 u39 39),Z5162,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2699,Z6284,Z2699,Z2699⟩,⟨Z3501,(R Z7112 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,Z7334,(R u68 Z166 68)⟩,⟨Z1178,(R Z4785 u78 78),Z1178,Z1178⟩,⟨Z2083,Z5401,Z2083,Z2083⟩,⟨Z2898,Z6642,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4026 u78 78) u114 114),Z7536,(R u68 Z372 68)⟩,⟨Z1396,(R (R Z4920 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2250,(R Z5697 u114 114),Z2250,Z2250⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z6819 u94 94),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z657,(R Z4166 u114 114),(R Z7756 u94 94),Z657⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2463,Z6058,Z2463,Z2463⟩,⟨Z3321,Z6985,Z3321,Z3321⟩⟩,⟨⟨(R u68 Z1008 68),Z4498,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u46 46),Z5207,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),Z6330,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3575,(R Z7142 u74 74),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7221,(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),Z4672,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,Z5257,Z1976,Z1976⟩,⟨(R u53 Z2755 53),(R Z6442 u52 52),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3831,Z7418,(R u65 Z213 65)⟩,⟨(R u96 Z1223 96),(R Z4841 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2176 106),(R Z5476 u91 91),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2933 121),(R Z6727 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z7621 u52 52),Z493⟩,⟨Z1472,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1472,Z1472⟩,⟨Z2313,(R Z5826 u114 114),Z2313,Z2313⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6870 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4246,(R Z7835 u52 52),(R u65 Z840 65)⟩,⟨(R Z1790 u39 39),(R (R Z5050 u15 15) u79 79),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u128 Z2497 128),(R Z6148 u74 74),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3388,(R Z7057 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3675,(R (R Z7255 u52 52) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1114,Z1114⟩,⟨(R u103 Z2026 103),(R Z5299 u114 114),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2806,(R Z6518 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),Z3874,(R Z7450 u94 94),(R Z276 u78 78)⟩,⟨Z1289,(R (R Z4883 u78 78) u114 114),Z1289,Z1289⟩,⟨Z2200,(R Z5505 u91 91),Z2200,Z2200⟩,⟨(R u57 Z2951 57),Z6759,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7662,(R u4 Z561 4)⟩,⟨Z1510,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1510,Z1510⟩,⟨Z2347,(R Z5862 u114 114),Z2347,Z2347⟩,⟨Z3231,(R Z6895 u74 74),Z3231,Z3231⟩⟩,⟨⟨(R Z913 u114 114),Z4306,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1851 68),(R Z5090 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2634 u52 52),Z6224,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3469,(R Z7084 u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,Z7295,(R u4 Z153 4)⟩,⟨Z1146,(R Z4756 u78 78),Z1146,Z1146⟩,⟨(R Z2055 u39 39),(R Z5326 u91 91),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6592,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z7502 u94 94),(R u4 Z341 4)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z4905 u15 15) u79 79),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2233,Z5583,Z2233,Z2233⟩,⟨(R u57 Z3013 57),Z6790,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4117 u15 15) u79 79),(R Z7727 u46 46),(R Z623 u15 15)⟩,⟨Z1594,(R (R Z4999 u15 15) u79 79),Z1594,Z1594⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5992 u94 94),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6950,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R Z969 u91 91),Z4386,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1907 117),Z5174,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2716 u114 114),Z6302,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3531,(R Z7122 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3783,(R Z7349 u46 46),(R u68 Z170 68)⟩,⟨Z1182,(R (R Z4793 u78 78) u114 114),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z5413,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2903 128),(R Z6658 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4038 u78 78),Z7573,(R u68 Z379 68)⟩,⟨(R Z1415 u32 32),(R (R Z4925 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2266 u42 42),(R Z5796 u114 114),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u128 Z3084 128),(R Z6825 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z664,Z4178,(R (R Z7761 u52 52) u94 94),Z664⟩,⟨Z1680,(R (R Z5034 u15 15) u79 79),Z1680,Z1680⟩,⟨(R (R Z2478 u46 46) u64 64),Z6078,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3337,(R (R Z6997 u46 46) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z1015 68),Z4594,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1959,(R Z5215 u91 91),Z1959,Z1959⟩,⟨(R u117 Z2738 117),Z6340,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3582,(R (R Z7163 u46 46) u74 74),Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35106 ok35106)
