import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s31351 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 963864884700430380) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 124808529707088) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 999887088542007322) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 117656804573212) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 138546787385396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 140752723673156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 679987) (lf 999903581619077182) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252850316) (lf 14362386518) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416508055) (lf 963882476886474828) (lf 12416508055) (lf 12416508055)) (node (lf 1098997070428668052) (lf 8191237151226128269324) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141304224653501) (lf 8191246178216592326704) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129237069837) (lf 1135009369000722460) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 1022421578413490188) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 828750302298963988) (lf 6376054863) (lf 6376054863)) (lf 3277079))) (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 11677466670) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 846767996055027750) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 1153029267081691162) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 1144008872278605868) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 1135009369000771642) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532684431) (lf 140752723869788) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566565) (lf 1044949473497514064) (lf 8389566565) (lf 8389566565))) (node (node (lf 29139004465171) (lf 15435874309) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511308769138242289688) (lf 9371909873022863589454) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 118211661586583) (lf 1153003977508569102) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358887615) (lf 8117504242315940200504) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12819112079) (lf 1035940071326973980) (lf 12819112079) (lf 12819112079)) (node (lf 35738356260921) (lf 1022424877082640398) (lf 35738356260921) (lf 35738356260921)) (node (lf 1585320401457315920) (lf 1153018271562596372) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375405))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 136351119769646) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 1044959919931719728) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 792724804620124198) (lf 7315693613) (lf 7315693613))) (node (node (lf 43433863553039) (lf 138547525812276) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416605713) (lf 136351925076026) (lf 35737416605713) (lf 35737416605713)) (node (lf 941365585509941392) (lf 720658413146783756) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66527500640313) (lf 8560081973902582349860) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 94561490010140) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 138552827412566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384921) (lf 6936768483318561112078) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 8117540273311982485564) (lf 3293443) (lf 3293443))) (node (node (lf 999903581619536014) (lf 125351037239324) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 8338874188302428700867) (lf 1022439171136667668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 1153042460818767892) (lf 128108474179749) (lf 128108474179749)) (lf 3359035))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 1035940071326974004) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 1130524465366270012) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449731119) (lf 936849888300892216) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 1135019265209892940) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 786496) (lf 12550824099) (lf 12550824099)) (node (lf 14832787653) (lf 8191093036038052151308) (lf 14832787653) (lf 14832787653)) (node (lf 1153058410180837560) (lf 8117423167627042734118) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14563877013) (lf 102258474123292) (lf 14563877013) (lf 14563877013)) (node (lf 35738221977629) (lf 139653412798566) (lf 35738221977629) (lf 35738221977629)) (node (lf 8389369933) (lf 7674728318260832927758) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 1153035866970128452) (lf 3326221) (lf 3326221))) (node (node (lf 125905692565667) (lf 837764092583641132) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 1022413882771505178) (lf 56630687948871) (lf 56630687948871)) (node (lf 1044962122311188646) (lf 7674692293861860409366) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3260741)))) (node (node (node (node (lf 286731) (lf 3277145) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 125355869110316) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 127558583844968) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 7010510430214329516058) (lf 909421) (lf 909421))) (node (node (lf 1812062219) (lf 126452763508764) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 1117018059967332404) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300559) (lf 1022439174492110918) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007219) (lf 972885282389688388) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 125353251864672) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 1144026463994642508) (lf 12819161239) (lf 12819161239)) (node (lf 52232775721031) (lf 1153035863212032012) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445872513900345131228) (lf 1153035865627951152) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569877) (lf 117653516058652) (lf 51131384569877) (lf 51131384569877)) (node (lf 69823216705583) (lf 1022435872064864268) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699579599) (lf 936836693356052500) (lf 140202699579599) (lf 140202699579599)) (lf 3375389))) (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 927837187193028654) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 1022438072832983078) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 8191345245313766752282) (lf 2056431) (lf 2056431))) (node (node (lf 81000834017446539126980612) (lf 95666572099630) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 113262180548666) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781587041621250719886) (lf 140753059471464) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16712114405) (lf 1044953871544025176) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836929063844724740) (lf 1117019160351539302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 126457662455886) (lf 1531963) (lf 1531963)) (node (lf 972895731106496662) (lf 747685508603494414) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153061709118423230) (lf 8191345261806441168952) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 12819062935) (lf 1144026463994478620) (lf 12819062935) (lf 12819062935)) (node (lf 11806208975238779568176) (lf 1022438071222370318) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 811043) (lf 7674692292762348781588) (lf 811043) (lf 811043)) (lf 3522861))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 918836583665713204) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140365) (lf 1022420481854636088) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 1044926383753330726) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961593105863934074886) (lf 12483338298) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318524526761) (lf 112156629106752) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 8191048000041778364428) (lf 1728595) (lf 1728595)) (node (lf 141303956283625) (lf 8191201135623248773156) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677910037) (lf 963864884028997660) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 15435874400) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 6936804512115580141582) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 1153043563014766652) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 139646433230876) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 1022407285433204758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003056068993060733092) (lf 828750302433181718) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506491))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 13825065012) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 1044959920737026108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718415) (lf 140749837697080) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 113258758144078) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 1144039658134208576) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482329) (lf 8191147079233580695564) (lf 16443482329) (lf 16443482329)) (node (lf 2089211) (lf 6936804530807277813808) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 125351036878876) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 138001326563388) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555702301) (lf 1153040261392826382) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260687) (lf 1153035867104346182) (lf 3260687) (lf 3260687))) (node (node (lf 1026913085091496068) (lf 1135001672419278892) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217821735768226848774) (lf 1044959918455324698) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498665) (lf 7674701301061115166742) (lf 57731273498665) (lf 57731273498665)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 139649520484396) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 846766896543399972) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 6936804518712649908250) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 1105948) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 1135033558256894004) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606508239) (lf 1022439175163199568) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859795) (lf 972886381901316166) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1106016) (lf 14161191059) (lf 14161191059)) (node (lf 104465954029718) (lf 139651667968076) (lf 104465954029718) (lf 104465954029718)) (node (lf 103367511432038939215151174) (lf 720657313769357326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9335178535360133824700) (lf 1153043562209460272) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164998020038557708) (lf 524316) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325179) (lf 140752723214348) (lf 17114325179) (lf 17114325179)) (node (lf 139652943757518) (lf 140748226986004) (lf 139652943757518) (lf 139652943757518)) (lf 3260709))) (node (node (node (lf 172037) (lf 3457383) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 963865984212058158) (lf 15637881001) (lf 15637881001)) (node (lf 630859) (lf 1022420481317765168) (lf 630859) (lf 630859)) (node (lf 1859755) (lf 828752502127525924) (lf 1859755) (lf 1859755))) (node (node (lf 112711552835723) (lf 113258623778868) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 9150548933142830039098) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 7010402336126691033100) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 140752253616220) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 16644087928) (lf 1237015) (lf 1237015)) (node (lf 11584834534455803985946) (lf 139651802185806) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287348809) (lf 855771899660582926) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304291885304) (lf 1153025970828460092) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 14966841499) (lf 13825064988) (lf 14966841499) (lf 14966841499)) (node (lf 1441187618913452080) (lf 140754333843470) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1859747) (lf 7674701299961603538964) (lf 1859747) (lf 1859747)) (lf 3391797))) (node (node (node (lf 204807) (lf 3449251) (lf 204807) (lf 204807)) (node (lf 33538393350181) (lf 12482723892) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301387) (lf 882808887701962812) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484269) (lf 855780696961564720) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745239183) (lf 126452763508800) (lf 11745239183) (lf 11745239183)) (node (lf 97318457376912) (lf 113256140750912) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761491) (lf 846764700271607820) (lf 1761491) (lf 1761491)) (node (lf 136905641238713) (lf 6789194543922755797030) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972893717) (lf 1116987273641295900) (lf 5972893717) (lf 5972893717)) (node (lf 68723839311931) (lf 1144052852273938528) (lf 68723839311931) (lf 68723839311931)) (node (lf 1558297154291384346) (lf 7969840194643703595022) (lf 1558297154291384346) (lf 1558297154291384346)) (node (lf 3227913) (lf 8191291221909447508030) (lf 3227913) (lf 3227913))) (node (node (lf 11476983971) (lf 1117019159478976540) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 1022424877619511318) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 140748227002390) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375425))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 103915728511117) (lf 1035945568885194804) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854107422429315212) (lf 1022438074443595838) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 972880884343177276) (lf 974965) (lf 974965))) (node (node (lf 11879456911) (lf 1117005966212005966) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 16912449600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449493) (lf 1153022669072302092) (lf 16443449493) (lf 16443449493)) (node (lf 1711436585663037532) (lf 7231970450385677025328) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10404224881745549475850) (lf 138546787024924) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 68723570745373) (lf 1022401787203895308) (lf 68723570745373) (lf 68723570745373)) (node (lf 16913244364) (lf 720658413683654676) (lf 16913244364) (lf 16913244364)) (node (lf 3195157) (lf 1153042464845299792) (lf 3195157) (lf 3195157))) (node (node (lf 10846892702916925472774) (lf 9297996777246626889772) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127007486173379) (lf 124806382223408) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196222757367775272) (lf 1153035863883120662) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 1135002771930906670) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1022439172210409508) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 8117414153830718210074) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 963864887183458348) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 1135043453861691444) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 1044959922616074328) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 140750777221190) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 15301640199) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542169) (lf 8486466157483194499150) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610110881991) (lf 8191020979543525720078) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884563509310) (lf 7969840217733447778360) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966595739) (lf 927853678659469340) (lf 14966595739) (lf 14966595739)) (node (lf 1564847) (lf 124805308334094) (lf 1564847) (lf 1564847)) (node (lf 53332555800657) (lf 1153012774004375572) (lf 53332555800657) (lf 53332555800657)) (lf 3227943))) (node (node (node (lf 1220741) (lf 3359083) (lf 1220741) (lf 1220741)) (node (lf 3154468899) (lf 11677728814) (lf 3154468899) (lf 3154468899)) (node (lf 13758980291) (lf 1022431476434206768) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 990882088713158692) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7527046280383705464964) (lf 1089588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 1135009369001033786) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396644407632368042000) (lf 720657313635139596) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800679) (lf 6789194542823244169252) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252047976952643590) (lf 17046741118) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 103916399648923) (lf 8486529212276024311894) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900403601495359512) (lf 8191093037137563779086) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162371) (lf 8117504244514963456060) (lf 3162371) (lf 3162371))) (node (node (lf 855771900466610318) (lf 1035945568885194780) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13624713411) (lf 846758100450377748) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 8117504222524730900500) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211577))) (node (node (node (lf 335889) (lf 3219847) (lf 335889) (lf 335889)) (node (lf 90671650296583557193433100) (lf 524340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 1022431477239513148) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 999895885037682736) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198697611) (lf 963882479369502796) (lf 113811198697611) (lf 113811198697611)) (node (lf 3557187619) (lf 117654187327552) (lf 3557187619) (lf 3557187619)) (node (lf 14430134419) (lf 1044923083876270092) (lf 14430134419) (lf 14430134419)) (node (lf 141303956054201) (lf 8560118003799113007142) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416393367) (lf 963865983540641820) (lf 12416393367) (lf 12416393367)) (node (lf 33539064438813) (lf 138553766936676) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 7674701296663068655630) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 1153042463637340222) (lf 3178765) (lf 3178765))) (node (node (lf 55528894341157) (lf 17046683676) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 1022438071759241238) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 1153018271696814102) (lf 128108608413863) (lf 128108608413863)) (lf 3522881))) (node (node (node (lf 1384601) (lf 3489890311) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 1144031961552699444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 1022435875822960708) (lf 52232238784583) (lf 52232238784583)) (node (lf 974931) (lf 140750106132540) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 117656670437462) (lf 14026940557) (lf 14026940557)) (node (lf 12416606375) (lf 927853679867445324) (lf 12416606375) (lf 12416606375)) (node (lf 16443285653) (lf 8191201122429109239820) (lf 16443285653) (lf 16443285653)) (node (lf 14020088509751603462204) (lf 8117423173124600873008) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15944730714125) (lf 102261024309276) (lf 15944730714125) (lf 15944730714125)) (node (lf 16912982202) (lf 1022413881831981068) (lf 16912982202) (lf 16912982202)) (node (lf 8523620447) (lf 8191048004439824875540) (lf 8523620447) (lf 8523620447)) (node (lf 3326229) (lf 1153049062854688862) (lf 3326229) (lf 3326229))) (node (node (lf 10847144907794593103878) (lf 1135001672419377196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 138001327063100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 828750302701617178) (lf 136904835899593) (lf 136904835899593)) (lf 3178833))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 117659287601196) (lf 15503515811) (lf 15503515811)) (node (lf 4899528773) (lf 124809066578008) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 1044923084815794202) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 8926265372) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 139646433230900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 1022431477910601798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13651122103079349665842) (lf 140750240350270) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1204243) (lf 1117010364258517078) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 117661435084876) (lf 12819259559) (lf 12819259559)) (node (lf 1098999269451923604) (lf 1153029266142167052) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141304224522429) (lf 1153030368069730352) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569883) (lf 1144016568389681180) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738356244527) (lf 1022424876948422668) (lf 35738356244527) (lf 35738356244527)) (node (lf 8523604055) (lf 846764700808478740) (lf 8523604055) (lf 8523604055)) (lf 3293463))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 918829987938271278) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1022424878693253158) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 8117504225823265783834) (lf 1941707) (lf 1941707))) (node (node (lf 42334217805837) (lf 95666571739182) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458762415) (lf 112162668904506) (lf 131404458762415) (lf 131404458762415)) (node (lf 131406606491791) (lf 1044959923018727518) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389566517) (lf 140751448309840) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004497941) (lf 15436128358) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 13825212494) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 6125012664882062114830) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358756543) (lf 8191291218610912624696) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966595727) (lf 13690830876) (lf 14966595727) (lf 14966595727)) (node (lf 35738356260913) (lf 1022425976594284558) (lf 35738356260913) (lf 35738356260913)) (node (lf 827491) (lf 6936804515414115024916) (lf 827491) (lf 827491)) (lf 3440941))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 138550143057966) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 140752723509296) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 846768000148668454) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448974183116652550) (lf 139646903238708) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91880723694654925561987088) (lf 138550948364346) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912791199888) (lf 6936651388628737638412) (lf 114912791199888) (lf 114912791199888)) (node (lf 13872496543863466164312) (lf 1153018272636338212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14429642899) (lf 837764092583575580) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 139652339056726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043081) (lf 7674638246268285353998) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326211) (lf 1153040264479834172) (lf 3326211) (lf 3326211))) (node (node (lf 999903581216882830) (lf 126450683084828) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1613893) (lf 1044959918052671508) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 1153043560330412052) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391803))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 13690830900) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 999902478013808700) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 972878685319921720) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 963883578881130574) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 138546787385408) (lf 12550824083) (lf 12550824083)) (node (lf 14832787605) (lf 7010510422517748121612) (lf 14832787605) (lf 14832787605)) (node (lf 1121530463204868280) (lf 1153025969352065062) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12416458905) (lf 4295393308) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311925) (lf 138555109113976) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241755165) (lf 1153029266276384782) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 8191345268403510935620) (lf 3162383) (lf 3162383))) (node (node (lf 125905692598437) (lf 94562295382060) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 846761398985261082) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 8117414151631694954518) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3293509)))) (node (node (node (node (lf 548875) (lf 3342681) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 126455380754476) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 17181728928) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 6936768489915630878746) (lf 893003) (lf 893003))) (node (node (lf 2885902347) (lf 126452897726492) (lf 2885902347) (lf 2885902347)) (node (lf 26941189316623) (lf 1144039658134208564) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945543) (lf 1044959921408114758) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056419) (lf 1044942876427747396) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 126452763508832) (lf 10134659219) (lf 10134659219)) (node (lf 104465954128038) (lf 126457528238156) (lf 104465954128038) (lf 104465954128038)) (node (lf 52232775720983) (lf 8191345237617185357836) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445872513900345131196) (lf 1153040263674527792) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569869) (lf 6442975260) (lf 51131384569869) (lf 51131384569869)) (node (lf 1432213954964701230) (lf 1022438071088152588) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 14967038159) (lf 990879888884596756) (lf 14967038159) (lf 14967038159)) (lf 3490077))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 113261375242286) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 1044959919260631078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 1153042461221421082) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017453136196747268) (lf 11678031918) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7010555477762724118670) (lf 963872581281824826) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125297806) (lf 720654015100207116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2040053) (lf 140751985180760) (lf 2040053) (lf 2040053))) (node (node (lf 10182836931263069331460) (lf 1135033558861054054) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 34638710399003) (lf 9298194954321929224270) (lf 34638710399003) (lf 34638710399003)) (node (lf 999917878962077846) (lf 792721504877281294) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1148555359906676926) (lf 1153043562746331192) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14966546583) (lf 963883575726948380) (lf 14966546583) (lf 14966546583)) (node (lf 1441187619047702584) (lf 1022439170734014478) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876195) (lf 8117414150532183326740) (lf 1876195) (lf 1876195)) (lf 3457327))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 927843783054671924) (lf 12550758563) (lf 12550758563)) (node (lf 51132458639373) (lf 1022424879901212728) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 140748629737510) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105863866925062) (lf 12482723847) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524526737) (lf 1026932871938015296) (lf 97318524526737) (lf 97318524526737)) (node (lf 712787) (lf 738678309214519308) (lf 712787) (lf 712787)) (node (lf 141303956283609) (lf 1153024869706203172) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3825410071) (lf 94564442800156) (lf 3825410071) (lf 3825410071)) (node (lf 35738222026805) (lf 16643981408) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117012018962432152) (lf 8191183109130111352846) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3383707) (lf 8117459209618201296958) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 15301640220) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512599404548) (lf 1022408384944848918) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074083391570215076) (lf 846764700942696470) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522875))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 103915460059277) (lf 1135020364117164084) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 140752723607612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 855787294031331388) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 1035941172919189582) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 15435874368) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832836757) (lf 1153018271025725452) (lf 14832836757) (lf 14832836757)) (node (lf 2056379) (lf 8560118009296671146032) (lf 2056379) (lf 2056379))) (node (node (lf 1946378259) (lf 126450682724380) (lf 1946378259) (lf 1946378259)) (node (lf 33538661785629) (lf 1022395190134030348) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057693) (lf 1153042460416114702) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293455) (lf 1153043563685855302) (lf 3293455) (lf 3293455))) (node (node (lf 1026915284114751620) (lf 837764092986343468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 140752723329050) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 1153025968278323222) (lf 66527500754985) (lf 66527500754985)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 837765192095268910) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 1022420480512458788) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 1153022670011826202) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 136347495137285) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 16643981364) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 1044959922079203408) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859763) (lf 990900780410830918) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 139646903238752) (lf 10403111059) (lf 10403111059)) (node (lf 104465551376534) (lf 9298276018015710412876) (lf 104465551376534) (lf 104465551376534)) (node (lf 103367511432038939215151126) (lf 6124985643284297842702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 7010609525898806263864) (lf 2089087) (lf 2089087))) (node (node (lf 10805797015) (lf 136347495432220) (lf 10805797015) (lf 10805797015)) (node (lf 12819325103) (lf 1022398488803180558) (lf 12819325103) (lf 12819325103)) (node (lf 53332690051161) (lf 6493992585651732906004) (lf 53332690051161) (lf 53332690051161)) (lf 3309861))) (node (node (node (lf 303109) (lf 3211625) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 8486466139891008454702) (lf 1400875) (lf 1400875)) (node (lf 647243) (lf 1022424879364341808) (lf 647243) (lf 647243)) (node (lf 2056395) (lf 846766900637040676) (lf 2056395) (lf 2056395))) (node (node (lf 112711552868493) (lf 117656670355508) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 1026922976333529146) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 7674485122781442850828) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523817079) (lf 1044957170078908510) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252013892092182534) (lf 16643981319) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11584825526706189451290) (lf 1035945568885276758) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526963769431) (lf 891800696679612430) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249059068) (lf 1153029269363392572) (lf 17249059068) (lf 17249059068))) (node (node (lf 14966513807) (lf 1117005965339246620) (lf 14966513807) (lf 14966513807)) (node (lf 1597507) (lf 124805308383252) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 8191210134026410508308) (lf 1876069) (lf 1876069)) (lf 3424565))) (node (node (node (lf 335879) (lf 3473785) (lf 335879) (lf 335879)) (node (lf 26941055082509) (lf 1135009369000722484) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1022424880169648188) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 936845490254381104) (lf 15906480301) (lf 15906480301))) (node (node (lf 13892722831) (lf 1089600) (lf 13892722831) (lf 13892722831)) (node (lf 97318323159184) (lf 13825065024) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728707) (lf 936836692819181580) (lf 1728707) (lf 1728707)) (node (lf 136905641107641) (lf 8117360117232259432486) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5973155865) (lf 1135001672419213340) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504365) (lf 126459138850916) (lf 33539064504365) (lf 33539064504365)) (node (lf 1558297154291318810) (lf 8117414147233648443406) (lf 1558297154291318810) (lf 1558297154291318810)) (node (lf 3260681) (lf 1153035866567475262) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 1144040757645852700) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 1022425977131155478) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 1153011674626949142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408193))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 103915460010125) (lf 14362001460) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 1022439173955239998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958563) (lf 990895282852692028) (lf 958563) (lf 958563))) (node (node (lf 14026940559) (lf 1135020364721520718) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 17046683712) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443482309) (lf 7010609501709550452748) (lf 16443482309) (lf 16443482309)) (node (lf 1711436585663037500) (lf 7674692308155511570480) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12550627475) (lf 102258876825628) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021037) (lf 124805308317708) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826911) (lf 6936651393026784149524) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 1153043564356943952) (lf 3227925) (lf 3227925))) (node (node (lf 88859811084653856798556166) (lf 94564442964012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 124806919094328) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 1153042460952985622) (lf 136904835916005) (lf 136904835916005)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 7896044228741662457902) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1044959919126413348) (lf 14564270279) (lf 14564270279)) (node (lf 13355938164704931299370) (lf 1153024869035114522) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11476885643) (lf 94566926254124) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155303) (lf 927843783054721082) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439694991) (lf 140752723837016) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389599349) (lf 972891879459455056) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 1117018060839911524) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 117661569302606) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610110881943) (lf 1153002877996924942) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884026638398) (lf 8117414170323392626744) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805764239) (lf 963882476215304220) (lf 10805764239) (lf 10805764239)) (node (lf 17114325167) (lf 1022408384407977998) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 6789194534027151147028) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260711))) (node (node (node (lf 1351813) (lf 3391851) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 1144009971320225838) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 1022435874480783408) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 999889287967916068) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 136348368306228) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622125) (lf 1144016568389992506) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858316945) (lf 6936642381429482881036) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800663) (lf 6936768495413189017636) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253527) (lf 17046757502) (lf 1253527) (lf 1253527)) (node (lf 103916399583387) (lf 126458199326806) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987383320) (lf 1153011674090078222) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195139) (lf 8191291220809935880252) (lf 3195139) (lf 3195139))) (node (node (lf 999887088542466190) (lf 14362001436) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13624729795) (lf 1022420479438716948) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 8191291198819703324692) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277113))) (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 138546787123252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 972880880249536572) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 140749300826160) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892968591) (lf 112159112298572) (lf 13892968591) (lf 13892968591)) (node (lf 1532083) (lf 14362001472) (lf 1532083) (lf 1532083)) (node (lf 14832836819) (lf 140748226920460) (lf 14832836819) (lf 14832836819)) (node (lf 136904835801273) (lf 7969840207837843128358) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563877015) (lf 95663954444316) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860077) (lf 139653278580836) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321741) (lf 8117423154432903200782) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 1153043563148984382) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 1135043453861691420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369609413) (lf 1022439171270885398) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 6936804516513626652694) (lf 131407143297191) (lf 131407143297191)) (lf 3547567))) (node (node (node (lf 1646745) (lf 9060122652) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 125351037239348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 1022438074846249028) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 936853186835775550) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 117656804655190) (lf 11879587985) (lf 11879587985)) (node (lf 12416606359) (lf 113263388508236) (lf 12416606359) (lf 12416606359)) (node (lf 1098999269854691524) (lf 1153024868095590412) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141304224719069) (lf 1153025970023153712) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537051025429) (lf 1026922976333217820) (lf 33537051025429) (lf 33537051025429)) (node (lf 138551150198956) (lf 1022418279878557708) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690001999) (lf 738678309751390228) (lf 53332690001999) (lf 53332690001999)) (lf 3162391)) (node (node (lf 11342766243) (lf 112161729380396) (lf 11342766243) (lf 11342766243)) (node (lf 8486466154191170060422) (lf 124807321747518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 846764701211131930) (lf 136904835899561) (lf 136904835899561)) (lf 3244369))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 11543511084) (lf 15503581351) (lf 15503581351)) (node (lf 5436416071) (lf 124809335013468) (lf 5436416071) (lf 5436416071)) (node (lf 1117020816129196200) (lf 140748227035162) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1812045835) (lf 9060483100) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 1035953265466703924) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 1022435875957178438) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007267) (lf 891820489096872004) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1144031962022789206) (lf 1543675923) (lf 1543675923)) (node (lf 12819259543) (lf 13690994764) (lf 12819259543) (lf 12819259543)) (node (lf 1098999269854576788) (lf 8117504218126684389388) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 139104664395965) (lf 8117504237917893689392) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 112155286831132) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823350956091) (lf 1022425976460066828) (lf 69823350956091) (lf 69823350956091)) (node (lf 8523604047) (lf 855771900063236116) (lf 8523604047) (lf 8523604047)) (lf 3326231))) (node (node (node (lf 1597579) (lf 3375461) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 112161863598126) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 1022425978204897318) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 8191291202118238208026) (lf 1941675) (lf 1941675))) (node (node (lf 80999653353768227677749252) (lf 963865986829303854) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221903) (lf 9371864826031473524794) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 140752723886174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852564533) (lf 990910676015480920) (lf 7852564533) (lf 7852564533))) (node (node (lf 83417800140907063963435012) (lf 15435874311) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622809) (lf 1144027563506270286) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962176198) (lf 7010456380421731205134) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1153061709118554334) (lf 1153035866164822072) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 14966841505) (lf 1117004865827602460) (lf 14966841505) (lf 14966841505)) (node (lf 35738356228145) (lf 936826794463068174) (lf 35738356228145) (lf 35738356228145)) (node (lf 843875) (lf 1153022669609173012) (lf 843875) (lf 843875)) (lf 3457325))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 139649654702126) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140421) (lf 140754334122032) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 855775199403425830) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593089371192508422) (lf 963872583899070522) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11215841098488869093392) (lf 139650460008506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912791167120) (lf 720660612170072076) (lf 114912791167120) (lf 114912791167120)) (node (lf 13872496543863466164280) (lf 6936804524210208047140) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1761431) (lf 94562295316508) (lf 1761431) (lf 1761431)) (node (lf 9224218816401005428890) (lf 1035953265466703968) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043033) (lf 8117360104038119899150) (lf 136903762043033) (lf 136903762043033)) (node (lf 3416479) (lf 8191345264005464424508) (lf 3416479) (lf 3416479))) (node (node (lf 10805772432) (lf 786460) (lf 10805772432) (lf 10805772432)) (node (lf 11953832472922519257092) (lf 140752723279892) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041039229092) (lf 1153049057888632852) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440955))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 1135019264605519924) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1022439173821022268) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 990893083829436472) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957263) (lf 963883579015348302) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 139646433230912) (lf 33538930286629) (lf 33538930286629)) (node (lf 14161584277) (lf 6936768482219049484300) (lf 14161584277) (lf 14161584277)) (node (lf 1153058409375531192) (lf 1153029267886997542) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14563942553) (lf 112155286732828) (lf 14563942553) (lf 14563942553)) (node (lf 35738221912093) (lf 139654620758136) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389369885) (lf 1153030365788028942) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 1153042464039993412) (lf 3211535) (lf 3211535))) (node (node (lf 774711505958748292) (lf 94564442865708) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217785703672605851654) (lf 1022420479841370138) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 8191201127926667378710) (lf 1908841) (lf 1908841)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 136350985551916) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1022413883442593828) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 8117360110635189665818) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 229381) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 15435874356) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 1022435876628267088) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056403) (lf 140750643003460) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 126452897726560) (lf 10403094675) (lf 10403094675)) (node (lf 104465954128022) (lf 136353133035596) (lf 104465954128022) (lf 104465954128022)) (node (lf 48934106488855) (lf 1153042460281896972) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345000124) (lf 8191345257408394657840) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478164998020038606868) (lf 125351036977180) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819325103) (lf 1022439170599796748) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 999887088139354132) (lf 17114587351) (lf 17114587351)) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 9298086850338686091310) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 1022418282294476848) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 1153043560733065242) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017453136398098436) (lf 1116988373152940039) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 8412679170193105797178) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125265038) (lf 6124958620587021942796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549861) (lf 999920074293493852) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876947) (lf 1135033558995271782) (lf 10268876947) (lf 10268876947)) (node (lf 11584834534455804051498) (lf 136353267253326) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 999917328870719638) (lf 828750301896310798) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304359002361) (lf 7674701321951836094524) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12819062927) (lf 113256140750876) (lf 12819062927) (lf 12819062927)) (node (lf 1441187619047702576) (lf 1044959917650018318) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892579) (lf 8191201126827155750932) (lf 1892579) (lf 1892579)) (lf 3244337))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 963872580610506804) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 140752723574840) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 828759099197292592) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956875) (lf 12483354682) (lf 9731956875) (lf 9731956875)) (node (lf 97318457409704) (lf 1035940071326974016) (lf 97318457409704) (lf 97318457409704)) (node (lf 680003) (lf 792721504743063564) (lf 680003) (lf 680003)) (node (lf 141303956283577) (lf 1153043561404153892) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5972893719) (lf 1035922479140667420) (lf 5972893719) (lf 5972893719)) (node (lf 35738222026797) (lf 16912449632) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376103963) (lf 1153022669206519822) (lf 6376103963) (lf 6376103963)) (node (lf 3178761) (lf 8191246185913173721150) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 1135032458745249820) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512800755716) (lf 1022413882503069718) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 891800697216483350) (lf 1892455) (lf 1892455)) (lf 3309887))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 1144027563506122804) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 140754334220348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040714415) (lf 882808891795603516) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 13825515598) (lf 9731956877) (lf 9731956877)) (node (lf 93089501971846011145191444) (lf 1144040757645852736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443449541) (lf 6936804511016068513804) (lf 16443449541) (lf 16443449541)) (node (lf 2072701) (lf 1153022671488221232) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 426012) (lf 1946378251) (lf 1946378251)) (node (lf 68723570810925) (lf 1022398488668962828) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718491165) (lf 1153043559927758862) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326223) (lf 1153049061244076102) (lf 3326223) (lf 3326223))) (node (node (lf 1026915284316102788) (lf 7896044227642150830124) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393167559) (lf 124805576917028) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282128667113555558440) (lf 1153029266813255702) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 963865983540690990) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 1022424878559035428) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 7010609509406131847194) (lf 811083) (lf 811083))) (node (node (lf 10403045515) (lf 136347495137287) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510375) (lf 16912449588) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967695) (lf 140752723771472) (lf 131405666967695) (lf 131405666967695)) (node (lf 1728691) (lf 999907979665588294) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1035953267681312868) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 963883576398102606) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 7010429358823966933006) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1720444884563640414) (lf 7231970454783723536440) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805797007) (lf 138546787123228) (lf 10805797007) (lf 10805797007)) (node (lf 140200551866543) (lf 1022399588314824718) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690051153) (lf 6936714443421567451156) (lf 53332690051153) (lf 53332690051153)) (lf 3162407))) (node (node (node (lf 565253) (lf 3309929) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 117659421818926) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 1022425978875985968) (lf 614467) (lf 614467)) (node (lf 2056363) (lf 855774099891798052) (lf 2056363) (lf 2056363))) (node (node (lf 774698310208405636) (lf 8926265396) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 1035930175722487866) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 8117206980551277395980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 140752387833950) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777027746147745798) (lf 16644104312) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105016045559963) (lf 14362083414) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287348761) (lf 936836692953399310) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249059064) (lf 7674737350748855124028) (lf 17249059064) (lf 17249059064))) (node (node (lf 14966841495) (lf 1144027563506122780) (lf 14966841495) (lf 14966841495)) (node (lf 4765294659) (lf 1022407285298987028) (lf 4765294659) (lf 4765294659)) (node (lf 64328477483045) (lf 1153025968144105492) (lf 64328477483045) (lf 64328477483045)) (lf 3473717))) (node (node (node (lf 598023) (lf 3506553) (lf 598023) (lf 598023)) (node (lf 33538393350157) (lf 6442975284) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 891816086956720188) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 972874287273410608) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 1105984) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 1135020364117164096) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 990879888347725836) (lf 1728659) (lf 1728659)) (node (lf 141303956185305) (lf 8560081975002093977638) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10268893333) (lf 918829986595848220) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504349) (lf 9298194966416557129828) (lf 33539064504349) (lf 33539064504349)) (node (lf 1558296054108602394) (lf 8191201123528620867598) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3293449) (lf 8191327250706466537534) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 16643981340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758963909) (lf 1022431474689376278) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 1153012774138593302) (lf 131407277777095) (lf 131407277777095)) (lf 3440961))) (node (node (node (lf 1384593) (lf 3539327) (lf 1384593) (lf 1384593)) (node (lf 130303739076749) (lf 1117010363385823284) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1022425980218163268) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 999902482107449404) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 1144027563976278094) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593222676) (lf 1144050653250650176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832672917) (lf 7674692288364302270476) (lf 14832672917) (lf 14832672917)) (node (lf 1711436585662906428) (lf 8191201142220318539824) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 12550627467) (lf 918836583665713180) (lf 12550627467) (lf 12550627467)) (node (lf 12685099180) (lf 1022407284762116108) (lf 12685099180) (lf 12685099180)) (node (lf 6510338135) (lf 1153003977911222292) (lf 6510338135) (lf 6510338135)) (node (lf 3277077) (lf 1153049061915164752) (lf 3277077) (lf 3277077))) (node (node (lf 10847144904496058220550) (lf 1035922479140831276) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023109831) (lf 103364831240252) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608659657) (lf 1153043560464629782) (lf 128108608659657) (lf 128108608659657)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 102266258800686) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 140752723410980) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 8191210137324945391642) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 11543814188) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 102261024358458) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491847) (lf 1022439175968505948) (lf 131406606491847) (lf 131406606491847)) (node (lf 8121131109) (lf 990906277968969808) (lf 8121131109) (lf 8121131109))) (node (node (lf 7748434236364146507923) (lf 1117018059967332359) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511056563710483300376) (lf 9150548944137946316878) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 119311441649815) (lf 720658413281001486) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884494345342271550) (lf 8191201146618365050936) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12819112087) (lf 112156629106716) (lf 12819112087) (lf 12819112087)) (node (lf 2089151) (lf 1022413881966198798) (lf 2089151) (lf 2089151)) (node (lf 1585320401457348696) (lf 6936768486617095995412) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309863))) (node (node (node (lf 1613957) (lf 3457387) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 126455514972206) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 1022438073504071728) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 1044925284241702948) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891648401540) (lf 136347495333895) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622121) (lf 125356808634426) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912791199944) (lf 7231790286609372577804) (lf 114912791199944) (lf 114912791199944)) (node (lf 7986798679) (lf 7231916400593078714404) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429659287) (lf 1135043454465704056) (lf 14429659287) (lf 14429659287)) (node (lf 102816351084699) (lf 9298194958719975735382) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384969) (lf 8117315068041846112270) (lf 14564384969) (lf 14564384969)) (node (lf 3252619) (lf 8560226102284798001212) (lf 3252619) (lf 3252619))) (node (node (lf 999903581619568790) (lf 1117010363385823260) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14161600707) (lf 1022424877485293588) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 1153035863748902932) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309881))) (node (node (node (lf 335897) (lf 3391869) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651596) (lf 139646432968756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960662733) (lf 990895278759051324) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735119) (lf 846777895753318456) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 1035940073407561804) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466531) (lf 125351037239360) (lf 1466531) (lf 1466531)) (node (lf 14564352197) (lf 6493992581253686394892) (lf 14564352197) (lf 14564352197)) (node (lf 1153058410180968664) (lf 8191201136722760400934) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10805780629) (lf 1035923578652311580) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860061) (lf 136354877866086) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389402717) (lf 8191210130727875624974) (lf 8389402717) (lf 8389402717)) (node (lf 3244301) (lf 1153049060707205182) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 1144050653250650140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 1044959918186889238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071984270166999238) (lf 1153022669743390742) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3178821))) (node (node (node (lf 1646761) (lf 8926003228) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 126450683084852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784527) (lf 1022439174357893188) (lf 52232238784527) (lf 52232238784527)) (node (lf 811091) (lf 972881983854805054) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 1026938371710943318) (lf 14027071633) (lf 14027071633)) (node (lf 12819308711) (lf 9150512914241415659596) (lf 12819308711) (lf 12819308711)) (node (lf 990910679371776148) (lf 8191210129628363997196) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141304224719037) (lf 7969876242132420296752) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237069845) (lf 12482723868) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198956) (lf 846753702403866636) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825498701911) (lf 747685509006147604) (lf 69825498701911) (lf 69825498701911)) (lf 3211543)) (node (node (lf 11745435815) (lf 9371864818334892130348) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093574) (lf 124807724400708) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1117020816129425608) (lf 936836693758705690) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359063))))) (node (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 1135001672419639340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 124809469231198) (lf 5973286983) (lf 5973286983)) (node (lf 1117020815994978472) (lf 6936714446720102334490) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5033271307) (lf 125353386082332) (lf 5033271307) (lf 5033271307)) (node (lf 34637904994347) (lf 15301640244) (lf 34637904994347) (lf 34637904994347)) (node (lf 122609573945547) (lf 1022438074980466758) (lf 122609573945547) (lf 122609573945547)) (node (lf 2007251) (lf 936856485370658884) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 1144031962157006934) (lf 1812111379) (lf 1812111379)) (node (lf 12013854871) (lf 1135019264605683788) (lf 12013854871) (lf 12013854871)) (node (lf 1761367) (lf 8191291194421656813580) (lf 1761367) (lf 1761367)) (node (lf 139104127525053) (lf 8191291214212866113584) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237020685) (lf 113254932676636) (lf 51129237020685) (lf 51129237020685)) (node (lf 69823350956079) (lf 1022431474018287628) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364418639) (lf 891800697082265620) (lf 69825364418639) (lf 69825364418639)) (lf 3277083))) (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 7896134300734210031662) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 1022431475763118118) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 1153035864151556122) (lf 1958115) (lf 1958115))) (node (node (lf 81000833945388945089052676) (lf 95666437881902) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 7896134307331279798330) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 140754334498910) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980582645) (lf 999917875270238296) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182728842672787832836) (lf 15436144742) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136351858360472) (lf 125358150811726) (lf 136351858360472) (lf 136351858360472)) (node (lf 999917878962176150) (lf 8117261024846317568014) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1153061709118554302) (lf 8117540271112959230008) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10403111055) (lf 1135019264605519900) (lf 10403111055) (lf 10403111055)) (node (lf 35738222010417) (lf 1022431474152505358) (lf 35738222010417) (lf 35738222010417)) (node (lf 811075) (lf 7010609506107596963860) (lf 811075) (lf 811075)) (lf 3506477))) (node (node (node (lf 1171591) (lf 3506547) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 102258876825652) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 846777891659677752) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 999890387479543846) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723237347941498886) (lf 12482723845) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215908654132547092496) (lf 9372080998813587701818) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912656949392) (lf 6936669403027247153164) (lf 114912656949392) (lf 114912656949392)) (node (lf 13872496543863466033208) (lf 8560118002699601379364) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1253401) (lf 918828887084204060) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 15301640288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885001) (lf 1153018271159943182) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 1153042463503122492) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 138546787385372) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 124805308399638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8707908163813707907236) (lf 738678309885607958) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473723))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 103915460059301) (lf 963883575726948404) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629901) (lf 1044938474623098940) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 999900283084193848) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 113258623926350) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 15301640256) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832836805) (lf 8117360102938608271372) (lf 14832836805) (lf 14832836805)) (node (lf 2072827) (lf 1153035864956862502) (lf 2072827) (lf 2072827))) (node (node (lf 14564139161) (lf 6442876956) (lf 14564139161) (lf 14564139161)) (node (lf 68723839311917) (lf 139654889193596) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057741) (lf 1153035863346249742) (lf 68725987057741) (lf 68725987057741)) (node (lf 3244303) (lf 1153043563551637572) (lf 3244303) (lf 3244303))) (node (node (lf 8412490009117514285188) (lf 11543150636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1022424877887946778) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1153024868766679062) (lf 66527500755045) (lf 66527500755045)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 138550008840236) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 1022418281489170468) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 1153018271965249562) (lf 909411) (lf 909411))) (node (node (lf 10403029131) (lf 1089564) (lf 10403029131) (lf 10403029131)) (node (lf 34637770743823) (lf 1117019159478976564) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858267791) (lf 1022438075651555408) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056371) (lf 936857584882286662) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 1089632) (lf 12013707411) (lf 12013707411)) (node (lf 101167016493206) (lf 138552156323916) (lf 101167016493206) (lf 101167016493206)) (node (lf 52232641372183) (lf 1153043559793541132) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513899808129212) (lf 1153042462697816112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164998020038606860) (lf 126450682822684) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564859) (lf 1044959917515800588) (lf 1564859) (lf 1564859)) (node (lf 17114587343) (lf 1044923084413141012) (lf 17114587343) (lf 17114587343)) (lf 3195173))) (node (node (node (lf 106501) (lf 3424615) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 9371873826633658515502) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 846773493613166640) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 792723705108496420) (lf 1859787) (lf 1859787))) (node (node (lf 95117487743115) (lf 8926003252) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781442908838841073806) (lf 117660227125306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092016033906830) (lf 6936615359831718608908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072821) (lf 1044956070567280732) (lf 2072821) (lf 2072821))) (node (node (lf 83572884127876) (lf 16643981317) (lf 83572884127876) (lf 83572884127876)) (node (lf 11584834534455804051482) (lf 138552290541646) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1777753) (lf 846764700405825550) (lf 1777753) (lf 1777753)) (node (lf 141304291885304) (lf 7969849227131725791292) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 14966546575) (lf 1035941170838618140) (lf 14966546575) (lf 14966546575)) (node (lf 1441187619047669808) (lf 140752723230734) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1859779) (lf 1153024868632461332) (lf 1859779) (lf 1859779)) (lf 3309873))) (node (node (node (lf 139271) (lf 3424633) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 1026922976333217844) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 855787289937690684) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484301) (lf 846773497706807344) (lf 16980484301) (lf 16980484301))) (node (node (lf 96216999387275) (lf 8926265408) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318457409680) (lf 13690830912) (lf 97318457409680) (lf 97318457409680)) (node (lf 679955) (lf 828750301762093068) (lf 679955) (lf 679955)) (node (lf 136905641238745) (lf 1153049058962374692) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3825410069) (lf 11543085084) (lf 3825410069) (lf 3825410069)) (node (lf 35738222026781) (lf 17046683744) (lf 35738222026781) (lf 35738222026781)) (node (lf 1558297154291384394) (lf 7674692289463813898254) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3211529) (lf 8117504245614475083838) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 15435874332) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 846759199962005526) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 990879889018814486) (lf 57731273252903) (lf 57731273252903)) (lf 3350935))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 117654187327540) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 1022424880303865918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712428351662) (lf 936852087324147772) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715087) (lf 13825531982) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 16643981376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564237461) (lf 8191183108030599725068) (lf 14564237461) (lf 14564237461)) (node (lf 68727329366109) (lf 7010609521500759752752) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 136347495333916) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 1022399588180606988) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353229) (lf 1153049057485979662) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 8191345275000580702288) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 102266124582956) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 124805711134758) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751456828358694338600) (lf 8191246163922941165590) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 11677368366) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 1022438072698765348) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 7674692296060883664922) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 136348502523932) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155307) (lf 17046683700) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439695047) (lf 1022439175700070488) (lf 122609439695047) (lf 122609439695047)) (node (lf 1126034062429536434) (lf 1044943975939375174) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14161207443) (lf 15301910628) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 8412679181188222074958) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038389123694614) (lf 8117234003248553295886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884563640382) (lf 7674692312553558081592) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12819112091) (lf 139646432968732) (lf 12819112091) (lf 12819112091)) (node (lf 17114325179) (lf 1022401787338113038) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018385) (lf 7010510426915794632724) (lf 53332690018385) (lf 53332690018385)) (lf 3211559))) (node (node (node (lf 1155205) (lf 3342697) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 9298122879135705120814) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 936845486160740400) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 882795697656070180) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 125351036878855) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 12483035194) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 1152999579327774732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147479) (lf 1153012775078117412) (lf 8121147479) (lf 8121147479))) (node (node (lf 1252047977019793414) (lf 16912523388) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 103916399648939) (lf 1144031961552781398) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691792317210438467608) (lf 140748226936846) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249042680) (lf 1153030368875036732) (lf 17249042680) (lf 17249042680))) (node (node (lf 14966841487) (lf 117654187327516) (lf 14966841487) (lf 14966841487)) (node (lf 13356277955) (lf 1022418280415428628) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 8191246162823429537812) (lf 57731139018789) (lf 57731139018789)) (lf 3522869))) (node (node (node (lf 204817) (lf 3187075) (lf 204817) (lf 204817)) (node (lf 33538124849165) (lf 125351036977204) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 936852083230507068) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 990888685782925360) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892706443) (lf 927853682350473292) (lf 13892706443) (lf 13892706443)) (node (lf 3959857203) (lf 1144027563506122816) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 999887087602483212) (lf 14430134467) (lf 14430134467)) (node (lf 141303956185273) (lf 1153018272770555942) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805780631) (lf 927837185984806940) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 136354743648356) (lf 68723570860085) (lf 68723570860085)) (node (lf 1558297153620230170) (lf 1153024868229808142) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3326217) (lf 8191345265104976052286) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 16912449564) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1022435872735952918) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 6936768487716607623190) (lf 131407277777063) (lf 131407277777063)) (lf 3506497))) (node (node (node (lf 1646737) (lf 8925904924) (lf 1646737) (lf 1646737)) (node (lf 130304812884109) (lf 1135024762163740724) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139599) (lf 1022431477776384068) (lf 44535523139599) (lf 44535523139599)) (node (lf 974947) (lf 1044938478381236284) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1144027564110495822) (lf 11879456909) (lf 11879456909)) (node (lf 12819308723) (lf 1144052852273938496) (lf 12819308723) (lf 12819308723)) (node (lf 16443482261) (lf 8117414146134136815628) (lf 16443482261) (lf 16443482261)) (node (lf 1711436585126035516) (lf 1153024870511509552) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 102264984453258) (lf 927843783054671900) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198956) (lf 1022408384273760268) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338127) (lf 720660612706942996) (lf 6510338127) (lf 6510338127)) (node (lf 3293461) (lf 1153043565162250332) (lf 3293461) (lf 3293461))) (node (node (lf 10847144907794660253702) (lf 11543248940) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7896134315035445444742) (lf 124807187529788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915945) (lf 792721505682587674) (lf 136904835915945) (lf 136904835915945)) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 1035923578652459054) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 1022413883576811558) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 1153025968546758682) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 11543085063) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 12482773050) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439662223) (lf 1044959922884509788) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121131061) (lf 999913477223727184) (lf 8121131061) (lf 8121131061))) (node (node (lf 1220629) (lf 1135032459349426276) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 9298122896727891165262) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631495) (lf 7305586271203111387150) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358887647) (lf 1153024871048380472) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966595735) (lf 1026932871938015260) (lf 14966595735) (lf 14966595735)) (node (lf 17114325167) (lf 846754801915494414) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348688) (lf 8117360107336654782484) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326247))) (node (node (node (lf 122887) (lf 3539307) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 9298194936729743179822) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 1022439173015715888) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 140748495519780) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 138547391594548) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 126456320278586) (lf 35737416605737) (lf 35737416605737)) (node (lf 941365585509941392) (lf 8191020978444014092300) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039929) (lf 8191147092427720228900) (lf 2039929) (lf 2039929))) (node (node (lf 1237139) (lf 1144050653250650119) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029098) (lf 136353804124246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885015) (lf 1153012773601722382) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 1153035866433257532) (lf 3260675) (lf 3260675))) (node (node (lf 999903581619568782) (lf 1144031961552699420) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 14161633475) (lf 1022438071625023508) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644005) (lf 8191345242015231868948) (lf 134705812644005) (lf 134705812644005)) (lf 3326265))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 90673421238057828838834188) (lf 1026932871938015284) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 1022438074309378108) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 855785095008075832) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 13691297868) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 126450683084864) (lf 1466515) (lf 1466515)) (node (lf 14564352149) (lf 6936714439023520940044) (lf 14564352149) (lf 14564352149)) (node (lf 1153058410180968632) (lf 1153024869840420902) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12416393365) (lf 11677319196) (lf 12416393365) (lf 12416393365)) (node (lf 35738221977645) (lf 138553901154406) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321693) (lf 1153025967741452302) (lf 6510321693) (lf 6510321693)) (node (lf 3260685) (lf 8191291225207982391364) (lf 3260685) (lf 3260685))) (node (node (lf 88255274414891845003001860) (lf 95669054717996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 124805308432410) (lf 1630279) (lf 1630279)) (node (lf 1071984270166999206) (lf 7010609507207108591638) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3195205))) (node (node (node (lf 7379454317793767374980) (lf 113258757996572) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 786484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 1044959921273897028) (lf 52232104501263) (lf 52232104501263)) (node (lf 811059) (lf 990896382364319806) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 1035945571099918422) (lf 14027202705) (lf 14027202705)) (node (lf 12819308695) (lf 9298086866831360507980) (lf 12819308695) (lf 12819308695)) (node (lf 1098999269854691476) (lf 1153025967607234572) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141304224653533) (lf 1153029268558086192) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537051025421) (lf 1116994970222805020) (lf 33537051025421) (lf 33537051025421)) (node (lf 16912982188) (lf 1022420478901846028) (lf 16912982188) (lf 16912982188)) (node (lf 69825498701903) (lf 792721505279934484) (lf 69825498701903) (lf 69825498701903)) (lf 3227927)) (node (node (lf 15503532199) (lf 113261241024556) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 124807858618438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425576) (lf 990879889287249946) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p31351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4a410c86910da1d2c3a2885b101e41523a3c74710413e863758fa0a0ab154c2a8860b0cea1bc2829c24d02ea406e1c7901aa0a320343a5881b0b3d413e35784fea09b1bac16d838f0681412e31690489f1f0e1c7c750398c8a40e438a42cf89a6135401642cd859e01d416650498dd60e443955047828a0c4a822c1450a55410e428886ea08310fc21e802ca07f1ae432b8716a07b08bc30145d38b4a174a81dc4371fb940e67fc86f6a06f0e54393503587361c9a819c5ad0b62081a41cc74b1072186a818c747102940be3218561205b161481586f110b61d2c40688691f7d40ae2c284330cba19c433a87152053130c2a7502790be203a812c24120071bac16d9002a04710ec21c802c8987130c40743bf813a0efc08d802ca0430dcc328827a905f20bc437501f8cf21c5280ec5af0b6200b280dc6eb05b60d1a80cc6bb0b0e1c523f9c8430fe5405e26885289fbb194c7ee501590da1d1440788690e96216c2b086f10cea153a809c64b0c7140462d586ad0c921712807c0db048e0e4c158500d848e0ac2805c14506193fe67fc88689e0316041f08f00a0131a54296482f90a220ba41dc83b0c35401e1f085d2900320c44218800a00b03dc1685003871e0cfa800c23b071205bc493c9270e393ffe2b2854f0fe319d437a444d8a9e1134406886b0fe13ff60b383269ff720347fcc86b10b51eae42187aa9fef0e9418e475390821d4a7fac2df0d2e045c1864ff3876e0fe22ebc04b0bae0a7c1034ff18076087c0e581e89fdf03ec0e240b5806e09c405a41118222043c34b4e9180720b7c0974e8f9d1e3a442028e9a9fdb3fac75484131d353fae20a84111d413a3e20384111d1d3fa601c815f00fd3f9e2d685db0c713f9602683bb086e0fda243c487097d3f8e2d585af07b93f86110821f04f53a5e32586009d172ffc2028c009d0b3a1474b84031d153a16204840f1d093f7e24b83bb07ed3f7637582410c713f6e0b384291fa93f6633284370c713926106821b1c913f5e10d82171c5d3f56025822300fd3f4e086815f025d147e28f86969fa3106424584c49f9f013420e807e9f9b09c41694fcb84e63ec27e4c10d025d3f067d880b70ca609ea7dec4270dae18127d8c03701691e3e42c878e8fcf215c3f34fa78f821f243a5874710b620542a885530cea182c37c4fa584820a0413d8345011e03dc05b4f9b8dce1924356870a9f2f109c03f4f938cda12ba7c1c86b0f813e060d3831289871d1443644bd897a01dc2614b53828a070a59dc4b3085e1132585c3ef00592486259859e8b7b273c5b0855f16761d2c3e8885b0b7a05a40b78abf0dd6248457582db068e091c51e83870dd61cf416d8a0b04820d1a490c6eb07020e4c5758a3d05b61cf45058241068a0dcc7d88b5e8e7b0aec7c145bd96c2273c59d874b10361f443c485bd157e1cf457547c38f861f243a2874710da205438a86110aa520963238fa68e7b157c2bc8921124a0d3c1c2859f0b3a06340c783ad075610440a880e9043201843a8873d0f5a1fec41282c50cbe08ec38d89279f560cc2412c0e90abe15e47de80a30aa610cc25b45bd96c2273c59d874b10b616f47cb8b5e8b7b2d844e78b3b0e96209440d87890abe15e43578f930b3a14bc16d892706920dcc381818d031e282c546811f01462c2c28283c307b62d4c2d186a50c8216f2493c6eb0af2249c7c0886d0e8a203c2a98431161615bc32787109f271bac4e78b3b0e961e242af8aeb1f360d241b9818f1416028c7d28f9316153e6e4e7870b0e1a19447cd836514153e4e32787089677157c2bc8869101a3f0459d87190e2a0e043088f930aa605bc55f4b3b8d661aec5ae8b3b1f8f14fc7e2c4d1028a149a7dec237102a1d1c3e4880f0e8a21b41a683851f79170e2d585c29f871dfc42487669f833efc594858b16761aec2658fba9f7f197421987150cf2153a7dec32d0cf615e438c4fbb8e2a3ee6308854e8fb321d41d687498e921f627d7c2db0d2d3e7e7c3881a9f033e047cf4f9b939e248c32786510dfe2c2c5058e79014633ec07a80bc9f2f3e6c7cb8fae9f6f16ac1ed85ca9f6b1a8c322836d0de53ece37582db067d3ec61a48faf8dea1a8c5464fad8e061cca7d5c86d1f53217c3e14fa78146097a7d2c559031e028c2b78b0a9f470b5c1964fa185b6091c19f45bd83b216f27cfc38d14793e76259859a9f3715ac4e74f99884618127cbc9cf06d22baa7cac80d101e1d2c3a2885b10da1bc430487149f271bac38a82db0c22197c2a98a3d02d2091c1a34f918ec6215c3fc4f8f8e3221b43a2880f0862191c7c7867d0a9d249e3758927067d3e3e32f82350e2e186c436883b90be20ea7c6c5330d6e1b1e34f831b0d8d3e2e15d865f070e0ea438b8f898fa23e1e4358868924f189437589270ab215747c28b5e924f1bac1a081690482282c316892716be19147c4885b0e9620342a98f870aa13e2632286f706e2273a7c3c4331652184426586750cf22cec378885b0e9621a438a8b610b121caa493c6eb068205a431289270aa610c4585856f1f0b1abc3884927848e28f4125862d0dd6203c3a2886d1f02249c5b04f8386ca0eb2493c9270e5606ac189830d0446081a7c0c65f0e360e1c5754f7f86ca028c0c74f7d8b5a199c10285e29ef715ec21783e1090117fe039807905a517f62fe807d0bfd) (ReplayFast.packedGroup 6 0xbc05240a7805e029a056c02f015904d602081348273010409c4137808204da099c041026504a60188128818700fc06140c7807e031a062c03f0189032e01f80ca819300fc06441f3808607ca0fac04303e907c602181f083f3010c0fc412b806204aa1e6c035079907de02181f6824f00c409343e5808a0f921f3c04507cd0f8e02283e287d701141f543e9808a0fa23fec86b10551fae43587fc8e7f210439f47e190821f823cdc8410f351e4642087908ebf21043af476990821da23edc8410fd51e6642487988eff21243bf477390921dca3dbc7db0f6d1ea63ed87a88f1b1f6c3c648039046200a3c5c8230f15209e421883c9033214442747b390a21eca3f2c851104d1f3e3e787e490171f3c41b47ef8f9e202a3efc7cf0fdd1f3640c88348f5f20643e6479d90321eba3cac8190f391e4e40c87928e77216439d475790b21f7a39cc8570e711d5642b87948d07211c341461b907e186a030c75700c11d3e3aa80608e9b1d3c03047438e9a0182008c74300211cfe39f80108e831d04008473b8e760042493c3890cbe05bc11d892690bf21b4407c85f101e155a2ddc5a30b75446602691188baf08842eb40b581ee02d27c2c6e71f093fce0268ff2a0430904810500f8cda403a80cc65d20313f7e0268fde9fa700e47e94fc980723f227dec2311f7944960478fca840f012c10343fb809a0fea1ffc04d07fd0fe602683f887ef01341fb43fd809a0ff2394c6e90e511c9e37487268e4b1ba4392472b8dd21caa0f3c03b03cd0d1e37583468e1b1b9c38640bb806e02ea05bc037016d07562d881d4878316bc1e0412f807204ba06ec04701b9178e2d685e2817300dc05c40bd806e02f22e2c5ab0b8917262d585c88bc316b42f045df8b5a177a2eec5ad0bb9079601d81e483db00ec0f641e9807607a20f5c03b03d50f7601e83dc867f1bac19f43418dd60d021a1c6eb06850d1637583448b8f16ac2e345cb8b56172a388c6e70e211c3e373870e8e171b9c38547098dce1c227a6c03b1e9940ce02590329fc700f47f147398e720042891c0990c7144865788a430576283a88fc3fb0b5e0ef434b511d8d2e047488d44d789ae1364016511b8c6218bc04f901ca17b42f4185511987760fe288bc6850db9096e32081d904b5445616d838f208d44268849113809a14aa888c5b10c6207a413e4483885e12cc2414ee39abe0a2c77150fd864a43f285bc325216e1b9209ec325027a0c3a887c6ab221b14fc370510b8cbe195c51f51098a56149c1de83f8a20f13442805105887e035c04f510382ca0712880c5450a5143fe35584e10d2d43f6191807e9b0f38ec6c682e91ccd34466c48d1108f6361a7a6c067003e07a26aecd5d1ea211ec7a650fb8d56151c36e5087864a04ec186485da10e217287cc6a10c7a1bca3dac7b50f4b210c3d24ecb9d9636bc1748f1ea1ef05e45ef50f587c23222879cf8907553e8e11d8fa2a1e336440bc8cdaa1df01b4876c06b038943ae6c88cdb02f23812874c4cb0b0615423fac8430fe9439e2c18714a1cb33440bc8dfaa0d71aac36f47c1a0d61f02871c1d90d4a168c32082bb046a0d7c2dd825b0f47209c42887a2a1c31a5428050df83b2304a86ec5b71951431603090c50159436e7c187d0a1b30b6c1854829908620a23b1c03f10ae1d8c062475190921d4403050a3a1460182857c061215e076a86bcff1061d4356413885110c1434e0ac807ea1a30a6c10350cf900a1dee42b877aa19b20c440950b982c642e2816c55d2059432e23d850d11c9432686389eb06ae278a863c35b06da291a3b8c8590ee143163ad874ea1871ebc40c876a964b041409a4b21964a15d42bb857916412c968618b250b022cda861c5830b0a2c52860cae50b062b6285fc04900960c4a422c851108a1a0a3d8c85f0f61201e42488069003215c3b145d18d7a144440085d08eb721643ad50bd836a0c3a85dc165217303ec03f50b782b60c3a85ac04900960c3a859c4250db942c607e807ea15f1e3c3a750ad90621ed2855c163215303f40e2475380c21d4c40450a3a1461d42853c0fb214b058c0e250a390921fea850c0470569427e079807ea13b059c03f509b8a7e149a40ac6bb0b06132c2a8881510461f2443983310c261c72800c65f0d764002289c14b02a6144a282c3310f96155a27ec4fd0d0e141284cc64506ce1bda81bc6e90cd640da3e5c7cb0fb6205a84bc6e90cc61c9a3ffc8510ffd1fde41187f69ecf3d9c2db8ecca12b1f6c3e54831908620c2849c2bb052519ee33d832ca1233e0c42d508f8c4218741ce872aa11b132c2ba854ea11703fc263807d05a54226375870b0d120cfa843c85f1039401e2d29006a10b1ae432b8714a03f0f842e848219042407a841c5690c8e028c59d50818bfe41fe1168326a0fb0d9c83dc2bb075941e621b8468a0ef108c03f50758ea60182839c22b0c091ef640c87bca0e3132c289506f827601fa7ffc74b0e2920f641e861a8e8b1d1442e486985b6402a3a5c56510d221b43a5874510b6203c7ff906d8c161bda80ac4310c864052835c74b10b61bca834c2470c71419e8118638a0cb1bac1ca866b0e55418e06d84aaa0c30f6c2345043a0861ffa82fc4d10a4d4176344869509fd2036435880ca03f154c2a88611203d416e40e859ea0b30fd47be50578cba1c6a82ac85d10be)) (q (ReplayFast.packedGroup 6 0x12ba367c6cf0d2d4a3e0c0922ca51b0ba40ed41178db60c042ef4115822e045434b5257886e19b492b476d8fbe1db2945c66705594a2693e8742a50f041409444738c3a18ac236446b88e6188c235528588ce115c31c52838f261f8a940c2a924ad49fe2e781f2a4fb1dec099527b8c4a18dc237527982c603bc52d5277884e131a256c7df0f09129e25384aca4eb198c39542c58e9e1e741625273a4ae0b4a3b0c3c50f9e1d82938c60524df01e42a5526d81fe131a935c0730a9549a622f84c6a4cf03e426251db80f2476a932c133001a07c2931c41d07f949860cb8728a4bf059492a925d80ee071292dc61d0c5611ba92cc5971e11495e32991aca4ab05942a5525380f60712513c5750aee289a928cf83249f1f441d5524d80fa01d4262476381121d8a925c0fb05a201e40e25249873a1ca2923c0f52205491607f84c500fa0b42804c1452012411a921c667040a177a920c4dd09da1a5a91fc119011e0ce40bb523d82321a5a91dc105024d48e609391f5106d48de0e781e8a46b0bec34b5233a3be049a918c10702f2049a51dc585147548be04780b6a45b020c06280a70ecb1d6c3b2522b80e612fa914c2df0059486e90d8766a44f1a4c187467f8cee19fc8f9c7171f560cb2585c4d7242614940a08b0aa2fb089c0f45077a08247ca550c22903cd26762b085651339296e01e9076801f41d403087810fbe04d400783e293f3296c4fc8353154143562c1917c8b7343542dc5225821204ca911c0e31ca548860af8326a43f0224062521d81ca34aa77ec41108163bf290dc77f0265486626a8696a42f07240fa521581ca1e4c3a7521389ae149a908c6950a4d0a4e11d829290d7105c435520f903221ba906c1c903b5482e13781e6a1932f0c1758c1a93d70d341ac8962928b27ac1a5835306aa25124f5d0c912860d844f550c986d60d7c4b9483fa19220fc1a8836313c148261b38962a40f0dbc1b18944a40b1c6c7cf859ea4070f7c28b52018c8a1bda8ffc24123f647227d7c6eb1f5d47f61208342a3f71a241a24191814606428fcc2db23b13fde7fb82b0a3ef03d405e51f58ee21df28f9c6650c7147c607680bca3df197c38e51ed896628928f5c4b3160547a61748ccea3cf0b6c18651e1a37a1c0c8f051e58d361bd28dec2db072246f48df51e3868618b439351e185b60e441a051df8ebe1dd28eec2d706960cba8edc07305a147661c68247068d113e218844ea39741d48e551d7a19e14e28eac65f1471474e4068788a3a329fc5a381d91409473e15d8e5aa39b1acc38c51cb901214e28e4c65106e61c2a8e3c6bb0e31471610283129f7319e47dc51c38ce21bc28e0caa909662a8a8dfc3910e4d46f63168346a377194438551b98cca0fd42ee45bb83b21a942dd51b786ae3e8a41ec66b107946d616e8206a367183419951b1847a09fa8d7c23d056146b611e8638a35718f43228a08a353298c2598a68a34f0ce434b51a59d060cd470251a386d239e230ac6150a9d46763518645233946863218b04a33f0234016515d8c8a1bc251ec65f147920560b788149f2b1a8c8ae48219f2a20828cec36d0df12c963308b24a33709341a1519986de1a8c37a51978ea21d9a8cac69b0acd464e31b827ea32303d4236518fa31e2a541aa8ac2a31f0dbc1ae8a50a31b18743934a0fa31a0dbc1b58a0ea31b2a541b889e6a31701dc1ee518989a213fa42ac74710a9461e03984c6a30b1dc43a651838cda18e28c0c241067d45fe42e859ca147428c25b517d8d661a6c8b8517b8c7a1a84378517984960934167517781223ec2896c5f3225945d63318724a2e719141b386f2a2e33e542a7860b0c221bc47fc8714a2df14cc2ce4fbb9f0e3eea8b6d0310aa145ae7fc86f2a2d3199c2ee5167839e07928b2c3b707ed45568aa85dca2c7198c2f185dd044a181a8b0c4d109f5033e12480cf0561457e7518e9908f634da8aec36f0df1456e1e287cf00c1456632486ad0e11455e20d841d0db9455640c91538bca1b0a755ceab1d3214346e843d78c960f5c2e15151848e0ad2372c6490dc9453e35390b908521b828a6c6ab0a8e1b828a5c7451099452601483f8a28f08c430051458d3a179c3625143846218128a0c819102144fe28887ff102144f60af812ea277091c19f512d8c9644b289cc5ab07b6140489bc111025d44d639d87649f9b04d43bd87428dcb1ab42e1454580f215143728fcd0dc141863259060a267156c218908ca18b156c86245678ace44c632186f0a25f192c358912d87b6170a895cffb0de921062598840a2531a6c863c6430ac2431c7fd86f0a24f1fd440951118c9e1c2a868c64f0ade1c22863c4cb0ac24316218854ea1731a9c36f5035845e180280fc4330a9d0b1e3a7879d058d3fde077807e9f9b1aa43004fc18c7a1be27dfc5330d853e9633487249ef71ffc2884b25846a209a253c62b094d21ae1db83fa907720ec4164859805e431242bc6eb1f4921462d591108ba316942e8484f806e3f02424c6bd203d211e10c8ff6908716147df48418cb23dea243c451090d20fe1b390c6907b1ba481a483780822c9241ac04b21a120ae11690b8904703dc7e645b98b4616e2092c0310249077601981dc83bf00cc0ef41db8066076a1e5c03507950f1e01a83c6878b00d41e243c9806a0f22054c02f015102ae01780aa814b) (ReplayFast.packedGroup 6 0x229c48588fb124e271247dc685116e23ea493cc0518122dcc48e8181030e2f7c7e48bb2921b18c413e885100ea01e411581c51811242e2a188a7138a249c604891d12162f7c7e4890c924f1a1407a88fb91f6071448e86e2921b1a443428c090daa13fa485c16f156d229e34285e5156e1b8c1c288a7138a23ec2da827317da16dc5fe84ef21ea29fa47dc8b7220516d66028b730302061c5ef92f51765150e1a486d70a861f5455b83850b691f566a6816321d916d618a85ad180a2dcc1d587d30fa23ea47c3903f156a29f44e1818123b9150e18a83490b5a00dc1398d4d0a8630244538c0517da0eac2da87d50fa61f443d98fa91f0e40fc55a8a7d13860b5c8ee817d05e1229e2d585ad156629ec4e08b45207e21b47d4816f23b9150e1c28ab685270a4c6af86510b5616b42a190b9229e229c30045438a8635a2467c0f924d1229e85c82930d260894185488582ce01fc441c22d114d150e035806d038a150a2c3cff10559150e467838517f50a4e1cc88fb1106150c14985731abe0d24313862f0b5a16bc328890d036e162c191858707f6214425480ff110a43f247dc8830a860a4c34286510e12189c31785ad0b5e00dc1cc890d036e162c1fd84a901f2117c05b801b21f9229e114827c910716b42a185af07f20a4c3898691036a23ec29485908b0f242c4418587114d243614981b50d2616b42d88d6f040e0c3a47dc2930e2614fc2c84885921a221445485878d72249a2a1d0fb229e0bfc859914d0526189c31786910db614a42a181b70951150e38985908527189c31785870526453c17f8543229a42cc25288faa1671a1421390b2a29b1a148ab45438d22150c29348fb8f8e32922c3c6270c5e1a442d68049008e0134486852d095e23ec2c388e8852716ac2d8914d052642de11481e885270a4c8a686510c6209f401b8d68852745341c08d5f06e60d24313862f0d221a4c2d685b10b5e0adc116883505fe475c85b83991fde0a4c07f80f109560fe42968c070f8f1c4c59042938b5a43f40098015121622d445386571f461f1c3d58293017e05dc0dd51d78b5616b48a3514d8b5616b485c86011adf1a146b786e0a1eb2fcc5f682e9176535be03a91031815325e2d585ad0c012f6e6448c970a1a2f6a6b4cd4d1815357e1b98ab69a9b22dc8524bb196960dcc3138bb11a9a2aea5d8cb4b0c4e2ec44e48d4d8e5a34ea5d8c16f176134ee1ce872697632d2c3138b4f0e5a1c9c39281b117d52aae348868509fd24fe086808f203924762d585ad00f601e430048bd916e440c0e2815d09fd22de03a80fb01ea2142456c07503891efe40b9095065d1d4e21985528b0f161c87a4521884e0c8607f84c483ff1ab438841178cd24afa08ac5830af22aaa02ac3270d7e475c09a40518082014469040538ea614da028c0450086359469f85210bb2176c48e80510dba045c36f4051975e2ec40218d3f008a3594290891d0bb204540288d69060e07fc92085c30b92193497f4051822a16cc0218d3f060235340228d650a4217646b785cd00a2015402986c10bde202c3df83090642357c84b88ac822b010c69f83011a9a2ebc5d880451aca148448e81150bb235bc7f88d3b116e35a436088bd26020ba40978d1a916f010c69f8ff11a762ebc5d880451aca148448e85d91ade0c1c34b924109be22da48ec0451aca010c69f85210bb235bc5d88baf0d121ac41808ff11a9a34ec9838d69248213c445bcd63127e346a290c0431a7e01146b2804917622ebc18383011a9a22dc28e8521221e35a43588ff1229a34ec9838d6e916f35340218d3f008a35944358d63123a1aac3588ff11a7645346b793070b6e35a445b84f1260945361129308923b01146b2886b1a9a010c69f8bb1223e01f420d841d229a35a448e930d9fe24bfc985c64d0b8524766b78d631a76172448e5309883a180a983c6b10d5624743608d63117a13e4982c2e91a354c0e085812e923b1b042db891c927f0ba42db88b6915b010c69f80451aca17641028d6f0d8224fc1c388ac8a43148434b530182aa056468d82e91a994bfe0e581e4a1a31abc86852fd81ee3ec297dc2e104960cfa97cc15d025d381e2e5822b0b8536567038cdf02f2365297bc65305014bd60b08fc899f333e476482531de94bce07b80ff08d9464607e9190a5e303d42375299a5321672977c049008e070a976c0fb22054bae2658556a5d314fc36e52e7845207b2972c6a723914b8e280846309fd4b86357870aa5b71aec26592daa5bf155c818887320314b768b58714a5b3132c96c52db8aba45c2424c5a510914b662ae92d78de23fec80f52d58cd2163c82452d39ff6153a968ce531cf60e9473047fd8ffa216a873c6bb21cd4b3e3a286f2a59b193c965c56f1f094b260478342a58f16b4962c6ab258713447d74fd98b5a3f627dbc6b11f6d4b06103830aa08b162c82252bf8b1e1caa95ec7170c260cb295dc22b03d94ae689e86e0a56f17cc37152b58fea1202959c55d203e4ac681888650ded4abe7fd8550a55b0c5429786e0a1b7163c7d243a9a1b60ea2955c1d70b954aa61ce872aa54f08dc19652a58daa44ba951c6b30af21c52950c4d10a954a7e7c38716a53b192c23484710b8603e42fd85f900fd4a6e35183570de54a667cf8714a52f1d1c2ce529587b6140a949c5bd16914a4625e84c701e6))) (q (q (ReplayFast.packedGroup 6 0x3f8c03e81e8a1db1a4c18547d58856194434282930e161a4434285010c621f54876931904fd1f562d685ab0bfa2fcc5fb8c0318121b043ea8bf1074e2bba3eac5ad0b5617f46048bfd17e6300c36087d522fb16c48be531d81f64c6e0ae81c4a1db189c31888b72496071439a82c9073e055c876872b1777068c15a4bb5a6362eec1728bb4a6370b9c1748c128fab2fdc5f985ab17da0b943ea531982ba4c5607a81c490af2fcc5fb82e7176510ae2d585ad0bfa1944318829310ae10aa857c45f016d25be2d585ad262a25ba7f0c413081e31da60fc1c9215d2ab62d585ad17ee30245b98bb318022ff40c28447134a26842f3899e90af058c0e280fb01ea09fa215c6510d0a0a4c388856f0b56194434282930e2218c49888281183e09ec116870b1fc213d407b82d1006e189c3498857257e48bc05b8fe9011a13ac39a842b073612f439582b50b120c045fb8c0917fe2fb45e38bfd18062f7c5fd850d0b6e0cac5564fe18b5616bc877832702ce3f8423183dca57f006c03180b6983f19441498631183e4c4413d4c1f8ca20a4c3428711257e307c0af907ea57f013431885ad0b5e10641fd88cf050209fc01d822901fe221495f807e9fc31a4434285009857023406e4c1f8d2216b42d78c1f07f2106c34284170a01307e60f85b10ca218c41498fe10b5a081c1428301049e30245d98c01178e104c0188041029230ac5f8821b01d60b12615c631052619447f085b10b5a081c342870b0c4e18bc14e84ab0b1e1cd260fc04d0ca21a14149870b183e1cd4116869317ee30245d98a7d030a05ec5b98bdf006e03dc04782d1203a044c1cd8312983f194434282930e16093c983849f1ad2307c7f68c03176630045f88bef1732054401880eb008621ea60fcc1f188208346154c1f8436084460f4d69883635a2983c627260d4c5e6018c070b2e3002983d2a90e694c0e3c08134a2af29f4654514d80ea01cc19350ef80f601f419348b780d622da56ec19703260c32544c135219e14da53ed14d13a929ee54385e7151923ee07090748fab16dc54445b582aa4c0a149c65105261f542da88fb148e30222dac7d50b6a0a4c34886850ca2179453d8bf321de22dc88181c5168a05748ab4a7b8b5616b453e85e714f60c6c56e4a7d94fa0c6c56f47d58b6a16b45a486510faa0a4c35f9317181216d498353178b5616b4118860300f60c9a988c5ab0b6242da983c5ab24d1297e2d58a5f24d3179c5a34a5f8b5a2d22523c6bf1595220e348868509f516d614986bf0b5616b42fe85b490a343d45ef896302de291a2daca5f1106109493482930d7e18c4328824f10a230242da8167064e088c116822904122fbc5f88bed04fa072498887970f1e07742db930717f94c462d685af03ea07c42e7828b17fe2e6424783f88b6b30142da82730abe16ac2d69311262b25ac2f38968a6232fb45f985ab21ea0c6c277898d261f16dc5fe45b58b6a4532984cff1244d214652f8883084a194442893129107297c149888300fa109c20f930e910749a43288a5f10a20a4c35f86910d0a2b2c9848c090d824c4444184fb262715bc26348838c6219447f1845b11062fca988cc090d821afc3488685261e3f8c2b784ff24422fca987c6bf0d221a1427d85010e0648845a25309a4d2300a983c45b1fc54c1605b9301804204ba95fc159229d49a63288a5f10a20a4c35f86910b5616b434287d52206071403d807902ba180c5a291578e0613fa8a7c6910b5a16bc294852709160fe252fc2930d7e16ac2d6865114be1f5487788b72206071403d807902ba180c5558703168b32a464d86c11899297e6058b4505260dcc328870314bd45362d585ad139e179c4e550fb81a612aa876c6930b5a16c4103839b06192b2e2d585ad0bf9297e35f85ab0b5a30146008595180e17f48768d6917fe01147458c010d7e18bc1278c0921f62fcc52f821d1fc613bc2378bb304e609c4018814f21ea2fc439a80eb058a1c8c52c8a5107062fea52fcc01180a18bc2d585ad08d22ff42228a5f06362b2c2f38acca1f71a4c0b383270a96088c28d831314c31c8c39a4a5f8b5616b453085e714bd43b66008c050d7e18bc2d585b100f601f42148421064e07a4604846917fa2fcc5f685b7088a2b2c18d8a5e968b302c3818c05168a300a85ac5ab0b6208ac0f450b38aea132c2a8485180d601d407c80ff10a135be2e789ce8f9b1f343a74d698b5a16bc28c83fa90f70a2c162487790ee21ec03f4d5f88b22ad620f83dc85270a4c3818651156a302a6a6c10d0a052ec634990b4968b1664600493f807224fa55ac7d511f743bc45b88bd838a01e40ab85438d2616b42d8830d061e0e6410342938d0a1944149869111f6150c87788bc93871a4c1ce830c8a87150c4ea490d8bfa302247dc6850d2223ec01e80390a0523ee3288293114e301432883730d0a1c2439688fb069224344e1406180c21f3c1e6490d914e189c31785ad0b5e4a4c55a8bfb121a12c42ca8599180e300c2a3853f07f606dc2548590956b0e142af897c921b229c600903f10e621d43a3874907560eb418a82b7121a14bc2bc85a0921b1a4434284fb0dc6249c2f2890c956743d44b649c38abe2762493c41f121703e422d84c691f7264445385438abe3012149c3730ca22d2c5d882930e06243c2a18ae0914f1f5447d45438a86) (ReplayFast.packedGroup 6 0x182430691f2a7d7163493a509d845a42729f1c22704de0b4a941c22703c91d0e20880eb0e85172607c80bc89f31ac42e4400f881e16dc05b8fb10882093c1e6928327c5000e27284f90d2d0006007800300024c0a9f4c07d00ee0b429f3c041029a1d429f2c07d00ee0b4a9f1c2110b6e4f860e481dca7bf1aa42e2512381e203745439122a7bb162c29553db8bb20fe29ecc47d01914f5e31184aaa7ab17040f453d382fa049a9e8c21d279f054c3a8453b82a61b0429d53cd81ee4ea29e5c62d0c6e12ba9e4d26d1f6e181a9e3c2e902554f1607c845f245d4f0e07e9102a78303cc06e40b981f202e2542c22f15094efe04e809b0c714ef607e84c6a70f03e49c353bb88ea487a9dcc0f3097d42c60ab90b0a76f0d8c18d90f9229645129dac6870dc14ece2d785ad0d221494935c41907f119de90f810924350ace03b926a85570acc31682aa8c3719dc30d53b18be6490a0ffc64903fd4ebe43a871aa7474e8c23453ada03a1aac1db869705c200b2197c355065d4eae07a93a9811e3ec29d3c0b1274b090c04f53a38ca63ec423553a183b23aea2e8c3e10bce1742545c10515154d6e20583b508f24d6a91dc14924754e7e28f916494eb1b041748a748173116c05c539d863e4c94099534d85be047291ec3f7269a0fea08dc11b24794e6e22481872733020c9cc4fb78c963eda0fbc29103ed22b603c88aca7330384053539784d218e29cac1c903e14e4e01a840b20e94e4620d807ea71f02249a3538d88924a3a9c5d26925254e263698110a70f116c05b50af81f242ba0fbc5cf03ed4da623e80c48ec3111c3b0936885071e04099427984f218941415385891e13129c1c50702694e0609a84ad07cd4dfe90d8a4ea6fb059424a537b883a0fea9bcc4290a954dde35881e8a6eb079498581e8a6e703d49b8c463016d4dbe07a80b6a6db03d47d8536b88b612fa9b4c0e9088e029a9b3c23100fd4c963de8782951705245459324a6cb0384223847d24594d8e04180e101894d861828696a6bf106c1fb535d811a03b405b535b8a1e0f8a17bc2f70d2d4d661158fcea6af10942a55355802a007403f401b8026006c03f43b987720f729a9c12f0d5604428adc045076a456a9a8c5ff047a476a9a7c2310c054d3633285de812702440498638a69717041ee53498522030a97fc21f25fd4d1e23d80c4a68b0a2c061503d806240f24b4c97b12d20d5c4e65343876a173c1f253418106111c054533f8d5e1c3299ec0ed1f614cee268852c892b00dc07a807e8913122424a8638a6731094263533788060ed41f183c50eae1fa299ac6690e554cce1a583831f453e9634d86f2894316247d244998932128431c429985320a9431c53318a1a04d2997c10705d20492130c07900f61764302425984b21834130532d883a176488c45bf8b7e3fc290ac1c90f2a1ef43c981db03e20aec18e520d808610242e7874f1f2f1e540fa4f898e061cc2624c231045217125dbc4d10a7e1aac2804bb5829204140be9238951747d409340038fb641d400183e2950f025c14c80dc893f105c24f9164950b03fc7cb4a57853a081c01180dc949f022406148a784f60a0407b80b690a314345ee47d5812a4072215c6310fa90ebe5da8c0f18920bac5db42938ca20a4c21583af0c6225bc45347d5a65a0a021d7c6510d0a0a4c318871117ee214413d828117da03dc1d78bfd08c613d49178bb317be0bac0bd896c875f21445f6824f05261944342870b0c6225bc215827b050203dc9068c09056e1cb42db8a87062a2fdc1d782eb17661f5489e43af8c621a4c2d585ad12da295c5428a8b069e293c19f8381075e3e2481f4a8798122fb42db8bf70b562fcc1728a86a41b2fb40198bf70b5616b42d886d7206a1b5448e822f1f9e2fcc200842718060b445ff82e5042a30040a9804514b20e845fd883505422fbc5cc921524192146997826f17e20a4c5fb931117e60e9c4288bb305ce2962997c2930ca218c4996caad04fd4cae348868507861402994c2e7029e0492993c149264b041409953238d260c4c85f9321827e446a98fc6930342066c18952cb8b562a1a7f0cfe118fe102c649517d85d6483281ed0750eea049a428c2930b5616c432881e900ea01e4428496f807600dc1404851825e1f5601092cb016d10ae2d585ad10a225bc81e842b0ca21a1414987d50e2225bc3188aad050203dc8818c090ade4c7a556c5ab22f925be2d586510d0a0a4c38887d509d610ac31885b104fe09ec85a81e900ea01e4965922f038a2fcc5fb8c0917be2ecc0bd82e712dd21462d785ab0ca21a1414987110faa214421586310b6201f49918aad03d209ea556c425085201f403b85ab0b622a3c604931f241613ac556531f97ee2fcc318828117da48bc27582e517be2ecc0bd896e951f01ec92e485188423f8a3eac42b0ca21a1414987110b5616b42d885af0faa4c7c7f1807d10a220d42d785ab1fc6105c211807d00f601dc2d685b109ea07145f98c0318122fbc5ff81e9176a1b042e78a8e90a316bc2d586510d0a0a4c38887d51fc601f403d8077085618c42d881e90502214499053238ca21a14149856f0e214c860e28bf29fc715bc1ee48518d2618c4149833f0ca21a14388842b0faa4c7c13780f708c613d49178fe300f607145fb8bfb0742214298fc6310b5616c413f827b08c6)) (q (ReplayFast.packedGroup 6 0x28dc51f83e1145953ce7568d8d030e335a52ec355069e297225fc425097d185e4088817108a425430b8332a9e31924a3f54ef81b63e4aa76c23b065953ae2bc8ad092e30d3c1a58970a9d30edc1ee54e78d624c2aa72c77324752eee0d28bba924315fc4904a89829a2a22197c16f065d538e0e593d4a8c3190ca3047c590321f12a66c6e729991d063a081dca93f53542c2949e93d727ac4f38355129d538633691aea9bf425443a87c92062132c2c1871d29bb18442ab54db9fe614028c2d185025153662bc90c4a9af05bca13c563284d3e762bf8f9c87eb0fd429654d58cba161438e54d382fe336a1e8c4d720460f4401654d186ba262aa67d3ed22d5533633691aca997187492d8471083e1312a64c22d1fd1531e32e8b22a98b012402381b88c2b218442d8845101a1852a61c7390e85412e11d94b4885f10bc82554c1a1d2130c87354bfa77e05daa5ec5ad0bfa32a23d1c7a304b54dbe047936ea977135c29449e586aa0d644f251f38712197c11d91f2a973036c33694b7a0c618dc15854b58cc210bc41c43c78fba0f1aa2fc43328bd52ce06d81c09ef73dec43754b18c5a09fa1e8d41d07a20f0295ecf871f064af22e9c6570ba552be7d092fb040d52b64329198a95719340f44a578442295a914c2dd245152a63818f169f170c6c3598f8aa9431cdc3944979870e25e24a5d4a11295281e39a870c9297281c1b4894a96a70e645a954a781b60aaaa52ca05057628e2a51c0f521495256a4a8a8106c2271aa50c36706ca271a4bcc65f0e2d259e4b3836912f13e2e1af8f8aa93f130c80f47c58f8a21bc95e460f8c2e183aa4ec1c1037a025406e549b8106038405450698dd219ac83454998b1a1ca24b3c34b069e259aa4bd055075552561b4836312cd51cea398346a92710dc2365491873a163439553ff86e64ffaa47c1b90e4606ea1cfc39f022d50de9df9436a91b0614662548b873a402a8c0c2db07220dcc8c0548984ba1ea440b54879412179c50554858cc617728d6c651052646b2928c38306960c6c92893329ddf0aec7775483a7f628aa777cef90e063bbaa15c66b2855520632485caa8571634a15547f807a00ec2e5547d8ae650b2a3dc0630059050e0a184d902391ede3db8866a8f30b6c1c7901b02ea42fc0b9901ca8ef08d415d825ca8eb406c826947384820dfaa38c5170ba604c40f78312a8df0dfc1a1546d8c9611b2a35c6a9281951a60bc8cd4a8cf091c1c98342a8cb1a243715463a7f62cb2a30c42f104d517e3308826a8bb012c02685e2a8b718dc13e545983e21e6e3cd8780a8af01f4103545590c21bd2a29ca170576279aa28c23504b9513e0b491f8a89b21ac252544b82d2063aa24c3a51cfd171e32585c69b3f0b6c6cf540f8722503a9fbc24127ed50d62d29434a80f0b74a03544787324712a22c38304760cc2a21c831109141be0a281ba81a306fc0de80d120dd510601583d1281950fe30c8330a87b1864199543b811e05daa1cc205061550de08d8176a86b1af442247418f261d02a19c6230c6e0a02a18c4330a0950be01d803704f150b6335942b87361caaa14c43708dd0976051864704b9412e32388269c1b06140c38e7296bf0d7c18d8ee896b32d642f38b5e9b3f0e44825834699cf367c706817919cd119622a84650c71509e2188554a84b024c05b542386e64092a10c0f70179507e30e862b08d137de6fb8e569f430e347d04df79afe05f46fb4e639cc62842a0ec04d07e600b29d0c35f2741506e07c93a8a83301dc884528b840a4a2aa0bc22f05a5398e15d8a449cab398c1d28e54a82b0274047846ea827012402381c0a82303fc169540f9f6618b43954f9988d611bc01e90228b8b17147cc85caa81b172c70381e4a0c719b48315029a1ce132c2c19028a817023c05d5409840a490c18585e5062a1b12069c0d3094d501e122820103a950163298470a8070d7c15d823504b518fe31f85a303b208d41b588390f422092a00d1bf0c5a4fda9fac85b0c264fd29ffc2411f654ff67be924327a310741fb52c9804608fc45340918176024496450898ca20904844529b84b61ea4433516ba2d61c5a848d29b212246da953c2d706a64a9a94ec6a9253941de2d69076800301040004b0b8b162c2a89cc6b122714f2611793c8a42b085490a539f882e4e7a8adc40322b54e760a5939ca41b084490652b38aee4aca88fc04d223d1136218844c87530d2c1d4538d882a4f420fbc21103ed4d16072938ca51f02249a2527181c24a3a33fc42924e1183e307867e8a8b01ec2a2453b882a14ea9e3c14f278d42c602490b0a65f053c997538f81ca4e3a9a3c0e5268d4d0e2079342a6630534998534181ca4d028bec20b22f9295e0788a56a45b03849165279846249e293fc21124fd4a3610a928c93d70d4c4f5499d8aba2672903c36d240d451635a9144a7c703dc9f153db883a4f6a9eac22b27a94e9e21d93a6a697108c9a548b78c3e22da215c61f0855212632c8848a3ff0dcc8ff520b844e482a911c0e524454876075921ca25b1aa48964837829220da41ac2211069208e1168822a67b023499e4a8781e22a1a028c03f00a130ae0768c2aa7f70e7408b5165882e45927f9c4171fe54fe633680db05694fde1c88fb287530e0c1d49332a7eb3e0c19653f382de154a9f8c7cb06654fbe261871ca7db) (q (ReplayFast.packedGroup 6 0x4454434822300da0c9c01c803d176d401e15d88aa9ed713448274e27a4521a5a6dec4cb21a92d966b3847f1ed12d8e7b98f6b08f635b25aecd091c4e05e46de4b578cba5442596c66328b92c36831954529dd2bbe3338205077646b2560c03b26b12a4e094800d03bd29062c185791669283611a909293ab1a9c7d749358c9a078496449338092013429648ef91de23b40164931a26a0312497c2dd0d2d1cf6a548f208b13112423e922c890b134429386970a521abc3588ff3076e0dfc1bc83dd093a40ea1cac04d27210d0e3288710865f0b5c19742bd969627542af8aef057a2d9439a8579207e21b443a90270e8a1d24aa38b63126a05a40b78ac123fe28341ca838706850e5639e8343a3f2290215ecb4b057a15dca3142bd857a29042428aef169627542af834315822a4c1ca87d3204e46cc832439593aa0d8412383950cd60eb415b82b123f206bca164343890a2754577816f0686205c84a91dd15250d0e15e8a4113aa2d2c2af8551099650ac59f42bd890a27545a58aef0abe24cc4978343158205bc1a794450f923e0c81887470f161f443a985532a2e167c0c6818f075a10c4208815101d20af48514343969624c439b8285090a2bbc4ea855f0686492c1cb8589230228322c4c3651ddd0d0e4ea8b4b0abe16240b483971cfe1c0c1a18e6b04820d94506458993aa162440b87490e7a28341b98b0d0e4639ac1b08a92961b0e5c7404589969627542af85510aa6132c2188433167e2c34596856f0b123ab2498c48515de2d5c4988ac0926b2d2c4ea855f12692d5e5a589d50abe05bc1a794450f923e9c8188b63126b154c21890d1161924c61c891bd28021ca40b48199234912164ea8b4b15de157c49a8931090a2b040b7834f07062904335883d285a4fec39b91b3165a205c406878d1036063c0c695170b3e028408f852f096212cc3578b0d0ade193c27f927b08de135421d902302ee08045dd8dfe890b27545a5855f126a24c45ab8b5d090a29047d09065107a47e439b81990e061bf43808c0520d112161c089d51696157c32d93fb165a423459f83e1200e0a44242508d85b6522c2c69499281e52843818ead21074534852500788664234866900696af0b6c1c089d516962bbc2af9275212e1cdc8c08a0d06ca555c52082bb27f646cc5968813102e10cca9587f30e922d5c84183b1161a0c547db92ff0615555e16d91f90356471281fcb4b0af240fc8428381070a0e1c5ae8ac114820b6c8fc82470cce08148e281a70569517e959867d28bd46ce2c6858f167e53d45964f95a3663e52aaac80d0cfa407aaa9c2bb1df547ee3288373048247ec388555182d25302aa7c5612261553632283710df1551e1b49546aa970c2c0d4830eaa8f551c37a4485886653d48938484aa931a8c86355478d462a4a81fc71b0e3240fc82b865f0d762d745968a4120b22cfa834d1f9072a19ac395824720d208040d782b4aa8b10641fd50078d7a401aa6fc6b90e390fd626883f4a87f0e142c186bb09960d3c0b7855729be50faaa1c39d29311f063e08332a4ef03e493b55418b5a16ac301553fa12e081aa9ed03110e6205c84a953b870a19ea1ddc5e30bbe0eec9e8529f8456079a125c2e104960d1a83ec0930169415632f907d20aa1f44338929eaa7310c47bf55378d5e4b0a8e9c73521a13dfe2b1855323a63dfaa9ac20527f153767c3880d0996160ca6e90e6a0d347e47d783bf20d1401e32c9006a2e3132c2c186bb22e154ce11283108adb15b43218f94aa63194497054cf811e00b29fac65f070e1c729f6c6810cf219d41a8838527da533c9fa86f2a90b06f404a81c0a1f712ec87d45d18cb217428a9d153290954be2f38aeaa92f010c60f517386d2525a82ad17320aa41f27dfc6b71f7d54b620e83f8aa57168ca95514b9dfe16dc7614fa5a2963e927ddc80d1f7554ae3208b24aa533fe438d552787121c6a33dc71b0e32184c33d54718cb20f8435e947093271e443dd436786ce264aa92c63d25ad546e1ce9096a887510c40943f5828a0fd2a1cc68928714fbe2c193ef21d11f36219951a8be31f342f85523894a548620d83faaa3f03ec1695367884e4d9a226c5630899547618d869f0d89546e32e9028889b191c051844caa3314cc36355178abe1672a8ac39d2941544e2b294f4aa231acc38a550f828a14a294cc85b101a3e1c42150458d6615e42af929887db05142c5866d01b60e645a981c1296e543c10081fd2a22484c822852701360fb434a82b110560c32a88c16500fe106c21284a6aa1f0e642c59009208e4fe41f78249245152de06d866d01fa03eca5b550d86924b3284dc4d12135542e011802702ed542606d84a8983f082c60f52658efe1e6493255078106030aa82c2712799540e07882d0aa031a9c38454ff884200f402380f1213953f69a99220a9f70dcc51b54f982ba3f228c2c151020e4612a7bc0f705a5525ea4b90f88f0f0084039812e8e7f165c78b41718e7e1e1c0b85183848e460aa7ac4cb0b02407a3a9c16f0abe15dc3a9444f8ac6113aa5ec105207951e62d594bca8ef0d94a3b54418c9651029ecc0e527b14a3e071928ea5b715e496d45d38d72174a8d6c6e723594eb631894788b7719042dd508986e6422293cc04724f142de0e790b6a513010c9444055829a015251fc04d275928de3288f84945b) (ReplayFast.packedGroup 6 0x16bc3b787750ef641d4200840518ea4e0c1fd4005990231dc5508c4b029e00c42d6919710f21eec3ba917d000a2e8401f874d0f1e308c60a82e9024a00340ef896b063e291cab24c7f8b6216bc01b94ce9847320463b917d232e00145d08aa1155a30cc01f8c4b029e00c42d585b11fe207ac611824f10f500166408c7722fa21e43ba919700922a84625814f006216ac2d893d71866001460a803b0faa2f9c083812505ce3fc485a81eb18a6308c63f824f04e655ac5c1875b1fc1001643c877527ae30cc6408c7722fa465c0248aa11896053c01882e9265e04945f38005001a1f543a680370f1e2e0c12981daa7af2a846258aad182a4cbc0d38be6a2fb03945d0819b17f921e66408c770f2221e407580e522fa30cc5d08c23269f088414e903290f300c46408c77232e2a84625814f20ea010c6118aa1189616ac7f88c1505d221e28cbc40108221014ab18c789fc3021407380a499032ff407e88bc98df09f41ba4aa197fa42ac5fe90a5269e30cc7f08c23190231bc3c7917d0eb61a4c07a80ef17062e845508083014a05e49eb8be699033f84611934f18660834637878f22fa010c6408031032e2f9c0ce81a117a22e840a49197251d2a862d585b1049e094c5508c14a69f429c5fe517d98ee16ac2d880eb01ca03a46198ba11706556c905955d18a63054127917c9fc3320463b822320663f8407580e518660a745d04c81880232027f0cfe106022f440a49569006241d43c093269fc3088c81982850b5616c4ab787810ed23f84619829d1742541c0648b8308ea11ec9058c75182a2d6c10b8c7e9fc3084ca814c6f8efa55bc63741ef84621b6c0f74c818b5616b463b84111fc231e436d934e98df308c3cb956d05fe320463f821118de07c40e49503a6223052637cc6f050a0a441448ba1186608b4a81556d8efa55b2ab8c5070b5a16bc285850f18f2548463a556f860255b69938bd0aad7010c108874caad3010c0208c2306022f42640c5ab0b5a320436b85fcaacf0c7c4c981daaacb179c63f55638a3a31d2ab0c14b0ced557e1a38374aabb023497e555b811a02d2215c6270c6210ac8c055578bce0af2850d5570096189c31883932142555e3499556aab300e42d885af012a0434016541797ca505a731ce6315e5173e2e78bfe9abf16ac2d78d5e8b9f2fbc2e78c08aaaf54448ec5547845a5042a96cca9190216dc60e552ba5863022a88c17302ea4072a77c1b1068952ee07b801b1f6152be214822f2a8152a62d585b10f6922f685288bca9332e0c2248c76a9172fc41288bf6a8c716ac2d6823128c551ee97183dca8e72dfc629844718b1518e2118602a8972dcc5f8825317d950062d885af00d651ea9ebc19306253e967d286c48fcb16ec3f288611f694ede5f68bf305ca2fda87bd0f717654e461109032a6b330f460b825317154c3e10a821918194b2622d83dca58b1a4434285028a3b16b42d7851d07f5489e34985ad0b620c3441a9226a5874c3c5f651b381ae12aa8d2c5b50a4d310e60e8c4304a62e42626cc1d189a0ba45e25181844a40ca86fc6910d261a2c342819d032e4472849cbe51fef24740e24be58b5616b4434c07710d12d6e2d685af2a592bde5fb8bf3074e2fc2576c5ab0b6209b43dac22703cd1be681986270c620e642a1819b056110ae18482b085df24e417793ad15890bbe34982ef0f6a10ac37c47b5952e1ccc5798ff7065216ac5ad85b1052628440f581d906ea304a37cc5ab16b616b45b0868515ed10ae6058aed0616067418742ef952e1ed484982b7062a2bcc7fb85ab16b60bbc508829316ce2764215856518bd10ae4ec85ab16b60a4c5b3863d085602843528af31fee156437c88650f16512c4ec8af31fee05bc5f247b5a1260adc18a8af31fee0ca42d58b5b152e437c177c2d70d4a08dc0ec825b0f6a0bba8a2cc170b6e31ea88ac6910d0a427e21084fea127424c19483750652427a86fca11213f0a4c1bc5093a1262bca7fbc34d06a23fda849c5ab16b618c430f9311152e09ec1a590df14213fde508829316cd1f5608987d495ef1b7c15e85e719512bd631386311fee40ca576c5ab0b5a1a142fe82250dc22ba6214860090d301d4300482f884a13122e9c5ab105d07be21395408287433488a838f10d2088c0f78143064d1216702818119b509369628d90828740fc16d838f217e21a488a814502ce050c0ba8173236507be81f93ad2a6e0e3c86681ef0b1a52820f7c5d3049a12140f7838f222a21a411194af069240fc9d68315132e2bb457b85650dea218440c914515d220be26886b11f5d174e12681ef071e44544348223219a051457a832721de4b542c681672211121681f93ad0d324b0a0f7c485222a0e3c4348223219a07bc0a284d11ffa149c294857307be174a35ac425213d1216575824da19a40fc9d69115071e21a411181ef05b642fc0a286eb230201ec0b3815f028605d40b991b3295e46942689537090a140429485270d620f7c2b9824d2526174e842882f0ba5093615e8b610d6a2d9c54b93b716b5050e1c7886902be059c81f911504460b6c85f8145068e424c0a1824d23654b160c38cdaa367080ca0e94baa34b4b542c69108a30344541c788690446433419350d58f0204da866d03f275a4b12849d1d90496081a846d473068141a630e93d6a0cb0dfc7d0503f871e))))) (q (q (q (ReplayFast.packedGroup 6 0x308e5e0925d18452bfe23d8afe984718bc2d5861f0b5e0f7423780fd2206308a625cc7518a5308e348868509fe187c31785ab0b5e0f745e8846e978316ac2d7807b00f201cc0b28bc107b92c2e318862f013e00f434886930d1616b42d88685009a21ac88d8141161613bc88e4be79fe621ac2c584aa8ec712d43b187f8977f001407a85ab0b5e2efc231925307b92f6632b92dc977f03d488180f5177e071403c8bc18d221a141ea84ff02ba4d540974bbf8d2203d42d585af0d0a0f7405b84ff00f64c025dec19f0a512bfe2b1856515fd28b68818aaa91d303d42318c22896f429437141558b5616bc20f92c8822702fc00286270c5e16b40aa84b711d2312c047938709563fcc5f38c4b02261a442d680050c4e18bc05f808f270e12ac7f9852d177a4eac149803d177e2f645168c7105de065c3954a2d82261a4429693ab05262f04644818918ca54140cb8c3f017e189c31885ad18e60ac41468565145931c63898c7500092f6664e8c870a1e2f625dfc6270c5e02fc25588e5163e15945df8c9d191e2f6441b8781032e54443b4872b18e22a9c9ec838905dd312e002862f0d2216ac30f85af0d0a312c88a83dd09fe4f0c2374c758d2216b47f9852d1641314e5e08c9d030e2e32625c0bf000a189c31785ad1abe12ac7f98bd717cf2e845edcc9108f632225ebc00509ce16b47f986910a4a064c58a8b1a97a73254652859719352c565ed8b150a12142c5e94b15990a143c5eb48e9896e055405f80050c4e18bc34885ad180e2ecc58b84ab18023fcc23e8bff11d2139c60193170a4a142458a4bbd8b5616bc047846323164dc2474c5ad1fe62ecc58b8c01180e30140c3859511d22dca089c049022523a63488be711d214b4089c11318fd2c5e2d585af083e357c1ee8c0508b62c5a25bc155000a16ac2d784b7083e357c1ee845b03322ecc6028b17830e2dca25bc199096d17a62d585ad206912de0aa803f000a18bc2d5861f0b5e2ecc60080e50bd210842738d6903560f746028e8b17fe2f1c220846f282a062423d814917ee02d45f88b170ff612da58cc6d50bf92c5e01885ab0b621d44104821303d22fb22f4c0bf000a189c31785ad0bd212a42c5886a8bd33004601841102aa2ecc0a88c4b01ca001434885ab0b5a3fcc5ff847b177a31fc0898529178e143458b8b1917fa30242f4800097fb1a442d585af0d0a108ca3d4bbd8b5a00147f98bff180605545d985ab0b5e2dcc0c2818717ee30145de83dd088230042088bb302a203940188bfd176600c42d585ad206a18048a3822504562fbc5f690f52896525a5fecc0108f61044072803f181216ac2d68b27165217a48514bbd87aa302c57ec7030ae1055605f8005007a189c31785ab0c3e16bc34284ef021a13d45de815517fa06646018c051802312c80e893f282a2dcc1ee84490846105c60484a917fe3f4c23d8bf30dc61b0457e4c4b9802300c05f86270c5e01240268b07178e12a48658bfe97fb53e46034155883e05547e48b3f80e613120aac4ef017e2ff4245858b03321a146018bff1fa62fcc7e48155123a2f1c60486e30a1a1b0459f4bfd89de189c31786910b5a301c62584ae977b001427a8bbd180a2f445fe4c4b8326149c4354bfd8ae618bc05f8627095613bc34885730b5a3fcc2928be6977b15cc08680050c4e18bc3488bbd127e023c0268933270e05dc2528ba1209223942c182ee977b00145de84ef17fa15cc27780bf0c4e18bc34885ad095e46944354bfd8ae64ecc5f3c5730c4e1f1c95482ee977b15cc3178559000a13bc05f86270c3e16b4255846f1fe62e845de85930b2a32325dec56315f12e8623e847f19052e0e3b280a4960f1a44024804d0a51271e023919e934f09f41bf499d82c24d5a3ddc99d0f76157c2b18b068f7726744e3855b134d00163dd8005177a00e45fe815d033207140d181a500ee01d403180f501f62bd49914a47836614a23ddcc7d0f7631ec523854d17cd291e317869118fa00145de8627021a2a845238b83127e023c026893302ee12bc8248b20948f00145de8aa10142291c317861f0f7611c45d08c7b18fa189c63b84ab2932165423e8af8948f291c07e8bfc948f00145de8c4b02c2291a625c7bb110530ce07c845f184702f460ac2930ae11eee64087ba97a305748544aa1808e5562523c1c517f920162d685af2a891eee5fe880518ee31f40028bbd0c4e18bc34885ad0b5e05740e2807701de1eec5d084ab17ce11f41fc819318ea14b45e8850f1629201663b8c7d000a2ef42cb8a468f7700145de8c7718fa00e40b484eb18f22a843dd880510021dec6118bd10092042c60a901d011a02045d080e526d1308e08495710269305601c80490216066c88d4aa1800a2ef40a685b517a1291e2758c788f7731dc63e8005177a104429b95710f76042c5e847bb98fa00145de80390c4e18bc2d685af0a0e55c42848bd118ea01241ff91b3203900165fe8005170603d445e400595421eec002817917ce2ff44b5c69315b921e607d88bc8f772a846258219042a30cc5568c14800b320463b8aa11896053c0028bd1020a21e45c1896b024a1eec0759227186525ae5508c4b0b5616c417482e7182a314c13981ea90f300145e88105190231dc5508c4b029e16ac07487bb024a0ba49848c148f7704140208c771542312c0a780310b5a) (ReplayFast.packedGroup 6 0x2dcc05584ef17662ab458b814f17e207be0738858815716ac2d7841f07ba11040aa8b731abe301434885ad0d0a300c27f841502a61b045508bdf03020214055875d100e14ec29c85930a0e301c4358bff0a1a06cc5e340cb818e032c60540ad89de2ecc2d585af07ba11045b9803d03de1dd43af8791015a02ac073800917e24a34a7f8bf283df2ecc02386310c3e16b491d93c7178e2fcc28e815b110a3f542e7894c8257055420f85e9058e2dcc5f880e70b5616bc1ee844109de07bc5d98bf3162e053c056875d0ee604ac85a90f4858f16ac2d8824f253e512a111c4411802302420985ad01d612e43fd8773024e48ec0a3814f178e01fc5f9851d0446173c4e740cb800a1a1416387f9127e1e6421180ca8f332ebc0d187f90f3126e64d583dc927f001434882c70ff21a146af84ff02aa2ebc5508ca1172206045f547f9807a189c31884ef09ce1fe40aa893f008e068c0cd81950f8e1c946259105203926ae317861f01fa4bc249fcb931752061c5b542c7800a0b1c0b290a90ff123a62478ff28ff3139c2778b27007a18bc30f846f0b6216bc5d78047011a00b43e3c6910d26066c0ca811c858f001416385ab084616b43428acb228e1b823ccd11719522f4c291ca5f169510ae20f811381fa1312065cacb23ae1b82063c0050226031c06580050c5e16ac30f85af0856148c0ae84f5151e0f7498a846e8ec71a44349868b0d0a018c07a911c8a471a4c2d684751fe62e845ed8199034a1a440cf80bf007a1a2c3428523217e4472291c6910d0a148c47484fe8bd7324c23d8c8a8a47139c317861f0b5616bc21083dd248e11ba215c00517a2357c07e8a2c83ef11d43e341f1970a11fc5c640cb8b5a11d47f986910b5616bc5ff847b08fe3004603841f1abe05541ee8b73088200bc07093990eba1dcc40380cb09de300c20381f1178e14a428693e7029a26e410485390bd61afcaa08c0883e31e645b980e1005e00fc05f81f7181217a42158bf117de0a2c10681f117f607245f9931117d9032e31386910d0a2ecc27f923b178e056c28d81ab0a962f7c9188591029e06d45f986d90e4d031e0898005018e032c5ff87f90b5616bc20b83dd088216b44358ff3009a02fc313862f0d221a1460084ab1ad2148c6018bc7082226ac23192e3180a24fc2cc876317bd26ae220862f0c3e2dcc237939909ea1d74a728bb28ff316ac2d78bff082e0f742208155245a2dca065c0050b5616bc065841f02aa0f7422087f9245a2e123fcc5ab0b5e107c1ee85ad1fe621ac2208155017e2c2c0c9922d229e14fc2fe8a7d171d032e00280bf0c4e18bc06587f88eb300f4313862f0d221a4c34585ab0b5a16bc342804d1fe6105c43584ab07ba35a429192e303324472163d11722ad032e313862f0b5a2f9a063c113017e0014313862f07be2bfc3ac82c70ff216ac2d7841f07ba11049168155007e02fc5c7840901962de4071821b018e064c0aa8b6f13562db45b8c149297926ae0aa8b6f083e0f7c313862f09de2e248a7850d1356066425740c781c6107c0aa803d16e2031c5b7921f0ece1dcc3bf8c22818f2dc4044821b01c6102407e803f017e012485881572236040c0858b6d207a053c5bd8fd504522ddc5ba828b0392031c93f876b8f2a1daa065c155083e02fc01e8c2716e202240658057018a1d9c3b9877f18462dbc024911b1056042c5bd814f16d9032e0aa8d5f1716032c142939116ee0a445c08b710a9a06945c64c2782aa0f7c313862f0d22064c0cc8b6f0a5a12bc5c6850f1355032e0aa80bf007a2dc404480cb0ece1dcc3bf8c2316de012488d81030216049c5b642c787be108c61380e101c60b1c0aa85e916f1309e2d585af08460f7422083df184e1d743b39399058e05542f48b7901920a14145918116ed0b1e2d585af08460f7405f86270c5e0b1a613c5ab0b5e108c1ee844107be00fc05f86270c5e48b462982c789522e1c2318bc110fe12541178225058e30e41458c26984748ec0848b6d2662308a629c1550ee616ac21185ad0c02451c104822b16f62dd401993c717f62db4611c4ef17110b1e2d585af08460f74313862f0c6212a45c3846310fe2f044ab82c709292fee20393ce8eb316ac2d685af1802107c0aa83dd16e61104017808301c2029c3ae87591002031c1428bfb23022fbc145903517e12fee3b9803f181210240fb8c0309de2ecc91d8bc717f62fcc0a7821d0ea12fee1808bef05220bfc5fd41f788121e6401f938d17e64c445f6821727ce2f1c17f830117f607dc5f74bbf88c62a3c1ee4aff82262bfa593c6910b5616bc342909f07b92bfe31783df0c4e02fc25887f9895226c2163c225055d044e0028113177e2f7c6118155180203941638c0502fa2ecc2778c030b32104457f84410ec62ffc23d84b50ff220049c7476381ca16b47f984750ec52bfe0aa8c01017e189c31785ab0b5e0f7403b8417017a12a45ff829315fd0b1e0aa8c0101ca00fc05f86270c5e16ac2d784e709ea118c6018bfd17660f747f581511812302c018817b00ee105c5fb80bd09522ffc381824f04e609c423d8bed17e23f5c8c28b27165e0b1c16282e9051a45ca611cbdf16e643dc0c084f518092efe0898005177e308c27a8005017e18bc318809f007a1a44349868b0d0a314c08e911d2802319603281c498a702fc01e80492641)) (q (ReplayFast.packedGroup 6 0x2e345b9853b03462daa29dc53916de2dcc06f80e501c62e1c5bc853b038a12945c78b6d0d0a01ec0b18165229e2ab45bd86e3171229d45ba453b81c62de45b9850d25da2e2229ccb730543057406f81c4815b0c4c11780370d2216b42d782a1015a06dc9bd8fcf02c2149a0edc05700b6076a28ed09d244d146e24784b98b5a16bc93544a5884e17a20edc1db02690b1e1da83e28447015c09941efa8b204ca0edc7810fb60f8a0aac5ab0b5a2c620a0c4930989032e1188a5a818f01140218c24815b189c3178c2b036e1292055cc9910a2322a002c0050156031c0568bc101de0712056c0ab018e02b406581410009054e38187368283139c34280ef214a1b8c31385ab0b5e2a3c7f187310342068c395412b8b5a4b2caab8a8c818f001406380ab015a04ac0a085ab0b5e2efc0638005015605046af8ba702a62e4c313862f0b5a2dac0bc8b9703322eac2558bd71fe611e45d1412b8282357c2738153172600f434885ab0b5e1a14547875907ba2e8c971812b02aa055c5458b9482ab2eb42d681c500ea018c07d8af51ade2e6a0a0c153028228b20a9c4f5263605062d585af00ee26e2056c0ab000a16ac2d7842307ba02b427a89ab263504960848a88815b001406380cb015602b409284230bd2050401e86270c621a4c5fe812b05624604185412b833a065c86f876318c9049621181410b5616b427784e70daa49545c98ba90c06141c11290ed033a065c5ca8bb5172d02b605580cb000a108c2d581410d2616b4300822503360c3a055c0cb018e00143488685173202ac21180ad0bd205040928d5f025613fa0a0c6d728c5049600280cb018e2e6405685ab0156108c2d6860117e62fc46008bb3029e16bc2d5842307ba011c01e862f0c3e16c4112822b17de2fb487a81251806139c237808d005a040c09492150eed04960218bf101d62ecc018852f08222ff41638c1e815b16ac2d780ab08460f74023803d0c5e187c2d884ef09ea300c0568c0108de1044076808d005a040c085812d178e296c85a814d041208941178bed17de2fc401980eb251102b62d785ab015613d46028aa117be13bc601842307ba11042d6815511d23ef42f48b730c022ffc5f98bf1058e06041048045080e054c0f740ab808e049420f80f3015a02aca64815516e6357c6028aa117be06042778c030b5a23a4056934f0b9e30243428bf30dc61b044e840ab815604940568d5f0d221a145d984ff162e53fc55940ad883e03cc0aa8d5f01562fb43488685289605045d984ff162e02b20a0c15516e62fc407380ab289630242d688e917fe102402285ab0b5e107c1ee84411abe30145f6821709de2a846018bdf030221640a68bc70a9a06cc6034125981202ac5f6821700663004209812509de300c0a08bf101d6076c9f385b5178d076e07587fb09ea30142778c030b3212e4220844926ba2dca0a0c1251802011c01e85b10b5e05040748b73011a00b40859227024a011c2d785b1007a30040a080e916e60234016810b178e13bc60184f5180a16649a780f10d2216b41168fe9082e2ffc2e785290a1a2cca0a0c0ab17da4d3c5f780f1024a13bc6018aa11812300420982170066011c01e85b10b5e05045b9808d005a040c0858bc7029a4a220a0cbef008613bc6018c091802104c5f682170066050483a880903b62fcc27a853b0b3230120edcc0917da2fbc0198141039208b47f48417241a2ffa0a0c4ef1806054c5f9822d1fd2105c2e783d517be16b427a8c05089206044d04125981230042098bb3024a2dcc074814103b6053c0a88bf329fe300a0edc0ab17da4d3c5f780431812085c019803d0e9a1dc40ed923117bd076e9a78bef008e16c42d780950faa00b45e3810325110506600812516e603a45d98c09082602ac5f68217008e00f4318861f289609f444f81410faa2f1c5b88187030a30145fb870306fd05065b990f7129d04965d98c01008e00f42d585b10b5e03b4046802d020604940a3814f029205445f98bc718061f5421084e729fe1b645ef83dd180a2fc43af82230b2a152c28d8c06824b011c2d785b1007a0234016810301da2ecc6008c0901562fb410b86910d0a14e40758bf1269e2fbc0e48141050a0a842f887d517be1d7c3cc81250ede1dd43aa879124fe076c5ff824f082e147497191f08f332ecc5f682eb21ea208c5fb475f82fa4dc460245f1a69e1a4c1894141a69e011c2d785b1007a023401686910d2630ac0a0811d035a0c4a0a0c6270c5e16b40d98141289914e69ae8c0901562fb410b80331802104c29c87510ff61d343b880470b5e16c401e808d005a040c5d985ab0b5a11042318c05155640f409490f5267a1b6414982bd16b215ac25c45398d2216ac2d78685008a01045ff8bc7082e1474a3d40ab9812011c01e862f0b56187c2d685b10b5e02ac600841326222fcc10e8799180a1d7c5d98aad164e00c40a78bf108de03ac076808d005a040c29c8c030be21afc3fc903d124a555c48c47f983124cf41398bf68be310846008bf101d63024209803d0b5a0af429f854910d601fc5ff821f008a173c2f8453997e63024342852f0a711d7e9888bf318121a14277875e8f3330249888bf30d0a139c3afcc030a731b8c36082bc81574c442d585b10156093c0f540ab97e608742d688e917fe102402285ab0b5e107c1ee844102aa) (ReplayFast.packedGroup 6 0x17c4038876309a2152c27e8559007618ec47388e30aea44a446b8fb70eb118eea3e85d1126e1a6c01c803d00da17c4038876309a2152c27e8559007618ec47c875f22523edc46d463b8ba224dc34c87630992134401c803d00da17c4038854b09fa156434d803b0eb2172c31d92d68ec71a642f8806d007200f403885012856152a34cc5d1126e17c40368039007a01c434c86b1285650b42a5857309fa15643af8759120623c448d863d25b11d7e47c88e71212132ca924759a85a15cca15891722f621943a3875922de238a3acc63d0eb1174635782650be201b401c8019007a01c4a15854b07ee1404264942d0ae6458c00a8013002e006448782bd11de240448b89230a6617422f8c83d073e50b439688d30be224da376c55f20a253d22f8c6ab0ebe15cc01e8039176e17c4376475f8c7618f4a3f89168ddb0054009801700321bb4351890f11de1d6696c89008ddb22d445888b30d5b132c95945f180da01ac037807106d20d8c43b45e99c620bac72e453b8d2a140a28ec35112e1146e3df85508973362ca348dfe89331cb441e4353886e1312150c0b50f01076e04180e11706541a08ac57300364d540ed807f0932036c08a851b0ae650b44828575122504560ed807f0932147406d80190ae6045410283fb161a129c21b84c684b7168c41c87a104b5045606d8399003200ec2b9942d27f20aac1198637047a091c15b8b0d20c6045492193c90bca4ec425c853b05420d4c44c453b8b0623f228ec49901b6076c03f857300364d5428dc51b16a512660ed807f0932076c03f8573285a23d42bb89128a3740fc0bb44b9918615e445a44998af216144734353914215f444d42a18b760d4c3d142658d5a53c20f9c23d0ca225ba0edc573285a011c02681db04ca23dc7c9839903e509960268573285a076c02583992012160448341f78096012434a831283e7012c02386370c560ad20edc1db03e616142c188e483e7013402580490ae614b434a83990625076e026804b008e15cc33693cb07320ad20e4c225083a17643004099882e53a204bc0dd004a008c04b80991fce515c1fc414182e60b8c8ec40d788324e12060c29d0932295c2ed9122816b00bc01f88fa815b4bfc11481e505ba0c4a02dc07500f24c047d840598dce1bac1bc401189be13c434b400f84ca45da006c00d00222f1c06f8ff6801b004400680df000a16ac2d88bdd00b22f5407280eb172a2f34046934f24162f2c0078bc880b300445e3800d00b2117c60a91f680b300445e380df220607c2027c1db00090046027801101be00141e186910d0a440c280404f8542004600680df000a1a4434985ab0b6207dc056800d028207dc5ef81090022037c01086ed009e2fc40718b99000a146c5ff83b5016e110402b805b0a75013e01090af180a2f7c00283c30c621a4c2d585b12416129405a952b17ee0d140c1896880232f7c006803701be16ac2d880d71732038c0448bf1241612945f6804f0022013440284190a3a14e2027c5b101ae16b441a81b8802300145ff83b51812013c02c803517de173c0e480110e761f7c3cb9343018207ca0fbc00d000a0f0c2d585ad0b6207dc60084b918fe035c025804d1732038c5f8920b094a54ac2e789148973001400681f718024f1408681db87864b120a0c14103b630040fbc0e501d62e645f881ad0be1076e00680df02824ea4149800507861a4434293c51a9a16b463f80d700d2012c026892d1732173c07185e917e10506006805700b2037c00283c30b5616c45ef810903b607dc06b8b9901c62fc490584a517da54ac0a08293059a0b4c142822117de04cc3cd9394828312940a081bb091612e20fbc691001a076c0108693215e301400e8bdf000a0f0c2d5868509f607dc98890d683ef037c00680b708823ec4084805700b600140fb827117e2038c5cc851b17fe0ed429dc3c524fa1f720fbc42501be00dc318884f17ee42740c193b712d9076e00680df000a1a4434985ab0b6202b660080e501d62e645f8808d269e035c9058bef023a2fb400780ad181105062d585ad0b622d540dc88350b9d035e01b85b10b5e271a006c0d701ce05043ac8539100a003461a8bcd01ce30ec2868005076a03845ce8bf10c4e15345508be10212068c0d081db03ee30fa006d22701ae038406f800d269e42945cc400da44e1d6425281410a72201406b80e100ae016c02c80df000a14ec3af8c0317de173c5ff83b50a1a0f9c9c087ed001a3e5a3afc75f263e2eba3afc22d0c4e18c4aa382d105262eeca1687328a77035c0708693178e14ec5ca45398d2214e4294475981ae039c07080e918022e9c61c934f0d2614ee0d083128283035c0a080e91802039c9768c388283037c881842501ae039c07080df17322fc40a0851b094a4d3c2e78c0917fe2f1c00283c30d2216ac2d68c070a5a143c59c8aad258507c600283c31105035e0f88b8516e6035c6b481a316d603945c388050a7310648a740d783e22e145b986910b5a16bc3ac85270a72106c1fc80d716d6038c9768b7881af01345b985b10b5e1f1c06b80db005a01bc29d47598c4e18bc349868b0b5a16bc342880507fe447c255906300fa14ee819931e83e32dbc34883df0a722db4082853b0ae614b42878573000a0ed41ef8b730c4e076c0f88b6b034207de39581f705dd153699580048a77))) (q (q (ReplayFast.packedGroup 6 0xec03782d104f2227413280390e5a005c01d801500d601bc16888d3200e0d4c48d93a111750d4e00b806f00721cb400a806b05a2234c803806d064e2d7c45c401786a61c1c2218039002e0dd469d801500d600dc01d806f0c5a13e21a9c35f06a51906384865106e9110e1af8682802f0d7c341806f00da0d7c1938039002a005c8df82db0722198c960435f88860d7a2f8c2db0625110e01c872d0d4e09940378071072e425c39386010c3a189c36e870909b63eba1afc0390e5a00540358037007601bc1ce872705a218743168c6e86a71abc2f84039807224e212dc7031cc900e6469801500d601bc168835304ca181c32f8037007600f448b80391192408445c889d06be08d432090e303b2401c8a58cdd1d7a3aec12d87030e02110c216847111bd00e63c88607007200f445c834b0d861aec34e4791857a1e4446982bd002a01ac03782d106a6181c01d9021113a3e2c45c47918d66181c46488b90d860d54447435386a624da3b1c1791c1d1d7e17582e919d91b0e16b91f28d071c0c37e85f08c0f005445545c7807600f42e34567802a01ac01b803b00de194c12084f985a209f21cfc24120350d4e45c86a3002a22ac32f84f9121e159c42d8f871f060d4c464814312021aec1cf44f989f200e401d803d11be22e444e8fb70ca6245c31e86830c0e1acc35d82bd0d3b2edc4804683802a22ac1c388d28c0f1a8c00a88ab0cbe42448b588c9069209044b744f9802a00ec45588df1172234c11a8fb706c63ed415d929b122d0e7e2be871486a70e248db41f3828a0c4208ac247071a4a2a00cc5792a7a536200ac015126e00640f983530d56181a00cc1f30d5600f401c8bb700de01b40358071022a1a0c8bd90f90ab20d2427e85031f421a5434e801900e20fec1a485b3073e1c4c0358037007600f4037883f047a4bdca19896f0c021ccc263861d2a12164427c469da486081436d839906151a0e037806d00d601c408a839f10b63e1c842892300324ff4037806d00d601c408a839f12021aec38c88d307020e143bb88c886a701bc036806b00e204541cf83530d064214491435383e64ec492185e506a51a0e43687451f6a22e21a9c9170fca22e200ac69d06a6237c0f9803d00722edc480890f073e1aec2d1806f00da01ac0388115002a004c00b8019099610c42ad90c5205240c432e865710e61c641c088b911de248c35287770d060b5c464469d84ca245a31dc2b7201d181e01d803d122e172c326889c85370a6c18745bb870a4a9a27ccf671ef107ce037807109f216cc303863b03e6236c27c82bd0d3a0e7c359806d00d600e401e806f00e2045492188dd0bce421443785bb103223843618fbf0d5e14bc88388d88c0701047e645bb8d3a00e401e886f10da20643a286c322f614bc2ac84fc83e7243c15e839f0af2156c3af81f30b7614bc299860316ae1b1643987471241180e01c803d11e6238c35791068b7707cc1cf82bd0af2156c4768f9d1f3e2d5a0f9c1f307020e343c841f383e61d7c2ad84f9057a1a741cf86b30b6600e401e806f00e21d8c3cd85e50c0616ec36186c50a5e0c543cc94390a011e661cf86b30d2a50222ddc39f0af20af435984f900da00e401e807110a6212c4148fbb0b7613243cc850120b2152a3cdc79103e60e7c2bc875f0f3653648188873210a490c3d1479b873e0af435984f90992490c3df879b210a1e8a3cdc87110de20a440c879a8f471e8c1cf47bf857a13e41cf85e70f472afc1c288d08f2307cc1cf84f9057a15e43af86b30e3221c4437886d105220648138fa929b21324340879b0bca179c92187908f371a7401c803d0b761b0c29785010f331abc45f4791957e234411b834d06591d8e3b1855b073e15e4218886d204e513c2a9476383e6156c1cf857909f20af434e86b300da00e401e8071210a1c54309876311a21e4434486950a0214bc2a591b90bca1b0c42988290b7622ba3c8c247086244ec1a3834902d2154c40987a5201e0adc12e887c8eef091ca9a47638ab60e7c2bc843109f20af434e86b323f20b6c0b4855310222064a048f7f111107ce3af889d047a0af4036806b006e00ec49b86af03e619442f8827d038a1c0c469907f11720c6c734475f873e15e427c82bd0d3a16cc389806f00e240bc8639015210a23b4303875e8eb3416455f44f9857a243c1cf84f90c76245c13286b111be24dc3598039007a1a6c8ca886110b6206440686c30a5e140426494d889f300ec01e85e509f2245a34cc57f16ad18ee1cf87130c761cc41cf863b00763edc34c85e50eb21d8c48f85e7248624aa3b1c90f073e1a643ac803b1f6e1d8c1cf85e5122e18f42f3902d248623aa3b1c75900763edc389855d1b7a245c2f285e70ebf24048dc92928eb3179431d803b1f6e2d2c48d893d0d421d64aab892923724b6c48147598c7624f401d8fb7123618f45a5902d11e11a6615e803b00de01c47db86071d9e00e46e2863b073e1acc49b89170c7a22e434d82eb05d23e9231dc06d007200f403886af0c7517c60368039007a01c42f8463b8ade17c627e92a10a050e7e1cf893886a701ac01b803d00e215bc327846b06a611c22e8c2551d7d0e7e1cf85f100da00e401d803d00e2174449b876309a2152c27e85590c76240c47894f5206221948bd891b1f6e15c231dc5d1126e1a6c01c803d00da) (ReplayFast.packedGroup 6 0x4fe233dc2050cf51c5e1c287171f564772414c65714791fde116822904f11f5e01780e720e91ea62af93f28f4f235c80d46f184be15e48b6461b846a10c4a3b86470f52186a0f7c6f70dea18243388ffe818715e412f87190e3640c47dc40098c9a4f7a003c20d24ca1d9c0618007001207ba33dc6650bc60fc406d8399056a092412288e5005a04fca234679871247ba308c4310ac6153a240c25f10061fdc1f0848084bf15e443987190af221cc12f871a871b17cc35486de84bf1aec2bc8873120a1c4c949865d0cf6097c2af89b120b226ea12fc67b0cba1aec2bc8873239a0af448287132526097c1c68b1b248608140a2839906221b5c7ac438d8cf215e4308854f0cf621cc48287132526197432f86bb071a4164483890915b519ee2bc8873120a1c4c949865d0cbe1aec487425f8de2244c3818349122a1a9c2ac857910e624143eb87c90e264a4c12f90570e321c6c33d86790d76184432f89070a9e203440d87a713620e344af47a7aa2e4ab41d5425f8de2244c38189150f92264412f89f725ca2a7c1978a5884bf1bc42bc8873132215bc56789050e264a4c4898349122a1e9c323882901461c7452c861304be075c0ec8ae70be64042489c6f10ab215e443989050e264a4c82b87190e361aec32f8917122520a63e48829153e4a9c52c49178af22414389929320ae1c6438d86790d76184432f854f0b5a24244838fa12a6e28d2484c5792a7a0d2c48449158af221cc8e682bc8de315642bc887310ca245448b90570e321c6c33886090cbe1bc45218b2f20b22d0248bc57910e6471a48ac57910e6471c2bc88730e36156443988650af2182448a91c30e3124562bc8873120a2cf42bc8873120a442c496865d07da2caa489cad315b6416451049099212243e5158a350b160fd2484ca7320b229a2483ca1d1552416455749058cae537a3f8c72d249101ae1a89445212a01ac43387f0920715d45a14901a90a239247ec6af0a0123ee899816f27e1148607f852107ae1312013c12f004e079247cc2cf078123de218902891eb195c87348f386d2159437b48f18d020cca477c5650dee3feca7a480182be53f2111c10910021dec1118a4e8027004c57a46b580261ad2476c013214123ae009951091d3004c86f439580260e52473c0131c4d0f4600983d091cb004c91448e380264eb2470c0132839034600980d091bf004c85848dd802628fa46dc013150923660099322910b004c44248d7802645e2469c0132539234600990769193004c90944d78026135a1dfc013077d230e00990fc9057004c41548bf8026410245dc01320450b3e00982ce9173004c7ea48b580263f6a016c013005901fe009807e9137197c44d48b38d423f021f6c01307d922c630686132a521bc2457c66b0cc6081a455c83d2a7d22860a58132896b11f42ca84b51f224d8a44fc57525b100e6208803881834d3c060489d8066525a44dc6bb27dd22663759182911f109c64b43bb8c560eea444c5b1125d1f5621b90fa8f8f19ac3e34777820e1f52163c403058d01b621f806c871b0e343bb488384164e5243ec0e12a0d1fb626887ec90ef18aca654859a892395a429c03522b521460098429045e42ea2dfc5bf0bb2447a420c149020a143c00593028073165c01c47998f320dc41b4836f13c520e600983db09aa0b3c81180b108e120d60a2853f0b1a417a3e3c2dd073a091410087c7056920a638986b30d761ae415e8adb258e16f2404c7331d69201e74880108e231a9c38847fb89a214fc27f47f98c3a188c25447ed809a012429f85288fcb166474f44a3a266449c420449b8946126c31c47d582f64ca23e3d42d03660c4a3dfc0131fea419a3d1c47108de15fe20f80f30989120632e857f099610cca4f85110b3212023cdc25502fe3f822b0c01326cd005e00b89db0ac62c4a00bc561002d1e6690392091281002e3b487db018a002c1f1479180ee01d430246c3862246d4186469d81b619b41c991508d073d2c6ad847b1e9d181e366811a89ff1aac27f45c7884a49b22b3c031005e32e22aac28d05163b82260cd451a7a0a246ad44438d564ba21e2c20527f22bba1a9c025005205da147ce83074a39a2143c40d078903663298243016209f2038c09502ed01be0a6813480db092406c809e80d71f2484a903110ce41b42aa403d8ca200ee13c827f039a07a201cc1510a1614dc8678836806f004c02490d2802f15944d240159ca234ac1488e408027004c46f8037113a00dc01c85e50b8e0054035806f05a222e400b803b11a6245c803837f274100e600988b90076181c46f88d3006e22748718fb7122d00de00a806b00de0b4400b856706a5004e22188ed0c0e004c259890e8027005c49b864311721a8c330806b00e2110c22084c10072004c00a80dd00de00f45d280372262218c42d946120960b444648d4307220a1c6ac403d802e24dc32188b90d4601ac03884430882130401e828d051e01b4a5a885b2a9d01b600a806b00de0b4461b403d802e24dc321806b00e2110c22084c1007222e4036909111920e5c0e28e7a806f00dc01e8d61089632ca27cc63708d9110e9fd803886bf0ba4717435386f250ba132c39121b1005e469801500d601bc168801506a6401c1328017006e00ec77b8ceb04ae3b0a1a9c017006e00ec13c889c84cb005c00a806b006e)) (q (ReplayFast.packedGroup 6 0x3a722aac555098132ce0b390ef0a9532ae6c08ccf030e399264ecd691569326e21b940499330a241468d28992f398473d83a11cdd314e72b8c531afd325605880b32745324e2a493528077194c01d4c919f9242341bc4c8b8c3e18c41404c8999a605fc6fe4c87a46e435a642cc3906f1320e30f863104fd3206966873698ff188c8c94c7d8c3a52c263dcc7b18fa32e40c58d8a98fb06247068cd498f733447068d8298f339dc6c7818519b131de149873698eb106c1fe4c7382c244da44ec2e9113931c605c81be98df194c2374c53830e3332625c18719b12e0e5c1876e8f7f0b743df4c499cb20e947404c3f917e12a261dcebb1dd20ba46ce4c398722479a13ac275272d1026311945a87a736a479a8f3d1bc23cec6a78cf508120f4a61bd42d073a1b0a47cc8f9005930d636a9378986300d40198e36984f4ddc9ba45e98bd235ec6c082e51b0530960a7903c86bf35fc1af8e4c984709b41664c1f885241ca60ac6e508522f6a606c031006a00bc65e4bd3a6ea48dc5e94bef85f21a5c3188bee925701144954baf975e35c40a58d8097fb4934a084bcd97aa2f325fdd52b289628225bcc00504f22de46188c41125a30325f7c2b120652f9e2c78c2a8a771a2429d4be19b622a2c6f440b981da023405c4bdda5fe539c7f84bdb8c0a17f4115948097af394c73083a71cdd2e6e33484ab094e10f41fd4b97973603ac5cb4bd58436084c10c8b6b1d8d2f365b58bcc839f073c0f58bd38b621a5a5b5c209261a2daa5e6c215043a3b025e5c2511411018601985b7081e01825e4c221115d2f0610a821d1c792ed60208bb4977f012c110807e977747a466545e98bd20b9c1748e32895b12b42944bb5807e34723b0c40b0ec12ebe0a781491b91029612780a49757102c1e440f1808e03c25d3c04b00fd2e9608b873297472e8c7ba84091ed12e8e20984051ed92e8669580e119992e765ce80e901ca32aa5ceccd301c234d25cdd223243a350a00dc41f01f2006a2f9c423076e02642f983f88c431884319846e8b7343e435085b89733199ca2e4b9781c634d25cac04d082e01fa5c9c253141124ae01f8d1e8a07094c49540e781c6039c65540dda2ca0fdc1de8502817350b406e401b803602e25c5c289051a344a263c0f9098d2e261db802c927f19342e1c6a90b8524f649f893c970b1a3c1864b838ef64c9a5c0d39321a92dee02080eb1f992dde31986210dce15c4273919096e31b9c374873296df187c317846c8edb11ec9c7876d058d2db6021803f1a512dae5b58b6d0436083476c4b6d96d63b441088eea96d7083c10e82191da9117622e8912895b06ac29243e98a1a4cc425683e8863b0524993932506392d7e8cd802c96b325144b08941069a258a589c17b02fe32e2420d0e51b05001e14580069003101423c88408ec7053433b43d388fe2c4a1e0c3c107a634342228d0287a7111c2248f64815b1cb435380ad0e1218744c243c19ec234242258f70815b1d8c0b188010e5a1a9c37383d321b6261430e862d0c56189c33194a3015a0714434807700c603bc36e809f0a7e136c1fe8697078223924c2c725034a1c9a1e9c3c3000a1d8c0b188010e5a1a9c37384e70dba108c93c90ff038a0e7403180f5212e1c9c8a3862d0c560f4c04f88e492bb351c23d8f0292b72d8c23e84791ac92006396819924c11d8e39686a70dc20e7439490970e4e19ac881819f00ea1b0a33ec76319d502b62e186db214a03bc03194a3189216ac2e5880124920e7469d8199033e18b431580ad013e078416785008ceb156c4c24673879e00b2330c645046a10cc3308673104e204c431901f0cea4572339c67d0ce64b5a4accff922b9255e45d928092ab256c4aa895712b2128c4ae4b57899618525aaceb102fa364259ec4cb227e53d244cc8ed11312ce645d8fdc9657058c07e8560964f08f458cc5ab0c9a18e258bc4d10a7a140235ac0470d692c4e0708840961b50b439a4b0b84d22bfe0e681e495eb10440924ab58c5e189c25443e588f64e3c3b683e49527053c1748a928b93116c07c841f02ba4e1c2e492bf00fe00940f18ab495df03e420f936a9567109c262429d853a448a0f7c3691f76216c0f74aadaa7a50fa289c51307552aae3369508954305bc19987cb21d12a1630f870894f316445908f50936f160c4db4a75847623ea52bc9d911f62d0a521c1b9037a036c2c840f181e201fa51fd48502ed28f62e092ba945b32fc67782e919c1278e4f18d0b197e05f466449e393c638a40c38d7893c705e40c08dbe93b708dc47d49d18a7e13442da9353213614a42c58b5a938f0124025831093734bbc0e181bd01de01fa4d5c04b044a01fa4b8c4eb257125be32f89de839f073c0f54969830a363249fc5790b0629ba49eca830aea29e22e8ccf90ba2094412b8ce88ba3174467049398986535249bc59103461fe2497c4b3136124b612b892b8b6e2822494d1c1156d24968ac86490d4e1b9c37090b909b6139c367946b039e172a491ce5f1c6a0ba46c248f18cae40a23d4cfa9204e05bc3d485510c3223c2377c60b0cea1bbc2a7491f870e43cc4bc432d85ae0d2c196491b8b3e217437b49198d2e13ec1e18004922f0f8495a881286830b8c0b98340922b36b41748ec8922701ec8c3490f8c864ac48994909881a0f22483cb0d073218dc482c8bf0402) (q (ReplayFast.packedGroup 6 0x2cda749c4cb08664b7a73fd2ff15fe4fe273ec93f03d136ce6d98e8093d727ac4f7836b14a1148629084bc8d931b2434b4e5fa31e25b472ac9d706ae25f2726c0f9245d387610283109c132bfc1574e019d423abc2cc8ea89b6739f42c98e7e93c320a438d437186e227824f9c7e513e519d62af867499df373c749850d1d491c3e38787110e69262ea4a8ae313160dbc52a49f999de27e24f9cea51d5a165c74e47e593e61f921d3c07b24550e8e11f802c87430e9c1d183a11c990e9e72f83a71ca136662cc8ab99caa39f23f2c7e51d4d27ce2c985951d351cc63988f469297252c57189f306e2262a54ed4a515c12a063998f4692cf2a044b394d115392a0655c8a8106962b8a67ece1d1b6605e467e4ccf995a13ac6674d978b1a52440a28663186d34960b78a9e9a4715945714d1b9c5a343c0bc8dc29a2b2d3c53f8ab70f8a2b82339c0b10ce5338e2ad89a4996324bc4d14cad9b1a335c0bc8e0097172c442598b30970f2e1c144cb8b05120a346564b8b99c632c25c3cb8702f22e2c144828d1a452e2e692828b1c112e1e5c58d970516345242ccd1b05163662225c8591cc91116002844b088a2e1a75fc1451d7b0e6418847c58d660e1416b87c50d8d17c616d85f10619375655b8ae1070a2d3a0b3c16720fd17c60b3914d21de22e42f848f9881209f412188f89b0b3d6c1d28f2a9a4334841458dd49afb35f41448d8483fb07f41884ebba12a4eba75cc72d206d3ade2ae8eb69203240418646f58ad64662377c6f70dde1bd275bd3ed070a15e4061953d10da153c3a2906c9d1740ac94c86f49cf71ea41c28e528b770e142dd8fab0185192632492aa9cc339841c283891441398654f83871439394e43680c28cf33eac33c4e1f8e6e302a6f6c667286d1d969cc876510f9377621b8d649ba718cca1b4297852e0a8c31c4a29945e28a269fcee305120a3469f4d758efe20da170c2e106e90f9620283e499ff36d467f81791c3d19f633e8da0913b35d46ee8ded1ba63754205889c801720dc00587809c9700141e1926719b212f2720c8e5061923a60d088e89bd31a246f445b98c7a16e2105c20b242d38f61c390549c6f05249434c9d993a35ea457c20b27c117ee11481e4801317ec004421f843e22ba068c39901a11bb62ba86ec9c6b0854ab348dd8dd62372469c5ad07f1007e469801f281935c60498d709c6343449ae4ae5a67a09ac244458595ca16145684a8598e61a145424305860a1a5a6ffcdc31bfe3caa064c0e30192430c161428f851e396a717c53f0e692eb63738373175935ee317862709552eb66bd817696d72dac5d64e27a47e402a6e3c6eb234d330666082531b8d2b5e329840908e127262bb89c8945f15e42bb8a2e935b26b42bb857913692726a758ad6935b27242c289ac9c47396c69b80e31afd38365458dd099c70a2c6714dff85d23b326b8cd711f6137c621b93a29bd31a3c3498c729bc335b49168d0e9b9b33543ea4dc9a4f6344a685c6b1252934066808f6f1a16111c7b14c499892399a6bcc5af0b5a18bc31395229a0335e468084451a0d35e6224844b1ebd35de472830a999f3ab4700818119ad26fe16582c900fd0c160df8305037526de4db89c90aea26fa4dbc579136d331692389e2830733146678d8b030635da667ccc51af2333a662cd831af239ca65ccead1c0205f46c645158d761c54821851488d310dc3fc8468897312e465c8cc5030e35da65cc18102fa32e23d3c7a71f5d32f665e8d889a4f10fc9d241e38096074c339400983c6002268bce91061932d668b8cb502f2349a242c4851d6127e641f89f89b8b18dc0ea88ba96cb03f44174b638d4e1c2a4adc95b16ca2d8a6dfc1e10b9536e607280eb1a8d36c691781ba98973abc6258d8e9877190435783788c8319041bc4ba1842a083c75b40e781ce2e82172c2e5187536b657f86388773108404c83b90951366e1d789629b272a2c6d04d29a12e54cc6944d7f9cb634dc6e880071c9535ee149811a9ac7358c9478ee49af306240be8dfa9ae3194c135863885cf05240a78ddc85cb0b9c6cd82e51b2535be4ce84ef08d52d565aa8e049acf379c33b8e1a9acb194c63784e708d935860bc817d02f633da6afc17902f633ea6add0971a513566329827e9a9b194c11f827c99df33bc5ac4cd58c56187407e80f519a935167848ee71e4a37c46b38cf981c633e266accd52321350e17b86de8e1b1a9c38642eb85d63a7265fccbf1ce534f6097810f192134d62788c729a5320f43614d1f80d201942a54d1d8f763282175c2eb1b11334e13894208aab08ac8b3424d849a3ac2260c5550982334c77c4d13a8de0dea682cdb91a0a05e47114d09825e4d4c0108fb119b133367278ccd030a35fa681c4370c9e11ba67cc14b000d13e631284f8813f10ec04f418b8306062c6624cef869e0da41b289f099d349d461b4ce18c3e18bc2344cdd874a393a66cc61f0c5e11c266ac4e724b519ce45d867311f12d7e97d834116bd334e1488ed2999f05ec6ff42eb82fa37f2173cc3b05d60b9c75c492b808224aa5eac04500823732457c1cb115d2f361c18928975b2f345ea8eb9042e3baa2f5c5eb175931c699a8c70999701d45e94b138ade1cda420c841162652346bb4cc980fa49ba612ce8517e630945d940f1845e03c265fccd502fe37fa65eccd3030e) (ReplayFast.packedGroup 6 0x1c22261cea70d0512ae5908ae1166a2d3c5918a390d76132c219885f27e90dee052803d2206018c069817502d21b6497680ef0da6403c8068b2119aa0b6c6738683175a44ea052d2ed2786029475380c995c2271459a8b4f156e28e41a79000814b52e45908ae1138a2cd45a78dd5156e531c35d871d098650fa01ec0c9071e4bb492f80c9073a440c06f8075248e03240ce8197034a06840b28543007a30d475380a50dce201c68d89c4814b329c7888e2d1bea343c4038cb70f36346c0528dc2807b440c03a80c9033a150c35592472786065c0d281a102ca41ac5b887330956201c1bd90691d4e14543998cdd09b6139c3728bd3007a2dda1bdc16516e2201c9238b2106f614567d6892486f705944039247278627143558777198a29fc49484db06aa1a5c181837a8957440c9238197034a33542b787d518e62c84492437b9aaa3c746f28ef519f23b72064d3c301910cf634b924109b611c2173c627100a12ba0bfc4db1b8d034e76786311d9e1a4c1a340c9a20603bc03b82e706f6032493a8b9a81930b9c881837b1af20acc03180c91d9e064c8f340c9867a0b9c88180ef06f641a40698d7905661aac92392ed01920d4ca9086651ba612aa064d0691d4e05fc06489c50e1213ac68d433da2060b9c1bd8d7905661aac0318075248e4bb45b88ba50a2a3b3c0c981751d4e0cf228ac37b22060acc0b28c3505ce034c1ef94b70d5603bc03a80770a5e188c4dc81311d4e1452492c9e31389145659a8b4f1472197c28a437ba2060acc173837b0e5602b457089c5166a2c8c5a68cd506d24684477437ba2060acc077806325da0b9c49b837b032624940ba88eb190e2b8a673cae1138a2c14a9c8a0495c71aac97d8ad1859e3eba492cb2106a64d7c788895b1b0a2b421bdc93722060acc03182e706f62c846528ece86f7440c077924725da339c5908c3b09d62492064c34906f63c446b68f2b1eb638b4687824f1b0a086414680c903b62aec0c08e8b15c5339e590817f9d5e3c446b68f5b1c5a3d24687828d02fe076a49bd10305661aac0318075248e4bb41738b710e6624dc5908ce7032605d4475833d867a321e19c830c867b4bec1678697067a321c51b81ff03da2dda643c6ff04fe321a673c733220601d403b82e702ca26e482687030b6a33144e2493785ce24dc88180ef16420d4c9af8dd51aba2c8a643c1e516ef17445024937a2060b9c590807502ca01dc4dc9247027e04bc492c9c51baa33f247ccb211e891b3e55b900114711a0e2b887bb1eed188e253841b1af20d4c91e95210bb612ac3118dd28a771594a6042e7a7860b9a274ce151b4e05e467942e782ca13a461a819f1a52440c15984e902ca30d406f807500ee491c17381990346067c2c8853b1f362d8c3008625126e0fc48828ed28a7711d44c58f1f1c36379cab08d5689d3440c15984e90b1e02b457089c5166a2d34591836911de468431e912f168d13a60cf819905ce440c159859120d62e94826910325da01d492381650a7628dc0ff89c515c213a41b28a0489d3271468b81ed09d114ee27584e70a761b9401e89eb138914ee37289c5190e00f4274d1d11b290e366768da302f23842173d3c325da068c17384e90a761642173c2e709d23eb434182e709d24bb40cc81a3033e164464e9103248e01d40318b770566139c26d8ce70e0e41ac367892506221b0c760934d06ea0e342ec81e911f12496031908904960b8c19b892511a221a2673c4e70ae210dc6b284f91a2532d69c58b4a957705bc55d468389d60b9e27492ed05ce16440d1853ba01e19b48d7837485cf13a42c882e702ca34f40d18c9d0dce34d21dcc56316090b9e92384e90332068c0cf816505ce440c61a807500c60acc2c8804f0d8619942ee83f11d9e3b4c693837485cf13a42c892470332068c0cf910300ea1a0c65a82e722b20ee429d830c85cf11d43dd8dc11ad634346f98e2b05ce0dda65acddd1a063722341c6650d8513a60cc81650b1e440c92382b30d0602b427384e90ab215c45a68b35164653d423984f9206226146898865186a4c2c8bd8b468d071a0c0b29103056637a40568c908d97163c2b9852f0d951a0e2c78199034615cc29786cb25da440c38f8683056640348d780ad06f51b2e84b898524b6271459a8b2316922c1435e83e10ac62cf2341d10300ee0acc05686cb169a27145918a3901ba15943418cb5051a339a769c9c71c81396672b85931cb10dde0708676814b4c9c3be83770eb60292768cad309662b3a767c6ab1f5e0b6c71c4261883a09844d54b6f800a0f0c5b74e3991ae0d1a6c5ce651b160ba471c4ecd95ce54bc15e4e259de63cb41d28f169a0f2b6c6838af09b7700c40178cba99bf1a14349869112312cfe03d8b3e8ebf32ec3af8cde845f08bc3714d07959e552452c4b27800a0f0c66c47779e0e389479d8d071b761ddc7914587964e08f42c34ec98d0a1b8a696c1f7118532de0428089196d34ae69583a51a591e6e6878dc31e923cac3bbc77723be1e6a763c249013d382697f8e0885370a6c1864ec185ba0c32757cf491a1e09547884ea9862207243714d339dea35541458edc99bb1c3c39946d18da21a5a01fc045007e34ca1d0c3a11cd6337472e401f8d560f6c325801e9d4f29045a74dbf99a206046fd464d8c9a36fa752c2f30f6f1edc3794ea18d6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a22b6c56d003e0c141cb9515035617c22b6c305073a05a4182801f169611a659a8b4d156e1adc34d846914fd12ae9fd8b2288d3132c2b2835d05ae11a47d386151f2911a6265857324ea2d24a1a9454873f1acc7504305938a0e7c00f83050d5e0acc664803d08d2472416984ab1cb616448078a9c873f007c18286af0ada0d245038305003e15b41a48623259a1abc37382b31a3e00f427384eb108202dc05e80230042090c32891bb073e1644468867f182a32d4701817b1b1d188e00f83050ada0d2496682b3007a48bc31192f518f5188e00f82b3060a15b41a492cd245e00f4275846900d515b600f8b4b0a5e3452234c01f0e690e7e35784eb0e061f544204305938a0e7c1a48305204a252a1cfc03d003e0acc39783051992188c2c886d3073e12145aa899d09de05841ca856d1be20234234456da0a602da1cfc6d3007a007c5a582b30e5e0c1431185910ae633242ac857109d615b421b90f108ce22641688e5b073e2a72369c03d003e2d2c68f82b30e5e0c1431185910ae61bac6648169036223ac2b685590f761b4c9d492571a4632cc168828e8da735bc126456d8ada2d34359869b104115b659b8b5123ca132c9574305803e1cbc01e856c80d736440c28cda803f14bc0358573003e163c182872d0d4e19e641e89c5166a2c8c51c8433099614141cb90970e4e2d2430e86bd07c21c242ac8b3c8a0b2b8455b84df02de08ec1c18504860b01ac00f858f138a2cd45918b4d15c20da42b294f5206221944598b47102620c433c83048d730f845a44679a25e44b42f288491691007e4e2801f169d186e35d86b9166515b64b383308ac70e2433c8fa2839f12e43818840803f073c00f8349209a137e55b834f15c1007e26f806b0b2215240e785730ada158c2b784370c9e47ec00f889923aa2b8430d88710e361c541c386bb1461186e3d28a3914fe2814a018b468ac715b426f806b039e15cc1c785628c232c04a3b8a308ac71c748fc803d0a5e28148ea86d30c222c04518861b0ac63e3a308c6bb0996439c438886f10da1eac3ff902720e218440988a2303720e1c05f8a0c8e3b0dcc8fe46d395b22b24365c56311ed15b6035857315c22cd45568ab68a2b2cd455b83b91baa205226fc98b0e66073c01e8e7909be0e7c1bf44df807a1ccc198c3791cf10c168d086f6839f073c4e242978d763ffca6e860910b623ca0e7c06b0b22073c59a8b4f15c20a5c1b08a7e852f2b8448881b102d215cc5568ab702ea23ac14b8ce70dce4b342b7864f086e0ce419d863924821244a0f42978ca2090484494fb06e61b542b784e7114e4bec28a8227184d073e0b48b35169e2d342b290e92062073c1b78a7e839f21cc4328b4d0aca2d3c59a86bb00d615cc38a86090ded01ae0e789c5052e2cd40358d9f156d01ae3f88b4d0aca2b841b4942d14720e0c11d816f066201ac7d382e78b022c8a14bc1cf138a2cd40b48ae10fe22d341b4942d1472132c2b2829700d62c14591858129ea3e9c818944510ca2adc4598397168e4a94394406b95c250b451c92d500d62ada14bd427206221942b68a7e839f271431186e7039e00f4365871d0eee0c14966864f086e137c16680db20c606fc173829689bf1b9c14982711a6a12e2182c5470da620141669421060a137c25c48058dce28dc6698c9309711dde38e86230d4e073c01e84eb0eee3a9c65643058d4e1b9c06d83048eef03dc3ea471d8c46073c01e871d1d4e1ddc97a94f28eef3a9c0e786230e3a00f43bb479b870e226a365c5470c461a9c37381cf007a2c843cd8ccf01ee1b2c3eac6e70ade136c05e935d05260c123cdcb21064205a438e879b29e613bc2358d0116022c247498af88f372c843bbc4eb06f63ad238ed50501ee4b3491746cf922a3c72261c08f175a4ea21bdd4f30e060dec73a41cf8986271436c86230dce073c355803d1d4e1b2c2b786ce8d971b2c65c46cf807a1b3c57046d38c5e189c6bc880525211b3e37384db09d61c0c4208af726ba0c12365cc071a69188e01e8ea71011073e0e789c48b872c847a441cf839e130e01e84ab9d4e3ad20e7c549007a1b6461a8733095605d428a8623259a502c97a87330dce152461a86ab18f61bfc26d84e70b86073c26146238e661b9c01e870306724bd402792410c463a9ca794623866a506c9d4940b283e1f545908c4915c1145637386ab204219441b9824129f64b3413f84db09ce02dc49f8cca89571aac2a484ab0e661b9c01e8375259a542ca0585151f0a31ec30f88068a2b1ccc966940b0a9230d437f84e70b8607ac261cea716ed12ae39986e7007a0a4c328811b09560d243818d35098653cca5f8b210cda0322261c08f175912ae32882930dce05dca5f808f18f90dee4b48cd681a7504c48040c9938a2cd45a78ea70d9d029659089c5166a2d3c5a694c70d763ffa01ed25f014a0e74881803d0db202944c28cd5015a491c9e187290ae21b2a052c0a50702034c1c780c881a7029488180ef034a4f0c01e86db0db21b4c6bc8dcd20d2130c38486e709b6350a064cae1138a2cd45a78ab716461aec49c943e814b440c077806300ea491c976803d0da602942b981990b220dec06980c886f70aac336806d056218d4122817f859e2fba052d10301de018c9e1803d0da61b6405280d302d223ac1bd84ab1b9a41a42618b6302fe) (ReplayFast.packedGroup 6 0xac4573843d087e0b2c47283d9210e2efa11acaf3014a234452c86a7284627dc567836b2266191c051843110261fcc3d2844f078608d4510900f0d3a0adc97f825903b25204573423586d6197c11a863f104a19245734839856e403c41c48f385ae276a475c90f14c5234656d80a515e622d62be8d068f970b5c11b816f06661f2c859489982d2190219bcfd9066e235c34b46a9913217e61ba92cc87af1aa42fc83d691671aa42fc893f08421b8a453c353138e05dc09f8e4087b317e41ec893e913705a485947ff877a0ffa3c3c7ff026102f6966940a817702ec3c380bc907320e4510485f8046097241cc65f0f4d20266fc8e6502fa36023d3c7a715b52016189830d21de22e23eacd851e211f263cd82bb14051f060de85b5039d1eaea6692fb117d1e9e3658ace8f430e1caa9461b95b6186c52c413185b604c23bbc64516491c6e7318a45162251445084717870e41ea38ac6ab15a11c36a03820104da3e04155453b8b6a3f24039949c89bf1adc1a784cb02de14ec26f8b108adb160c2b64681849a4bd4242432f8d4e0cba32dc1c1037e04fca1d435986aa0d644f441ef8d7615942c184cb03dd16065cc867a82633df409891c48aaf0da42ab42c584360b122abc5651d1512ae1aa8562885f194c41c40a5938a007e05293fb014a12ac2ab8397003e422484b883d21a22cd451c8b23169228141dc8b050cb653d42d28235085e204a00fc0a50aae12ac00f86af052f1f1c30e401f814a12ac2ab82970b021a04a7d8397059a2a7400f86e919be1abc16d8faf217e13542698e3907fe1c3459a8b231e022d22386d0530356066461c914d227a3ec462946818d5e0e5c381863ba5f618761cb88e305b6414c7d790bf059d1606052855709560b6c2d686af0c323eba14bc0a50956155c39683970e4e1874a8085590c4e1ca42b992e51d7247844ea8169099243445708551102620443d288310ffe1a0414b4557814a4fec59a80a509562b842c0942d107a1cb455b84cb16961adc2b985568b032adc1a7816f099628e4591838304761604a18455782de2c8c53f843306aa1a7c16b85568c33414c1cb8b2d0c31185e0b785650c2e182c2a944ab814a2cd45a68a7f0956159426585810c76407a12ec64b04b918661828619059d1a0696a8b230b02132c48886ab072e0b6c47190530c823ebc167861928e22d2230cd275040606ac18946178de6216c406816f0aca154c2a886190d021f0213ac65304ea11b2052c0a51389155e30b855686f72c842c88f0d0bfe4f347e48fef06f51b4e16d908c8c7740c4a5640a5814a2d3a308c65f0d950a5e3088a0084bb0f6c12e41318262480a12ec6b12819029659a80a514820a5c53f9423140a0dac12e864f0da64b34868863b0e691b4ea6391d50d7310dc44c463b940a0dac52086410d761c5443a874910da409c57084cb12221bac0b488eb0676155c21684330c722c8c3368a39153a0e1c1d6425d89961aec1dc8b051f7610c43d090290c26531c8ea863b04b919fe86886410e6919e6476839323b241742da935302ba290a320c38f05b6238c85f8ece83ef15bc476817502e6275484381f7059e04bca03820109fa0c2c1ed92e68c470dcc826461b8aca18563519170852f0a5c30a90650149185614b894b0e660dfc1668a9d1ded0a5e59a80a50482406c0b48ae1292a2d3452082968bbb06e49ae90ea8adb0d3c55645158cf6241a052c0a5156d0e7e265861721d103260b78aa10c265302052c0c916960e7c052873521a2145459b8abb14ba2c242659427150614ee16b869f0c2d145605280c90e6a434429d80a501921cd486886af23760d2428a453b93ca281411b8a7f05ae2cd41dc8aa089bf132ca6b40c989be0322197c6410e1903260648b4e82b70e6411e89052999032605280c921a21452064c0c9014a1abc00f846902b6186c5998ad914de195c0b7871682b7007c3578469065e0e1452a8adf05ae43040b784cb11ea21b48138fa902b50cbe570853b065e1f24818943e8a7724f45564505a57a493a234c39924863df41028b990dae0c2c33d8e1d0d2a4594234415ba87a155a052cb4f014a2cd45a68ab72526195c0ad40a592222d3455b835d019219ec05244698b6a14020adc16f0a7500f635492b6803f2714234815b003e1abc68f803d060b238c3d3403d860a2cd400f815b09962d2c35b82b30a5e05a401e85730356163c59184330aae20443ff851107be0f845a486630bc6177445a8c38807b056c0ba801f1a3e23ac1828469166a0e5c1598cc9007a49d433f850527521ba49fd82db24922c8c008858106f514163578373048253ec32892cd25f6229c273937482b70c140ad858f16462cd400f8b4b0d6e15cc297846909962adc0b784330aae20443ff851107c22d241ef86630bc60acc2ee88b520e204c435785050cf228e43918e1c82b70c1400f84690ada00f455b816f073a1abc5a581bd24ea056c33f8b490a96108460a92691c0515b600f8b4b060a2cd435b816906a64fec59a84cb0a5e2c8c9af84330b02155c282881114721ffc2888f7d0d7111a62348305003e2d2c59a8b4d140a1a6c2b2954d10b62034a7a84aa88d30c1423483970ada262c00f8b4b04820d1c16a94a10ae62cd45a686b70d3615945ab91e488d30c141ce8305003e11a45a545f186f22102234cab702de)) (q (ReplayFast.packedGroup 6 0x137c18b82410abe15c439986831d62066480d44df814a15e411a80a3014a0d843298441062e090437587330a0a157c26f86b91fb22d048cc885b1f0e2784842838714651416052865308820c5c12086eb0abe141435c8fd910520904aa8901a8a0b08d4051873306c20c5c26fc2410b2210d475a901b049e05cc0ca819325f235b46fa8dc3264e1df43ad949b1a1e09cca518dfe862f08d4051837906c2029418b85710abe2a0221fc59111f10c5e11a8361046a028c1bc80a50e6631b4635843524ae0c5c73c857d1e9206947308f30886b16442e141918ad206421eccb1f154e46641c2885b11623e0c19640a38146007a1bdc06318c905ae35b816a866f0d3c73d4319870e0e1450941f78d660c6c16b83850a09064636290188193019c0328327138d028e0fb8a9703ee032411a8b430aea157c19b8b112266204c40b880d0f4a1e343a4881b06c2167c5c580a328461c6a051cb1112760d840a08393201e1a7418c82b72842088497f8a110762547c0518191062a2eea19bc1f70abe2d0c2ba80c9259a0dcc19b80c9259a0dcc86887350ade07dc2af8b430aea1b9c1c983330b222cc475686130dda2034258881b2a2e14bc33c837b2756065415b925b20190cde73182cd0ade19fc72b81991e190c661b987aa83ef07dc18c8a728667193c35c41f7846a03241b083191482157c1c793ff140607dc51a82cd070e3bbc3d041f781920e3c9ff8a03046a47e40b4953916060e4c9ff82db21a207dc39a4319846a03242be83190abe0ccc0b48337099653043cd86f1144a0e04a9c93ff12dd0cde0b4855f0afa1aec1c984cb298243a432b88110f0e16f2199c55f0afa1aec2658332863308d4064864f063205a42af90d1259a15bca7d8735066a0f641668337070e1f2477c4337a9821974414833714550f669668339066a15bca7d81f686673eec40d916f0c820af20fbc8ed21a21abc0ba8faf03ee42fc36c82cf0402552a18cc67f019303245a180c9046a0c5e5398aaf14820d841c2855f0c36394a16cc9132151032616c8a9705b22b1406482d9046a0c5c26f82bc862f0b5c16c80c90abe08d41b08b111276295c2ba861b046e08ec40e8a11148a167c0ad8b8a8193032486842d9819208d435d857d0c8e05b42ac82d909963eec15e884b2a310b6611a80c921a2191c0b685590afa1aec35484cb1f76206c2cf892906661844466815a82db30ec99f416baa3221548b740c9846a1954064816b02da2b142af823506c21cd416b8575099605bc30d851b103a0e0c2cf893b171629140add4cd087e10f414986a70dce056c472921882db05ac35d857d0d52157c2658fbb1036167c4948617154505ae06482350e6a05ac56283610ca215bc0b685750abe05bc30d90b3103a205c2cf878d0962063c050942882db4b342b786510d4e2c842c88b310abe1bb40b784b11c5250545d6416b846a0d8406482930dce1aec2be856f259a1aa4324925707b2231c4658e61143a2af4265855f04be030c32f879b123e168c3528fbb240a1d1c437902902d605b418c8317108a1f44a8b843505b2530c1d646498c922aa2354c56d0469032611a80c90cab2a5c323c56d14a10326064823506ea4b341b083330c8e2b141b082d7142208dc52b46478abe2a943e589fc86670ccc2b686178c222334365867b0cae16f2199c57d0abe1aec4fd83331545032611a83750192191c966855f0c2d191e525856d14d9185e54b901910e61d1c4908a62819308d41ba859116424b341b084bd1e7624a416b8b8b0abe032211ac23515b5113686884bc86df47ac58d423594b21aa4052861706de08d4369872d21a21cb4353857b0c8e0e5c8e48727212e3b4432a84cb0866184c48b844c8c8f19d4396883d0d4e3b4430988131062191c29786dd0bca2124a8d8abf159a287c1aa82d714e9191e2bd86470b35113656689f509661132369c2bd0d52029430b857b0a661adc34f86d30abe184c59e881107be20648a98aea8c8f191c40e46d387c21af42bd855f16791aa630b80a515e6192680c886d0c8f409c3094617846a2b4a1b7ca5915b62bc41b780a50dea216c406951286df08d41b78ad4873f243c57d436f86de1a8c11a80a5073e1bd442d880d0c8e2a6c2ba86168c8f15ac1cb90b302d21b4a31fc3891d7653b230dc55f0f51184e2af94f48ac70dac1b8c4b3161d0dae25e85710f763dba11ad3fb04690d7650c858115210d661ae837086670dac11b82d702de1f0c1994235846a1cd41cf90d115b6029433a8af306b2296430989450ac62a7a309c0a5107227dc56787a706d644cc309948886b30d641cf823523a517e684481b123fd0d6611a80a515e60d6446886510bf118465518611143917e6227834915b619d454f8a590ac70b5c064435986b219441b9844f8e6a4b821acc8b515b508d611a8ada866f1aac3758336846b113c0528af3046a0d6432784370d5217e4510855f0cbe2264a6043378b5a1994a2e833689570b348908ef6889f02945798235073e508ca868437299a15f435d8a591442158c54f43d987b63edc1398c9a873f2bcc1acc61b15e10b2e12c835914a509661b5835506de27c211acadb11a22bcc0528a59046a09644a28a9f13ee23cc56742598afa1aec33a8a9f11aa3494567835505ae12ac40a839f11f628841c086a50466036c33694cd27f2) (ReplayFast.packedGroup 6 0x15cc052844106c21ba436b90a5064644bc03b80df01ea03ec01d81ed1b2a021c3e380cf015305fc155408786c20f64890856b233246ac432891b0e8e16740438bef170e28d44778a2a810f10441098dbb0992134c1fb892b073e10b4129808701521d743a893e702a235ca216ccaf1976331c6618477024619da1eccd9d19ca05e4705439fa2424b4c8cc4279a57608ac3258dac849705749a9423f86f608fc9e1924718fe359211fc6530d561b8c12592e3059e08fc1c58638849709fc13c81cd059e4f5428041d186f20dfc846824b0d260b8c59c419181460634391871f046a1cb405083610dd21aac0e889c7042e0de45fb83a1032216d49a98c7306220c3403d807923b64d4437182051d2e1efa10bd4750356479a0e8c6ab01460634391871f046a028422083610dd21b6436b8323064a44bc1cf8bf71cee4d4c6c181230c760a84a6281831082119c2318093250a42bc9718b0b1cda0b3c71987c703a2085c8028be716da2e5c03042a18db239c436b8e77082a2fdca858607035e06ac0f481771a5e372c719808f264e085c1508cd0873f0c940c686d9062a1aac05187230e3e15cc11a872d01420d84374837906fe34f447182db28ea18741208fdd07163ebc0b481ab085a132418981cb08120adc1d8880f0fa50e2e2a6845708ca13f212dce511a623914724887a832317a49f182271082542ca1b94ab03c906360519249014620f411a83610dd20e7469d8627031a02b40cc924b237a0de47988ef71c360e9478f90a502c603d49a9818f9abe36ba0c6c0a3073a08d4050844106c21c4c0c68e791d060de41bf832905b651d41279087192206bc0d58d911a6e374499387830efa1ebc3ad838b29360a3466d82711cb5063686880a18142007a0b5c16b0fca0dc20b5c4b113e61c0c73a85971ce1028611a8191031e05ac05084bd06de096c841835d1e4902860b5855f031e064411a80a106c2028c25e836f06e2420c0c68573033e167c40e90270e7a0c6c58e875318722ac21b8ce9d0e0639ba0b5c18f046a028c1b8855f249215cc0b54371831e08d41b885730abe05ae0b582bc86e30644050818f046a0d84197908306c2157c0c6c18d06bb0c6c15e432f814612f411a839d285a0cbc381940f1cea39bc7358bcd144d0cbe4f982b319663324168821b8abe112a0c7c1910142028c056872d0436063c12dc4bd06de3a8a10dc72d065e54041cb918c831f08d4051819101421cb4924872d015a12f4751883d073a3a0c0c78929070647b4a41418f8e5a0e7484b80ad18161a9c7d791e109b6134c0d583ff1d5506360c6925f05b2063c3818f1d0e7e3c620c7cf291e4e165c790418d84b63972050c191014a12f411a83610ae2157c050818d06f23ce41b88b2e831b02845a080a1014a157c2b88191097a2cbc1b88f710e6e02940c8855f014206342b880a3072e0b6ca3a90871f9206640d58eb118721b641ec916509f906362b884bd031a0dbc58f85771edd06362ba8563165d0286052855f0ae2064425e823506c2466442d880d01420de479c818d06dd0286052855f233215c40c884bd031e0dbc7b880a10e6d063e052855f2332218440c82351f1a0af4052855f233215c40c884bd01410636a89839e8143028c1cb88670e9221943c58235014a0d8416d9475210e05a47e4818d031e048409180a104364aa4a07862d06ba0dfa10dc8650f1605a40c780a110ce1d243a38573033206bc0d5859d0b3e3ac45da8c391b9e104418a86d702660ec4625878104361f5a1aec2db072e4aa4847835d04ca2b7410f8d8a86bb1ca418a86d9076227cc15b819304fa087c1894317874e42a20c8d3fb0147064454b81911686028c18b80a50abe0d748cc885b101a226ca3a43d9833206ac677435d8322028c5b34317814a15d411a80a306f202940c8855f06c20c5c8cc88650e8e16742cf853506ba11d41ec85711e8a39cc0d18199033e354c70c8de301ca19da1ecc235014602940c8837906c20c5c2af919910b63e0c1ec8a4526662b121ecc235014602940c8837906c20c5c2af919910ca1d1c1ae859f0b3a10dc258906301b611d429a83790e6639e46ab8199033e03946b3435d86c21ccc21a4317958e05bc3998e791e9207be0cc8e1a832308d405180a5062e10fc1ec81ef14ca0644365865f0cae0d7221fc317046a028c052893d0abe29dc1b4874b1d1642140618a6714e20e1c2c08a1487b308d40f786bb046a028c0528317127a0f642af84cb1f76206c2cf916f153210fc1a48365204a27a221fc4b10d76132c7dd87891182238c1c7905305b6137c320871506fe05a4386879b14310f662af837707b239ec52643d983de15b4529419194ca06445354377869e0da45294317846a028c0528361062e0dfc1ec85710abe10fc3988e7308ea47dc2bc836119ee39cc62f8c611e8a068c0cc819f1aa638646f18d6106ee36ac0a3814b029a04bc78d93891e810f660528579014608d418b837f06c202941ec84ab0ad6466443287470f16167c25884df91c6413480181690c4a18dc0c780a108de11b427084f31f5d12ae11a80a3014a0c5c1bf83d906c23e8439984aa87b30d8426f856b23321a8c42d8f871f064214a9d8abf0a0a23144f68e8b1c7a0f6433d8a1a8a0b15ac30a44df86c21ccc7a48e79034a3cc41c28ac2862f02942bc80a3014a))) (q (q (ReplayFast.packedGroup 6 0x2860518723033e00ec7608235003e0dec18682df11761cb400a821706ee163c05093c3248e1b545398a9514d2359489784cb23564aca050c0a30e46067c01d8ec1046a007c1bd830d05be22ec34a86890dd2033c125872d002a085c1bb871f03320744456855f0b1e15cc37192e30a0213fc23083d507b60f3c31c86011da611a4121924b01420f6201dc01f01460054396855f0b1e08d401d80a9097a15c474e836f152a298c1b4890e8153007c051871f0e461cb436c86d706460c9401d80a91fa606ac0b486cd062a157c2b982350dd244bc2a680dd06920de41bf82db06763ebc3298fdd062613241c58ff104fa0adc1d887d30253409c2a840dd9fa600ec19186cd0db2028c3968723046a0054374863b06ee360c7388151054102a622080150abe08d405186e9298a51d40e8837717ee37ec7388e731cee4d4c20a88411b064a142318b0b020e05447368e33025216dc3ba87e1079900ee00f80a3002a1cb42af86e9046a0664852947501ea0ddc1bc803b0ae2317c67b8e19049605e46d5403b803e028c39680150abe066411a90a501ea51d41bb837901f60dec0d183230d9a1b5c391871f0b1e15cc37480cf0076092c1ec403b8dd244bc01d80a11d8e1f1c05440a1a24229a450b866113cd005605180dd249208d405180a1002a03740df801f04de0a2438186fd055a08fc1b0839d27f64aa4a16853b02d60acc14b416b82d613f46d98927248a32ac55c83a51cb10ab68a693fb25520a5e2618876851309bc96680a084df037400a95150145096e07e925a837f03740519249047e037400a80a3073a4feca8a81bf01721f0211fc0a3073a028c06e9275115a08fc00a80a12552545461b8157038a03d407e856f24b508fe06e8015046a0d84051914d21de0e749fd8729014a54546599083098a05aa0e9c6e91386096a091c7030b1e131417581cf104637dc07586fd0e3e0e7400f948f17ce4cf414291ad047a4a2c156824f04e63f9422a8bdb117230c45ea8e8f1c02051c16240dd824608d405180a106c208fc0e981ab01ba09bc8688c851cf109be06e823501460d840508015024608fc0e981ab0b1e1ba438f8c8104de3f2403982890c9e15bc35784c3167e2c9ca1b8dc709ca11aa144c23501460d840508015024608fc0e981ab01ba3214640426f99021ba4642864f0ade1abc027825b987250da06ec23501460d840508015024608fc0e981ab035e163c8a690ef19663f4c06e909707fa450c2628e991d562e8c6e88d911a6e3a8c8af80e50015037611a80a306c2028400a8123047e074c7e98cb30a9a0324877914d035606bc5da858f08821ba438f8c8104b6193c2b786af0986413c9df84c520ba13f465e80dd286e0a5c2b382cf0c322eb45ce8e8f062620141ed9143059a072c0a38c4b18a63f5c83a82bd21461e04a438d11264e330212dc0150e6d08fe3918397047d074e091823501420d840e990d11cf251d41bc41d383a6048ca6280a3003e163c00a80a10dd208d438f825b0b6a523c64081d10c9e15bc357826f17ce4cf48d6829304e2114c639844b1b324b42137c7a3087210ec769425b8dd2096c0e8856f06ba202212dc36117ee0e842f488410306089c1378aff2509074e091823501460054050836103c6074c8de823fa1a20cc20f1d14d0b6a057c748880483a7028c38f80151966453409194c501421ba42a681d303a2193c0e7856f1ae2115427e41d3802a3204050412381460054050819f034a048a0c7cda51c2605e4678418d831e386a091c8ad2106497c37480cf061a1a24043812282ff3c641d28f2e82470c3418881d311562c4c82e408782ba44da00ac6ab010e02840bf80a3285a08d40c6872d014a0d84374839d27f6423c95492750c5a18ac31381910a76046c038837906fe0ce4829861d00560ffc01f80152a96087c6c38fb71246289c091827127d240d419e86e282470d7c1468d2a802b1b5c00a403f8c4e18ac61593c10f4643fc2394015838e093c0e0830103aa308c13980e70ace078c51380150ace039c01f8d7d0512048c0c384c121fe3a1464c825a83c73acc6c68e951c8e048c9064071a5524fec1ce940f1cea39ac038950b144e196c6978291051a390c5e48ccc8323028c9fd839d037e06f46cf8c2b0b6a17c20bfc2350146063404380a501420d8404fc8ad285a1cb4374839d27f6423c954809f24ea18ac0ca8193186e033c12586ab24960dec36c86d7214a44bc03b80f501fa46441fe846f079e138487f88e51f5e0be485b80d906f20f4c0bf8a270b2e3b6c6a882911e5d05fe2e88d3313bd027e1ce92752552423ca1686e902fe027c077819b038a01e4361409f8c5618b4067837b0386055c0e280f501fa464492d809f079e239487f417f8c56033c8528163064601dc07a80fd232226e492d82fb21fd021e0508191010e033e30f862f000a22f41e19190810f1aac11a80a3031a06441bd819f03460664391871f0b1e15cc39680a501420d84374824b010e0c447608ff51176033c92580fb044249ca067c6ab1fea0c34125837b03a2033c9d3823e819f1a5476083110d564bfc12e82e5019e448470e82b10492078c63a8ea8819f1aac2b5919910ca1d1c2ce852f0dc6140497185e507861d7c6ca85b91725021e3558191033208d405080a3031a1cb438f872306f607440cf81a30b1e) (ReplayFast.packedGroup 6 0x3bc46eb8efd024105ae0bf83a5082238446ed8f151a92048611183c6822f1b542ec950e80ab080476384d6800f005439986fb0e0601540b5838f0242003c00a87350a7e13440da8529034a06dc39992cd0dce162c1cc81170dc627445ad86c9028e476c18184bd172e34bc6e58e43000e393a0b7cb8b169d045e373811705ed05ae00780150e6a14fc2688055036a14a42c587330e064b3437d86e7176e15342f982f70dc504a66fe817b1b110156007814300a902461a087ed0a7e4b342688bb702462d7c04883b71779048e29f84d1095a05d446e40918e3a02440e74055801e005439a853f0e661c0c96684d10df61bfc2c581452a1e048c0cc835300aa3f4c37193db06210156268853f2a1e141c5db85f30dc60c94191805502430d841aa8a9e80ab12f46c18dcb1ce23fb4090805482471b9c00784d1111205143f6853f259a162c091862b0c4e1a5c16f80cd176e092c89b913d037201cc18882a9012d033616f84170be63fcc1db8fe30dc6238480883231186459c05780cd2749048e373800f09a222240a2853f259a162c07b84f5020206e408b913700e60c943718ea90622172ca35829d012e4cb42c34117852625145fb4101951e092c2d788d281ef14fc5db854d273e17cc7f986e305f2177a06ec5770cc102e626894db0a49028e2da84eb0a4d02867688ae080a71044029409f8b2e39ba038d2fb2a1500fe8d48a7e80771064262401f8abe0ee200ac00f27f60e740a2942b0b1a007c00a949c803f0e749f593fb028a163403b80752212365c36c8ffc802b0e749f593fb028a16344568d9721061b64a0c90a4801f028c11a803b003e003c00a839d107a285c741838314a242244f382cd239d00ee051800f2492028c00f80ad210622b4007819f034a356a00fc00f0146492401d801f01460de41cb800f002a46f410b81ab02e644f46e880dd1b2100ee00f8235001e468c00a8a94803f003c0519249003e0de4051800f033246f200fc00f0146492411a8015001e028c0cc81a523c60ddc528816f1c35003e11a801f069e0d2400780150146503c528401f807600fc051872d001e007c1ce93fb065e00ec01f80a10dfa1c0c051872d001e08d400f809f055a086ca8293fb255250b4038409f807600fc051800f18e21f0201dc01f0abe007c051803f01720b643969083115a0284381800f002a0e749fd809f2352064c2da803b1a0902e6051800f007e0284381872d210622b41ce93fb2552027c0c981570076096c0e240a18146007c00a80b9014202e4051803f0e5a003c00f8015046a420c16c839d27f650b48d4924b1c4902e6966803e813f0e74674403f803e0054051809f06f20e5c01f800f022e46a405c836a81434fec25e91a91cdd027e00a801f001e00fc2af857101723d1201fc00f014600fca8a4071a48a496a01fc07106f2028c1bf92d5072e003ca168015003e027ca3a853b02d20b6c829872b0c4e18ac35f94130ca6090412786e90d561c5401f8dc7038e070426480a1096203dc132821f0172399c6c68e3b029e38d207bc653060207546118273020211b41ea8d2c814302e42af812920b5027e1bc839706fe194c395942d2496367c19c81930482479c18994a3043e09f2038c09f0142003c0519515003e2fdc05186e90d56046c007942d073a4fec29d8070813f003c00f80a3013e545206ecb831c6d028600780a32a2a003c051942d0142064205cc57514e5028600780a3013e007a01dc0f5017207140ab81c2801f00540518235001e0d241b2834f14a24fdc4f3400f814600ec2c7801f002a03742af84bd23520dc40cc803b001e005400f80a30b1e037425e91a90abe08d41b886af21061cf439186e901422bf47a78c8f074a021c7828cd31a09028601d800f002a007c051858f01ba12f48d4855f046a0dc435790830e461c7c37480a118b21bfc0438e251b52385c07d8179284a33d206ec03b001e005406e8199259a03dc2d685ab0256243207bc03b0dfa1c0c0d581990c9e028c00787230e3e1ba4a1b8dc703a60ce400a80a3229a43bc0f1861d0626186426181cb03f618142e28c4b14f60af206ec03b01461c8c96680dd0d2618c4149955e81bb00ec11a80a30dd2007c38f8723259a1bf4381864f0b1e037407b821b20fa073c2da86e91fea5314a478c39061a0dd416e87bf117609ac3d140f781461c8ca62803b0e06193c007871f0dd245348778cb303c6048c25c813f05f60c040498fcb1b8a35c206ec03b01461c7c391800f259a1bf4381864f0b1e420c0cf837b0dd230e41868ff50f7e0dd416e88bb04ce09ac1318ad7085631ba050c0a30b1e00547398e192106068c0cf83171e36354c6f18f3901ca052c61c867702de12cc524406189ea11b201dc737001f028c2c78573046a007c00a872d0abe2a541b4800f0076246c3218a62807723ac1b7400f846a0054051872d152a0da401d8723001e085c1bc400f846a007c05080a30dd21c7c01d872307421cb42af8e7317ee003c66886ab1cba110410b80dd035e06ac0e9950b176a34bc6e583110c96194c23087b501c2052c11082cd0bfe39b471982d31c3a4d4c10a886900c231e206ec0a30e461ba401d8235003e02845fb855f1ce61aac7fa89c70e3e0e8400788410b6a4d4c7608311291e17fc4ab91da801f03dc007928481530e341ec83a509d1)) (q (ReplayFast.packedGroup 6 0x162c02c80070a0e087c92580fb151e06640d181a5050a0714190821b02ba36bc6f38d571e7e386c41b80e50469070ea77833e81c7073c11f40a9800e08ba02cc1c3001e02a402c821f000e003c2838f1f1dee086411f8193032e53e40ca8de71e6236bc6ab83a5106e0c740718cf9051a1e0c7658edf0f3a4bfc12782c2847f001c6358c6d001e13440a28527248e0594403818c80b3087c547800f0b1606640d1819f034a044c07b80070436386c6f38d571e3e3bdc798805902120a3445082359f86293a117c379231e39e210fc007001e070c0548e788437463c8fe8a0e818351e4626812a80d701ac73c409f9ba234dc618809e80ab05145c292270b1604bc69a807b00aa03040dc421787b61ac428041fb967e04ba0c8cdeb1b6a3d747a98149020a06420e8c1d11e11078e2d6808683ab1b9c27884eb1509074e0908e7883a33c0c6a38eff0eda383a0b3c6d902cd073e0cb80ce8393446431c40a389a2028a04cc529013213ea0c5c0f504d61efca124183945228bc51d40b7816e46220bbc5b52135035e1a984eb1f9204347e9950f00f605dc18883f901363f9a066c5b509d64be48a4852a813f0394301405981c603ac6a7403b9ce2027c73a4015828650da003c015000e00ec0e980590e661cd466e86e70c3e092a02cc1d300760574097810f001e1344003801500b21ccc39a86a70a7e2462029c59700a502ee295804d119102de34385268153050c8c7408d88d622ec64a403b800e005400780b7015200ec046818b019a14fc05d872e819b03e42da80cd0a56035c0dd40cd81f216d42c58fd10199023671785b50a72023407980d727ba033659f812f09b214a2046c5b50376162c59f805926a61cd201dc015001e38bc05b8007015212e407c8183002a003c01d804701ae4cf4046935d04d609dc139845300b21ccc1498ae5019a4f0434a84d725020752066ca470a4900ee05b8007015212e40c18015001e00ec2c5906e80771cd439987010d4e016407c84bd156600ec22986e3028a14e40dc839905fa03346b841c381ee003a054c0b7000e005439987350dce1a9c0548cdd03a2187c3278c7b122644da054c00f002a1cd439986a70dce02dc00387010a7e074c2da8fd30a721344054909a816f001c00a81c3016e07ec0c540b7838602dc00380150e661cd466e81d10dce1a9c30f865118f617fc89b41c3816e001c00a800f0e661b9c37e87350a7e03640e181cf0b6a134484d8cdf09f614a42c591371fe6057c8ed803d0dc6072475f41c3801e005439a853f0e661c0437e86e7000e074c2da8fd309a2426c66f80a9815213ea0dfc92902de0e1405040d984e2208c11794f6816f001c00a800f037e036463d85b503164bd47e98fc90386134484d86ab2202162c27d86e3016e17ca0c5ccbf031636fa06cc015001e38bc0e98007001e070c26886ab09f60f0c00280d9227a016408840d983861aac003800f09a213ec1e1800503a616d4294909b0b163fcc3f681bf002a1b8c01e85f30bee18840888697246e036439982e10e023e620dfc015000e078c0df81fb83061ccc05dd2cd146e02ea0f1c015001e38bc0038015001e016439987350d4e1c040e985b509a2426c66f84fb0a52162c9a98417076e3fcc039815f007a1b8c1ee85d508aa35c20e9c0150e6a001c3fd800e837f001c00a81bf03a31ccc66e86510c9e502a0dfc00f011e00543998143037d070e00a8734837f1bf45d683748323104c5bd417f88be131c8578927122600840978b1682d709842ec8790825304a474d840d1d0d04a6208840b1d110366204865301b235345c4846c82430b2c12c8358815f05140074009876e026495f8009126a2e54057802c800f005439a800f000e3f1a08bc5ad1bd904064e4858481ef050c1bc40cf828a484480540cd8bc219ba060c1ab0362162c0a18311244e543ca1b83530bb60fe2054c1ab0362162c0a183112a1e50dc048c5db1fe5015654383110182543a003c00f0b1600543998703000e01540d8819901223f4c7e492cd122600fc64b8a588123015400781990362001c00a87350e661c0c2c58559019e00fc25e809101520dc205bd2cd0e650156003800f002a1cd439986fb0dfe1b9c2c5855900aa06d40d280cf007e12f4268853f019a14a407b80bb0526044489b913d00f601cc37180b7284a00942ea83f881ef04a41b840cf802a1ccc38192cc80ab001c00780150e6a1ccc38186e70b16156402a85b509d613449668529007e12f408081b926ba0336644837080ab003c00a87350e661bec373858b028a0154268853f0fda2edc44485290a9a43fc066862b01ed01560078143000e0154054ca59069e294202ac00f028a005439986ff0e061b9c39a858b00aa073c0dc8bf708c6115c99e80ed011a30ac14c9281047a213c823817f1d790156220800f0286051400380150e6a1afc39986fb0dfe1c0c373858b06f622b454781a3019e296402a80f5248e1254231845f214a1b8c84383111c4a1a5429481171d524f6c36185b307660a14090816b1c2a369c6ef8f13020e08649ce40558152015407e88c2819f033c54788ad06f60514925882b2a3e0a6c75f823d053e1efa02ac4e907b202a436c86d7118606440df924305563fcc02a950e837f0c6454b4191a32213e42398c7f0562514a0bfc6d70dca42da090cd411c16) (q (ReplayFast.packedGroup 6 0x3f2201ac005006a02ec8e540cf88be49da066c15f0d2632443918fac819323a439540bda61e30b205dc14d178d02be5fb8bdf02f62eca054d52d1886282204fc005078618bc30f846d0ae1019e03480672a8102765f9814b178d026e8fa8e3680c315c43298060812f2dcc5fb8185176502467a38f430b323cfa047c21904263b12035c07500f24c1202cc6730ae1014603d802680530b3c10b40218ca612eca1484f52925005657f901303d9003e00780151f8e0002003cb5f02ea00b2000c0012106014400380210d02003c00a80010042001c014821e80a30084275800f000e050c0a28001002a008410f80290dce1abc26890eb00d60dd41498bad05ee5212014c1450a7e4534868935d1b6100860078fc5002b003c0a1801513d600840cc800706ea39e2010c00f0286016400a800700420dd405d4021801e008400a8001000e057c22189d10dce0df40908c6c8043024402c800721d6003c0a18015001e001c00084d1227a00a400e802100a20dd435786e725c2187c47340598002528c0078143000e00540574051802a001c1be81d2802b003c0038059002a162c02880011fa6023a02cc059001e0054028819900023f4c003806b06f205cc0918bb680b30054028800700b21b9c2fc82930d4e046ca1d4059801e050c00a80510002003c003943b06f2463c08c84d918d631b43688442802b0274003800f000201447e981990286016404b82930ca21b9c1a9914d21de06c4064858b049a1c145d680150136221404f822d05a2045c14f83f90151027e028819900023f4c0d88059000e003c2c68143012e194404e824d0e0a2eb404d8e830b1609f4114809f064d02a62568695208d027e86883a701c50276003800100a23f4c0cc805900d5025e1bc806a80b3003c0288001028645340cc8007245e43441174051801e162c00080070286014404b90a5116e016445b80f50139016629f86e70496016204ec379231e31b4125818c812f0144048d0830001023e29f80598d4e1b7426890d1176e17cca874051801e05140a1805101520a4c3738001000e134486886af05ee1772028c00102be087c37382930d5e44da01fc4f7226d00060078145000200fc456837b00a2065c02c83ed07ea1b0a02cc00f0002051401f8051032e402c34a852d0d12033c9e1924725da07cca7c8a8f000e550c0a180590dce141c1a988a707f24f6c04e809b21a205b42738b6b1fce303404886510e0e06fc4f58f3e80a3003c0a2803f115a150c1bd80072a86050c0008059221e01441f683f50d8606841bd86e709a21abc99d852707de491c9e188e720d2349c1ba844e80a3003c0a2803f115a150c54780072a86050c00080590dce141c26890d10d5e05b42938697062e025c9769247220605942738b5d0cfa063c68d80df01de26e4606821916a60c0c0c188591a42053c08288370c061e0420587691ac6388201fc03f001e00040a280bd019a050c02c86e7000e141c26886af267605b4293835309ce034c0d6809f0ca20a4c8dd8bad286e1a5c047848d1d462e74746824f1cd201ac5d781ad0606014406b826d1c45035e5d08b81113900fe0078001000e550c02c910f21a212f415e8eb51cd23a8c080831b007d033626892f50a4d02f60078007028a000402c81bb1c62001c0078485014643aa05dc9eb0319027e02c8007013e02f4035409f866a0dd204bc1e301990156353910c8003003c0038059000222b40d2819f03321b9c0a1900b0a861a24043805506ea27ac0c6911123ed02460c88efa80ab003c00380590002069480586890dce22b40cf8543010e07cc0a181990b16163434491bb21a20c5c02a8b5d037e33fa02ac6510d2a1a241bd86e7248e062ca87809111f9000604b8007001e050c02a80af001e06c40f9822120161a543448143114e0274a8581af028a489c2c580590dce001c283865123760054384826d053e175c06b86c31cd22ebc2ed82d1248a3a645d18dd122be2f0406f800080ab003c0a18007015e025c0078145244e162c02c86e7000e141c32880e7090a43ac73480bb09a2075473c950f04da1c1428f8111226e434402a84f5028e0e9c0db8303174238146e88ea30252042404f40e780b21944003827125c1038e0df8ea28177534c70240af86ea27ac73c4097801e050c05d80af001e0164373800706ea0a4c0a28097051e06dc0d880e7090a43ac38284d101c5025e007814500b202bc1ba8651049e02ec2c5858d0dce001c2838097036206bc453900b01ce027434486950e12035c7418e5b1cd22ebc10c80f7050a0b0c3d6877f026e374207bce6115e5025e007814500b202bc1ba82930ca202ec2c586e7000e1214875870509a2075434b91372a1e01ec039814701ee06e40f9809705520a9c70e81c881ef06dc1818e228177003c0a180af001e02ec0d88e26817702bc1ba8273001e162c02c800701762d54734870502fe3a8c6c88e3f05d2434401f40bb80b202bc1ba8293001e162c00380bb051e06dc2268b97051e13442da82930dce1abc071c697226e0c0c0a38d7e8177001c007858b00b2113426885b50dce43443578e3101421a5c0dc83031a8902be007814300b2001c73c953113d50166057800f01ee087c0e78059001e038c92592ed0726519c97d81750175038e8c78059043e073c00792ed01c5073e00780f7001e) (ReplayFast.packedGroup 6 0x4c576800f015a1cdc03040138c3e02b402780cd02ba02a434280c70e16003453088ad038a2a3c98c819901de004c46c40cd815202b4063800d0b5616b402c931115ee3b3460440c7801a003c05ec70322ad02a606b80bd009e0304275800d057a2d149889319015102f684980c080b318c430f827b000a0f0c2d580cc809f01640278293001a16ac2d685fd01c6031a027c0590e060034007804e80b302f42a680c11ad2003434886930b5616b42d885fd018e038c641819f0332047402c40e38b5616c40f540d7801a1cda063c00d0c62187c13d800f14fa31046348c1b219209444a040c1801a387a05ec0ad001e00d405dc00d02a502b60068aca813f0034060406b82e602a2027c5ab0b5a17f48ab4035801a455a00ec00d0b5616b42fe8b450579003600e837b0019007600680352786007201ac035003a3b2444780792152003201ac00d2156007600e800d25da00740358035000a0f0c670861f0e22003402786d50c62187c2d89247115a09fc0f287bb0295013e00e8035009e00340b286850dbe2f940e2406b803a00349768035003a003400786310b56187c2d89247115a09fc0f3811909d601aa027c00d214e1b6c36c861f001a003c31885ab0b62491c456827f03ce018200ec04f003a3b22027c68b19be013c00686d7006a003c00283c30c5e18c42d5861f214a429c07780f5232209fc0948b7902da15c4056809f1af626b46518b8d125a306204fc035001e18c434981c316b101ae01a800d001e18c434988e9067e048a027c6850dba035c0064035801a00d49e1804e806b013c006868500d6027c36f924716de2bf4006924716de16b429f800f0c4e18c488192ed115a03bc37c8c9d055e255408b8034813f01ac05d804e80d7013c2d585ad15d222b4006404f801a1a1402780fd00d612da04ec6310b56187c13e9359141101ae006804f115a223a027c00d0d161a1400e86e3222e337c38194a3013d00d661e8c2905162ea200ed093001b03dc2da800d006a489a006c035000a0f0c0358441003a16b42d78685017a1b545b5804f0b6a14fc006809d10a654845ff40bd817a00d457b806b000a0f0c0638ce119b203e400e861f001e18c434586850dbe42d413d8d9b02c23422027c04f018f01ac063845f017a18c430f827f003a038c36a85b10b5607ac06940c780d602f400e800f000a0f0c2d585ad0b6216bc34280eb16de13ac5db9521006a038c36a8b6b02020ebc0f58f4d17ba19cc06381031849038e05e801d09d600d457b800f1b3616ac2d6868501c61b7a080c00f12d901ae080804f017a16ac2d8806b003a040405e8c0b0daa052c05e861f0e221eea0a5c6310c3e09ec00283c30b56317c61e8c9f182e45145e5406b83d607a40358c828203007427580f7803a302c05e86d9001e215c4b640cf84a209545ba40bd803a00141e186270c5e18c430f85ad0b5e14fca9080bd019e03dc0b0810119c23364979842504e22efca5d933d045a20bc16684af056a06d491341018b5a16bc00e853f2a42033c317817f0b8e052c149872d059a2aac08041218d7a2f62067c0f7000a0f0c05e8183019e00742128e4b09760584090800f0d1627140c282931a1106162ae89d683070074067842518161b5400283c30b5616c499c84c700ea052c14981e517f505fe05e861f2a02052e3dd8121817a3012067c0bd000a0f0c670800f180a033c08bc4451345033e00e80cf017a301400283c319c214fc9ae87bb193a1cb4080c591020103de05e804e819f187c05e8005078603da05ecc0b0e06007405e853f096215641a480cf01cf003c4e285751375036600789b6819f14bc00785ab138a272c4eb859b10ba43e205ec0bd003a1a1401a86df0a7e1c0c2ac83490a5e003c2d589c51396275c4dd863d0d4243e44328747019e35e444f89b0819f15cc2ce40bd81ce0072054c6310c3e09f400283c30b5602a205dc1730db2003c030c5ab1396001486e8c1c806b007436d8173003a1b6c0078005078616aca9589ca803b153401a801d017500d63458cdf003a00d42a685b5244d00d601a8bf70c621a4c1a2800f16b2007401a8ec90c62187c85a827a806b007476486850dc218c430f90b50e0600d425280cf134d00d6342801d0dc21c0c2a68ec90c5e00d4a0b80d900c100d608b80eb0a9a007476490b5017a1afc2d685af0b6a300c5e38041006a141c286937b17fd00762a6815f1f921a2c00e8cde819b2fb4a95948b14110076066854d262230cc00e81210dae034a090c54d019a4c443428c33003a2fdc30f870b191618c43498120803b30cc0af8693003a1c0c0a58c9101fe08b4399839b05a100760af812f003a1a1436e8be50ac103362a68fd30199034e64580050b56034a066c68b19be1534988800f000a0f0c31886930b56302c36b952b13824c5c066834517ee25ec4c68351069a27341498a08819b1c0c0664173800a0f0c348868b0b561a141148bd282db00142d58b7f1826140c634414b8c62187c98889a6825316c42fd41238c62187c13d8b5881d730040758bf082430d144fc4119991600141e1862f0c3e11b42d594731826267c4b281d9128d02f605e930f0426303a08bc0050816103464641019642301a07bd50119c23472073c6d51815038e1158ae881af429403b91d681a72fb45fb8b73125a302205dcec9123a))))) (q (q (q (ReplayFast.packedGroup 6 0x12602485070aea0292024c0bf006a0054785804900a71094210841b03a101260858dd9006a383c00a8f0b02ca0754024807f26fa4f0c06f8ceb1e1211f490f93450ece3c3c3bf8837039d012601a810b1bb2383c084804d00c63c0c23f80490f02078c8528eec80931da43ed9363271e0b1c0e98cea806b0054785816503aa06546a380491e1211f40298da109d63c3c27781890b2a3bfc052840b0a0e14f401a933719d63c0c026849480a706546a380491e1211f46dc80151e16042c6ec81d5029204144008f03009a106c9be8ceb24364d8a024c1971df606546a380151e1605942b9810b1bb2075407e8425072a2e9c03f8f031dae0aac28782912012229200ac10b1bb2142c0be8e0f032a351c024815d1b4220dc01c877d0f023c243ad876900a600546754053810603849b18475074e110400780a680932a3c1bd817d1c1e042c6ec850b029a01040ea8049026e071424a8bd101be33ac784802f00a505f60858dd90a160724784816382163764084806f0efa1dc40b48a8f17a205f40b141c98a16165c57a413780be042c6ec850b029a012409b87850fde2f4492c85368093065c77d81951a8e042c6ec850b0a5e15cc0ea8da1020a00e478480fd039201fc5d380491dae0aac14888a483c7042c4508dd883b33c0c4ae847903463c420eac8ad1cb5074e78489271dfd073e2758da082fb383c6d0817d0cfa233c78741c99b421004212841f08323c2c77f8f0302a20ed423f850907c61fa43b881c3801e049a085c19b1a8e055c0e2810b1b42064c707819f1e22037c07a80fd19d619f4784847d0b124d9490f8f0f1dfe1d9c27387731e160544918410b8216055c09741bf884e26aa0c4c441089206220ddc49f22ca351c6dc93ba836f02f4a1d41a1830e48cc9cd4189a6de33aa0b1d23b1b4102de2459164813713bc6d0401580f6233c787855902c63bb40ab8dd9023e14bc03980b7002a1434781848b15de13f200ac015013605f40c482e91c1e3bdc8928ec2816f15642978f110b2602dc0524191832214744ca419186a20d5c4b1406980d2260c1c48383132d02b605689708137026c41b40498092444a0c7c00f1389063628380a4831739fc97f8227294d06162bc83368307003c4cd417f8e5a4b920bdc6ab09a202a20bcc55d06a244ac2a741738c8a1bca0b6c6bb21ce160c2658f7a82bf090c1d14015829a041491c40018002005201fc001007d05560008278810f000404341538002201a0a5c00104e904ae00086c8825300044ea4123800250da08ec0010f7d046e0008c728233000459c4117800252fa088c0010c0d03de000849a81d7000491a401180020042071c00111cd035e000953681a7000481d40cf80024efa066c00124ad000e00080028127000404940c980021222063c001053103060009352817b000408d40bb80020bda057c00121fd02b600081108157000431c40a980021a5a051c6431345027ea2194f4800f4bec003409d8d12028c88340978002057c89b407d80024d82035c0011f5d01a61c3838912e5019e1a581f680cb197c31f4035889200d200fc399003d0086059802080c30d4475b405986961f12027c9eb16b1012e20e85be806b03a425a401f847a0f1200ec9c71aed004e20383e8801b085454940058d7a1202000c013003a00340008005078618bc30f9247278611c4222801f134500760098001015a327c00e800d25da035c00685ab0b620a4c456924703ce012a006c00d00b2302453e80350abe013a01ac059006a302202cc01302aa302a027c0011809012e00080050786451404e4035801a148a00ec0011941004e0f880018026000403190a51761004e000806500c601a40068035018200742a5856f001e162c25f8012803b0004007801c806b0034033804d0096012434885ad1266347c58a85cf11fd0076583800d00ce013402485ab0b5a220444b88871116179c0554013808e013455a800d00ce16ac2d68897110e222c43f85e70bd5000600e8001263a004c00e80c10526302c0068b0d05990076030801d0c3e1a143858013001a4c1a00ec001009e00d40308703001a00744569220809f018460587030526013c05685b100b2079403e80752625013e01a80ad0026003498b8523181100d62758001809e21e402785ab006a0184149806b012e038c5bc816d019e0a4c000406b852600342d585b101ea4eac85281eb075e424c0958c4118d2306c5e18be904a205ec063400181c6003400080c680c3004c00680ad0e6e189c006872505de0af46528ca90af2297a01ac04f006a0a4c3818061015a01ac2d888ad03ca027a030c7032946491c00e4035809e004c006862700c2025c01a80c91f1100d601a806b178a2e440bc896b17d5025e849804e80c3004c00686270b5a528c84980d70e4a00d400e82ef057a4a4c29786571952411452f404f815202bc066804f012e030414994a900c20ebc00680bc80c3187c34280610e1502be054804f01764f3405786310d260d145ac8bf6819b0034a57854c818f16ac504800d0b5a25044a8894d0bce432205dc293018102a6605800d015231dc07140a9809e02b402c404f8176302a009c013009e067c8539226809f013c05680130152030205eca7d128231a460d8257171d02a614994a901a60a4c966942080c3059c2a6404f801a003c05680bd001a) (ReplayFast.packedGroup 6 0x168c60888af049e00ac208841518ae319c0c48231185e006c1298b7c805716a42d2800d184207d42d1801700061e7c4058795177200c400e8c5102b2010c02b874f01be032c2f68c6680070074628801705f62da4001401d802e0bfc6278159001a308403e8c5b0b52169c2d285a3081a023c108820d18ce30bc1e487e30fba1e543f381f905222e7c078841d18aa0f9c28481b318c5005e0068c2100fa316c2d485a5188e083c0fa87970eae007400b8c50803b311c0068c21041e16a42d281f50f2e1dc403e8c5b0f3e202c0258c670b6a2ee43c780eb18224f54015802300ae003c093801d020e06a45f140eb8b52168c17481de811f16a42d2800d184207d43cb875700fa316c00bc5a70b462422006c5b50612313c1808c47060e01f462d80571772005c3dc8833001a31440258c67044a108ca718c1105d2211c6178bf502ae03ec03f404b8b4a168c360821d082a17ba006c07d06020c1c00b87e9177200c46238c5b16d216a42d385a50b460f0c20683c90fc61f743e787930ef2003460881cb1fe22f7435880a9220e0314025808118aa01141f387390a12041c63181ab17c5005e5dc8c4718b62da42d385a30ee21e3c3ab800d18223fc435880a9002e242462840178d62311c62d83db09c2170462e81ff18ce1b8c360801680fb2fd42da8bb900ae2da42d485a3029e319c0e48c2f02a21f3c0a38c5109da13740a480eb00fa30440478c47189e0ba40ef8993108d05462da819d1771053e0a785b51772054462881470f9e06763bc819d03262f8a0cec057020e070a0a8cb690b52169427684dd01d6311c10e81f518420c1c054414f8b6a2ee402b87970ee21d5c0a38c5109ce31740c98be3020e4f4a0a4c42103924f5451e822b005607340e78d592695051e2d385a307920f2c5d5840108824ef462b405797ea015c62d8151029a2ee42da8bce80af015c5e781491772051c5b4815280bb53e45f1405780ae01742d485a5032606740cd8be3189e2e7c044814f184207d43b59348829f051c5b48301188e053c0a98bb8844707d461041738ffa05ca0bcc57b0866132c0bc41858abe06120c1c39103063eca10fd42b12bd08168b08ff3202d07560b481d4837b071c4d640d58cce08147be8203056a0fcc06a81bc843742140454187830e48ea003c341000d08669998982842b036475a421389aa0b8c05441d58d5e0752103c4371d2e02aa0b8c55d0ddd022e55f8385131d014ea6c84cf099a10c42a9865d00a6209c3f987f501162cec0ed84828117022c11d823902e106e65208902823b0e6418881b9061a2e14154811c84070514a2341f78afa3efc907908483e7071c4af41f18cbe549a032c2d7069601920afd13322823e3205fc0bf02bd001e05f800683db02fc59541eb817e30fa014c0bf0051023605f808c82b702fc0ad41e7817e19ca0f1c0bf137d076605f8f9883ab02fc182411d817e047208cc0bf0231032e05f80ca83a702fc28a41d1817e10ba0e7c0bf26f9072605f885081c702fc07141c7817e0fb20e2c0bf07a106f605f88e481a302fc06841bb817e12520c4c0bf11b5060e05f88d682fb02fc52d4163817e0efa09cc0bf118504de05f88be821702fc45d40c5817e0b3a016c0bf005901fe03f80bf801e224205cc577203d029e15d894e813728fc0de4099865a0c7a049c4d10d5e1b9c054406d812601b2031c4d10131014e4098871108501368ba84a10171011e1938e7d0bf500562138073090e2cfc22e84910155002e72d80151e22068c0d28d471df6002c76b82ab052200d6007895e8017002c01a80531e15002e02382850016042c6ec80151e22066470781090346351c0268f0b029a143478184191e1236e49bf404d80ee440a023c0151e22068c6a381991c1e075401a8f0b009a081c2e68053084a108420d804680a705940058507021637646228052809b00d478581650016141c0858dd9002a3c440cc8e0f0212068c6a38041188a00ac0e381cb1d8600cc10195211e060134029c54b0182003c6c9404d811210942108f091dfe4e3c1da9134808f3c0c7848eff076a0f9201ac0151e220664707810b1bb204240a682830016141c0858dd90a1a3c0c00a8f110332383c0d181d50ed2011c54781a5006a22ac2c840479a8e11d4245921f1b723c2201ac02b04060fea005c0151e220664707810b1bb204240058f0b00de1e043b481a31a8e00d47848db9034a3bec5278285008e16340a18e610093003c4ec4047802a3c440cc8e0f02163764084800b1e1601bc3be80351e122bd40d18d470f021da40448db9018a12cc23a938f1e061d5c0dd8a8f1dfe3c2c1fb83b3050d00d600a8f110332383c00581631e15002e0858dd9002a3c440cc8e0f0212069477d81a31a8e0754297816500a6002c25880fd00fe2e9c76b82ab052222a44528223027216843b789c7208e050c3c1881f062a0b54466800f11461e543d9832b2476220c176400b802a3c440cc81a300a6383c0d2810b1bb20754784800b009a14649be8fdf19d600d477f84470306359427c90d128de344c4fc8ef6806b14640dd84ef0ece35d46d0400b802a3c440d18f091b72042c6ec81991a8e3c0c0e881d9080a002c04d4015821637640ea80151e16059401a8e0f021201246a3804701de1ad41ca807f1e123c0c210850f1dfe4d6c3ef87850271)) (q (ReplayFast.packedGroup 6 0x32025c5e327a2177a021c83d00170b34005803f92be029c4c840398ab6268a01bc39901a900ce067806c80631bac109402f838e074a015c5470a9201fa00ec68921c1005e3818f6a802b003c00b8daf002a2a2c6f340179cf2007400b8e79002a379c0158e1b005e037c07d80ef01ea002c6ab8cfb00623d0c0a68411006611d423d8f3722ca3ccc01b877d0f021d6c3b480b526820ae452740378056386c0188f43002a379c0a69224806700543b18de6806300ac70d8e79005e03bc07a8cb719f6355c258801709de13ac79983c11e8e49c40c0847508f61d8479b83b326bd00be98d8e78805739e40cc802b1e8e3d242ca8017014900ae73c801709d63d0c0cc80a50b2e3d2200bce7929f2386c01780151bce04240158f33002e3d0c20685071cf22a245e88090805f39e40ae8c6d007d005e73c815d002d00ae27784f500563d247a18f470b26063a015c02b19f63d0c2838e7903de00546f38109010a01bc3c087691cf205740d181a51aae3cc4070887d26920a3476f8ef701f608845d38b95083e3cdc9a38f3e80573d0c015802f0a0e39e400a8de7024a07ba017c4f50122162c577402b8822249c79f4015828a00540738f48803b2f4479f401798da054a00ac19f1cf1004e085946c801b44bc00986b107b600343468501085218a43258e07086e18145db8549003601fca4980ed095251049bd400d803a01cc03d8013001a15bc32586b107b6381c8978fb708ea110457f825d002e008c3028fb1176e524c00a80c9001e01cc0118fb101b21ccc6f0401d8026192c35883db1c0e44bc7db84370036524c99e944104ba4bfc00080230cda3ec49b692fd0f222edc9bd84a7001e257c00e8fb725fe44bc2aa90bc803b003c36b800b1a7e21640da8e0c8037109c25d807e802700342b7864b0d620f6c703912f0026109c25d860500fe057400d86eb06fa27e45fc401b9f6e44bc213864b0d620f6c70384bb00fe005c2aa8aff02ba138c0bd812b002a085200bc4370dd219a40aa40138c961ac41ed8e071f6e524c013807310be3ec2006c64b0d620f6c703912f086e11c483c80f91f62109c011946b0c09000e0018bcf00562ee4082802f18b6006c037877d001a314400b841f0b4a007423a801318aa00c44858b7c803b169c2d48003179e00ac5dc8105003a010439d8771001a314400b841f15de2df40c3808318ba2e7c22c93b8805f00cc0178b9f001a31442bf80168067005c0178b9f006631540018bcf00562ee42d385a508ea124c631850f07d61f7c3c28836805f169c2d48003179e00ac5dc8105003a01040178b7d01061cec3be9326806700bc5be801700622d945fa403180062f3c0158bb9020a007400b804108ea123c5cf80e1010600da017c00d18a2249c00b402b801a31442778c5b17ea00ac5be805d003600740018bcf008216a42d38109010a1cec3be806e80570034628801d002e107c0018bcf008216a42d385a308b639345f1810917ea05742e481bb270e47dc60882090102093c3a0401b8a0e005c0068c510006006c5e7401d802e00346288031006600bc5dc8c1116fa17245fa401b8a16143463180b718a9005e5fa800d18a2005c62d842118ae000c5e7804100ae16a42d3816500562f8c084803916fa00bc04287390ede00745cf80ef00fe006c9188bb8803b000c5e781090039006e2d385a900062f3c0158be3021200e45be802f0082021439d879718ae03a40068c51002e316c210805700ea08243a6801b0826319a01cc017248e316a015c01718b600ac9238b7c8057005c62d800d18a2139c62e8003179e13bc5dc810518ae015c0d08195173d005e5fa8c57001a314400b8bb909ea2fd462b80171772000c5e7802b02120172015cc5718ba16642088003179e0634544401d81ca00346288003179e010402b85a90b4e1cec01b877d08ea11ec09a8c550a0e459200bc00d18a2000c5e780410062041400e8c630056141c286801718aa2e7c8b280e508ea00dc044819917c500de2d485a7126100ae00e8c6300062f3c08280310822003462880410b52169c41b877d0f0a1cec3f780810056166462e937316fa020c0428b9f035e2f8a015c0570a6d00760018039179d005e0068c5100062f3c283850d093e3152006c5a70b46003400b890918b5005e00685a70b460f240158c57084a2fd40b280fd00fe082400e8bb9081e100c00b8c6718aa1e5c0f68ac10f1e311c0758c10805700342d385a31755007600685a70b460074633840f0791007600685a70b460f2421481610b52168c02f840b0806315c62a8189185e2fd400b80fd0f2e01fc560878f18220774127825300b62df2006c00d17e9006e2d485a502c226ac11140178b4a1034205840f0806316c62b8c6718aa059407e81bf158230841058c10801b1f3c3bc8003179e00345dc800f247500363ee877b00062f3c02b92f9020604ca001c00d1842005c0ac801d18a2000c1048211041a319c617817d01f62fd2001c003177200c400e8c51002e0034610804300fa316c02b85a90b4a07d43ca801b045200ac617803718ae10443a780e517ea066c5cf4037883e03fc01b402b802e006c11485a90b4a003461081f50eaa000c5dc8031003a3144021807d18b6015c3a18c57083e237c5fa401b8b5216940068c2103ea1e5c3c7801d18a2005c0ac807d18b6) (ReplayFast.packedGroup 6 0x6600489c504be40c48998003800e000c4d14009873a2762003d423000e04040078052800f0e6400383730031001e0318007047a015401a86510dce1c445b1807102221b5c812943b23620a043fb90a70136056417d80af008d001e02a803d0012019400f85910362533421e800700cd007e02a8065073201c403481a7006a007c11e8651011e0e8416493ff0cb604ec14081e3116607a2034c0650732194401a8711003e00f400486e7038252cc590800f011e0e840428e9f259a01f2032c28500aa00f40048651049e1b9c1b980d90202003c032827104da019c03481ad0546045c086806c80d30dcc032806704da09c40078101007a002406c801f050a093c03482a5038216d4036ca2d03b601d2034c055006a1a9c32886e70245019e02a803d006a1a9c00486510dce1644336812280cb015411e803d0012194437380650b2203dc0d894e080cb0024047803d01b2007c1cc8c48803f006402a819727fd00660078101003e006202ac00f0202188c02a801f80ca014c00489bb011e022c00480a5049e1b9c00f8083000a273a029c05312bd019601e89d880ab023c004803d136e029431189bb0032257c03480552266205c818909504be086200cc0091376029400f8065003225d455f84310ab623c200cc009014a023c00f84cb006a0d2c1c280191342056c002899880cb002400f89bb014a00f401a89a913a6128c0ad89b480c700f4004859102b600d2029c08f001200f44db805280ab26a4032897480a702044ec403d801e00d439690d1006a25b4047800902fe26ec4e289a312fa44cc40b9095093202d201ac00f002f0af402c896c8013093c0078101138a016404780d7014202dc4d6800913ba25fc4d9834b070a54f4307905710da3ea4196860d23a6225444989a519c6014a004c53f002e15bc01e80b701261a54050950f002e035c047800f138a1a2437380550e06019c00494650be62edc04380c1192e2f5c03c807307320b42004c0a101ae003c4e280b701261a54a87805500ce005c381803d05be05147e38101011e1a2432886e7062a02ec192913d17c2441c1db8ff3001202fc01b827f12be00d415b83a91305015605b86e700da015201ec0b7097a15bc00bc0b701261a2432886e70e120d0c29f803d167e030400b403d816e024c34a86890a7e543c16f82dd028a1944373803d03b2023405883b701c500f610287fb00c644f401e40b78b163f1c06b80a10202023c02c800f138a27744bf857900ca07ca050c58d020201643f882bc81170e144be4067925205bc050818500f900de2c080370b210166007899100b24fec00789b1031e15dc0338143001e26ec0c780671f1a2134813843303aa4baa033c067001e25f2033c00f00ce2712025cfb72882012a033c08f06960c6c16b8059001e1a7c03386b70a663e34426884b1f521ec43f5933305e2257ca168a8b0ae641c2033c059001e26eca15925112bd016600780490d6601640a1808f011621bc40c951d0bca019c01b91b912be26b4040c06512f9019e00780490d66023c02c808b10de2064363852f2a3a17940a28143016e179c033897b09a2405c37280810a4d02de0338abe8117050c359897912be06f401b821b2399016635f800f138a012434f80d900b22624045898f016e261c3e691d30ce902de29986b30b0219944af865f254605b443783df22a9022e29988f503ee179c43985e5131a4a5c897867480b3036400789bb001e271402486b30a663e3402c884b1f0e1fac4bc8699239a42144af8381011625dc4d784cb0261022e00789c500921acc7c6884b1f0e25e44af85810116057c19989a0816b4ccc4af40a78e6a0052048c375009e005201ac3870069023e0078990811318f44e54085897a491422880c68107253c06689b08103162c7f9407d9962271203acd4b1a320ba469c406f800615c2036c4430d5605ec29f85f3012e007201bc03704063df4122824905be238202fc5770aea2c6a02ed12f07b6192c8308471084e499a025d2ff0095016e351896c8007000c036856f06fe1e6439b80148007000c2b7837f00de1aac0c1806a800715bc4eb805b13b2017c001805d138a15644a7864506b601d44dd857500fa4794299917e80fb26ec4e286ad136501d611b835b0c8a50ac4af807501ba26ca03ad42b12be4794431945f1361017e02f883500df016c4ec405f80ba27142b785591376132c02f885b101a02e44d8405f93f2017a001c05d00b615bc2ac8943130625dc00189bb29ea40c4432909912e5000e219894312c20db48ce837d10c6000c3bb821e80bb016c9fd89d880b7016c389856f0e66002a02dc9c500de01b402d855900ba250c322902d12ee015c4bd86a122e2071c4dd405d80de01b44e285790ab243347d0834900ba26ea037c06d00b627142ac806f00fa257c15e8645205a15e4359869b1b7a01d4410865702d247e44bb8759137501f64e2865f0af201d44bf807d0ce20d9c81c407d8cbe01d48b88143137901d634d8959254501be4a889431b7a050c4a4406d8ade275a02dc9c50ade016c4a9855900da030c4368fa9254e25b2036c56f00b60e144ca405b938a01842bc805b065215bc2ac89f900ba26ec02f885b1f0e07c44af81c7130d017e900894e80bb1aec2658fbb10b61bdc304860b2051016e2b78559065227e47454057a25a))) (q (q (ReplayFast.packedGroup 6 0x1ba441f8017014d004e00883db225e3edc325807b084e17d4a49800d025e3f240878012802344bc358802f00221074019401384e609a41a28014802344bc7db822b0022181401781e10d6200c400985d502320052017c00b00223edc897822b0aaa4bfc01d80370c0a00f42c8802f194e1ac41dd80a909c6017201ec663000d00de7db912f04560142008c00b0076002c897912d24c61ac40088033802600c60188015801e0052009cfb703c20f6c0f381fb0025009e0138018802300643cc912f225a002c2f280190022282c4ff8a030086027a008d12f225a002c2f280190022009e5398a8d14d2027c2b2896c8023006432280271f6e44bc97f8555225a047c00581d70d621a8c00883150f6e0bd2008c0330dd60044370403380321a8c32286eb0bca04ac01984c9105a21b401e8265006d00f600c8b1b25662cd201bc019006e2cc40908b28806f212480c8b6080671a8c9674027a25a002c89785e5003220fc0138abf14a22abc4f78aa910921a8c0b94027a25a047c005912f0bca3edc0eb8019004e191411b803314e62a3453485a50cb22124219883a8067191408f8fb703ae1a8c16b8ea4804f00644f38a0b13fe280c35182d705e642b4424402589b64ed4016872102ea0d1a005c5d3004a1ba43478fb7225e08ac1ed803700164bfc00b80a7176e04f4013400b804a1ba4005853f0079002e7db80250dd21a3c31a863309a244bc11583db0c961ac428085b5202e1074019812d00fe02cc979800b1ab100ce2da913d025e0c3c2ec816b005a1512012c4d11f6e44bc11583db0c961ac4054888905be459c0858047004a14fc5db912d2272027404380ad0b6a025c03991011fa2052c236862d093a1c7c0db811d0cdd00967db912f04561ac426880a922ce0b7c444810b07b6009428091390b6a01ec80b860507e6175401940259f6e44bc11586b109a202a48b382df1112042c1ed864b0a7a150460f807f038a02cc979802500160112023c4d107b61ac4685811b22c100660078018808b02fc6ac403f808200fc72940438aca253a020c36306d225b2001c00f000500564c88019138a25f400a804127f620d44d889bb00b605e2020c06113b100ce05f8b18803f1ac41ed864d03a213ea00ac96d0066002c00f8014807f409c3a28170807b002c053403b80be0b9c59a40398aba271200fc039003e0d8c4b94003800601ba01cc003032100de0018e5e806b000ca8a403380061cda017c0030e5d00b60018732803f000c4c040198006275a00bc00306f9002e0018378801310cc8ce886310b655543bb40078d62012a002c003001e25b41bc8e550029000e0078003000e253a001c00312da016400289bb0b1a0af4357853f0e5a05dc026400593b2023c003800906ea4b344b689c500720012004c0d7000626ea002c5bb12f9000e047801700060e0428380070012001400c800b005a403c2c88eb5000e002c14289c50faa528c8528d0f01fa52dc0778f731ada24bc3b24019803200160028003003e00b604589d8803f0014001801f12be0e1c4ec401f8012045400285070012403c2c8801f002e000c1c082db025247e484387ff1f9200b494983e1136100b66db8a8b1d2a064c6f7401f800a1cd200bc5751389002628380170012000c4e283810e6a001c2ff8fef003e1a9c01f82cd136e1b9c4b680c106ea013c0168a43005e00cc01d80d102ce089c3674033827e25b400385ff1fde00fc16683810dce164401b818b280e04dc555911f05f617a2017c007259a422a016c0070e6a17fc7f7801f009e0dd437380c10d4e00fc16683532a1602f40169283049202540178591006e19b49fc803307f60884a0887f8805f001c166802f0d9e2ff436c803a803f001c16686e705b63e84094824723f21c04381801f06160c4c36c9547035627ca00fc29f0402058c0554017800a0026001838100121c9c003801721a2422a00bc007059a141c00b80030012007c1c080db095218dc9fc8007040207ac0a08090803f26dc00b801f000e0b341c0849700820fc401a803d035647e40484041807e001c166858107f500fe00393e4807b005c00382cd0b0221ac2ff8fef0dce07f41888a4305a653dc14a807701560fec327835313463e8438383c0806b001c2ff8fef059a08b4169807707f60ef401a8a4306a604a48404035800e06ac17d91d90121007e00385ff1fde3ad200bc9b7000e16445fe8f7321a201f2004c007059a141c33586670cda4f94152859117fa0ff44ad89b0800700f400180058e5a005a001c9c5000600d44d14003811e27142ba89d90d761c6443a8749259a0d241d6800713b2271400292cd0692132c12f8441011e1aec01e85750e32000c446894f0a6214d443a874910da3ea4401801f0012141c01f82c1057e1d3c3de864f0e6a1afc4e286e7075601042c88f571d021664547811314f1010621b866d0d7202ac4be8233013100164ec86bb007a27142ba871910ea1d24265825f1006007c3a384410e6a023c0048507000e14441ef894f259a22341a48513008200fc16082bf0b4210148518475000a16449498f550daa45a2020c7d90e3100f686889a30032271401ad1332062097c4ec4019800e010a004c08f000e253c0048713138a097c818913313460064327870f06921aec2be871910ea1d241cc871712bd007e02280410a2d) (ReplayFast.packedGroup 3 0x307c0158013267a4bf4704800f00120062009c01908d614840798e09001e00264a789b1007200244af400d80020032003c0010016001c315800d80060172000c013086e3edc897822b002e00343328000802f002c00980111f6e44bc115801b00f61814332801680373edc0f0912f04560f6c3259379003600a40589492802700447db912f04560f6c325912d07ae015c0f080130a92007410b84fd00521a341218207002a00940398138802701fc00d80b329250046008801300ae3edc897822b004200ac00f84e3005f1ac40358014802700448978fb70456004c3028665086e000400bc0d30029000600c80010dd6)) (q (ReplayFast.packedGroup 2 0x642ae8adb1376010401f85570e960e1c8429293146a160458d4007803202244b689bb138a000e4d886a3113e0062000c64b1f6e44bc1ed80010006078401784d5018a042c058846d084e1314079801502ea4e92001d12f0bca002c0008007001a009c01d862b1f6e08ac0f2802300220f6c358800309fa) (q (ReplayFast.packedGroup 1 0x40a1802d00090006052800927f6003c000801912da000c4dd400180124fec00c80070002028a004c049014a006400492db0d460402004c0a50372) (ReplayFast.packedGroup 0 0x10006163441a80348007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31351 : (runProg 6 (evenMask 217) (s31351,get4 s31351 0) p31351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h45 h56 h64 h78 h79 h90 h91 h96 h106 h109 h112 h120 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s31351 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z954 91),(R Z5158 u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1818,(R Z6326 u16 16),Z1818,Z1818⟩,⟨(R Z2715 u120 120),(R Z7304 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z175,(R Z4016 u78 78),Z175,Z175⟩,⟨Z1127,(R (R Z5401 u90 90) u112 112),Z1127,Z1127⟩,⟨Z1998,(R Z6626 u64 64),Z1998,Z1998⟩,⟨(R u57 Z2928 57),(R Z7458 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z384,(R (R Z4606 u56 56) u120 120),Z384,Z384⟩,⟨(R u91 Z1375 91),(R Z5673 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2186 106),Z6860,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3199,Z7670,Z3199,Z3199⟩⟩,⟨⟨Z661,(R Z4824 u78 78),Z661,Z661⟩,⟨Z1553,Z5994,Z1553,Z1553⟩,⟨(R u45 Z2412 45),(R Z7071 u16 16),(R u45 Z2412 45),(R u45 Z2412 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5243 u56 56) u96 96) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z6409,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R Z7376 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z4186,Z228,Z228⟩,⟨Z1163,(R Z5519 u96 96),Z1163,Z1163⟩,⟨Z2022,(R Z6698 u64 64),Z2022,Z2022⟩,⟨(R u57 Z2951 57),(R Z7477 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z446,(R (R Z4693 u56 56) u120 120),Z446,Z446⟩,⟨(R Z1419 u27 27),Z5724,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2230,(R Z6916 u64 64),Z2230,Z2230⟩,⟨Z3246,Z7719,Z3246,Z3246⟩⟩,⟨⟨(R u79 Z739 79),(R Z4844 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1607,Z6070,Z1607,Z1607⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7117 u64 64),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3823,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5307 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z6486,Z1924,Z1924⟩,⟨(R u53 Z2760 53),(R Z7411 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z291,(R Z4308 u90 90),Z291,Z291⟩,⟨Z1196,(R (R Z5581 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z2079 u120 120),(R Z6749 u16 16),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3072,Z7510,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4752 u78 78) u90 90),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1496,(R (R Z5812 u56 56) u120 120),Z1496,Z1496⟩,⟨(R u106 Z2272 106),Z6972,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3325,Z7759,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4883 u78 78) u112 112),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1706,Z6158,Z1706,Z1706⟩,⟨Z2602,(R Z7169 u64 64),Z2602,Z2602⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1102,(R Z5358 u90 90),Z1102,Z1102⟩,⟨Z1967,Z6556,Z1967,Z1967⟩,⟨(R u53 Z2822 53),(R Z7438 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4506,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5634 u56 56) u96 96) u112 112) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2167 106),Z6803,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3101 u123 123),Z7601,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4785 u78 78) u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1512,(R (R Z5865 u56 56) u120 120),Z1512,Z1512⟩,⟨(R u45 Z2356 45),Z7010,(R u45 Z2356 45),(R u45 Z2356 45)⟩,⟨Z3380,(R Z7807 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z897,(R Z5074 u90 90),Z897,Z897⟩,⟨Z1782,Z6246,Z1782,Z1782⟩,⟨(R Z2663 u123 123),Z7251,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R (R Z5179 u56 56) u120 120),Z970,Z970⟩,⟨(R u4 Z1828 4),(R Z6342 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),Z7323,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4030 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,(R Z5405 u90 90),Z1134,Z1134⟩,⟨Z2007,Z6642,Z2007,Z2007⟩,⟨(R u121 Z2934 121),(R Z7463 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4650 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),(R Z5692 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2194,(R Z6873 u64 64),Z2194,Z2194⟩,⟨Z3205,(R Z7677 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z671,(R (R Z4829 u78 78) u96 96),Z671,Z671⟩,⟨Z1568,Z6010,Z1568,Z1568⟩,⟨Z2444,(R Z7076 u16 16),Z2444,Z2444⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z5261 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z6434,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),Z7392,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z251,(R Z4228 u112 112),Z251,Z251⟩,⟨Z1174,(R (R Z5538 u56 56) u120 120),Z1174,Z1174⟩,⟨Z2026,(R Z6710 u64 64),Z2026,Z2026⟩,⟨(R u121 Z2974 121),(R Z7481 u16 16),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4698,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1447,(R (R Z5743 u56 56) u120 120),Z1447,Z1447⟩,⟨(R Z2239 u123 123),(R Z6933 u16 16),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3260 u123 123),Z7727,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4848 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1628 u64 64),Z6086,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7131,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5328 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1939,Z6494,Z1939,Z1939⟩,⟨(R u117 Z2784 117),(R Z7421 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4406 u56 56) u120 120),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1209,(R (R Z5591 u96 96) u112 112),Z1209,Z1209⟩,⟨Z2083,Z6776,Z2083,Z2083⟩,⟨Z3089,Z7528,Z3089,Z3089⟩⟩,⟨⟨(R u4 Z548 4),(R Z4759 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,(R (R (R Z5843 u56 56) u112 112) u120 120),Z1500,Z1500⟩,⟨(R u106 Z2284 106),Z6982,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3339,(R Z7767 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4888 u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),Z6178,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2610,(R Z7191 u16 16),Z2610,Z2610⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,(R (R (R Z5369 u56 56) u90 90) u120 120),Z1108,Z1108⟩,⟨Z1971,Z6562,Z1971,Z1971⟩,⟨(R u117 Z2846 117),(R (R Z7443 u16 16) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4528 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R Z5642 u96 96),Z1302,Z1302⟩,⟨(R u106 Z2174 106),Z6826,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7633,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z599,(R (R Z4793 u78 78) u90 90),Z599,Z599⟩,⟨Z1516,Z5914,Z1516,Z1516⟩,⟨Z2363,(R Z7030 u64 64),Z2363,Z2363⟩,⟨Z3386,(R Z7822 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R Z914 u90 90),(R Z5086 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1790,Z6286,Z1790,Z1790⟩,⟨Z2670,Z7259,Z2670,Z2670⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R (R Z5189 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z6361,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),Z7343,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4036 u56 56) u78 78) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R Z5410 u90 90),Z1146,Z1146⟩,⟨Z2011,Z6662,Z2011,Z2011⟩,⟨(R u121 Z2942 121),(R Z7469 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4660 u56 56) u112 112) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5704 u56 56) u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2210,(R Z6886 u16 16),Z2210,Z2210⟩,⟨Z3209,(R Z7686 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z678 u16 16),(R (R (R (R Z4834 u56 56) u78 78) u96 96) u120 120),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u91 Z1592 91),(R Z6026 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2448 u109 109) u112 112),(R (R Z7081 u16 16) u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3789,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5278 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6454,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2748 117),(R Z7400 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z264,(R Z4270 u90 90),Z264,Z264⟩,⟨Z1179,Z5556,Z1179,Z1179⟩,⟨Z2030,Z6722,Z2030,Z2030⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7485 u16 16) u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z493,(R (R Z4710 u56 56) u120 120),Z493,Z493⟩,⟨(R Z1471 u61 61),(R (R Z5749 u56 56) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2247,(R Z6937 u16 16),Z2247,Z2247⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7740 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4855 u56 56) u78 78) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6100 u64 64),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7139,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1087,(R (R (R Z5336 u56 56) u90 90) u120 120),Z1087,Z1087⟩,⟨Z1952,Z6537,Z1952,Z1952⟩,⟨(R u117 Z2788 117),(R Z7425 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4450 u96 96),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5601 u96 96) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6783 u16 16),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3093,Z7567,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z561 4),(R Z4765 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1504,(R Z5852 u112 112),Z1504,Z1504⟩,⟨(R (R u45 Z2318 45) u61 61),Z6996,(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,⟨Z3353,Z7784,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z849 65),(R Z4895 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z6202,Z1744,Z1744⟩,⟨Z2634,(R (R Z7201 u16 16) u64 64),Z2634,Z2634⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1116,(R Z5385 u90 90),Z1116,Z1116⟩,⟨Z1975,Z6586,Z1975,Z1975⟩,⟨(R u57 Z2914 57),(R Z7448 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4542,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,(R (R (R Z5648 u56 56) u96 96) u120 120),Z1311,Z1311⟩,⟨(R u106 Z2178 106),(R Z6838 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7644,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4797 u78 78) u90 90),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1520,Z5966,Z1520,Z1520⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z7038 u16 16),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3413,(R Z7839 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z938 u27 27),Z5113,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1803,(R Z6302 u16 16),Z1803,Z1803⟩,⟨(R Z2691 u56 56),(R Z7282 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R Z5206 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z6390,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z7358,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4154,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1158,(R Z5415 u90 90),Z1158,Z1158⟩,⟨Z2016,Z6682,Z2016,Z2016⟩,⟨Z2946,(R (R Z7473 u16 16) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4679 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1406,Z5720,Z1406,Z1406⟩,⟨Z2220,Z6898,Z2220,Z2220⟩,⟨(R (R Z3234 u61 61) u64 64),Z7692,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4838 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z6042 u16 16),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2465,(R Z7106 u64 64),Z2465,Z2465⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3801,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z5294 u56 56) u112 112) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1903 117),Z6470,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R Z7407 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z277,(R (R (R Z4298 u56 56) u90 90) u120 120),Z277,Z277⟩,⟨Z1183,(R Z5570 u112 112),Z1183,Z1183⟩,⟨(R Z2056 u56 56),(R Z6733 u16 16),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3010 57),Z7501,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4718 u56 56) u120 120),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1479,Z5802,Z1479,Z1479⟩,⟨(R Z2266 u42 42),Z6956,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3317,Z7755,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R Z4871 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1692 65),Z6129,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z7159,Z2581,Z2581⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1097,(R (R (R (R Z5348 u56 56) u90 90) u96 96) u120 120),Z1097,Z1097⟩,⟨Z1961,Z6546,Z1961,Z1961⟩,⟨(R u53 Z2818 53),(R Z7431 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z323,Z4478,Z323,Z323⟩,⟨(R u57 Z1244 57),(R (R Z5618 u96 96) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2125 121),(R Z6791 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3097,Z7586,Z3097,Z3097⟩⟩,⟨⟨(R u68 Z580 68),(R Z4775 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1508,(R (R Z5858 u56 56) u120 120),Z1508,Z1508⟩,⟨Z2348,Z7003,Z2348,Z2348⟩,⟨Z3372,(R Z7793 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z882,(R (R (R Z4900 u56 56) u78 78) u120 120),Z882,Z882⟩,⟨(R u106 Z1752 106),Z6218,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2649,(R Z7237 u64 64),Z2649,Z2649⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3987 u78 78) u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R Z5389 u90 90),Z1123,Z1123⟩,⟨Z1982,Z6610,Z1982,Z1982⟩,⟨(R u57 Z2921 57),(R (R Z7452 u16 16) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4594 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1369 91),(R Z5656 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2182 106),Z6845,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3183 u61 61),Z7656,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z657,(R (R Z4819 u78 78) u112 112),Z657,Z657⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5982,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u45 Z2404 45),Z7065,(R u45 Z2404 45),(R u45 Z2404 45)⟩,⟨Z3420,(R Z7852 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R Z943 u27 27),(R Z5125 u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1814,(R Z6312 u16 16),Z1814,Z1814⟩,⟨Z2706,(R Z7296 u16 16),Z2706,Z2706⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z958 91),(R (R Z5161 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1822 4),(R Z6330 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,(R Z7305 u16 16),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4022 u78 78) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R (R Z5402 u90 90) u112 112),Z1128,Z1128⟩,⟨Z2001,Z6630,Z2001,Z2001⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7460 u16 16) u64 64),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z387,Z4610,Z387,Z387⟩,⟨(R u91 Z1378 91),(R (R Z5676 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2187 106),(R Z6862 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3200,(R Z7672 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z662,(R Z4825 u78 78),Z662,Z662⟩,⟨Z1555,Z5998,Z1555,Z1555⟩,⟨(R u45 Z2413 45),(R Z7072 u16 16),(R u45 Z2413 45),(R u45 Z2413 45)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5251 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z6418,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),Z7384,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z248,(R Z4192 u90 90),Z248,Z248⟩,⟨Z1164,(R (R Z5528 u56 56) u120 120),Z1164,Z1164⟩,⟨Z2023,Z6702,Z2023,Z2023⟩,⟨(R u57 Z2953 57),(R (R Z7478 u16 16) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z452,(R (R Z4694 u56 56) u120 120),Z452,Z452⟩,⟨(R u91 Z1429 91),(R (R (R Z5734 u56 56) u112 112) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2233,Z6919,Z2233,Z2233⟩,⟨Z3247,Z7720,Z3247,Z3247⟩⟩,⟨⟨(R u79 Z740 79),(R (R (R Z4845 u56 56) u78 78) u120 120),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1608,Z6074,Z1608,Z1608⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7118,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3830,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5308 u56 56) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1931,(R Z6490 u64 64),Z1931,Z1931⟩,⟨(R u53 Z2761 53),(R Z7413 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4310 u90 90),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1203,(R (R Z5582 u56 56) u120 120),Z1203,Z1203⟩,⟨(R (R Z2080 u112 112) u120 120),Z6754,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3073 u64 64),(R Z7511 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4754 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1497,(R (R Z5813 u56 56) u120 120),Z1497,Z1497⟩,⟨Z2276,Z6976,Z2276,Z2276⟩,⟨Z3327,(R Z7762 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4884 u78 78) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨Z2607,(R Z7171 u64 64),Z2607,Z2607⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,(R (R (R Z5359 u56 56) u90 90) u120 120),Z1104,Z1104⟩,⟨Z1968,Z6557,Z1968,Z1968⟩,⟨(R u117 Z2843 117),(R Z7439 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4518,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R (R Z5636 u96 96) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2169 106),Z6809,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3102 u123 123),(R Z7604 u64 64),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4786 u78 78) u90 90) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1513,(R (R Z5869 u56 56) u120 120),Z1513,Z1513⟩,⟨(R u45 Z2357 45),(R Z7015 u64 64),(R u45 Z2357 45),(R u45 Z2357 45)⟩,⟨Z3382,Z7812,Z3382,Z3382⟩⟩,⟨⟨Z903,(R (R Z5075 u90 90) u96 96),Z903,Z903⟩,⟨Z1787,Z6253,Z1787,Z1787⟩,⟨(R Z2665 u123 123),Z7253,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R Z5183 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R (R Z6346 u16 16) u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z7333,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4032 u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1135,(R Z5407 u90 90),Z1135,Z1135⟩,⟨Z2008,Z6646,Z2008,Z2008⟩,⟨(R u121 Z2939 121),(R Z7466 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4654 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5698 u56 56) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2196,Z6878,Z2196,Z2196⟩,⟨Z3206,(R Z7681 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z672,(R (R (R Z4831 u78 78) u96 96) u112 112),Z672,Z672⟩,⟨(R (R Z1579 u15 15) u27 27),Z6014,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u79 Z2445 79),(R Z7078 u16 16),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R (R Z5264 u56 56) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1865,Z6442,Z1865,Z1865⟩,⟨(R u117 Z2744 117),(R Z7394 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z253,(R (R Z4238 u56 56) u120 120),Z253,Z253⟩,⟨Z1176,(R Z5552 u112 112),Z1176,Z1176⟩,⟨Z2027,(R Z6716 u16 16),Z2027,Z2027⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7482 u16 16) u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4702,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1450,Z5745,Z1450,Z1450⟩,⟨(R Z2240 u123 123),(R Z6934 u16 16),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3263 u123 123),(R Z7731 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4850 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6090,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7133,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3858,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5329 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1942,Z6502,Z1942,Z1942⟩,⟨(R u117 Z2785 117),(R (R Z7422 u16 16) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4407 u56 56) u120 120),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1211,(R Z5592 u96 96),Z1211,Z1211⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z6779 u16 16),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z3090,(R Z7530 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4761 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1501,(R (R (R Z5847 u56 56) u112 112) u120 120),Z1501,Z1501⟩,⟨(R Z2293 u112 112),Z6989,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3341,Z7778,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4890 u56 56) u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1737 u42 42),Z6182,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2611,(R Z7192 u16 16),Z2611,Z2611⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1110,(R Z5371 u90 90),Z1110,Z1110⟩,⟨Z1972,(R Z6566 u64 64),Z1972,Z1972⟩,⟨(R u117 Z2847 117),(R Z7444 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4534,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,(R (R (R Z5643 u56 56) u96 96) u120 120),Z1305,Z1305⟩,⟨(R u106 Z2175 106),(R Z6828 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7641,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u45 Z606 45),(R (R Z4794 u78 78) u90 90),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1517,Z5954,Z1517,Z1517⟩,⟨Z2364,(R Z7033 u64 64),Z2364,Z2364⟩,⟨Z3388,(R Z7831 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R Z915 u90 90),(R Z5102 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1791,(R Z6290 u64 64),Z1791,Z1791⟩,⟨Z2675,(R Z7264 u64 64),Z2675,Z2675⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z5194 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z6362,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R Z7352 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4037 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1153,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1153,Z1153⟩,⟨Z2012,Z6666,Z2012,Z2012⟩,⟨(R u121 Z2943 121),(R Z7470 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4670 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5705,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2212,Z6888,Z2212,Z2212⟩,⟨Z3211,Z7688,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4835 u78 78) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u79 Z1593 79),Z6030,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2455,Z7083,Z2455,Z2455⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3794,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z5280,Z1023,Z1023⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6462,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2749 117),(R Z7401 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z270,(R Z4278 u90 90),Z270,Z270⟩,⟨Z1180,(R Z5566 u112 112),Z1180,Z1180⟩,⟨Z2032,Z6725,Z2032,Z2032⟩,⟨(R u57 Z3000 57),(R Z7486 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4711 u56 56) u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1472 u61 61),(R Z5797 u112 112),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2248,(R Z6939 u16 16),Z2248,Z2248⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7747 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4856 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,(R Z6110 u16 16),Z1659,Z1659⟩,⟨Z2560,Z7142,Z2560,Z2560⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3862,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1088,(R Z5338 u90 90),Z1088,Z1088⟩,⟨Z1954,Z6538,Z1954,Z1954⟩,⟨(R u117 Z2789 117),(R Z7428 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z316 79),(R (R (R Z4454 u56 56) u96 96) u120 120),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5604 u56 56) u96 96) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6787 u16 16),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3094,Z7574,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z566 4),(R Z4766 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1505,(R (R Z5853 u56 56) u120 120),Z1505,Z1505⟩,⟨(R (R u45 Z2319 45) u61 61),Z6997,(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,⟨Z3355,(R Z7786 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),(R Z4897 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1746 106),Z6206,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,(R Z7214 u64 64),Z2639,Z2639⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1119,(R (R (R Z5386 u56 56) u90 90) u120 120),Z1119,Z1119⟩,⟨Z1976,Z6590,Z1976,Z1976⟩,⟨(R u57 Z2916 57),(R Z7449 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4546,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1313,(R (R (R Z5649 u56 56) u96 96) u120 120),Z1313,Z1313⟩,⟨(R u106 Z2179 106),Z6839,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7646,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4813 u78 78) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1535,(R Z5970 u16 16),Z1535,Z1535⟩,⟨Z2401,Z7043,Z2401,Z2401⟩,⟨Z3415,(R Z7841 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z940,(R (R Z5120 u96 96) u112 112),Z940,Z940⟩,⟨Z1805,(R Z6306 u16 16),Z1805,Z1805⟩,⟨Z2694,(R Z7289 u64 64),Z2694,Z2694⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z5226,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6394,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7361 u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4162 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1160,(R Z5510 u96 96),Z1160,Z1160⟩,⟨Z2018,(R Z6686 u64 64),Z2018,Z2018⟩,⟨(R u57 Z2947 57),(R Z7474 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4682,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1407,(R (R Z5721 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2222,(R Z6900 u64 64),Z2222,Z2222⟩,⟨(R (R Z3235 u61 61) u64 64),Z7693,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4840 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u91 Z1597 91),Z6050,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2475 u64 64),Z7107,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3803,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5297 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),Z6474,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R Z7408 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R Z279 u78 78),(R Z4302 u90 90),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1184,(R Z5571 u112 112),Z1184,Z1184⟩,⟨Z2060,Z6738,Z2060,Z2060⟩,⟨(R u57 Z3011 57),Z7502,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4720 u56 56) u120 120),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1481,(R (R Z5807 u56 56) u120 120),Z1481,Z1481⟩,⟨(R Z2268 u42 42),(R Z6958 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3319,Z7756,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4872 u56 56) u78 78) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u65 Z1698 65),Z6130,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z7160,Z2582,Z2582⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,(R (R Z5350 u90 90) u96 96),Z1098,Z1098⟩,⟨Z1963,Z6549,Z1963,Z1963⟩,⟨(R u53 Z2819 53),(R (R Z7433 u16 16) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4486 u112 112),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5621 u56 56) u96 96) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2163 106),(R (R Z6792 u16 16) u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3098,Z7592,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4777 u78 78) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1509,(R (R Z5859 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u45 Z2350 45),Z7005,(R u45 Z2350 45),(R u45 Z2350 45)⟩,⟨Z3373,(R Z7795 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z885,(R Z4901 u78 78),Z885,Z885⟩,⟨(R u106 Z1755 106),Z6222,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,Z7238,Z2658,Z2658⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3988 u78 78) u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R (R Z5397 u90 90) u112 112),Z1124,Z1124⟩,⟨Z1984,Z6614,Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R Z7455 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4596 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1370 91),(R (R Z5659 u56 56) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2183 106),(R Z6847 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3196,(R Z7659 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z658,(R Z4820 u78 78),Z658,Z658⟩,⟨(R (R Z1550 u78 78) u96 96),Z5986,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2406,(R Z7068 u16 16),Z2406,Z2406⟩,Z3422⟩,⟨⟨(R u91 Z945 91),(R (R Z5134 u56 56) u120 120),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1815,(R Z6314 u16 16),Z1815,Z1815⟩,⟨Z2707,(R Z7297 u16 16),Z2707,Z2707⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z961 91),(R (R (R Z5174 u56 56) u112 112) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1825 4),(R Z6334 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2717 u120 120),(R (R Z7306 u16 16) u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4024 u78 78) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R Z5403 u90 90),Z1129,Z1129⟩,⟨Z2003,Z6634,Z2003,Z2003⟩,⟨(R u121 Z2932 121),(R Z7461 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4618,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),(R (R (R Z5689 u56 56) u112 112) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2188 106),Z6870,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3203,Z7674,Z3203,Z3203⟩⟩,⟨⟨Z669,(R (R Z4826 u78 78) u96 96),Z669,Z669⟩,⟨Z1557,Z6002,Z1557,Z1557⟩,⟨(R u45 Z2415 45),(R Z7073 u16 16),(R u45 Z2415 45),(R u45 Z2415 45)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R Z5254 u56 56) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z6422,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z7385,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z249,Z4220,Z249,Z249⟩,⟨Z1165,Z5531,Z1165,Z1165⟩,⟨Z2024,(R Z6706 u64 64),Z2024,Z2024⟩,⟨(R u57 Z2955 57),(R Z7479 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z461,(R (R Z4695 u56 56) u120 120),Z461,Z461⟩,⟨(R u91 Z1430 91),(R Z5737 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2236 u123 123),Z6923,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3258 u123 123),(R Z7722 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4846 u78 78),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1611,Z6077,Z1611,Z1611⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7127 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5309 u56 56) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1935,(R Z6492 u64 64),Z1935,Z1935⟩,⟨(R u53 Z2762 53),(R Z7414 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4388,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1205 u56 56),(R (R Z5583 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6764 u16 16),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3074 u64 64),Z7512,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4755 u78 78) u96 96),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1498,(R Z5838 u112 112),Z1498,Z1498⟩,⟨Z2278,Z6978,Z2278,Z2278⟩,⟨Z3331,Z7763,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R (R Z4885 u56 56) u78 78) u112 112) u120 120),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1734 u42 42),(R Z6166 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2608,(R Z7172 u64 64),Z2608,Z2608⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,(R Z5361 u90 90),Z1105,Z1105⟩,⟨Z1969,Z6558,Z1969,Z1969⟩,⟨(R u117 Z2844 117),(R Z7440 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4520,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,(R (R Z5637 u96 96) u112 112),Z1299,Z1299⟩,⟨(R u106 Z2171 106),Z6819,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3103 u123 123),(R Z7611 u64 64),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4787 u78 78) u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1514,(R (R Z5870 u56 56) u120 120),Z1514,Z1514⟩,⟨(R u45 Z2358 45),(R Z7021 u64 64),(R u45 Z2358 45),(R u45 Z2358 45)⟩,⟨Z3384,(R Z7814 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5081 u90 90) u112 112),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1788,Z6254,Z1788,Z1788⟩,⟨Z2666,Z7254,Z2666,Z2666⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z5187 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z6354,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z7339,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4033 u56 56) u78 78) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R (R (R Z5408 u56 56) u90 90) u120 120),Z1137,Z1137⟩,⟨Z2009,Z6654,Z2009,Z2009⟩,⟨(R u121 Z2940 121),(R (R Z7467 u16 16) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4656 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5702 u56 56) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2198,(R Z6880 u64 64),Z2198,Z2198⟩,⟨Z3207,Z7682,Z3207,Z3207⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4832 u78 78) u96 96),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u91 Z1590 91),Z6018,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u79 Z2446 79),(R Z7079 u16 16),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z5266,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z6450,Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R Z7396 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z254,Z4243,Z254,Z254⟩,⟨Z1177,Z5553,Z1177,Z1177⟩,⟨Z2028,Z6718,Z2028,Z2028⟩,⟨(R u121 Z2977 121),(R Z7483 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4704,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1469 u61 61),(R (R Z5747 u56 56) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2241 u123 123),(R Z6935 u16 16),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3291,Z7735,Z3291,Z3291⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4852 u78 78) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6094,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7134,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3859,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5331 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1948,(R Z6530 u64 64),Z1948,Z1948⟩,⟨(R u117 Z2786 117),(R Z7423 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z309 79),(R (R Z4408 u56 56) u120 120),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5593 u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z6781 u16 16),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z3091,(R Z7565 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u4 Z555 4),(R Z4763 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1502,(R (R (R Z5848 u56 56) u112 112) u120 120),Z1502,Z1502⟩,⟨(R u45 Z2299 45),(R Z6991 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,Z7779,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),(R Z4892 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u42 42),Z6186,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2613,(R Z7195 u16 16),Z2613,Z2613⟩,Z3611⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,(R Z5372 u90 90),Z1113,Z1113⟩,⟨Z1973,(R Z6568 u64 64),Z1973,Z1973⟩,⟨(R u117 Z2848 117),(R Z7445 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4538 u56 56) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1309,(R Z5646 u96 96),Z1309,Z1309⟩,⟨(R u106 Z2176 106),Z6829,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3158,(R Z7642 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u45 Z608 45),(R (R (R (R Z4795 u56 56) u78 78) u90 90) u120 120),(R u45 Z608 45),(R u45 Z608 45)⟩,⟨Z1518,Z5958,Z1518,Z1518⟩,⟨Z2368,(R Z7035 u64 64),Z2368,Z2368⟩,⟨Z3390,(R Z7832 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z916 u90 90),Z5106,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1796,(R Z6294 u16 16),Z1796,Z1796⟩,⟨(R Z2689 u56 56),(R Z7271 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z5199 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z6370,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),Z7353,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4039 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1156,(R (R (R Z5413 u56 56) u90 90) u120 120),Z1156,Z1156⟩,⟨Z2013,(R Z6670 u64 64),Z2013,Z2013⟩,⟨(R u121 Z2944 121),(R Z7471 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4676,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R Z5718 u112 112),Z1394,Z1394⟩,⟨Z2214,Z6892,Z2214,Z2214⟩,⟨(R (R Z3232 u61 61) u64 64),Z7689,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4836 u78 78) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1594,Z6034,Z1594,Z1594⟩,⟨Z2456,Z7085,Z2456,Z2456⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3799,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5281 u56 56) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6466,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2750 117),(R Z7402 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4286 u90 90) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1181,(R Z5567 u112 112),Z1181,Z1181⟩,⟨Z2052,Z6727,Z2052,Z2052⟩,⟨(R u57 Z3001 57),(R (R Z7487 u16 16) u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4712 u56 56) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1476,(R (R (R Z5798 u56 56) u112 112) u120 120),Z1476,Z1476⟩,⟨Z2249,(R Z6940 u16 16),Z2249,Z2249⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7748,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4858 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u1 Z1663 1),Z6114,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2575,(R Z7144 u64 64),Z2575,Z2575⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3863,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1090,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1090,Z1090⟩,⟨Z1957,Z6541,Z1957,Z1957⟩,⟨Z2806,(R Z7429 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z321 79),(R (R (R Z4456 u56 56) u96 96) u120 120),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1235,(R Z5606 u96 96),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6789 u16 16),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3095,Z7576,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z574 68),(R Z4772 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1506,Z5855,Z1506,Z1506⟩,⟨(R (R u45 Z2320 45) u61 61),Z6998,(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,⟨Z3357,Z7788,Z3357,Z3357⟩⟩,⟨⟨Z859,(R (R (R Z4898 u56 56) u78 78) u120 120),Z859,Z859⟩,⟨(R u106 Z1749 106),Z6210,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2645,(R Z7226 u64 64),Z2645,Z2645⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1121,(R Z5387 u90 90),Z1121,Z1121⟩,⟨Z1977,Z6602,Z1977,Z1977⟩,⟨(R u57 Z2917 57),(R Z7450 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4550,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1314,(R Z5651 u96 96),Z1314,Z1314⟩,⟨(R u106 Z2180 106),Z6842,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7649,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4814 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5974,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u45 Z2402 45),(R Z7052 u64 64),(R u45 Z2402 45),(R u45 Z2402 45)⟩,⟨Z3417,(R Z7842 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z941 u27 27),(R Z5122 u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1808,(R Z6309 u16 16),Z1808,Z1808⟩,⟨Z2695,(R Z7291 u64 64),Z2695,Z2695⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R Z5231 u56 56) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z6398 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z7367,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4174 u56 56) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1161,(R (R Z5514 u96 96) u112 112),Z1161,Z1161⟩,⟨Z2020,Z6690,Z2020,Z2020⟩,⟨(R u57 Z2948 57),(R Z7475 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z436,Z4683,Z436,Z436⟩,⟨(R Z1415 u27 27),Z5722,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2224,(R Z6902 u16 16),Z2224,Z2224⟩,⟨(R Z3237 u61 61),Z7694,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4842 u78 78) u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z6054,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R (R Z2477 u16 16) u64 64),Z7108,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3806,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5303 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z6478,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),(R Z7409 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4303 u90 90),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1187,(R (R Z5573 u56 56) u120 120),Z1187,Z1187⟩,⟨(R (R Z2077 u112 112) u120 120),Z6740,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z7504,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4722,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1490,Z5809,Z1490,Z1490⟩,⟨(R u106 Z2270 106),Z6967,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3322,Z7757,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z754 79),(R Z4873 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1700 65),Z6138,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R Z7162 u64 64),Z2585,Z2585⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3874,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1100,(R (R Z5351 u90 90) u96 96),Z1100,Z1100⟩,⟨Z1964,Z6553,Z1964,Z1964⟩,⟨(R u53 Z2820 53),(R Z7434 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,Z4494,Z330,Z330⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5632 u96 96) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2164 106),Z6794,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3099 u123 123),Z7594,(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4779 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1510,(R (R Z5863 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u45 Z2351 45),Z7006,(R u45 Z2351 45),(R u45 Z2351 45)⟩,⟨Z3375,(R Z7796 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z887,(R Z4902 u78 78),Z887,Z887⟩,⟨Z1761,Z6226,Z1761,Z1761⟩,⟨(R Z2660 u123 123),(R Z7247 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3998 u78 78) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R (R Z5398 u90 90) u112 112),Z1125,Z1125⟩,⟨Z1986,Z6618,Z1986,Z1986⟩,⟨(R u57 Z2926 57),(R Z7456 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4598,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1372 91),Z5660,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2184 106),Z6853,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3197,Z7662,Z3197,Z3197⟩⟩,⟨⟨Z659,(R (R (R Z4822 u56 56) u78 78) u120 120),Z659,Z659⟩,⟨(R (R Z1551 u78 78) u90 90),Z5989,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2407,(R Z7069 u16 16),Z2407,Z2407⟩,Z3424⟩,⟨⟨(R u91 Z948 91),Z5137,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1816,(R Z6318 u16 16),Z1816,Z1816⟩,⟨(R Z2713 u120 120),(R Z7301 u16 16),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,(R Z5176 u112 112),Z966,Z966⟩,⟨(R u4 Z1827 4),(R Z6338 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2718 u120 120),Z7310,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4028 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1131,(R (R (R Z5404 u56 56) u90 90) u120 120),Z1131,Z1131⟩,⟨Z2005,Z6638,Z2005,Z2005⟩,⟨(R u121 Z2933 121),(R Z7462 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4620,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),(R Z5691 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2189,Z6871,Z2189,Z2189⟩,⟨Z3204,Z7675,Z3204,Z3204⟩⟩,⟨⟨Z670,(R (R Z4827 u78 78) u96 96),Z670,Z670⟩,⟨Z1562,Z6006,Z1562,Z1562⟩,⟨Z2418,(R Z7075 u16 16),Z2418,Z2418⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z5259,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z6426,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R Z7387 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z250,(R Z4226 u112 112),Z250,Z250⟩,⟨Z1167,Z5533,Z1167,Z1167⟩,⟨Z2025,(R Z6708 u64 64),Z2025,Z2025⟩,⟨(R u121 Z2973 121),(R Z7480 u16 16),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4696 u56 56) u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5739 u56 56) u120 120),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2238 u123 123),Z6928,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3259 u123 123),Z7723,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4847 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1617,Z6078,Z1617,Z1617⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7128,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3533⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5327 u90 90) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,Z6493,Z1937,Z1937⟩,⟨(R u53 Z2763 53),(R Z7420 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z304,(R (R Z4405 u56 56) u120 120),Z304,Z304⟩,⟨(R Z1208 u56 56),Z5586,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6769,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z3075 u64 64),Z7520,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z546,(R Z4756 u78 78),Z546,Z546⟩,⟨Z1499,(R (R (R Z5839 u56 56) u112 112) u120 120),Z1499,Z1499⟩,⟨(R u106 Z2282 106),(R Z6981 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3337,(R Z7765 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z811,(R (R Z4887 u78 78) u112 112),Z811,Z811⟩,⟨Z1735,(R Z6174 u16 16),Z1735,Z1735⟩,⟨Z2609,(R Z7188 u16 16),Z2609,Z2609⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1107,(R Z5364 u90 90),Z1107,Z1107⟩,⟨Z1970,Z6561,Z1970,Z1970⟩,⟨(R u117 Z2845 117),(R Z7441 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4526 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,(R (R (R Z5639 u56 56) u96 96) u120 120),Z1300,Z1300⟩,⟨(R u106 Z2173 106),Z6825,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7622 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1515,(R (R Z5871 u56 56) u120 120),Z1515,Z1515⟩,⟨Z2362,(R Z7026 u64 64),Z2362,Z2362⟩,⟨Z3385,(R Z7816 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z913,(R (R (R Z5084 u56 56) u90 90) u120 120),Z913,Z913⟩,⟨Z1789,Z6262,Z1789,Z1789⟩,⟨Z2668,(R Z7256 u64 64),Z2668,Z2668⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R (R Z5188 u56 56) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z6358,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z7342 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4034 u56 56) u78 78) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1143,(R Z5409 u90 90),Z1143,Z1143⟩,⟨Z2010,Z6658,Z2010,Z2010⟩,⟨(R u121 Z2941 121),(R Z7468 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4658 u56 56) u112 112) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5703 u56 56) u120 120),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2207,(R Z6882 u64 64),Z2207,Z2207⟩,⟨Z3208,(R Z7684 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4833 u78 78) u96 96),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z6022,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u79 Z2447 79),(R Z7080 u16 16),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3787,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z5267,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),Z6453,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z7399 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z257,(R (R Z4262 u90 90) u96 96),Z257,Z257⟩,⟨Z1178,(R (R Z5555 u56 56) u120 120),Z1178,Z1178⟩,⟨Z2029,Z6721,Z2029,Z2029⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7484 u16 16),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4709 u56 56) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1470 u61 61),(R (R Z5748 u56 56) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2242,(R Z6936 u16 16),Z2242,Z2242⟩,⟨(R (R Z3311 u112 112) u120 120),Z7736,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4854 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6098 u64 64),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7136 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3860,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1076,(R Z5334 u90 90),Z1076,Z1076⟩,⟨Z1949,Z6533,Z1949,Z1949⟩,⟨(R u117 Z2787 117),(R Z7424 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z310,(R (R Z4442 u96 96) u112 112),Z310,Z310⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5594 u56 56) u96 96) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z6782 u16 16),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨Z3092,(R Z7566 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1503,(R (R (R Z5849 u56 56) u112 112) u120 120),Z1503,Z1503⟩,⟨(R (R u45 Z2316 45) u61 61),Z6995,(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,⟨Z3352,Z7783,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4894 u56 56) u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),Z6193,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2623,(R Z7198 u16 16),Z2623,Z2623⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R (R Z5383 u90 90) u112 112),Z1114,Z1114⟩,⟨Z1974,Z6570,Z1974,Z1974⟩,⟨(R Z2857 u120 120),(R Z7447 u16 16),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4540 u56 56) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1310,(R (R (R Z5647 u56 56) u96 96) u120 120),Z1310,Z1310⟩,⟨(R u106 Z2177 106),Z6836,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3175,Z7643,Z3175,Z3175⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z4796 u78 78) u90 90),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1519,Z5962,Z1519,Z1519⟩,⟨(R u106 Z2391 106),(R Z7036 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3412,Z7837,Z3412,Z3412⟩⟩,⟨⟨Z917,(R (R Z5111 u56 56) u120 120),Z917,Z917⟩,⟨Z1802,(R Z6298 u16 16),Z1802,Z1802⟩,⟨Z2690,Z7275,Z2690,Z2690⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R (R (R Z5204 u56 56) u90 90) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z6386,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),Z7356,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4040 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1157,(R (R (R Z5414 u56 56) u90 90) u120 120),Z1157,Z1157⟩,⟨Z2014,Z6678,Z2014,Z2014⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7472 u16 16),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4678 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1405,Z5719,Z1405,Z1405⟩,⟨Z2215,Z6897,Z2215,Z2215⟩,⟨(R (R Z3233 u61 61) u64 64),Z7691,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4837 u78 78) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u79 Z1595 79),Z6038,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2459,Z7098,Z2459,Z2459⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3800,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),Z5283,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),Z6469,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),(R Z7403 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4291 u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1182,(R (R (R Z5568 u56 56) u112 112) u120 120),Z1182,Z1182⟩,⟨(R Z2053 u56 56),(R Z6730 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3002 57),(R Z7500 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4714 u56 56) u120 120),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1478,(R Z5801 u112 112),Z1478,Z1478⟩,⟨(R Z2264 u42 42),(R (R Z6945 u16 16) u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7753 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4869 u78 78) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u65 Z1689 65),Z6126,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z7155,Z2576,Z2576⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1093,(R (R Z5346 u90 90) u96 96),Z1093,Z1093⟩,⟨Z1959,Z6545,Z1959,Z1959⟩,⟨(R u53 Z2817 53),(R Z7430 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4470,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u57 Z1242 57),(R Z5607 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R Z6790 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3096,(R Z7577 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z577 68),(R Z4773 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1507,(R (R Z5857 u56 56) u120 120),Z1507,Z1507⟩,⟨(R (R u45 Z2321 45) u61 61),(R Z7000 u64 64),(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3359,Z7791,Z3359,Z3359⟩⟩,⟨⟨Z864,(R (R (R Z4899 u56 56) u78 78) u120 120),Z864,Z864⟩,⟨Z1750,Z6214,Z1750,Z1750⟩,⟨Z2646,Z7228,Z2646,Z2646⟩,Z3618⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3986 u78 78) u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1122,(R Z5388 u90 90),Z1122,Z1122⟩,⟨Z1981,Z6606,Z1981,Z1981⟩,⟨(R u57 Z2920 57),(R Z7451 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4552,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1368 91),(R Z5652 u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2181 106),Z6844,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7651 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4815 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5978,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u45 Z2403 45),(R Z7053 u16 16),(R u45 Z2403 45),(R u45 Z2403 45)⟩,⟨Z3418,(R Z7850 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5123 u56 56) u96 96) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1813,(R Z6310 u16 16),Z1813,Z1813⟩,⟨Z2701,(R Z7295 u16 16),Z2701,Z2701⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z5242 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z6402,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z7369 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,(R (R Z4175 u56 56) u120 120),Z225,Z225⟩,⟨Z1162,(R (R (R Z5517 u56 56) u96 96) u120 120),Z1162,Z1162⟩,⟨Z2021,Z6694,Z2021,Z2021⟩,⟨(R u57 Z2950 57),(R Z7476 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z440,Z4686,Z440,Z440⟩,⟨(R Z1418 u27 27),Z5723,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2226,Z6910,Z2226,Z2226⟩,⟨Z3245,(R Z7696 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u79 Z738 79),(R Z4843 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u79 Z1599 79),Z6061,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7114,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3809,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5305,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z6482,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),(R (R Z7410 u16 16) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R Z4306 u90 90),Z281,Z281⟩,⟨Z1193,(R (R Z5577 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z2078 u112 112),Z6745,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3052,Z7509,Z3052,Z3052⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4727,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1495,(R (R Z5811 u56 56) u120 120),Z1495,Z1495⟩,⟨(R u106 Z2271 106),(R Z6970 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3323,(R Z7758 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z755 79),(R Z4875 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u65 Z1703 65),Z6154,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2601,Z7167,Z2601,Z2601⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1101,(R Z5357 u90 90),Z1101,Z1101⟩,⟨Z1965,Z6554,Z1965,Z1965⟩,⟨(R u53 Z2821 53),(R Z7435 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,(R (R Z4498 u56 56) u120 120),Z334,Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5633 u96 96) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2166 106),Z6796,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3100 u123 123),(R Z7596 u64 64),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4780 u56 56) u78 78) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1511,(R (R Z5864 u56 56) u120 120),Z1511,Z1511⟩,⟨(R u45 Z2352 45),(R Z7008 u64 64),(R u45 Z2352 45),(R u45 Z2352 45)⟩,⟨Z3376,Z7805,Z3376,Z3376⟩⟩,⟨⟨Z888,(R (R Z5069 u56 56) u120 120),Z888,Z888⟩,⟨Z1765,(R Z6234 u16 16),Z1765,Z1765⟩,⟨(R Z2661 u123 123),Z7248,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4008 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R (R (R (R Z5399 u56 56) u90 90) u112 112) u120 120),Z1126,Z1126⟩,⟨Z1995,Z6622,Z1995,Z1995⟩,⟨(R u57 Z2927 57),(R Z7457 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4604,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1373 91),Z5661,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2185 106),(R Z6855 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3198,(R Z7666 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z660,(R Z4823 u78 78),Z660,Z660⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5990,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2409,(R Z7070 u16 16),Z2409,Z2409⟩,Z3425⟩,⟨⟨(R u91 Z952 91),(R (R Z5144 u56 56) u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1817,(R Z6322 u16 16),Z1817,Z1817⟩,⟨(R Z2714 u120 120),(R Z7303 u16 16),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31351 ok31351)
