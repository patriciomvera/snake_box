import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s39215 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 792714901499150356) (lf 90117)) (node (lf 100617059360931) (lf 125353251864654) (lf 100617059360931) (lf 100617059360931)) (node (lf 981896882577490058) (lf 9150611976940543574062) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132506789404841) (lf 8855473108646722584676) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1646727) (lf 3482023) (lf 1044943972181000224) (lf 1646727)) (node (lf 7010555477762724118670) (lf 1035947767908483077) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855446076609772716176) (lf 7896125297933001785398) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7449927727) (lf 16845553686) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 136348368306220) (lf 8560145037491505184828) (lf 1204243)) (node (lf 16577388695) (lf 1080959575597105196) (lf 16577388695) (lf 16577388695)) (node (lf 12691900403601361141784) (lf 8043744298613848326220) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16712130791) (lf 855787289937690684) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832607387) (lf 100061195714565) (lf 14832607387) (lf 14832607387)) (node (lf 13624729795) (lf 136354475212844) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 1080981565829988436) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138823) (lf 3473749) (lf 107762072190996) (lf 1138823)) (node (lf 11879653543) (lf 117656804573268) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 7896125296833490157620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893003) (lf 1022420478901846028) (lf 893003) (lf 893003))) (node (node (lf 5033271307) (lf 3375485) (lf 8191201135623248773156) (lf 5033271307)) (node (lf 16174686377) (lf 126458870415365) (lf 16174686377) (lf 16174686377)) (node (lf 51132995624981) (lf 963870381587464246) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507057660081) (lf 124806381305888) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182836929063844724740) (lf 963865983540641797) (lf 7674728344649111994430) (lf 10182836929063844724740)) (node (lf 2039989) (lf 100061195714604) (lf 2039989) (lf 2039989)) (node (lf 52233044189259) (lf 1135030265090900044) (lf 52233044189259) (lf 52233044189259)) (node (lf 1121531563521933528) (lf 1022435875420307518) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14966841499) (lf 1116992772206690358) (lf 14966841499) (lf 14966841499)) (node (lf 1026932878448541828) (lf 9297969756748374245422) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 1117018059967332436) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 103363488743436) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3539291) (lf 107762206408726) (lf 1155205)) (node (lf 352267) (lf 136347495596037) (lf 352267) (lf 352267)) (node (lf 8707854109071898083468) (lf 981883680853753908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 1022431474152505358) (lf 1958091) (lf 1958091))) (node (node (lf 9887797121270329483268) (lf 9060335621) (lf 8191327236412815376420) (lf 9887797121270329483268)) (node (lf 33538661834773) (lf 1080989263955099748) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232641470487) (lf 8486484158687564480566) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056437) (lf 1022420480512458788) (lf 2056437) (lf 2056437))) (node (node (lf 118209782145171) (lf 1135002771930857477) (lf 108864805060676) (lf 118209782145171)) (node (lf 1414164371881672730) (lf 1117004865827602476) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 9224371956933029609626) (lf 131948912214094) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7449862207) (lf 16845946950) (lf 7449862207) (lf 7449862207))) (node (node (lf 158331889188880) (lf 123158993141765) (lf 158331889188880) (lf 158331889188880)) (node (lf 1646665) (lf 8855355985369596788782) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 1117015867252473942) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 127552744914956) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598023) (lf 3178857) (lf 855774093314916384) (lf 598023)) (node (lf 26941189316623) (lf 1035945570965700694) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 9298140896832749518900) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389501005) (lf 1022439171136667668) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731791) (lf 9060384812) (lf 127554489745446) (lf 2214731791)) (node (lf 16443154597) (lf 1135039055815114757) (lf 16443154597) (lf 16443154597)) (node (lf 122609976533143) (lf 9298276005921082507318) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 1022435873809694758) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 1026919680147488820) (lf 122059750096976) (lf 1269787)) (node (lf 516143) (lf 138546787287084) (lf 516143) (lf 516143)) (node (lf 15101305037) (lf 126458870415438) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 14764761180) (lf 3383707) (lf 3383707))) (node (node (lf 810740302977712260) (lf 1135019265209892940) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564270277) (lf 8043744282121173909550) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 9298185953719744233562) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440955) (lf 96766553096206) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3457357) (lf 6936714443421567451156) (lf 155655)) (node (lf 6715398561535624495238) (lf 131948912164869) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132458688581) (lf 9298276001523035996206) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835899593) (lf 9298276031209849946212) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1646725) (lf 3424627) (lf 14764703776) (lf 1646725)) (node (lf 8781505959783715618958) (lf 1080983766262743130) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 8855355989767643299894) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 1022413882771505178) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 138546786959367) (lf 107764756545596) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 918833285130780716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043081) (lf 9150548943038434689100) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781943) (lf 1022435875286089788) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832607373) (lf 963870384875814966) (lf 14832607373) (lf 14832607373)) (node (lf 46734412128323) (lf 1117018059967332396) (lf 46734412128323) (lf 46734412128323)) (node (lf 1013431976714764496) (lf 1026940568519524436) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277077) (lf 738667307118886924) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3424599) (lf 120956211920916) (lf 1204363)) (node (lf 1384613) (lf 15033475156) (lf 1384613) (lf 1384613)) (node (lf 114912724082829) (lf 8486421107193269551156) (lf 114912724082829) (lf 114912724082829)) (node (lf 909355) (lf 1022431474018287628) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 3473789) (lf 104464611000356) (lf 10403029131)) (node (lf 3691421747) (lf 136354475319416) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1080963973643927606) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 124807857881120) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12147957909) (lf 981880385204600878) (lf 107764890763326) (lf 12147957909)) (node (lf 2039961) (lf 1026920777309929516) (lf 2039961) (lf 2039961)) (node (lf 52232909905947) (lf 9298185946023162839116) (lf 52232909905947) (lf 52232909905947)) (node (lf 208915598770268) (lf 15235268670) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 14966841487) (lf 1135007170716205110) (lf 14966841487) (lf 14966841487)) (node (lf 56630687948871) (lf 8043600166933097791534) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134568226422340206660) (lf 1135033558256894036) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3506467) (lf 104463000387596) (lf 3506467) (lf 3506467)))) (node (node (node (lf 1105927) (lf 3514795) (lf 120956346138646) (lf 1105927)) (node (lf 24741897609229) (lf 138547391594580) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 1116991671688134708) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056395) (lf 1022399588717477908) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 138547525812229) (lf 8117360117232259432486) (lf 918813498284261508)) (node (lf 1387141674136125476) (lf 1135032458745249797) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 103367511432038939215151126) (lf 1026943872557416502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 1130511269615927332) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 918833288956182580) (lf 118760409858116) (lf 1677910037)) (node (lf 4094074925) (lf 119852807864364) (lf 4094074925) (lf 4094074925)) (node (lf 51133398294605) (lf 123159664312398) (lf 51133398294605) (lf 51133398294605)) (node (lf 210014103650366) (lf 1044959922079203408) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12013838499) (lf 1026932874152804428) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 963865983540903982) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 9298185951520720978006) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211569) (lf 84671925010446) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598021) (lf 3309929) (lf 855787287454646304) (lf 598021)) (node (lf 91277957943850287122169894) (lf 1080981567373705302) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556937) (lf 1117015864970772532) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980517101) (lf 1022401787874983958) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473613) (lf 119855827861548) (lf 104465416306736) (lf 3288473613)) (node (lf 34638307680295) (lf 1135043453861691397) (lf 34638307680295) (lf 34638307680295)) (node (lf 8191327264458147414166) (lf 123158993158220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982748852) (lf 15235072038) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1269907) (lf 1080962874132037637) (lf 122060555403356) (lf 1269907)) (node (lf 1564847) (lf 1080981565829988396) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 1035953265466703950) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 16846143582) (lf 3260681) (lf 3260681))) (node (node (lf 1026919682362613892) (lf 8926167118) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638143177) (lf 1008926174976098350) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227497) (lf 9298239996915272777818) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195197) (lf 104463134605326) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 548875) (lf 3490127) (lf 8191093040436098662420) (lf 548875)) (node (lf 1384489) (lf 136348368306254) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 7896026217641687826484) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 1022395190134030348) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1384601) (lf 3252619) (lf 7305658340891777351716) (lf 1384601)) (node (lf 62125695688745) (lf 1117012563415990362) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 963870381587415094) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913489) (lf 1022438072027676698) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403094675) (lf 819750798753185838) (lf 8560226102284798001212) (lf 10403094675)) (node (lf 16711606453) (lf 981883680853491756) (lf 16711606453) (lf 16711606453)) (node (lf 1117015867454570696) (lf 8486484170782192386124) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1693419988264484952) (lf 1044959920737026108) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120958896783500) (lf 123157517230134) (lf 120958896783500) (lf 120958896783500)) (node (lf 97926681079912863791333380) (lf 1135039055815114796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709823844560) (lf 1135026961187029076) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211543) (lf 7231862344203410636812) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3227993) (lf 10066591766) (lf 1597587)) (node (lf 1908905) (lf 125351037140999) (lf 1908905) (lf 1908905)) (node (lf 121510062301325) (lf 98961684283444) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355938164704931299370) (lf 1044959917515800588) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11476787339) (lf 3383707) (lf 8191237164420267802660) (lf 11476787339)) (node (lf 417811) (lf 138553498574972) (lf 417811) (lf 417811)) (node (lf 12544182333624451366932) (lf 1008923976489680950) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974947) (lf 120952923586592) (lf 974947) (lf 974947))) (node (node (lf 10256632912558071889926) (lf 1026916381612605486) (lf 8191327250706466537534) (lf 10256632912558071889926)) (node (lf 4228358171) (lf 1135007169977434156) (lf 4228358171) (lf 4228358171)) (node (lf 12765570287955625000986) (lf 9150666036628746534988) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1711436585126035516) (lf 15235317828) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 122058542629006) (lf 112155823800325) (lf 122058542629006) (lf 122058542629006)) (node (lf 98531217821735768226848774) (lf 9150404811357684154414) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134568224772871192612) (lf 1008926177660452950) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3260709) (lf 107761535320076) (lf 3260709) (lf 3260709)))) (node (node (node (lf 581639) (lf 3457381) (lf 10335027226) (lf 581639)) (node (lf 33538124849165) (lf 981902375437156438) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 8855401024664405458996) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 1022408384810631188) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 98964972404780) (lf 8117423167627042734118) (lf 9961593089371192508422)) (node (lf 12148170917) (lf 1080990361923141637) (lf 12148170917) (lf 12148170917)) (node (lf 119311441748119) (lf 1135030263614505014) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 1022438072698765348) (lf 2056403) (lf 2056403))) (node (node (lf 5972893717) (lf 98964972666932) (lf 127556503011396) (lf 5972893717)) (node (lf 1423205656064065580) (lf 138546787237932) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1567320846287667276) (lf 1117010363385823310) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3227907) (lf 16846028880) (lf 3227907) (lf 3227907))) (node (node (lf 29140078338083) (lf 1035940073541779532) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973352521) (lf 1116988373153202222) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 9298276023513268551766) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424565) (lf 9529720846) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335897) (lf 3457387) (lf 882809985133166624) (lf 335897)) (node (lf 97318524510351) (lf 1135024762163740677) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 9150611980239078457396) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980484301) (lf 1022425977131155478) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436219409) (lf 125353386082348) (lf 114361021104176) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 810743593928343596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 963882476215369804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 1022431476434206768) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 1135006070465789957) (lf 14698111115) (lf 14698111115)) (node (lf 1564849) (lf 1026940568519524396) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 1117019159478976590) (lf 6376054863) (lf 6376054863)) (node (lf 3195149) (lf 6493893502061884063756) (lf 3195149) (lf 3195149))) (node (node (lf 56628540153895) (lf 117656804573262) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214723) (lf 9150566940944269787182) (lf 5302214723) (lf 5302214723)) (node (lf 108807751488355205487591464) (lf 1117018066946818148) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178821) (lf 118756785979406) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 7305766418486741418004) (lf 1138821)) (node (lf 3288670245) (lf 138546787237895) (lf 3288670245) (lf 3288670245)) (node (lf 59929625468941) (lf 8855256909476329340980) (lf 59929625468941) (lf 59929625468941)) (node (lf 9150666052579047833768) (lf 124803965255692) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1138699) (lf 3449251) (lf 7231970443788607258660) (lf 1138699)) (node (lf 11216124826914660876304) (lf 1135026961925505114) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 1035927976699084854) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510795824) (lf 15234973722) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 95666437734446) (lf 8560280145480326545468) (lf 12013723795)) (node (lf 16711606441) (lf 1116991671687872556) (lf 16711606441) (lf 16711606441)) (node (lf 9150593986187843141784) (lf 1026943874033811532) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130777) (lf 1022425979815510078) (lf 16712130777) (lf 16712130777))) (node (node (lf 12819062935) (lf 1035927978913873974) (lf 12819062935) (lf 12819062935)) (node (lf 125907840344261) (lf 7896017207143898185774) (lf 125907840344261) (lf 125907840344261)) (node (lf 811075) (lf 136354475212884) (lf 811075) (lf 811075)) (node (lf 3162395) (lf 90169349013516) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106501) (lf 3391835) (lf 96767089967126) (lf 106501)) (node (lf 3154468899) (lf 126452897726548) (lf 3154468899) (lf 3154468899)) (node (lf 8117504253868195217548) (lf 1080962874132250676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 124804099473422) (lf 1941707) (lf 1941707))) (node (node (lf 42334217707533) (lf 3506559) (lf 8117504231320823922724) (lf 42334217707533)) (node (lf 12282388643) (lf 1035953267547095140) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587159) (lf 9150548930943806783542) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 811040) (lf 811059) (lf 811059))) (node (node (lf 12282175639) (lf 1080959577006932014) (lf 122058542137406) (lf 12282175639)) (node (lf 4228210715) (lf 981896874993221676) (lf 4228210715) (lf 4228210715)) (node (lf 122610379350227) (lf 119852807913550) (lf 122610379350227) (lf 122610379350227)) (node (lf 1139548161054572732) (lf 1022438074980466758) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 158331889188880) (lf 963882479503720524) (lf 158331889188880) (lf 158331889188880)) (node (lf 1035937878814244998) (lf 7896125293534955274286) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8707908163813707907236) (lf 9298140915524447191126) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227943) (lf 118756651761676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3408231) (lf 104463939911706) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 123159664713814) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644899552838074382) (lf 8412697181293080428596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194605) (lf 1022425976996937748) (lf 7584194605) (lf 7584194605))) (node (node (lf 11745222795) (lf 8926117932) (lf 114360350015526) (lf 11745222795)) (node (lf 12685058213) (lf 1117019160485757030) (lf 12685058213) (lf 12685058213)) (node (lf 119311441649815) (lf 9298185933928534933558) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 1022413883576811558) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 981883683739484212) (lf 120959567364166) (lf 14563877015)) (node (lf 16980091061) (lf 125351037141036) (lf 16980091061) (lf 16980091061)) (node (lf 139103053766861) (lf 1080983764853276750) (lf 139103053766861) (lf 139103053766861)) (node (lf 3416479) (lf 14496325720) (lf 3416479) (lf 3416479))) (node (node (lf 88253503491431971867082756) (lf 1117004865827602437) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 123156979941422) (lf 14027399367) (lf 14027399367)) (node (lf 9076843046387410583718) (lf 1117015867520909402) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424567) (lf 8117315068041846112270) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1106053) (lf 3375473) (lf 12751192096) (lf 1106053)) (node (lf 96218744414351) (lf 123159933149274) (lf 96218744414351) (lf 96218744414351)) (node (lf 1008921229187940496) (lf 9298239976024551850036) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584211023) (lf 1022438071759241238) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456909) (lf 131948911886341) (lf 127555160834096) (lf 11879456909)) (node (lf 12819292327) (lf 95663149137964) (lf 12819292327) (lf 12819292327)) (node (lf 66526426865737) (lf 1035940071327039564) (lf 66526426865737) (lf 66526426865737)) (node (lf 974903) (lf 1044959919931719728) (lf 974903) (lf 974903))) (node (node (lf 12684845205) (lf 918834388602028086) (lf 12684845205) (lf 12684845205)) (node (lf 4765294659) (lf 1135026961187029036) (lf 4765294659) (lf 4765294659)) (node (lf 15101321431) (lf 1135043453861691470) (lf 15101321431) (lf 15101321431)) (node (lf 3326221) (lf 6051198665889813790732) (lf 3326221) (lf 3326221))) (node (node (lf 88859811084653856798556166) (lf 15033475150) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 1117015864568119342) (lf 14698520779) (lf 14698520779)) (node (lf 128108608659657) (lf 1135033564967960678) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293509) (lf 675621310113693716) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 972858889278324756) (lf 155653)) (node (lf 127005338427555) (lf 125353386082382) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 9298185929530488422446) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 9298194966416557129828) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187973) (lf 3539313) (lf 13288128544) (lf 1187973)) (node (lf 8781505959783715651750) (lf 1035947769988956250) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 8043699250522946633782) (lf 1728595) (lf 1728595)) (node (lf 909391) (lf 124804904779802) (lf 909391) (lf 909391))) (node (node (lf 1543675923) (lf 136348502523948) (lf 104466221613116) (lf 1543675923)) (node (lf 100617327796375) (lf 1116988373152940076) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 1008923977966075980) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130775) (lf 1022424880169648188) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684796045) (lf 100064484294710) (lf 12684796045) (lf 12684796045)) (node (lf 14161600707) (lf 138553498501164) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 1117010363385823316) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178773) (lf 81373255860236) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3490133) (lf 108861583835156) (lf 1204359)) (node (lf 1384615) (lf 119852807913477) (lf 1384615) (lf 1384615)) (node (lf 100344827939107644646129676) (lf 8043699249423435006004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 892971) (lf 1022421578413490188) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 3391869) (lf 103365099356196) (lf 1812062219)) (node (lf 16174686353) (lf 126458870685798) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 981884780365381686) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506789224625) (lf 124807186710560) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981044251920580612) (lf 963865986695086126) (lf 7969876249829001691198) (lf 10182981044251920580612)) (node (lf 16711590057) (lf 963870381587218476) (lf 16711590057) (lf 16711590057)) (node (lf 52233044189211) (lf 8486529206778466173004) (lf 52233044189211) (lf 52233044189211)) (node (lf 2072827) (lf 990896378270679102) (lf 2072827) (lf 2072827))) (node (node (lf 12819030159) (lf 1135007169977434117) (lf 12819030159) (lf 12819030159)) (node (lf 1026932878649892996) (lf 7527091332868290822190) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 1135032458745249876) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 7674701295563557027852) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3342685) (lf 108861718052886) (lf 1220741)) (node (lf 11745452195) (lf 136348368306260) (lf 11745452195) (lf 11745452195)) (node (lf 44535523139655) (lf 123157382594612) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958059) (lf 1044959917650018318) (lf 1958059) (lf 1958059))) (node (node (lf 9731940491) (lf 9060384773) (lf 8191345250811324891172) (lf 9731940491)) (node (lf 29140480991253) (lf 1117018059967332357) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 8855419040162426601526) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 855774095798157348) (lf 2007267) (lf 2007267))) (node (node (lf 14429905047) (lf 1135002772535476270) (lf 8560226106682844512324) (lf 14429905047)) (node (lf 1414163271698956314) (lf 1135019264605519916) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 9224362949183415074970) (lf 136347495596110) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 210014640652382) (lf 972891875365814352) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2617548835) (lf 123158993141767) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 9150503890549486485550) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 1135030265761988694) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408175) (lf 7010429358823966933006) (lf 3408175) (lf 3408175)))) (node (node (node (lf 139269) (lf 3211625) (lf 936838887815544864) (lf 139269)) (node (lf 34637904994319) (lf 1035945571099918422) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901283135817486237712) (lf 1026943872423198772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389500973) (lf 1044959918052671508) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 117653515894789) (lf 8117414165925346115632) (lf 3288473615)) (node (lf 16443154581) (lf 1135039056419192944) (lf 16443154581) (lf 16443154581)) (node (lf 135804653068439) (lf 112155823816780) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549861) (lf 1022438072832983078) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107127827) (lf 1035926877187244037) (lf 127557308317776) (lf 6107127827)) (node (lf 4228309039) (lf 981902372551442476) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 131956428636238) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 15235514460) (lf 3178761) (lf 3178761))) (node (node (lf 1026913085091496068) (lf 1135019264605519879) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012101) (lf 1008923975952810030) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 9150621008329054142554) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473723) (lf 8117414147233648443406) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3490125) (lf 7231862348601457147924) (lf 548871)) (node (lf 8486285992611741450374) (lf 131950321729614) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 7527091336166825705524) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899561) (lf 9298240003512342544486) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1253521) (lf 3473779) (lf 14898937888) (lf 1253521)) (node (lf 8781505959233624260750) (lf 1080983766396960858) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151171) (lf 9150503894947532996662) (lf 5839151171) (lf 5839151171)) (node (lf 16175194287) (lf 1022420479841370138) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422740499) (lf 138547525812268) (lf 8560181066288524214332) (lf 3422740499)) (node (lf 1499317) (lf 98961281417260) (lf 1499317) (lf 1499317)) (node (lf 136903762043033) (lf 9298122895628379537484) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577650871) (lf 1022438074309378108) (lf 16577650871) (lf 16577650871))) (node (node (lf 103364428988556) (lf 981884783251111990) (lf 103364428988556) (lf 103364428988556)) (node (lf 46734412161093) (lf 1135032458745249836) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095064) (lf 1035947767908483156) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293461) (lf 792710503452639244) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3473751) (lf 127553281785876) (lf 1335435)) (node (lf 15637749925) (lf 15033073671) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301381) (lf 8855355988668131672116) (lf 121510062301381) (lf 121510062301381)) (node (lf 811083) (lf 1022435872064864268) (lf 811083) (lf 811083))) (node (node (lf 11476770955) (lf 3506557) (lf 7674728330355460833316) (lf 11476770955)) (node (lf 434227) (lf 136354475212807) (lf 434227) (lf 434227)) (node (lf 51132995510293) (lf 1116992771199762486) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367919390896) (lf 124808529051680) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 810731505810817156) (lf 981880385338818606) (lf 108864402407486) (lf 810731505810817156)) (node (lf 1116992775226982552) (lf 1035927976698888236) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 52232909840411) (lf 8855473095452583051340) (lf 52232909840411) (lf 52232909840411)) (node (lf 208915598770236) (lf 16845881406) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 104463940632718) (lf 112155421147141) (lf 104463940632718) (lf 104463940632718)) (node (lf 98530627489893313900199942) (lf 1008906383766503470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134568226422340206628) (lf 1117024657037197396) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3178789) (lf 7305793435686459179020) (lf 3178789) (lf 3178789)))) (node (node (node (lf 122887) (lf 3375461) (lf 122055857782806) (lf 122887)) (node (lf 33538393350181) (lf 138546787287047) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232238784527) (lf 1135006070466052148) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056363) (lf 1022401787740766228) (lf 2056363) (lf 2056363))) (node (node (lf 1171471) (lf 138547391594503) (lf 96768163708966) (lf 1171471)) (node (lf 1387141674136125460) (lf 1135032459349426276) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 103367511432038939215052822) (lf 1035951071812173878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023651) (lf 1022425978070679588) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 98961281417221) (lf 8191345268403510935620) (lf 2214797335)) (node (lf 8389107765) (lf 15033024556) (lf 8389107765) (lf 8389107765)) (node (lf 68725718605909) (lf 1026938369496236110) (lf 68725718605909) (lf 68725718605909)) (node (lf 1720439936224313406) (lf 1130531063778312272) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12013854883) (lf 1026932871938015239) (lf 12013854883) (lf 12013854883)) (node (lf 5436416069) (lf 981880382318821422) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 9150621006130030886998) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309873) (lf 792711602964267022) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204817) (lf 3359083) (lf 936852081955274784) (lf 204817)) (node (lf 91277957943850287122169870) (lf 1117010363385823237) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579145) (lf 1135030263480287284) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177933) (lf 124804636344342) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 15033475116) (lf 107763951239216) (lf 5435957261)) (node (lf 30239992635415) (lf 1135043454465704056) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1035940071326990412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 16845684774) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1080962875541815348) (lf 127558113624156) (lf 1269899)) (node (lf 12819292335) (lf 1117010363385823276) (lf 12819292335) (lf 12819292335)) (node (lf 52232909938767) (lf 1080989262411497550) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 15571116136) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 9060384846) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8412697177994545545262) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 9298276025712291807322) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309885) (lf 107761669537806) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 90169885884436) (lf 286739)) (node (lf 2751782949) (lf 136348502523982) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 8043600170231632674868) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579048063144) (lf 1022398488668962828) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1646745) (lf 3375481) (lf 7674638258362913259556) (lf 1646745)) (node (lf 62125695672361) (lf 1135026961187028997) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 981884780365332534) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 1022439171539320858) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 918829990421299246) (lf 114361826410556) (lf 12013707411)) (node (lf 1499305) (lf 123157382332460) (lf 1499305) (lf 1499305)) (node (lf 1008925627905540248) (lf 8855419052257054507084) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 206716307161192) (lf 12617277500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 990895282450497676) (lf 1026920777309929477) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 97926681115941660810297348) (lf 1135043453861691436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 125359358771284) (lf 1859683) (lf 1859683)) (node (lf 3227927) (lf 7969732107153134878732) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3277145) (lf 6936714444521079078934) (lf 1597603)) (node (lf 1400875) (lf 125353386082388) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 981883680853704756) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 15234859020) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 3408255) (lf 107763145932836) (lf 13624270987)) (node (lf 12282405043) (lf 138553498501127) (lf 12282405043) (lf 12282405043)) (node (lf 12544200348022960848916) (lf 8412679167994082541622) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 974931) (lf 124809334456352) (lf 974931) (lf 974931))) (node (node (lf 10256777027746147745798) (lf 1035923578652311559) (lf 8560262132181328658494) (lf 10256777027746147745798)) (node (lf 4094058523) (lf 112155421147180) (lf 4094058523) (lf 4094058523)) (node (lf 12765570287955624935450) (lf 9298239989218691383372) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1711436585126035516) (lf 16845930564) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 122058542596238) (lf 112159112200268) (lf 122058542596238) (lf 122058542596238)) (node (lf 127008023060679) (lf 9297978763947629002798) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 8486484176279750525014) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309861) (lf 108861046964236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171591) (lf 3506533) (lf 96767358402586) (lf 1171591)) (node (lf 59927477723149) (lf 981902375571374166) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465414) (lf 9150548929844295155764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 1022413882368851988) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593105863934074886) (lf 100064484048940) (lf 104464745218086) (lf 9961593105863934074886)) (node (lf 12148170901) (lf 1080990363466727526) (lf 12148170901) (lf 12148170901)) (node (lf 122610110881991) (lf 8486529194683838267446) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 1044959919126413348) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 963869282075574277) (lf 8560226107782356140102) (lf 5972959257)) (node (lf 1548469) (lf 117653516222508) (lf 1548469) (lf 1548469)) (node (lf 123709890977997) (lf 1135024762163740750) (lf 123709890977997) (lf 123709890977997)) (node (lf 3260675) (lf 1022438076188426328) (lf 3260675) (lf 3260675))) (node (node (lf 29140078370853) (lf 1080976068271767557) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094345) (lf 1135002771931119662) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 1026943874973335642) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473717) (lf 6125057700878335901710) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598041) (lf 3506539) (lf 891817184522125344) (lf 598041)) (node (lf 97318524477583) (lf 1135024762768031830) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353737) (lf 9298185932829023305780) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 936831192509579286) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 126450682658821) (lf 118759067680816) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 819750793317302316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 981896874993287244) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 1130517867491098672) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 1135006071070359604) (lf 14698111123) (lf 14698111123)) (node (lf 1548465) (lf 1035947767908483116) (lf 1548465) (lf 1548465)) (node (lf 1576312102422495310) (lf 1135033558256894030) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3244301) (lf 7674485122781442850828) (lf 3244301) (lf 3244301))) (node (node (lf 30239724199971) (lf 119852807864325) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107553867) (lf 9298140893534214635566) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205353373736) (lf 1135032465456332900) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195205) (lf 120955809267726) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 7674701299961603538964) (lf 1204357)) (node (lf 7046766629) (lf 138547525812302) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947140) (lf 9297978767246163886132) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052578913616040) (lf 1022407284762116108) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1006739467) (lf 3473785) (lf 7674692301558441803812) (lf 1006739467)) (node (lf 11879702697) (lf 125359358771205) (lf 11879702697) (lf 11879702697)) (node (lf 51133264076883) (lf 1080963973643878454) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192074417) (lf 124805575901216) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 95666571952174) (lf 120958896275516) (lf 14161207443)) (node (lf 16711606425) (lf 1135006070465789996) (lf 16711606425) (lf 16711606425)) (node (lf 1117015867454455960) (lf 1035951073288568908) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712114409) (lf 936853182742134846) (lf 16712114409) (lf 16712114409))) (node (node (lf 14966546583) (lf 1080963973643681797) (lf 14966546583) (lf 14966546583)) (node (lf 918844288368394372) (lf 8043591159733843034158) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811043) (lf 138553498501204) (lf 811043) (lf 811043)) (node (lf 3244315) (lf 6936723446222775697420) (lf 3244315) (lf 3244315)))) (node (node (node (lf 172037) (lf 3440987) (lf 8117414151631694954518) (lf 172037)) (node (lf 385067) (lf 131948912214021) (lf 385067) (lf 385067)) (node (lf 8707800064226900869260) (lf 1116991671688085556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 1022407284896333838) (lf 1941675) (lf 1941675))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 8191291207615796346916) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 1035953267681312868) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 9298122883533751631926) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 1859616) (lf 679987) (lf 679987))) (node (node (lf 14429659287) (lf 1080959577141149742) (lf 127556100358206) (lf 14429659287)) (node (lf 3422904347) (lf 123158993141804) (lf 3422904347) (lf 3422904347)) (node (lf 122610379350171) (lf 15033073742) (lf 122610379350171) (lf 122610379350171)) (node (lf 1139548160517701820) (lf 1022439174492110918) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 19327623192) (lf 981896874993221637) (lf 19327623192) (lf 19327623192)) (node (lf 8486466154191170060422) (lf 8043699246124900122670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 1026943874704900182) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309863) (lf 8191345237617185357836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 57349) (lf 3424615) (lf 108861986488346) (lf 57349)) (node (lf 90673421238057828838834188) (lf 1026938369496236037) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 8486484157588052852788) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 1022431474555158548) (lf 8389501029) (lf 8389501029))) (node (node (lf 783705509597364358) (lf 9060335660) (lf 118758396592166) (lf 783705509597364358)) (node (lf 12685058197) (lf 1135033558256893957) (lf 12685058197) (lf 12685058197)) (node (lf 135804250415255) (lf 9150620988537844842550) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 1022420480646676518) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253525) (lf 123157382996020) (lf 122059079008326) (lf 1253525)) (node (lf 1564735) (lf 126450682986540) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1117012562409111630) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 15235481688) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 1117004866700378188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 1080959575597416494) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 1135030266030424154) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473719) (lf 91268994875406) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187975) (lf 3408241) (lf 891820483057057824) (lf 1187975)) (node (lf 105015105904783) (lf 1026940568519524357) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080978823225868432) (lf 9298276004821570879540) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584210991) (lf 1022439171270885398) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940557) (lf 131950321729580) (lf 7674701321951836094524) (lf 14026940557)) (node (lf 12819292311) (lf 981880382318559276) (lf 12819292311) (lf 12819292311)) (node (lf 66526426865689) (lf 1080976068271833164) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 11811971120) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832328853) (lf 100060793061381) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 125359358771244) (lf 13356277955) (lf 13356277955)) (node (lf 14967070935) (lf 981902372551442516) (lf 14967070935) (lf 14967070935)) (node (lf 3162383) (lf 6493920523659648335884) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 15033024519) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980235) (lf 1135030263077634094) (lf 13758980235) (lf 13758980235)) (node (lf 128108608659625) (lf 1117024664016584816) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342661) (lf 7969669061156398088212) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 9932374036) (lf 548869)) (node (lf 127005875298467) (lf 126452763508814) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 9298194936729743179822) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388489) (lf 9150666049822886068324) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1253509) (lf 3359091) (lf 13959299104) (lf 1253509)) (node (lf 8781442908838841073806) (lf 1035947770123173978) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 1008918478931460150) (lf 5839167571) (lf 5839167571)) (node (lf 909359) (lf 1022407285701640218) (lf 909359) (lf 909359))) (node (node (lf 1812111379) (lf 138546786959365) (lf 7674728343549600366652) (lf 1812111379)) (node (lf 135802505322647) (lf 1135002771930857516) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930391) (lf 8412679180088710447180) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130743) (lf 1022425979681292348) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832279693) (lf 100064618512438) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 1035953265466703916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961617) (lf 1135024762163740756) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195157) (lf 82472767504396) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3539285) (lf 114359142055956) (lf 1335431)) (node (lf 15637749927) (lf 119855693643860) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114897932) (lf 1008918478797242420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909411) (lf 1130511268005314572) (lf 909411) (lf 909411))) (node (node (lf 2885804043) (lf 3416479) (lf 7674701308757696561188) (lf 2885804043)) (node (lf 1080961229026295952) (lf 131956428824688) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 51133264076869) (lf 123157516812342) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367919587536) (lf 104460248924192) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83418980840614172431630340) (lf 963865983540641799) (lf 8117450202418946539582) (lf 83418980840614172431630340)) (node (lf 16711590041) (lf 981884780365135916) (lf 16711590041) (lf 16711590041)) (node (lf 51133398278171) (lf 8855464088253328293964) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056411) (lf 1022438074443595838) (lf 2056411) (lf 2056411))) (node (node (lf 14966513807) (lf 1135007170581987382) (lf 14966513807) (lf 14966513807)) (node (lf 1630279) (lf 819750794927980590) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1080990361923141716) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 7969849200743446724620) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3162463) (lf 114359276273686) (lf 1351813)) (node (lf 11745452171) (lf 136348502523988) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784587) (lf 1026919677798547508) (lf 52232238784587) (lf 52232238784587)) (node (lf 1859787) (lf 15234875406) (lf 1859787) (lf 1859787))) (node (node (lf 13758472331) (lf 119855827861509) (lf 120957285662756) (lf 13758472331)) (node (lf 33538661720085) (lf 1117018060839911524) (lf 33538661720085) (lf 33538661720085)) (node (lf 65427317907479) (lf 9150566945342316298294) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007251) (lf 1022421580024102948) (lf 2007251) (lf 2007251))) (node (node (lf 7896026202252887867526) (lf 1135002772669693998) (lf 114362363281476) (lf 7896026202252887867526)) (node (lf 1414164371210584090) (lf 5637783596) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 9224371956382669815962) (lf 138546787287118) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 210014640652350) (lf 1022435876628267088) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 87650737709102135901454371) (lf 123158993625164) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5436416071) (lf 9298077843139431333934) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 8855464093750886432854) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457327) (lf 81373390077966) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204805) (lf 3228009) (lf 936845484885409824) (lf 204805)) (node (lf 34637770743823) (lf 1080981565829988357) (lf 34637770743823) (lf 34637770743823)) (node (lf 12396716465226540187664) (lf 1035951071677956148) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7315497005) (lf 15234924564) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 117656670355500) (lf 103365904662576) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 1135039055815114759) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 963882476215320652) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 1022439172344627238) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107127819) (lf 1035926879268028468) (lf 120960775323736) (lf 6107127819)) (node (lf 12819292335) (lf 123159664312364) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 136354475212878) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 16846127196) (lf 3211529) (lf 3211529))) (node (node (lf 8412526037914533249156) (lf 1135019265344110668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564335817) (lf 9150548926545760272430) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243881) (lf 9298194960918998990938) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506491) (lf 103363622961166) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 7674584206371291693076) (lf 155659)) (node (lf 8486322021408760414342) (lf 131950455947342) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 819754093462863924) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905372803273) (lf 9298276032309361573990) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1384593) (lf 3506547) (lf 15570108448) (lf 1384593)) (node (lf 1450033) (lf 1117012562409111557) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 9298077847537477845046) (lf 6107586627) (lf 6107586627)) (node (lf 16040911023) (lf 1022425977399590938) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570224147) (lf 810743599364210734) (lf 108864268189756) (lf 5570224147)) (node (lf 12282405033) (lf 98961684070444) (lf 12282405033) (lf 12282405033)) (node (lf 136904298930377) (lf 1008926176989364300) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 1022439173821022268) (lf 2039929) (lf 2039929))) (node (node (lf 120956615032972) (lf 981884783385329718) (lf 120956615032972) (lf 120956615032972)) (node (lf 55531042086981) (lf 1135033558256893996) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958095056) (lf 1080983764853276756) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326229) (lf 936825693675978764) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3178841) (lf 84672461881366) (lf 1597579)) (node (lf 1450153) (lf 15033491540) (lf 1450153) (lf 1450153)) (node (lf 114912724033677) (lf 9150503893848021368884) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 1022438071088152588) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 3539325) (lf 7969876235535350530084) (lf 13624254603)) (node (lf 450611) (lf 136354475335800) (lf 450611) (lf 450611)) (node (lf 12544200349672429731908) (lf 1135007169977679926) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1085498367650955440) (lf 118753900298272) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1237015) (lf 123156980359214) (lf 8560226103384309628990) (lf 1237015)) (node (lf 4228358195) (lf 1080963973643681836) (lf 4228358195) (lf 4228358195)) (node (lf 50033349713947) (lf 9150621000632472748108) (lf 50033349713947) (lf 50033349713947)) (node (lf 208915598639164) (lf 1022431477776384068) (lf 208915598639164) (lf 208915598639164))) (node (node (lf 122056126677134) (lf 112159112151116) (lf 122056126677134) (lf 122056126677134)) (node (lf 98531217785703672605851654) (lf 8486322024702932336686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598382910851810972958756) (lf 1135039055815114836) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195173) (lf 7969876222341210996748) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3391845) (lf 127553416003606) (lf 188423)) (node (lf 26941055082509) (lf 138547525812308) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104534087) (lf 8043744285419708792884) (lf 52232104534087) (lf 52232104534087)) (node (lf 1663147) (lf 124804502126612) (lf 1663147) (lf 1663147))) (node (node (lf 43433863536651) (lf 95666437472300) (lf 7010609516003201613862) (lf 43433863536651)) (node (lf 1387137825643986964) (lf 1135032458745249799) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038389123694614) (lf 1080987068085960758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023635) (lf 1022431475628900388) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 98964972617780) (lf 120959433146436) (lf 5972893719)) (node (lf 8389107757) (lf 125351037091884) (lf 8389107757) (lf 8389107757)) (node (lf 68725718605901) (lf 1035945568885194830) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 13959454800) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 1035940071326973957) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 123156979892270) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 9298194958719975735382) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375413) (lf 855761998686978062) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335889) (lf 3391851) (lf 990895278289027104) (lf 335889)) (node (lf 91277957943849737030778894) (lf 1117010364258517078) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353741) (lf 8486529193584326639668) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980484325) (lf 1022407285433204758) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288604689) (lf 15033491500) (lf 8560181059691454447664) (lf 3288604689)) (node (lf 34638307581975) (lf 1135043453861691399) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 1117004865827618892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991351) (lf 1022420481317765168) (lf 991351) (lf 991351))) (node (node (lf 1794203) (lf 1116991671687872517) (lf 127558247841886) (lf 1794203)) (node (lf 1564861) (lf 1135024762163740716) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 1117018059967332430) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 16846225512) (lf 3326217) (lf 3326217))) (node (node (lf 30239321546787) (lf 117653516173317) (lf 30239321546787) (lf 30239321546787)) (node (lf 5302231115) (lf 8486484154289517969454) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 1035953273654001764) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 108861181181966) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 96766955749396) (lf 548883)) (node (lf 3288670247) (lf 138546787237893) (lf 3288670247) (lf 3288670247)) (node (lf 59928820162573) (lf 1008906384169156660) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855486620552901755048) (lf 1022399588180606988) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1646761) (lf 3408249) (lf 96768029491236) (lf 1646761)) (node (lf 11215841098488869093392) (lf 1135026961791287386) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 123157516763190) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 1044959918455324698) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 918829990555516974) (lf 8117540273311982485564) (lf 14161191059)) (node (lf 1499289) (lf 1026919677798285356) (lf 1499289) (lf 1499289)) (node (lf 1117015867454570648) (lf 9150566957436944203852) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 206716307161176) (lf 15235252284) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120958896734348) (lf 1026920779524898870) (lf 120958896734348) (lf 120958896734348)) (node (lf 97926681115943860034904068) (lf 7527082325669036064814) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827491) (lf 126458870415444) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 8117306059743079727116) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 91269531746326) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 126450682986501) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 123157382545460) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 16845471756) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 108862657576996) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 138553498591356) (lf 12148170915) (lf 12148170915)) (node (lf 12544200349672429617172) (lf 8486466144289054965814) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 974899) (lf 122052435230752) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 1035923580867362862) (lf 118760007204926) (lf 84023517546404981246148614)) (node (lf 4093992987) (lf 112155823800364) (lf 4093992987) (lf 4093992987)) (node (lf 12765561280206010400794) (lf 9298276018015710412876) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1139548161054703836) (lf 1022431477910601798) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 999903581216882830) (lf 112159246417996) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 127008023044291) (lf 918829986730311726) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 8855419057754612645974) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162407) (lf 114358605185036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3539301) (lf 8117414153830718210074) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 123159664697430) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364581849158054887438) (lf 9298122882434240004148) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389533805) (lf 1022420479438716948) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956875) (lf 112159112134700) (lf 107763280150566) (lf 9731956875)) (node (lf 103915996995749) (lf 1117019159478976517) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 8855464076158700388406) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 15235055652) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 963869285229969460) (lf 114362497499206) (lf 10268893333)) (node (lf 16980091061) (lf 119852807913516) (lf 16980091061) (lf 16980091061)) (node (lf 139103322218715) (lf 123159932780622) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293443) (lf 1022439175700070488) (lf 3293443) (lf 3293443))) (node (node (lf 55528357437477) (lf 1080976069681348684) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047159881) (lf 963865983540953134) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 1035951074228093018) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522869) (lf 90169483231246) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598057) (lf 3539307) (lf 936853181466918944) (lf 598057)) (node (lf 105015240155279) (lf 1135024762902249558) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353681) (lf 9298194940028278063156) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211047) (lf 1022431474689376278) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456911) (lf 126452763508780) (lf 120958090969136) (lf 11879456911)) (node (lf 12282388647) (lf 918829986595848236) (lf 12282388647) (lf 12282388647)) (node (lf 48934106603593) (lf 123158993207372) (lf 48934106603593) (lf 48934106603593)) (node (lf 974951) (lf 1022435874480783408) (lf 974951) (lf 974951))) (node (node (lf 14698111115) (lf 918834384642424837) (lf 14698111115) (lf 14698111115)) (node (lf 12752224432) (lf 1080983764853276716) (lf 12752224432) (lf 12752224432)) (node (lf 123710025195735) (lf 1117024657037197390) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260685) (lf 78074720927756) (lf 3260685) (lf 3260685))) (node (node (lf 56628540203047) (lf 119855693643854) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214667) (lf 1026943872020545582) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404901) (lf 1080990369439416422) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227973) (lf 122055320911886) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 104463537258516) (lf 1335429)) (node (lf 7046832169) (lf 117653516222469) (lf 7046832169) (lf 7046832169)) (node (lf 100344237589254090412032012) (lf 918833285265195060) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909421) (lf 1022408384273760268) (lf 909421) (lf 909421))) (node (node (lf 1812045835) (lf 3187075) (lf 7969840206738331500580) (lf 1812045835)) (node (lf 11879702673) (lf 125359358771207) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369477) (lf 1116992771199713334) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507191877809) (lf 91266109194272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 95663149137925) (lf 122058407919676) (lf 7748434236364146507923)) (node (lf 1482921) (lf 918834384642424876) (lf 1482921) (lf 1482921)) (node (lf 1794139) (lf 1080987069562355788) (lf 1794139) (lf 1794139)) (node (lf 16712114393) (lf 1022431477373730878) (lf 16712114393) (lf 16712114393))) (node (node (lf 12819062927) (lf 1080963975053443126) (lf 12819062927) (lf 12819062927)) (node (lf 8412634141899923931268) (lf 1008905284254859310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 1035953265466703956) (lf 1876195) (lf 1876195)) (node (lf 3277083) (lf 7674638245168773726220) (lf 3277083) (lf 3277083)))) (node (node (node (lf 303109) (lf 3473755) (lf 103364159832086) (lf 303109)) (node (lf 3154468875) (lf 131950321729620) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898132620) (lf 1135006070466002996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958115) (lf 1022408384407977998) (lf 1958115) (lf 1958115))) (node (node (lf 9887797105876965343236) (lf 95666571689989) (lf 114360215797796) (lf 9887797105876965343236)) (node (lf 819754100241744018) (lf 1080989263820882020) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232775720983) (lf 1008926175512969270) (lf 52232775720983) (lf 52232775720983)) (node (lf 1666396739890462770) (lf 1022408385884373028) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12282159251) (lf 1116988374025961518) (lf 7674737355146901635140) (lf 12282159251)) (node (lf 1414164371881738282) (lf 1026932871938015276) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 9224371956933029675210) (lf 125351037141070) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9335178535360133824700) (lf 1044959921408114758) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 19327623184) (lf 981896877879017548) (lf 19327623184) (lf 19327623184)) (node (lf 1035945575462789254) (lf 1008918478394589230) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9003074083391570215076) (lf 1035951073959657558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375405) (lf 120955675049996) (lf 3375405) (lf 3375405)))) (node (node (node (lf 139271) (lf 3457383) (lf 114359544709146) (lf 139271)) (node (lf 1433647) (lf 1026938371710943318) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 8855419039062914973748) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693645) (lf 1022435872601735188) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 5637505029) (lf 120957419880486) (lf 1187857)) (node (lf 16443220149) (lf 1135033558861054054) (lf 16443220149) (lf 16443220149)) (node (lf 122609976631447) (lf 9298194941127789690934) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980582645) (lf 1022425978204897318) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563877013) (lf 1026919677798285317) (lf 127556637229126) (lf 14563877013)) (node (lf 4228309039) (lf 131948912214060) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 1135026961187029070) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 16846094424) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 1117004866834595916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 1116988373153251374) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 8486529214475047567450) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 7674638246268285353998) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253511) (lf 3441009) (lf 1044942872669356064) (lf 1253511)) (node (lf 131403384938639) (lf 1026940570734198874) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080987069898653840) (lf 918834384776822838) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 909415) (lf 1044959918186889238) (lf 909415) (lf 909415))) (node (node (lf 14027202705) (lf 131950455947308) (lf 7969849227131725791292) (lf 14027202705)) (node (lf 12282290327) (lf 123156979630124) (lf 12282290327) (lf 12282290327)) (node (lf 12691760790363645214744) (lf 1117004865827668044) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986798647) (lf 15235153968) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684845197) (lf 100064484245558) (lf 12684845197) (lf 12684845197)) (node (lf 13624713411) (lf 126458870415404) (lf 13624713411) (lf 13624713411)) (node (lf 123160269373654) (lf 123159664312404) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211535) (lf 7231790286609372577804) (lf 3211535) (lf 3211535))) (node (node (lf 127005338443943) (lf 15033491534) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504387) (lf 8486529190285791756334) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803303) (lf 1135039062526099568) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162439) (lf 82473304375316) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3440973) (lf 6125057704176870785044) (lf 90119)) (node (lf 127005875364007) (lf 126452897726542) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 9298239972726016966702) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789388457) (lf 9298240002412830916708) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1384581) (lf 3391859) (lf 14496235552) (lf 1384581)) (node (lf 8781505959783715651726) (lf 1080983764853276677) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107603027) (lf 8412634131997808754742) (lf 6107603027) (lf 6107603027)) (node (lf 7449731119) (lf 1022408385213284378) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 138547391594540) (lf 8117450201319434911804) (lf 5570207763)) (node (lf 135801968320663) (lf 819754091852234796) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 8855401037858544992332) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 1022431477239513148) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832607381) (lf 963870381587218437) (lf 14832607381) (lf 14832607381)) (node (lf 1613893) (lf 1080989262411497516) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 123159932780628) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227925) (lf 84671790792716) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3408215) (lf 8191345242015231868948) (lf 1597575)) (node (lf 11879653541) (lf 119855827861588) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301387) (lf 8412634130898297126964) (lf 121510062301387) (lf 121510062301387)) (node (lf 909387) (lf 1022425976460066828) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 3441021) (lf 7969849213937586257956) (lf 9597722763)) (node (lf 1466419) (lf 136354475212805) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 1026920777310175286) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085498367919587504) (lf 124807723647008) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12147925139) (lf 963865986829303854) (lf 8191237178713918963774) (lf 12147925139)) (node (lf 2039977) (lf 123157516566572) (lf 2039977) (lf 2039977)) (node (lf 51133398212635) (lf 9150611993433217990732) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 12751495230) (lf 2072701) (lf 2072701))) (node (node (lf 14966841495) (lf 1135007169977434119) (lf 14966841495) (lf 14966841495)) (node (lf 47834058006599) (lf 819750795330633774) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 1117019159478976596) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326241) (lf 8191210129628363997196) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1613957) (lf 3318163) (lf 118757322850326) (lf 1613957)) (node (lf 26941055131661) (lf 138546787287045) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232238784583) (lf 1080962874132299828) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859755) (lf 16845488142) (lf 1859755) (lf 1859755))) (node (node (lf 13758505101) (lf 131950455947269) (lf 127554355527716) (lf 13758505101)) (node (lf 11363464594523139899412) (lf 1117018060974129252) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103367511432038939215151174) (lf 9298140897932261146678) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 1022424878559035428) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 819754097153851444) (lf 8560262135479863541828) (lf 1253401)) (node (lf 1548349) (lf 117653516173356) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 981902372551442510) (lf 1810525) (lf 1810525)) (node (lf 210014640521278) (lf 1022438075651555408) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11208532131) (lf 1026932871938015237) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 95663149400110) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 9150611998930776129622) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522863) (lf 82472901722126) (lf 3522863) (lf 3522863)))) (node (node (node (lf 335877) (lf 3260777) (lf 11811553312) (lf 335877)) (node (lf 34637770711055) (lf 1080981567239487574) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226405969936) (lf 1080987067951743028) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177957) (lf 16845537300) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 119855693643820) (lf 8117423173124600873008) (lf 2214731789)) (node (lf 1499191) (lf 1135039056553410672) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 981896874993238092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547829) (lf 1044959919260631078) (lf 16443547829) (lf 16443547829))) (node (node (lf 1270064574753816586) (lf 1035926879402246196) (lf 122060286967896) (lf 1270064574753816586)) (node (lf 1564855) (lf 1026938369496236076) (lf 1564855) (lf 1564855)) (node (lf 1135030266232520908) (lf 138553498501198) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227913) (lf 15235530846) (lf 3227913) (lf 3227913))) (node (node (lf 1026919682161262724) (lf 5637783557) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638077641) (lf 9298122879135705120814) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 9150666044325327929434) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 8117423154432903200782) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3457359) (lf 8117306064141126238228) (lf 286731)) (node (lf 8486322024707362447494) (lf 136347495546885) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 51132727140421) (lf 819754093865517108) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803241) (lf 9298276037806919712880) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1646737) (lf 3539315) (lf 7231871364596804927524) (lf 1646737)) (node (lf 62125695688749) (lf 1117012563281772634) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586579) (lf 100061195911222) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 1022431474957811738) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 819750798618968110) (lf 8117504244514963456060) (lf 10134659219)) (node (lf 12282405017) (lf 963869282075574316) (lf 12282405017) (lf 12282405017)) (node (lf 136904298930329) (lf 8412697194487219961932) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440295513) (lf 1044938474623098940) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120958896783508) (lf 123157517213750) (lf 120958896783508) (lf 120958896783508)) (node (lf 97926090784102505085681668) (lf 1117024657037197356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958062288) (lf 1117012562409111636) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162391) (lf 9395503116) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3211609) (lf 972859988789952534) (lf 1335443)) (node (lf 15637815465) (lf 125353251864660) (lf 15637815465) (lf 15637815465)) (node (lf 130306960662733) (lf 9298077846437966217268) (lf 130306960662733) (lf 130306960662733)) (node (lf 614443) (lf 1022439170599796748) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 3359103) (lf 8117450188125295378468) (lf 10403045515)) (node (lf 417827) (lf 138553498501125) (lf 417827) (lf 417827)) (node (lf 12544200349672429731860) (lf 8043744286519220420662) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1085497268139327664) (lf 124809065988128) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 47832446984211) (lf 1026916381478387758) (lf 114361960628286) (lf 47832446984211)) (node (lf 4228358187) (lf 1116992771199516716) (lf 4228358187) (lf 4228358187)) (node (lf 12765570287955625001034) (lf 9298194953222417596492) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1711436585126035516) (lf 1044959921273897028) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 122058542629014) (lf 112159246368844) (lf 122058542629014) (lf 122058542629014)) (node (lf 98531217821732469624815622) (lf 8855256906177794457646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134550210374361710628) (lf 1135043453861691476) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227941) (lf 8191237151226128269324) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3424613) (lf 792718200034033690) (lf 319495)) (node (lf 33538393350157) (lf 981902372551442437) (lf 33538393350157) (lf 33538393350157)) (node (lf 43435743043599) (lf 1008923976355463220) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023323630321834) (lf 1022407285298987028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961448974183116652550) (lf 95666571690028) (lf 103365233573926) (lf 9961448974183116652550)) (node (lf 11363464594523139899412) (lf 1135032459483644004) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 122610110882003) (lf 1117015865104990262) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 1022435873675477028) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 98965106835508) (lf 122058944790596) (lf 2214797333)) (node (lf 68723570810925) (lf 136347495546924) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718556749) (lf 1080981565829988430) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195139) (lf 15235416144) (lf 3195139) (lf 3195139))) (node (node (lf 24741763391523) (lf 1035940073407561804) (lf 24741763391523) (lf 24741763391523)) (node (lf 7047028805) (lf 1026916379263615022) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 9298239994716249522262) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391797) (lf 936826793187606542) (lf 3391797) (lf 3391797)))) (node (node (node (lf 598033) (lf 3441003) (lf 12616957984) (lf 598033)) (node (lf 97318524510375) (lf 1117010364392734806) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556881) (lf 8855464075059188760628) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906676941) (lf 1022408384944848918) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 125353251864620) (lf 108863462883376) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 1135043454599921784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061472918) (lf 1135019264605536332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 1022424879364341808) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 1116991672560844852) (lf 14698111123) (lf 14698111123)) (node (lf 12819341489) (lf 123159932780588) (lf 12819341489) (lf 12819341489)) (node (lf 6376087631) (lf 1135032458745249870) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 639588115048153100) (lf 3178765) (lf 3178765))) (node (node (lf 30239724216359) (lf 117656670355534) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107537483) (lf 8855419035764380090414) (lf 6107537483) (lf 6107537483)) (node (lf 108807456308923179341512744) (lf 1080989269927788644) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3547567) (lf 114358739402766) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 103364025614356) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 138547391594574) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 8412535051706494795828) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150634525732254580904) (lf 1022401787203895308) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793767374980) (lf 3424633) (lf 7010609514903689986084) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 1135026961187028999) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 1026920777310126134) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992432) (lf 10335576090) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 95662746484741) (lf 118759872987196) (lf 10403111059)) (node (lf 2039991) (lf 1080962874132037676) (lf 2039991) (lf 2039991)) (node (lf 1117012018962432152) (lf 9298140910026889052236) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 206716307046488) (lf 16845865020) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10403111055) (lf 1035927978779656246) (lf 10403111055) (lf 10403111055)) (node (lf 125907840311491) (lf 810743595673223214) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 131956428636244) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 8191093036038052151308) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3359067) (lf 7010555464011580047382) (lf 1089541)) (node (lf 368683) (lf 126452763508820) (lf 368683) (lf 368683)) (node (lf 8707854109071898132676) (lf 1035926877187457076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 1022398488803180558) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 3473791) (lf 7969930278730879074340) (lf 1155085)) (node (lf 12148170899) (lf 1035953265466703877) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 8855401025763917086774) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 127558583386144) (lf 811091) (lf 811091))) (node (node (lf 10256777044238889312262) (lf 1080959575597105157) (lf 120959030493246) (lf 10256777044238889312262)) (node (lf 4228276267) (lf 963882476215304236) (lf 4228276267) (lf 4228276267)) (node (lf 12765570287405265141786) (lf 117653516222542) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1139548161054703804) (lf 1022435875957178438) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 158331889188880) (lf 963882479369502796) (lf 158331889188880) (lf 158331889188880)) (node (lf 963880284776317062) (lf 918829987132964910) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041039229092) (lf 9150566962934502342742) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211559) (lf 8117540246923703418892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3359079) (lf 103364428267546) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 123159664312327) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364644900102929465358) (lf 1008926175378751540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 1130511268542185492) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745239183) (lf 5234851845) (lf 108862791794726) (lf 11745239183)) (node (lf 99517816152213) (lf 1117019160351539302) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 9150611981338590085174) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859763) (lf 16845668388) (lf 1859763) (lf 1859763))) (node (node (lf 1253527) (lf 963869285364187188) (lf 118760544075846) (lf 1253527)) (node (lf 2072765) (lf 15033073708) (lf 2072765) (lf 2072765)) (node (lf 15101305051) (lf 1035947767908483150) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 1044959922616074328) (lf 3326211) (lf 3326211))) (node (node (lf 55528894341157) (lf 1080976069815566412) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 981880382318870574) (lf 13490512069) (lf 13490512069)) (node (lf 8781695141208057757862) (lf 1080987070501879898) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408183) (lf 7305658328797149446158) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 1044939574134423584) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 123159933132890) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080987069898653896) (lf 9150666023434607001652) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 925807) (lf 1022435872735952918) (lf 925807) (lf 925807))) (node (node (lf 14026940559) (lf 126452897726508) (lf 122057602613296) (lf 14026940559)) (node (lf 12282388631) (lf 95662746484780) (lf 12282388631) (lf 12282388631)) (node (lf 66526426882133) (lf 1026932871938080844) (lf 66526426882133) (lf 66526426882133)) (node (lf 974935) (lf 1022439173015715888) (lf 974935) (lf 974935))) (node (node (lf 10403094669) (lf 918834388467810358) (lf 10403094669) (lf 10403094669)) (node (lf 1597507) (lf 1117012562409111596) (lf 1597507) (lf 1597507)) (node (lf 15101321435) (lf 1135039055815114830) (lf 15101321435) (lf 15101321435)) (node (lf 3293453) (lf 666609712812425228) (lf 3293453) (lf 3293453))) (node (node (lf 88858040197222780681601030) (lf 119855827861582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 1080987067549089838) (lf 13758980291) (lf 13758980291)) (node (lf 136904835916005) (lf 1117019166458445926) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260741) (lf 127552879132686) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 8191237155624174780436) (lf 1597573)) (node (lf 11342766245) (lf 117656670355540) (lf 11342766245) (lf 11342766245)) (node (lf 100344827885064449117683724) (lf 918833285667848244) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893027) (lf 1022413881831981068) (lf 893027) (lf 893027))) (node (node (lf 2885787659) (lf 3219847) (lf 8117414159328276348964) (lf 2885787659)) (node (lf 16174686383) (lf 125359359058020) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369429) (lf 1135007169977630774) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856689) (lf 124805710135328) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220629) (lf 95666437783598) (lf 127555966140476) (lf 1220629)) (node (lf 1482905) (lf 100060793061420) (lf 1482905) (lf 1482905)) (node (lf 52233044189267) (lf 1117015866581385292) (lf 52233044189267) (lf 52233044189267)) (node (lf 16712016089) (lf 972881979761164350) (lf 16712016089) (lf 16712016089))) (node (node (lf 14966546575) (lf 1116992772072472630) (lf 14966546575) (lf 14966546575)) (node (lf 1026930679425286276) (lf 8855247898978539700270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 1080989262411497556) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 96766418878476) (lf 3178785) (lf 3178785)))) (node (node (node (lf 565253) (lf 3490139) (lf 104463671476246) (lf 565253)) (node (lf 352291) (lf 131950455947348) (lf 352291) (lf 352291)) (node (lf 8707854107422429315212) (lf 963869282075836468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056431) (lf 1022425976594284558) (lf 2056431) (lf 2056431))) (node (node (lf 9887797121270128132100) (lf 100064618266629) (lf 8117540260117842952228) (lf 9887797121270128132100)) (node (lf 1482805) (lf 1080989262411497479) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 8412697182392592056374) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 1022413883442593828) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 1116988374160179246) (lf 8560181070686570725444) (lf 14429642899)) (node (lf 1414164371881738266) (lf 1080976068271767596) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 9224371956933029675162) (lf 126450682986574) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986864223) (lf 15235334214) (lf 7986864223) (lf 7986864223))) (node (node (lf 158331889188880) (lf 981896878013235276) (lf 158331889188880) (lf 158331889188880)) (node (lf 1035945575395639430) (lf 8486421103894734667822) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1080987070233444438) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 122055186694156) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204807) (lf 3506535) (lf 127553684439066) (lf 204807)) (node (lf 34637904994343) (lf 1026938371845161046) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418129) (lf 9150566944242804670516) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315693613) (lf 1022438071625023508) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 8926167084) (lf 122056931524646) (lf 1140973581)) (node (lf 12148056213) (lf 1135033558995271782) (lf 12148056213) (lf 12148056213)) (node (lf 118211661586583) (lf 9298239977124063477814) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 1022431475763118118) (lf 16712114405) (lf 16712114405))) (node (node (lf 1777817) (lf 1026919680013271092) (lf 120960238452816) (lf 1777817)) (node (lf 516151) (lf 136347495596076) (lf 516151) (lf 516151)) (node (lf 139103322218701) (lf 125359358771278) (lf 139103322218701) (lf 139103322218701)) (node (lf 3547567) (lf 1044959922884509788) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436579) (lf 1135019264605519877) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1135002771931168814) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243941) (lf 9150612001129799385178) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391803) (lf 8117360104038119899150) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384583) (lf 3457393) (lf 13153894432) (lf 1384583)) (node (lf 131404458745999) (lf 1026940570868416602) (lf 131404458745999) (lf 131404458745999)) (node (lf 1080987069898621072) (lf 918834385179476022) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7449927759) (lf 15234940950) (lf 7449927759) (lf 7449927759))) (node (node (lf 936845489248256140) (lf 136347495268357) (lf 8117423179721670639676) (lf 936845489248256140)) (node (lf 16577388711) (lf 1026916379263352876) (lf 16577388711) (lf 16577388711)) (node (lf 12691900403601495359512) (lf 1135019264605585484) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986667575) (lf 16845766704) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832328845) (lf 100064618463286) (lf 14832328845) (lf 14832328845)) (node (lf 14161584323) (lf 131956428636204) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 1026938369496236116) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303))) (node (node (lf 127005875314855) (lf 125351037091845) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 8855464071760653877294) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404873) (lf 1135043460572610680) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227975) (lf 84672327663636) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p39215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x280a94bca7f14fa025a8e1c56d0ade352a795c7ad0ec924c694e85fd0c1a08c494f92970c9618fc1b6837306520c5c79586ab1dfe4a9c8e189311dd60a0c12f892e92630ca48db92a106c224c2953c72508e211d46af8d192472374a3b4c769024621dc3c451ed80ee47b441952a3a5461d9a952c8312547224440b529d8c7e4a72950c64b0c7e474c04b805305151ebe44887aea53f18fc301929d86e61a9a94dc0f7012d4a5e1b692971e554a660af8096a52f0d7c18b8cd8a52b15bc6a9529385460a8404b528b846e0d341a05285a4b645d2941c341187614da921c49107060eda61dc7e70fde2102435c35f24b920a644c88288a2b145463d8671185a4a4c28a8c7b163208dc3368c710b2a19c4616866918ee194461d867908ba18c443588b11096201443c869918920e342d8824d083d486e3188695243621aa916c6770ada1bdc921522982be08b4901c0fd012d48063f787e68a2b145458c48af8fb62176440885c8a2b145445888a1069a19449419229185a15346348c5f0aee4a12451c63124061f8a28ac51518be22bc451857b245a4a2c62948a38a2a317c63486390c6e05b445147c786be480228ac237245a21ac3288515185a19bc63885950f8e18c2949c3ed18754a4645787dd251f1d1435a833ca51b205c232528ba44a30ea277c45b09dd4a268d188a0a50f1a5c1468282a50b18e431b854702da1502941c6510e5148262cb9208a5031bd433e8742a4ff191436a8542a4fb0ea42e1527b8cd21cda93cc3e3012d49de3cf8799913a1e6293ac7a524e747b403b527189121322937c139012d49b633b8742a4d71a2c355526990e218c2933c68b050549962aa87390d8a14f2451c5570a811d663ac88a2a4c7117434c52178cc2485a3b0c76111421caa916c683187520e641c922d106f20dc3b088a10e5149864588836a45b14cc29886272459497e3418748a4bb1be43a34839915e22cc3b08759114220e4299925b8c421ca292cc67724af1be43a15255985a145691c8c3a8a2314440498514a4a71c2c0a18308a4a3198492644ef851a1a62274c4ef0d9a13a2927c6850df20d8c3a2524d8e52492e3ef92498dea19f43a245c78b2e171a399c6610e65491e112821f0b6d49162cf85a30415490e8bd8742a48320dc435852f0d6e18c291fc76110d618c291ec5790b1d21b6318826910da22943e1523b8e6218c445088b110d520fe14f83748ebb1d7441f52398cc2153491bc56f0e5222843b08837115e464a91ac47d0a5d48ce452883887f70fec1fb8034a4631d0c23ec47d107148be90888b4a45b1acc3a1522b8b42168c01a52298ce21cac63d5227892215ec2a252258dee15c43a15223915220264408808a443157c338873aa43f228c452887aa43b45c443c521b916221e290cc4870a9214ba90bc8af0ec222842a68728a42b19dc3a247dfa3ee22ba136c5970c6221b43ac87c310b222cc13685c708a21d2a3e3c3f318751d6e2cb87df0fc61d643ad87c310b221c413687c70b8d484e36c84f08f8f113c318475f8ebe1f1a908c89910b5483e11d8268a41b08d41478268a41722d43a15179a2f218c2904c3a90b8d20ae42e88811055481e2b78c3aa3eb1d2c8fa8268a40b18c441e9203910221c2900c2ad067947fe11d82ad068947f624284c6a3f71244385857b028613c28fcc83723ef22c445047c591021f128fac7c5110222da8f9c2090d1a08328f8c10f025547be02b82090d1a47128f6c8770ed147ae1bd83b8a3d3011410f81c703c9479e0a78105024206ec8f2c78523c7227c3d051e1892214fa8efc0e7036d477608a81130db5184e3848612a3b7010c0ad8096a39b17341ee91cca303071c0f1508180b2476a83ec34d230141ee83d9081078641f283dc3c9079e41ea8edc381076d0efe1df83bd23b30f5c1ec8436a3af057c1f491d2a3ab010421980c8a39b015c8e651d380ae088c04b51d187f2193a8e7c89f0f91473610680330775472e02c83dd012d472684686932109471e35c86b50c62171443688a510b11eb644f87aca383015c8e051c5843e015c0e3820ca387015c11191c1841a007404b51bf80ae088410740078022001c000807707561d8c3fec89d0ff911a62348096a37b1d844508730a3771c8c33686e30e6d46e6391856306ae1b7439c51b7864e0ca404b51b587ce025a8d9c6f7090a46c68d7873111421d843ee8885067a18b435e51af8c3e188c8d6c6bd067a46ae44488990fc146a60458512a34f202c318875d10e505d6381850909cd05ce0b981750069469624887250a8a0ff41dc51a391621f728d0c2ad0df20d148cfd18b0e8911f63ac88b288ef11dc047847c836b050c0da51838b2a197c8c1519d828613aa8cdc59d0b6946663c988910efd465e39283f90a8546560a181aea3271a0c1f987430d6614ba8c8c7230ce20fe439e86c50a85463e1f08720a31b0e5c01a51878cc60d3c3955181a30e1d8445091810fbe1d6445987490c3a1caa8c5c8b3231322943ef51878fba22bc19f86b50e8d4616155833ca307075c2d851818682188c395517f906e20e43b08759114222cc394861d0e8545f634282350e8a45ee31888b322f3229443651778cc21caa8bac4870a9614ba8b9c37b07ae1b7c1cf5171916222ba8b7c75d1171184e2cf868d040e176a1dfc381077d184630880950c25) (ReplayFast.packedGroup 6 0x165400e80190cc601e404382e704124b8c1ad80830082007c0228047011208d48c287dd1162212c3de88a125c216c412d87310c82151c20b80db077210fc4e7826d13594bde0fa85c4a5df0d6c977866325ee243411a92f98d0a47da97bc35b008e21c41b38995121e0aac8c292f583ae4bce3ee88b125894bc611b833d0fba22c4973891ea5df2344976c35b25d7011c43888cd11de461432d8760a5d3011485452e78cb6165442587cd114216c416784ab0e614b9632d872aa5c7167c96b52e18b2a212c3de85ab04aa177414686a6a5bf0b2412a92dd8fa61efe44087bea5b70104023846d08814b661f99174a30b08ec8c252d78bfa1c0471a52d5a5a24b4e0f5828d04d14b462fe92918d121a9a298c4890ada14c28fbc72b23ee4a42407c881101d4b3e2b687428ec31d843ee51cf8952473a86ad0d50b824502443c2bd0db5214611d835d0679113e22785dd008e21c45658595110e241c32f829f064225cc0eb85ab1096214445888810fba1f4c9678375068e0c5c95882c8a59f0d944d2923b846e0d243e3508f8592401e42888810fa5221e22785fd00f200740438943041648ec920844f0bfa2b7434085dd008e21c456585950086011418b89a50dfa07d4154908f200e171442c88a5110e1af42518a48a58b1f34164523ba47649061908972a477011c4388acb03ae241a8dec6430d5546ae3e287e2a12346ac35e444f889e011476a844f008e21c45658f311fa7169c7b54f9b84263b9a764d2c500ed395e03b92c5018124c645887dd0679113e498844f0d7e01e400e808705ce395c56e86891c6a1a9c14f82089caf1b844b9804710e22b2c0418087010a0b9c04485bf2382006403c801f008a23dc4a18a170772036c483826d846a197c0eb826c9c6b1a242ea444f942e113c2b88ab114e626ce38185050e41113e22788f78d160a7c353444f808e21c45658079003a021c483844f15ba1c0434485d5062e0822227c65f003201e404180db1286007404385bf0416113c47b8931862e269247bc089003e01e42df83b90dea08d43418041008a0d8c0fa826d23ea092c1268f9a889f1bd432f8943046a1a0c1a38317134a0d8c0fa875b0f8d09b637a868306c607d47e99091089e09b2438c59d10e1216e45991890679203642d8899101921c636f86030b691b4e91b88d8850b0a14020804711ee24c43248e570d461b4c236843f0a8e2ac432d87251c6a236491b88e68da717f42ca87251d9219743698a9515ba241c1f782370cfa18c44388881107a285c524856f24311b4e32e85dd0b2a1c9436989b29c6b01040228e349daf22044284e359dfe3b5c1268e349d9316544e789e111aa26f433e82370cb60d344d689b30ade0fcc2a591bd2481395e1428041008e23dc2fe85dd1262165439286490c7e1aac21d92cf0cb60a7c72b89b391be26cc51b8a25069a08dc33e83ef0a9a48ea72bc7250da6273c46a89bd12261bd41a6854b090e0d848d882ad1c4b0c5c4bb46d38cb6010c0208045008e165436986c1071a153c2d48e251cae3b244278899114e1cc41a38251058a0b9446852cf8b2a2a5456e89e10dea19f414f865d07de241c4a1823706c218c44388881116e1d2c2b78a168ef7012c44e877b01a14b363d281bea59719f42e152c98f4e11923b3c8910ece01da3d3c81b03721fb43d352a988ca4a8e95180769e5701dc79581d898e7213c44c88a68d93055c04b428591ee0a14364863f0d5631cc15191b6a54f134c26c81b29ebb06fc95484fe9e6720b43c7c89d0f1d3a0628780968d93014c02c871f1d023ccc3644f41914a221c35e4f339ea23d042248e468d931b4402a80590d9213b44f88f5d097e3d02740c0551d010a1647b8c731e661c7c3518285236d1da63b480769dd706e4325d2a70f250a167ae8eff0da21b24325863f00aa014c02b80591d02391c77582851e8213b413084bf124d473e9638123105e1e1644f87849e6731cc49888f70e3e03ec23a84711e651dc63b891cf05314b1e1e685009e6716947ae8f331c694b1695087649ecb1e8c0e04f338e4a0e8c2b38f331eca129420b8cf4a587361c2a78d0ca58315342a58cf4a57f040c09952bd8ada15bc6a452bb9aaa15c46d852b99bb634842a48d9aa56f376c2b68dc2a56b06dc8f1d1e30ee14ace23a8096a5630aac1568c1a8fb322643ec48899132222435e47cf914a1f3a418c89110614abe3cf92ad913a1dea955c1b9255320c4953c8910f4520ae37d84c71056170a950c89f0ee14a56950856d25294a866dc85711ab94a7e1af8f6d86c22eca47bc93118e61b3c364863f0d4e1a9494f822d01fa23dc7b6809723a601642ea92a715bd23de47b8f6d808a011c7b68ed70b4e3cca4b3c34d0696234247bc0fd0d9208b494f86cf0c7e025c8e9802500b217541908373062e0dc495092a712ce266447b81d706960d7c84b52a79eda3bac2e08f40926331cc367863f0d820ca449886030d4e1a942da85b7045a03f40238097004a4a86116832103c124c6639863f126208b430786a698e71b2431f86c10c1a1a944b0c3e50e4124c6194893118e64a8478b82a312c131ce19489310c7e1aac9538f1706420d2c6394961864225848db834b12bd25861a58960a54f2b2c567809708ea37ca950cacb159e4a4a639cc73069a2c5294fc6c90d82057c390529d8752)) (q (ReplayFast.packedGroup 6 0x48cc3ac9284a63f158c39c531d8ce21cd298dc6390e694c661ab8738a62f0d5c9105315853a0a6c04b531385560d12988c5a9095a4c3e4118852a61b1984394530b8ce2156439a48378cc2153441b9300a613203c41e53078ce21cda982c5650ce21cea981c6710aca1cd2980c4890a9a4bfe1f7852ea597154c29e52bf845e1852954c48724fb0fcc2975269895a207c41d42998eca1f2c14c52658aea4866248853ca41b0d5c39b51ff871a16a28d2c65b0e61468611d8344a32720a42635073846a21d27e6c37b0775395e8bc8858916313dc38848a587de48623adc6870eb5227e02892a8913b00e472b48998ac2162a44bc07d20e520ae2cb882a8b6b16742da48918df649f2447c72524c90efe02c83be911b01648d2488b8ade464a442c35f234120462cb881091031c2c7e6487f809a4afa43bc5972595219e33d920c90cb0d748ff45a98b2a16a2090c03b0241170e2cb85c283b700f40ed41dd807a07720ecc03d03b10e4601f8390871f00fc1c74393807e0e4a05fc039017d02ee01c80ba817b00e405e40c18072030209ac04d026904ce0268132826f013409b4131809a04c2092c03b0249033e02580ce81a3012c06840d38096034a0fcc04f03f107de02781f683f7013c0fd4395807e0e52091c03b02450eb602883ac875f01441d743ab80a20eaa1d8c051076117162cb85c4909b229442647a991621ea242bc8b110ad1d4e43b87528fef21dc3fb47b190ee1ec23bac8770ee9212643b88668f0321dc3c0481990ee2062400c87710011d4644887508fff224443247f591221fd23dcc8910f711e4e44887928f0f22443c347ef91221ffa3eac7ef0fa91f063f787c090472124411480b9092202a43ac88124d121a6440887e909f226444b47d191321f4240fc899103d210e44c884e8fdb1fb442147fb8fda1fea41ac7ed1069206e3f6881a90071fb44014847908e21a23f5c8470fd51f2e42387ca8f77211c3dd47b3908e1eca3a7c89f0e9d1fce44f87f28fd3227c3f4474d913a1d32422c89d10891ed644e87b48d7b223c35e4873911a1af2437c88b0d791ea644286bc8c6321d4318476d90e618c23b5c86f0c6107163d481c480ef1db403b47658ed601da3b1c76500ed1d5e3b18076802f1d5c00b47538ea6005a3aac755002d1d463a880168e9f1d3c00b47e78fce1fbc97ec8bb0e9516ae2ca85aa8b5f16542d745ad8b2a16b22d8c5950b610e0602c83809c6b167c71a52db8cd64b6a142c7230509490e02c9242a4f71c8c93d51ef843e47ba8f9c05723e5491e2ce9246a3e3010c8f851eb80b247aa910c723244148963419224a44f1c9491351e18e4a47828c0c21f2301473611291cca3ab03ec8ea420980ae0822105c0570415083602b820c877701641dd43b980b20ee21dbc059076d0ef602c83bc841f015c10741e3808a078a2a0c7250a8114fe392853e8a8b1c942a2453d8e4a14f22a1c7250a8546462ac91908e731c8c39c43858b420e1206dc05301b5176e2cf85da828b01540a240c980820322095c043025516de2ce85b68b7716742dd45d98b3e17622ebc59f0bad17562cf85d48ba7167c2e941e1808a07820f4c04503d1079602281e483cf01140f3439d808e0e721cdc04707350e8602383a0873f011c1cf43a3808e0e8a2dcc59d0b7116f62ce85bc8e7b1c8c39e473b8e461cea39bc7230e6d1cd639187349f8701147e148718cce21c293fc72524fd491602b9244a2e7011c8b94f99849e092c7cc474d8e9a005a954c3c5255102ce059864ea5f71b6c08e92f8892b124c24a8034a5f3191c97c51cf82a200fc8e752f98c8a02d4915516f832a063c05480c8902319f42e244578d06115c3a5916f10210e061c083b8a5ef1b0c3658720a5af167c10392d6a5e31b7c301872084ab197c0eb8254a5df016427452e18d02492e37a874aa33b16542cb8e02a31f1bd437b8dcc9f9b15e48ce431b86363f3286acd670ae2370a83ad0d522a116d636f918f0b6941ce09d850b0e0613a427583d907060ee280dcd670ade376a80cc5911d0314347404fcd8632025a7e1c07f004a07924cbcfc32036112480c444fa0e63f34224907484db113c13687dd8642259a136c321050a09b447b85fd089e011c438924b0cc60c5c3ee8995157208dc1af92f08fbb020c043808511ee17f404491c1053e1a2c2ee8369050608cc32687dd128e0d7c97b47dd8b2a198c0eb82ab25de16ac970835f109e22c44cb88990fba221437a88a706861af439881610a4a120c2a3854313154bde331823725de2594978c67d23ed4bbe11b81d7055624c4970524b84da23dc2fe844f11ea0c5c469835f2496011c43892e511dd09b6190826ca5db234c1ae88cca5d7165c34086fd25ed09b6227804710e2259c136890d12be196c4e7c23b25d109b62278967008e21c44e7866304da24bc11a92e986c24be2136c44f12ce09b44e781d725d60d7c97452eb889e259c13689cf25d60c5c48752eb86c201140eb90a8939f23341b092ea84db113c4b3804710e201e400e808706b64bbc173820925c609b4486895f12ca196c11d82ad067a07d437e86810eb62532136c079010e0074227896725de0b9c10492e306b6011c43892ed0cc609b44978ab9046a46140fa86fd0d021d6c500426d889e259c97792ed05520d6c0eb92f1089e259c97792ed03ae) (q (ReplayFast.packedGroup 6 0x71c0f054ef83ca47a411585d4a6af176c9ab85d2a9db16f4115919aa9d703f41ba54e981f203f421d54e78d421a7432754e587f2154c2a054e3891214daa70d38b116952861c694a0a6eb121c2b79374a9bf1be43a2547da8fa224aa6ec3f90a79536e01781e4a9b31a242fe86a4a7574c042a693aaa9af4db43a146afa5261ab635786330d595356335846d0d4922462cb8890a9a71b7493d54d1a3f214d2a67c72923f249f2a66c72926761c42a65c2a90dfe1ea2a64c02f04114d3633c85970bc64d32a63c8a910d21a52a62c49109cd4b3e37b92cea9871d6439554c188b652fe2ee8694a97b179c38854bb8aea47823e4c57525950a56074829501764a843e454b98e8a18a419e54b78fa2213c44482cb093e1c52a5ac713109e21f2a59c7070ba50cee316833b1e8152c62fa86890d4952be283858ea95b48fc3de54ab90ea21baa54d3ed0e89529e9bd839b06f6139aa52ced71079528ea4f8422a94316a420d949f9016214aa4ec22b03d1526e1f183a2a9330aa43d450ada15e129c8565497916e203c229549585661b6aa49c237067952462ee828d0d2d523e0e38208a91b19dc37685e728f21d12a3fd47f116d522e426887aa913505445a54878bce16aca41d4830e2552162f385a8a907213444a5481a2e21d12a3fc8690d2d51f68b88742a8f70d2c395521da43a1d0aa3cd21d0d2951de5ab8b6f0a962e0aa3ac26703ed51ce07081b6a8e3051408cc11b02321b6aa37c68d050511063198641087510e6220863908711e9e07787a708c1512e1e183790246512c1c7546d8b8207e2a35c0ef1ec951a60ab822305fa0caaa33d2ab09f9519616f812aa8c71c7c1f486170b7a1c7c30c94618cce185aa2fc5850d55517637385bca8b7200c3cb5459871e1fec3bc5457a1de11447f0545588621202a29c0fb08fd5146098801303ed513e0b6853ea89b18cc320843ca8971fec3c654498d2645b2a23c095011a11faa22c5df0721186638f8618a8870f243b352138e16050c9099252a8831c2434682070ba950fe372873ca87b10a4219864e826b054408184bf026928964f4856f144950ee0138096a8732174437541781e6505aa1bc5b3073d50d60818122a86707240f254318b0a144aa17c4d926c10bde18082f70db51dde3d98776a85b1ebc3b980baa857041409154298f221e140915427801a02f2a12c10302461e0c3c7887e8f571ed43d554238136508a3bed2a10ef9508e06894230ef91e6e084816702661e4c3cd5423a54202f2a10c09d0176059c3cc876ea51f45c48d1928ea83f507443a87e3116e4a3aa0ec6b10d72216e42d8744a837089c0f25279808e49e2a0cc5b30745505e05380c8a82b213c38954138ada4e22a08c489090a3642a07c56d1ba5503630e8744a8171c54a04c7a91125501e0848130a80b038c0709064a807028c068540181de03947e553ff807600fc01e900aa7fb1a1411d91f6a7f70f447a453f99e6e3b842e08f56a7ef129c09153f58eca211c2f953f38cc61caa9f8c49509d54fbe11d826a9f9b0f5c7e653ed909e22d29f5c1c303b14fa68cd93451f994f9e2ca9340a7cb1f7c39653e382421e143c853e18d0a1d2a9efc2a927454f7610d9272a7b71bdc3a553bf8cba4efa9ecc3ef08454f5e3768746a7ab081c184537389e64dca9e9c6ed277947d634291f4a7a3075c2d553cf855222229e6c62f06894f2e35a874aa7930d2c8c247eb86a21fac3aa53c78dde22229e2c6e506aa1cda9e1c0e701814f060eb82c8a75319849d453bf871a16c29dec7290fbe1d1a9ddc7070db54ee633793b78dce466a9b7c6df26dd4ed6315852ea74b198c9d253b38bba4baa9d8c0a700694ebe3318728a6cb1b7c9b253ad8dbe4dfa9d5c661264d4ea63318b3e915f22bc17753a78df24e0a9d2c34f0e614e8e2cb86fd111141ce3439072a74322ac8c3539f8f5222829cec3d301de4e6e93a81b6a7330254048851aa72f12242438d80867f0ab419f420f8446083a9cac5dd0b6d4e4e3128742a723022c28d538f890a12b29c6c3f90ab6150a9c5c84f0e294a8e9518462a7131bb48bf538791661d6439453858cb61ca29c1c48726e94b2e1fc92caa703155c2c5536f8e024dba9bfc5f70e414df636d937b86fe0e6a8bfd17f0a5e188431387290fbe1d0a9bac54b250a45fc29788b326e94de63f78816a6ef45c429793758c4e1d0a9b9c5dd0e414dc62ee83a50ba54dbe2fb9246a6c70d5c39d52478ba61764319868d248e4d8c104536d8fbe1caa9b5c68d0ba54da60e481e0a6cf03dc14353658e0217dc39084f3064e131c1d285d30bb218cc8f99363838e16da9b0c37b076d4d7e1c6935d895a106c4048820a63b157c98e535ba10a420c2248fd0a6b31fcc1c85357844a08229aac38f26a71fec03b53518cda1b8c39a534f87b60f74390534d91224d2e388934990ae224a9a3d087210612fc81845b58c1216d29a2c66f0732466a9a1c8b324664c029a0cf4111654cfe3ae8872a67b0e34934533b8eb22252981c6dd26054ce622d8452a66f08c430a53358bc21c4a999c84f10754cc6143828904860832997c4c7105220ea996c2170ecd14ce99385328f97075c96242978eca1f2c14b532b8bc247fe32e91fea4d3152493488a4a65322cc91988a4a64f47e439853258cc61cc2991c5610b214c861c6914ca50b) (ReplayFast.packedGroup 6 0x36aadbc0fb2b6d46d611791b4abb3100cac055d7885a5602aeac2b50069574e07b847885c30b841c755d18aca50fa9c7c54f271d573e1f6841aab9b1b7498e55cb8b42167c36a86cb09ce57261ec83b8ab8f4ab43c780d10513003409842818512190c140426b8cf609aaae2c6b10c61570e2fb9440ab831ce439d86dd0dca1452181c66d060556fe45d8748a69b1bec27b934ca4f319ac11786a324f210daadec65528f5558e11d8884a43315ec90c4da78206369aaadc3cb06f2111cab15435829250d2aa9d553088e556aaddd273106613faadcd2a12af156de21680c8ab6b104cad9c09b01be02f2ad8c66f0b6d56be1bc9576ab5b111cabb55ab838607daad4c03f079649caad3c023003605741f28096a56b4ad405e55a587b6025a961c0a32585568e01c80ef2b43052caa7559f8e321c748ee559d880655e2acdc051273556663fe83b0ab2300c4ac85597813a55eaacac4030735564e04e80eb1d9255eaac8c4d9076d563ea2d83ae8b6716cc30b42e185c213f2ac6c15f0e3e0caaac5c5cd07ba0ee2ac4c3e3073d561e1ec83b6ab0b057c38f83e90a2d560e1ee83b6ab030dec1eb839aaaff10b423c557d87c2144aabdc0eb082202f2abcc09d017955960a79564aab7205c40a87ef2542556cabbc3c5075555d60a595739dd604caab8c231012d369e0a494291b4d55be06f84110896508aab6c09b01be0342ab5c6030cce1a9aab3c7852acd55a61ed83b6aacf1e840e0556582064792ab1c4c30755558611591caaabf4a843f9955d882e0e3caadc0110179510e0289442aab3006c0118096aaaf072415e55558032008404b5553878a111c2305551882e02f2aa7c04d27354d567a088590b8d0b46028837926a9079616881e4aa9b08c430b542b82560b4c17186da815b053ca1540ab815602b4327554b87ca056426a8512aa9316cc1ce554788960342a1bc3e3286d551613380cea9e3087ca7852c3889203423b4c03b0ed14b061bc85c107594ae61bf83a084ef09dc96192b884ef4b0495c427184e209dc3275543897e04ca3bbc0fb085202b406440bf817e1ddc9f55541807a053402683d527b954fe0a581091dd604c28d4c08f235154f610981c303b950960a49424800b20049398005075554ee076939aaa7319ac21f40b1816209c406d51e583724794091536187ae4d828dac0fd236954de01f83cd24e554d61ef842b073554ce05180ceaa6312fc73e484d8b56213442c552f815e48aaa96c055022e54ae0b5922aaa53038472055279c9a054475755258d861cdaa91c5e31b39548620880eb0181545e0a48da7820604c2638c59f18e2369c1c68d311e5f177c6964c718bce1784695838d1b4931b66368c710bc631ba796cf2d1e5e0f2c7a44f9baa2e3e6c769551f858a4faaa8ec153029e3972a8dc0e7013a02eaa0dc59d0b46506aa8cc15d0a35545e10d82171d793cb61e983cf1e593cae0e18f2aaa2b039c0778e28aa2710d41d0551185be540a71ec04f009638f2773c0a701b53b6676c8ef9042a3b9a76cc21d042e3b62a87c7950265543608291ceaa172024210548d8ca652326d3c59d0b3e36ac6d0cda10bbe369aa84ccfd19f2178467b550782663ccc27e550581ce027495a80baaa0716742d181e6aa0354046f685e71be954062f085e31bdd3a9e2d38ea6a9ff052c09954fd80a2013473854fb8d961b542cf85a1077213b2a77c3e90c2d51563178534a62319741c69310a69f3cc42548f5aa5773a9c2548eae908f16742d0839e8ecb211c3b251eda54202ea8f4c42b07be0e727aac0fb28a93cee07d847892c31b2c36183e712c139ee36586c3269d1c6e95e92ba8ba33cec7aa84bf1cf5173e2ce859f0126024430a43038dc61cf2143c6770dda1d12004c04d00123f1a0e5d1ed09f90496319863b050d04660e582bc80c3056426c81448013013c7ed82fd0011017e0ac84d900b70f6c28b4009823201447f685cf00123fac8b98e470dce1742004d4ef1f8a01447f6805b09b23fc425b8119009e3f6c2548009060616948f48fd50b4e3fdc38d9468801312a425b800900be018415f81250f1a20d427e54ef8232473617191f09c8f0dec1cf45cf80a23fb402d84d91fe2138425b8119009e3f6c1d983dd07b20f5c8e28ff71fd63f542d3830309523f148f886e70b1e2a72181c00b00be018427e839305c31fdc419405b8232013c7ed80511fda016c8e68ff706063fc41708093012a05140178117021e08347e48fc50b9e51a415f91e71fa10b861818ff100a23fb40278fdb239a3fdc1708a3182ae0512170c11900a23fb4018802f021e0eec7e285cf0ba21b9c1cf8feb095228c42d382e11fa9174602794691fb5173e0288fed009e3f6c2e786bf0dc245cc36f94ef1fd63f5425485a714610c0e0288fed023205641ed871d0a2d04660278fdb00a23fb47238e450606056426c83db05fa051401881190ba20eea181c3031fa153de1c183b6a9e7137c27286da8607013c7ed80511fda391c72294f709be139436d8303039653d40288fed1c8a391c27284df0db6013c7ed800900ba017ca799469057e0b4c7e294f9837e1e843c28120a9ef013c7ed80511fda53dc2e894f305fa3914723804f1fb6055ca348145056e046c36d54f7809e3f6c17e8157028a00bca7ac223041953ce2e685d10e4147c60aa91f0a9e3)))) (q (q (ReplayFast.packedGroup 6 0x5bbe95781b8a56b027407392b4a7c74f8c09856ed820a0482b75c1052dd3053ca7c56e7807600fc25956e5902e1fd41c856e38bc65b863778712adbf19e434b56a98b2e5aa2443c0310066221ab6ec45d2b9d5b6e25993d92db3047c05b818a8d230e342ca83ef0a92195c76b880910ea47fc348841aadaf0dac9ea56d58dce1812b69c0d701fd5b463a98794a4df06c40d780d724dd527ea4f93d8ad9f12b44118872ad9b05b42bb853ead97165c33f8874ad931214a04966ead8f19fc91f53d98a924f62b62c57923290aee15d8034ad870ae492945d98e121762b5bc6792d6d5b063e8884f0596129c38b56bf8c5e0d0ab5ec38d29095976a20965d0c25574633895d091631bc445856bb81de55d2a51c38d29465212b5cc65903ae179ca4385ab0d6a423a987c38d290a4c3c25956b788ba1a52a45c6790bce194c1c6845d290a522c34a56b58aee05b4a724c3b98765a6ab59c57702da06bc0d891f12d63505c0c656af8c562222b56d69f2d355aae27b8dcead531bec44456a790861daab52c5970dde597ab51c7b30ea95a86088812aad3f20ec4208889240218b41a2569d87c20e6ab4dc5492d0d51ae3b3946aad33101c34c545da8ba16dc1f1c3e30735474633591d0ad071524b4153cf8de64f3ab4bd5810b715a561f68422ad2703e406456918cca21d2b47c67924c54636373918cad1b383c70385e11c155a2e2f38e0cad1321a434c5683871a5a0cb43c4872d0d521e3299486ad0f0fbc29a567b8a9259eab42c7a910955a0ea5285b0ad0318ccb3fc641086d59f61f0839eacf7194c2f38487071a0fbc2d494a50a6959e633d8696acef17dc38085d4aceb065407c916ea31b19bc8cd918d0b6d59ce0ef8034acc753b4b31839a86fb0df41cd56718dbe17dc9b785b70b760f5c1bd866f073559be37884f70e2959b60ae812aacd701641da8034acd3088c105546f840e51ba9eac70927a9599e2438534accb015402981b28b9753c42e585b6acc753b404a83e303c216dab30c6ef0cea178c2e293490e25597e2438f40a31b077c8c654ed8b7a53b40f04d838dda1bdc6c15235a59e12242b69234acbb08c41ee861a8fb70bbc13487c50fb54b4e34486a925a638d2b2dd0a904a23ea2b2cced710d216ac1258696acaf5104b2ac5dd0e255246346828329221752b29c5dd0d2d4206a20861307ba490c8408542aca318a43a2564f8dda1be4655564d8cb616aab25c5772c93155cb23c49702e614fc2a0849907fe00d224bc49707fa14f2b22c59f147248aa234c46f08d1590e37696418bce58fea448286a8ff19dc32982870bce51fab1ec66916b922be0fa88af0bc24baab1dc68d2882081c2ee928692634db4450862912614b5696a92e2ac73184cac19440ac6f179cb1447c989221f22299c3ef0a9a14ca447c73b0c72223ab1ac68504760d8443a87e3107a0d1435d8534a95b0a3c11a94ad04b158ce14694b5a96a1a5a97ac34925e9213632985df109a58ba9b6d36d0e894ace23992b2ac6351ec94493c8ac5f177c975562d86d20dd2a49c2ab0692524ab15c7530f3a059a97ac2ab046e4bd419e55238bce548ab14c6f30e254d562cb9354a70f19549c356198caa5862a1dc0472875578e0a795e285c30f34170555381d6554a168c3c305a102fe10980bea857056ca15400580a200128f2c14f23c9467e37c919eac2319bcb085575821255d2b13c6ed29ad557e073955eac4b052c0dc54638462518a9f4c66f27d15076312941ca4d3121c93451e78076479ab0ec2ad2c39537e33b94deabff0564aff430182ae0c02afcc3c72bf157b602295ecabbf0f7caef52c381ca4b0aaa3c0e52a8d4b061e792c0aa870534aa1551f8426547ab11c14b2a09508e06f9422a8db085ca36461984621862a57c579295d4a162a59284a66b1bbc99a41c58b360712b10c3e10a2d580e0ac96028b6708ac2d955d186b257420f2c22903c9552e2c1954aab1b08c4ac6554987c655229f5c21327d552163299484a8cb056ca3248918cfe2242a58c6672961089e11381e2a80b0394a02540181e250029d4c6552751204637a881090ff052443f48778dea21daa47c21f291d002602580089c8f0f5c7234ee781e63b9ab0fc3e1108d0e061ec8380850b18dc14251ef838e47ba8f5c3d723d546060229180a33f0d7c8cf87c6ac3b08dc1af833cac37165c8bd9248a70f4e1ca6f55d5856e5752b0cd36d29bd18163029344ac2f1574181561587f2156c2a05613ab02174ab08c5f5296210ac8cd560fac22364c5ab86630cb2366c6cb86e32c1d584632f8b56987730ec1a1560f86ae49eab06c61d0c46216ab05c7090bb558261f4851aa53308b494c56078d1a175ab02c22703c1580e26d8144ac033d043eb82eeabff0bf42688144ab630e6cad8839eabfb0f9428b48638fe6218aafdc3d9077916ce1f185b286030c041958703028957e625d8447075557de38385d8abeb02540498209005e0512af9c04d029a1d9a9dbc1e1276e078aaf8c2170b4e070c0ed40b38dbe16da058c0f501b602c405955ef8a0a13a2a0cc3e3283150ee236847528760e6a9fbc10502a24fdaaf6d18129e21b9c9a255eba3c6477a3bdc79f001a1deaaf4d2a12b65579e1b48280abcb0984a9955e389564792af0c027073d577e02380fb085a025c013839cabbb1c0c27855db81ee) (q (ReplayFast.packedGroup 6 0x5ee62b78d62af6f5ab4bbc81610ad215b40d781431b7d5ec6bd88dd70616315cbdb8dd316de0d24b5c56fd8bce165437688b7116a3b5c42796fd11115ede1fa97b586ae46eabd9c69508ba3552bd8c3f50cd24f1462b97ab06b60d94bd68be8af5f0b1425957ad8d0a1bb43a288b32312524c5b757ab86ae46ec6e98669278a315cbd592f516dd5eae1b0883f17d15b662cb867d295559ee1b0941ea9470aac376859503ae1af43ea82c8a61f195c1f784872cf64c3ca5181612db15e9e334873aaf4b468c4255797848a0a2abafc6830e9546b61a491acae7722cc8c49492ae0717d435354dd8d0e0fb491f51ad9e3e46b2945c34d25164c928d9c3f32e05435641d969a87eb0d9c1fa91b30dda0d845fd94dd2e6e370c24284f721a95b0614f8280a9bb0fd46ed848723660c2c63586ed05560d845fd901b29ba22d44598889278e48cc3158df90a6e14bca2083310bba5b02a6ec7430d06359a8d9d4dd07ea0c2c63582ab0dda370c24291b2a9bb0fd41858c6b05561bb4b9b8ddb090e46cebab919386922e0a8b2c64b026d435686a8d67244a5cec498d193116911363a987a487eb0d9c49843f18ab65372158c6852c4d0abe33e859706c2217419b82b1055e21d41fa83f1089a1d3c2e388770f6e085c0fb4931af2e46cc498830b2ebe45940b684f70dda5e9c15d97a3a716229a8b2d1b32f2e24c4185975f2f4645942ad97a505765afeb5f88a6af4b1214612834b05561cb4453884f278e22c468dd6fb1a3545968d9870d2f2e1444498830b2ebe5e8c27b9164aebf5e8c3768c4f06c20d2c155816d17c61cb445388a1109e45c4bd2855b1a0619846a483ed2ebe5b1c11b8b64af531b6415c83fd0a895e963768d4921021a0c6de8743278e15a4241853eaf47151c2a797a302da5e9484097a7ae965e9c5dec36117795e9e37696150ad25afc90557a5af4a30946748d1b05564894b8f88b4af4b58542b496bf116a48949408d60af47313c681834b02da58542b48d4916ca1a0c331962692635e5c37691b306165e9449884f72716229c45a940da81a1ca2498cc4f2f460d2c155866112620aeabd2c70d2f2e14448d986ed0616153cbcf97a3989e340c1a582ab02da4e342419756af43064477381b0af3f13dc89a579d872e0e12bcdc4fb0e29595e68d965717795e5e8d997378af605b48ca56c78b2e5b1ab5fc84f2cdd171e33e85c6a3675e5cb5f91b3090e1c6c9c452e9869a08dc33192e8a3675e5cb5f8db1090a0c2c62b834b05561cb4b9b91b2af2f5afc2a58db10dda12141858c5706960aacbce97572e6f229c1b0884f2d522fa4b9b88b0ad7f0d9cbcb8143061606bc0b0979b2f3e121c9c496bf2e91496e919875924b6599ab5fc34b05561cb4450926123465afcb33579f98ae0d2c155872d1142468c1a1823716dd5e6e2a58c5706960aacbce979b11415e768c39476af37468c1a1823728ed5e5e2b4830b2f2e5e6c2439388af37355462b97998d061bb41a593e50e855e5e2a58d5518ae1a0c376834b29ae198ca3b57958eb251eabc9c2ab18cd5e4637884f7090a20a442784c726e222c2bc7d1f103155e36a3d978916255e2e42786ef0bc64f1c24d8710af130d349f9578785564e7ca3d57858ca621d2bc1c70b0922050c2bd84ea8577153c98642b985720aeabc0c16d23c15d7ebaf8dbca3c315ec8f0528ba5124a2aa2ed67328b95c768c4971d22f15dfe29e81810a895df6022804305c95deeb7987e0aef34ca43a3577791564c32bbac6892c2521b62cb868103ea21b2b1ad2311149507e11d86852c6a507c19994aa836b0dac0da56138bea584c8cd5773a0524594254914caee3315c15684872ead5dbe5b7937516955db62b792a8aed72224bb4d23327695d9e1d28612ae7f4624b9f57658ada4e0abb1cbf70bce2fd2bb0c6850e895d7eb2b8be2aebb1c2471a574b8d0a5d2abadc6770caa4db2a42c5e7290a12943885481a9022282bacc47d24f95d563f09754aeaf507435e888924025d5645a94b8ad4b4924b5288b2a83b18b4a0e57538bc24cd49a48810aea3597c459574f8a961ca2ba6c1b3035e02bc06d574b8d062f32ba4cc570ade30d2ba3d117221212a480b574587ba13a2ba1c4eb09d2124c1dc574189ee2d92b9fd71d1e815cf60b69614ae770e941d486131bf10e8e1ef83a2ae73198468c53e3820605249f15737adf63752b9ac5dd0bc651046f654998de65262ae7c3e10745469e8d395ceada35b4409956ad890e5ab2b39c047008a16f2a2ed67328b94cf6243933cae6701ec01a573182b604aab97c711094a16a2b96c5970cfe0fcc43a572b8bea51029e3c597278d5ca605b8190a4eb06e40279274ae4f56048cd572581da08749cd56ff8c8a1b6ab59c2ad2dfd56ee1ea95baa9cb05b42ab857729ca5acab91d5d50db55c860a99504ae3f1214b54571d8c5a1ae419e56ff890a5bfab8dc45b0b111dbe3a6876eae33080ca4857178b4e0e42b8ac04100860632b89c50f0a0a0512b33c54b2ccd5c4636f94ecae1f1b142a1570d871a573ab85c5dd070e466ab84c7010ba55b6e1c696daae0f5b64259570587da21d2b81c68710e95c0622385c2adff1bfc8d856fd8e221274a4256fb8bba5102b7cc05700b2176ab7bc1612d895bce37996f2adeb0fbc21056f3855252da2e2c6750bc61bbc2e256f181a2) (ReplayFast.packedGroup 6 0x58c0b297b78ea63ae40dec7a5037706ec03581bcaf1b1774a48c66711ed332e665833706be33446589491114245c4bc5d22519295246bc48b269e4f199c2fa88f699970cdc665835f19a1332e19b870d2f160d7c4c78991199a1bb41b086550cee2eacb3d87291152228442e886922e249b47938ccb0bc6170c34a844719293c9e2bd87070d1a5c6479383b502e6489c326978d292209cc0d8578b866e1c341af898f13220d845d5978b2cf6332c33e8ccb0b2e15ec24883f12f9232143948c9511525cd4593578d8af605b40d78375244e0d4c326946905055e2e345829f0af63c9c1d9816d035e489c0d8813b0c9a035c04b81fd05055d0698687df24495c6612197189e4f1c1c2bd849109e2139c2e9813b2c1105bebe2816f1e4e5f2ab81c6672e053c9e19b816f19a21bcc7938f29170544d61f384789e5333446b386830e8a5f4c45b416faf6e05bc38685112ed65d0489a416faf6e5efc794870702de5dac79386f309220cdc5bf94df0caa5bf492888b511662dec2a7884f11121d6459d849b2f1a0fc489a87110dce134c2ee92469e5305bc79452518cee4e1a794d76b16fe2df4a6f8655116a5e2c926416f8de63ca40b786892ed65f442a797ce82df5dac24892510a9e05babdfd7b7066e5efab09c7070d12524cbc097d318d6156c2ca96131be55f562ad9780afa7124411b888502c24e346b396911a415f46be7930d114245c43a2868316955f3e248872516762d2c9c691d10d0605841198884a4a32df4928816e82e32df40b78b652492120cb5488b482df1c9447688eb16fa2cec33e9249271a22cc0b0817102de46244428865245608cc57e868b23a15f3645091710e8a1a0c64a57c98cc62c9abe2d7c50de65edc79397c91bb6597c459901b10d55f2e3868dc30a225e7abe4cf272f8a1bccbdb97c9090e152cb2e57c9af6e5f1ebb58b6eaf8b5edc19b8cd12f7f5dac59357b7855a0cdc1558c1506a6334488197b1869a2c9aa2ad4550689584e37386672c2549ae935886aaf5f121cb2f888911661f84435852306895dae11b834d2f124a2419e57638dda4dd464a5735846e5a4290cc3f90ab24862b48c3ed2d215c2e24284f71e3e2222b61c4870d061d2c45992332e7e5db41a385470e755a1e8c583448b8b07d42e2567b8a8e5e02b2ecf41111222cc453940cacaf178c2e154ed8dda49b2439c87309e6208c25745318a6252e623e92cea89f19dc96752bd8cbe1db2935c8b52ed622ca905d18b050d43562cf86111ed53c3e0b085690a813c061b08286977b075c9e89007059d295e14f926a907f13dc242881f109e20fc25849c185561bb442dc3610d0a08ec42d483fae1622c23a0c5e70dda52221fac3032f4e37ba19bc6ed289e5ec43a083f50b2a179c19b82ab107d0cdea2797b10e820fd42f385950dda0cdc41fd65f112a1c4a19bd44f2f621d041fa964306c2194c2d285950cee1a3c386833706162e74b2e8c65107e48fc44996e2907f0fcc61a43f58e8219dca2797b10dda0fd45de85651e02295c1b0835b289e5ec43a08bbd07ea1594376830b107e0aac33b86e30cda270432b96350ade3c3c5e68d61040e184cac092bd2d8653b2787c3ef090e1bb4b6c93c70672435252bc367177a151c376944f2f62121c1fa8741061620fc1558287116a222431588b3246614bc2b4853502c219dc91a881f2dce06bc226814314ad2ef61fa86ed289e5ec43a0830b107e121c5de4f019a3258d42b78d5e977b0d5c18182ab0cee1a3c376870d177a0d845fa973516f608dc1a486592cba184488c8f0f29562224290920a977b0aac376975706922dea41fc67706ae318c1818565184a5d24b1a4741a89e5ec424383f52f7e159418597b71e025d8c1fa86ed289e5ec4bdf856506165edc78085950a8e121c1ab967b0556597c44a88b32972121c2ca8889107620fc1f7865d2d0e229419c8741295520fe41f8bbca973165437682ab0f52207442588890fc24924a5c87450d0a595c1c697af277d59ee1fa944f0dda5ec4bdf856506165edc78085950a8e121c1ab8c2507de197441f967b173920fe1b2883e9e030d5c6f78c631a323c041ad8361107e2fd2780c3ef06ce0dd414f8b7b17ea08dc1a4866529261a1478088a2af6f513cbd883672f6d5efea2797b1090e0fd41ab83032f4e37bc185976398ce2dfca51c3492945513e1b383f50aba1bb4bdf867706ae0c2c18197c1055650fcbb183612f8a5bf43a185692f8e120ca2757c78bce16543768f410f522254425871111625af427997831a055f161fa855d17ea05b4bc08dbb1abe42049a68decaec70aac1fa83030cee1a3c14388b711665bf44348d190cae5f0c6af83ed08ba45e434a823b2e6a5d8abe1cd190d1e357c23b8f1b88ba3c6abe0c55d06ae0c0c631943f184a522c61a57bf87ea15741ab97a70616319c15583031bde165437697372d935b246df543f86ae05b48c84d1b86b250fa4e1c5690e8d270618597b70cee121c1fa83570606151c2b286ed184a27044e182ab089a2ef4bdf88b5109e4f1c68d8712af7f1d0c2b78ce8889b0aac24386ed050e22d4459884f111248ccbcd862b0b32166c75285350376058c0b2844caf77196432b8b3aaf6f121c1fa83570606151c2b286e324f61bb468e83ef0616319c15597b72f7618943a097bd911220ec29757bbac6a))) (q (ReplayFast.packedGroup 6 0x370c44288b511660d2424284f71e8231ac2ca8ead1be6479c33386e7107d5b265a58b7b29162ceab0bc45d1e9955366fe8b7f06ae1134aa68c672c270d2478f51358922156c1fc82ad0de605bc1ad8747046e2e0c22691349e533ca42cb86251bf21d1445b88b32312584a0b8c16f02e20da40b6816f06b60ab4bb58b7f15fa44d432a94df24a25a5cb1888b50a8e153cb3d83471626585c5b2818f0dce19bc08f883ead87153c92856978cee5862b2cc5e72cb15a1e3e882c8a9470d2c78f417182de0da4379816f06b605c4b0b82bb114245c42e594a315f905c60b7835b02da100c1fc938d2c2a489c366856924ba22d44598759055a5e240b88b650d125e42b0bcb3b29470ab4bb545dbacd6176aa1fc6550e514eee03e812aa73f08b48ed530b863e0c74949809708e21aaa54dc70715353c6e2ca939f27093a962e585952ea138d633b86831ac5332e02a805303552a6e2fa86890cce4d5c54d8e34953b199c2fa8cca9537523cb4b47418a3613b22e5c3632ec1126e8cd9581248d11361ab961682df0cdc2e5844d199a19dc24d8cbd0dda05bc1ab874119920c0c2b28c85153658d23a0c337089a172c666849b197a1d04a768a9b8ade3252226c49b0dda05bc1af844d068e0d5478f97708bf317ec2fc8096889b05bc54d83030a8e2a7422649fb809e0bca226c35f26160a1c4599189246622d440f82ad09361bb40b7872716de121cb2f976d28aa058c0b296e72eae16642cd89fb089a1faa54ec16f15360c0c2b2854706be4c2c14388b3116a207c45b8677055a126c37685cb046e2a744424d558b364eea674c16302ca06f254ed2330cee11dc6748a9d090e597cbb6816302ca5b9c2cc859b1d4a27ec0de4a9d9aaa3c6c54e4ce999d25db46864a9dae6a355254dc2ad26160d7c14396fd116619dc24d86ed153a2a6c6e9965f0c5a16642cd88852777058c0b287530f4a06ec752530b82de0d5c2e586ed0936375c24382ad02de4c2c18185472f7249aa985c5cb0936375c0b78def16fe121c15686ed0b2a1ea44258889100e1f8432f94a32c3a319cae88d1d071a4efc12893d8893705bc1ab849a9e1f5cec143449b82de0cdc24d8f0f2c2e3322892c49127753c3e19b85cb093633340b7855d0e825e04bc58cb0893705bc7878f1f068e585c24d4f1f86be0ab43769755283a5bca24dc35f0b9605bca1f849b261622dc45a8ed7109e5a1c3a096e31bd9126e0b7855d0b960ab41af943f0dda3c7c14387412c7e22d42ee87d9109e0bbcb3787152f8607ac6dd88892bee127424d958122493c7e15686ed1bde1654bc096c89e1f172c0b78f0f1e3e5f046334f1f82de0d54b0b4f0f86be0ab42e58f0f1e3d5a1e6f78d1d265637d2aa6c6e506be0ab4376855d0e7a44d431c82370e8d4c2e14392491be93c7e63388af18c53c3e1af82ad0b9644d40b786e506aa0d7c15686ed046e157439e86390e8e120c2488f1f0d7a3d0490088b3068a3c3c435474786be0ab429e85430ad20584b438746a26b2dfc5bd88afadfa0a1a2e5c33702de19a49e297490b964c2c60a45cb82de5ed41af82ad2e921bb419b816f0b9619a49e2954d2d8644d445756c398ca315c6318c251626121c32f83ef046e5b62aa6c35f2e921bb4386816f0b9619a4b6188af053e1a2c47b86ab08d65532b61c6ed0cd24f14b615749ae4e05ba5dec65f17795c9e2ae9774ae1708dc8cf48af855a22bc6f68b7b17ea524c0fa87e10fb20bba457c2ad0b2a22bca4983492ef522be5be88af15f944c611b8349233d172e0b78669278a0cdc2e58c1522624c2e65e848706ae46ec6649219a9462c9a898c33702de172c33493c5182a0aac376870d2f8a2eacb008b268b9748642e591309b63121c2428db09e3f1c3428885951e3e13dc6dd51ad916a1d2a898c70d0a220d7c376816f0cd215f438d913109ee36c4be78d4899975c9c2eb45cba4321a240b78669278a0cdc386930b2f920a8c8d686e30bea332ca5885cb2e9146b638683372f920a7cba582a306be0ab4376970b235a12145b28be32c030d2442d51ad8e1a144415696011b762fd45bd84f7047646b2b00c2ad0d121654bed96010bba07ac35297498bae0f6423c570b989e30d424297d8a6171c3490c851106be0ab437686890b3e05bc39183f90ab24c2c8e897a70d8a08cc1a3853d0f8e15a43f092012e1622ecbaf8d48ac231bb45ce8c57184a318c24385490cba1654a0f5219a4321c1c376816f0cd24f14b61961119965eaab08c16f2e921b8cb089350af575f2c376816f0cd25eacbe797d0ae9305bc90c97d2ad870d7c1569749186a5b0c62b5219afae05bc33493c5066e1c3490c857b2f920a84151832b02765d32bedc5950f521af4425920123fe524c59d57d9973a2c4c6318c250476197c2ca83ed29555f2634486a70d5617fc30097c908f15f5e344816f066e1c3414f97032f8a5f4ebe586ed02de19a49e297ab2f9e30d4be8cd5f29462d2abe7c35f055a15bcb6157abaf5605babe5c4872f555f1633493c511ee1804be4866911ee17fc344829f0d565f1423c57c981160caabe2c5592eeb0d5cbd351358cd20a7c34586a70d565dd489a537187da1a549b88452aeeb023406b9330999719a4371977482df332c0b741bd8ea606f29dac8a71142222493093b49997332c19b835f19a25d8ebb18cbcaf7f) (q (ReplayFast.packedGroup 6 0x59441a240cd855a0d7c0668455025d0e5e088966c853311b435641df8d12175a097cc612c262de2066c35f055a1bcc0b78397019a5dac097945d26b20a640ef85dd055a0d7cbb58b6315f612142e58bf5116a153cb548b3916e6115e34494d48533224c22b91711386503a0efc8b116c504be156835f2ed61bcc0b7812f26b215e418f940f08ae1c4c2ee81df053223a447394a2853311d42398713063a1c54aaa943b09e613e427d80db0b1600242a38bf5093a127c875907f204203b410e8299118a476a0efc58f0d5a140c15082a311d2077a22bc89511261d648b882bb0b962eea0efc8e7012d04be156835f093503366f481df1b7213dc2428a93152e0d7c15686f326b22fcc342823b295e1774436845b08da357494a8d1707da1d2c22b88b5116603344148889231213242cc859b068a04bcb15486d84760d7c15686ad051a21b4a0794d50ad21a248fa81f51bc921b65bc86ad152a345c332886d1bc216541c693bb0f52151c40e9675023e12c2436c6ad051a52c46f28d5d07da21b2a57cbf30d0a0d7c15682e72872379434494af1bc2199c37394b10bea11b454ec5b7291e2a72a57c5951e821ea4459884b0e9647fc2b4940f1a2d50e62cb943925d5528e15092b3290315e4a57858f0a064a4a1d9c5ff0e0e1a241d985d283bf1bcc173857926b22fcc34285cb116e22d442787130bba503c0ef8b78a81f158454dc46d0b19077e68b81df1bc21654b9a8d5c83bf345c33386e70b6e35740ef97351536165c6f25359853e58b21cbc2bf06be0ab4379816f0cee22bc14388b51166207c3ac83972ed60aeca07963f16c617ac24284f7111218b42cc8eb9110a479c0dd84b126b21e82a07c35f24a2151c14388b30eb20aec32a82ad2ed622d442788b710d222bc33b940f16710e5e1af8287116a213c15688af1bc20e5cb378db8a8bb0d7c1568de909375dac5ba4455aed6528c588439795322a541af86f308aa158492d83970bba58fa22ac6e7050e22dc434880f0cee1bcc173963f1a2e195c2ee85e31bca1c1c923849b1aba0e94ac0863308ba0fb4b4785bb0baa1154146948f01960da4092540f8de615e492d83fb0bba23a4473839716e14f9e3418d58a77716541c696cea67306b40d783691dcd0e661fc866f018e10dc18e839923b54c163429562a5a705ac06c81b0a4c705a409f81aea4b703140b58190872f19bc373919b072e16dc0ef918d092a57540938169027e04721fdc7110d2a13ccb8d43338cde0fec1998034a43305b40c7519182aa051289ac5572f010cde2ab816d0aee5e82199c397086d05be199835702e20cdc668976302e20cdc0b78333068e0d6c376913519621214bab82ab06a63052199c33702e20ccc8dd8cc924b632f42439191199a19a49e292191829496e199833702e246ec66491912e4e33328c8c16f06b6590a199c171066e33440b7835b0dda464465e854b0c560da45d5868506661d128c8c171066e334438691350a2232c427b97b1222d0cce459875924b60ccc3965135866e05c43768cd102de0d6cbea8c852f9a0aea892c6670dce5172758d60d26d918ae243862a9d5b228431491a30f8d3a9611d85c49bab08d414782569b77167c8924db18d1a52ca686c023277506f62cc859b037a3ac2557c79f0375171619e92890e610fd6344970282e32abc1ab85c5055a05c41fa8d0d156646ec379816f06b60da46ea82872dfa36ec68c940f2ef13436156816f06b6375c14396fd2376374a557c2ad02de0d6c0b885c5155e5dac1fa8db10de651dc5fa45c582e20fd42e283572f4e1594bd385470cd24f148dd82ad1b621bcc0b78369226a49ac2b68be31a0636ec11d868507de19742ca94aa8b8b05c41fa82ad1b621c3428886f302de0d6cbab85c52d4a18ac6e18df909ee15b41b486892ef249745fd8d21116a08ec342866b11125e445c188850b2a3ab435f83491be6479c41f462b8a962fd22e2d7c71bb50fd60b883f50c562abc1ab82ad02de0da42e28ab3237605bc1ad82ad0de634346eacbf71d4a37ba686c2872dfa22cc68c92330a925db46af4ab386ae4c122e2c16f06b60cdc6eb8be90cee0a1cb7e88b71ba6217443483030dc619b42e285651baa3434383865709361774bd94aaf855a1bcc0b7835b15662abc6ed8dfd090e0a1c1b488b511662fec444918910ca3ca62cc859b2f7d18ae0b883f50c560d5cbd385650a8e19a49e291bb02de0da4794513582de0d6c5f497ad18ad3ca615686f302de0d6c79484872eae49ac89a823b0d0a172c44288b5116614ac44491892c221654a498b7aa26b2bf41a48b9c9e532dbc5f4960118ad18ae15686f302de0d6c6ed84872d4a37e41b486890e0e2fec11d86850b9622dc45a87c5101e22242ca862b1be6199c2fa85d325a60e9480d93391acd2fd6b2e861f0c4a520439443f582de0d6c0b886f3055a5dacbb7417182e21bcc0b7835b06d205b479482ad226a585c1ab844d23220fd4b6497bb0cee0a1cb7e88b717ea34646af8869051e498a1fac55d06ae0ab43798bf72a9a0fd42e5848327cd585e386851102de0d6c6fe8dc3050e121427b88b51eb2222289ac16d02de0da4379835b09225e0489a92272a9a1574bdd8d2107d611dc6b38b8317f6585c8be4f2982de0da40b886f306b60cdc386972717062fec15682371e521a142e5885b0a22) (ReplayFast.packedGroup 6 0x503cb6a818f0b2215e40948516907f06f439d878b148e292c296835f0de60fbc332917d0fd316642cd97b686a30d7c4398744837b14b439d835f0de60ab43158351172205bc296835f055a1bcc315873b06a22b9457084870a520b2c11b96c92c2634cc63c85610cde1b9c3f488b5116622248c485990b360d140b0816502c61d4c0de8523031e1e9408f81bb107e3ad42bc8dce8fd31bccaa643518de60d7c156852d090e5d5c31585290b4a1cec16589c716a2528c2b783f32cba22d445985470fa21f6442788892466166c75c8537037605843d0818f0f5a1fa408f83512c520b34177821703b5271e0b7852d06be0ab4379862b2d4a14a439d82cb0e1a0b9cb0989c7277627ea5fac46d19d12da60af8a9d8af2145a4fdc6671a5e30bc34485f526b21b9c54e49c7846e14b41af82ad0de618ac24383ef0a925de4b5686650ada05940b189c70e8a52ac45a85990b363ae440f87d903765b9c3cf878f0e9a53fc4fd49c78e760b2c439d359093514b639d82cb019a14b4402cd9b0f162d5a2e5cdad0f162d72296c52d05961c348fa8b548a5b1cec165870d0f162da2294c52d138e20145ab873b05960d7c37982ad0a522d645ae8595055a2d842e588b5116622243ac93850a4a4c1459a84c915f1172e43585cb0ad2503c9ac8bb68a5321cc32e8b61025f15349de930d17ea14a44509171234604ba439cda3247234f2402c9c70e760b2c1af86f30e1a0ab40b784870c56201469485952cbe1af43d488b3240220743a2886b0b9618a42b483452f5e21ca402c62b090e0fbc2a496ad2cba05846b78595071a19743d48805103a5c1c21149c78a5a1cec16580cd138e2d5c39d82cb019a2d742ca873b05960334379870d055a507c32d9563116e22d445988890eb2120c9c285471e3e59fc5aa55638596558ab3fc23b25e60fac3a355638de61c342e58f1fa3ea3c7aa0fc73b08a92da68fa8d90938f1cec16580cd0e1a36248fa8d928a5b1cec1af86f3055a1e2c4e38b69283e366c6d68da319fe11b433585950cbe503c52b856917be21ac8be9305116a14b4444541f96d2271c3c582370e760b2c1af86f30e1a0ab40b784871a521654b2f97af0d7a1ea4459926b240220742e58569068a21ceb73816102ca058ca0f8561281e2b94439541f9a664d645e24d299a52381c9ddc46d0ac233a62c685910af259fc0af851696d3271c3c5873b05960d7c37983ef0cca2da46d68da30b2a45f49ac8bde96d319941f7878b0e760d7c37982ad0a92121cab197571ade16541c687a9109620142d882510845271e3c5873b059603346cd84559b220b2c22a478b869a517239dc2cb23760d7c39d82cb0de64eec3c59641138d272e1af82871166462445b86770cb22da24e3cd93244233da3c5c35f0e760a1c45991890f160b2c37982ad02de22bcb2f92211396271c31685990b363ae46748344a7770d7c39d8287116a213c459878b05961bcc15696fd0ac61ce4372963f0bce4eecb798f0f18894eee2a48f612cbd1cee16591bb0e754cd6320843ea5e71a1411d88748e770b2c1af93bb283e5d2499a92f32c7a1cec2b2856319e95d26165816f2442158c39c97a70dca30acb098b3ea83f5d240b792210ac65e9c69253bb8f160b2c1af86f3055a507c9dd933525e658f439d856316ad4cd6baa8563266a310c372927aaeab5e9c62397518dca1ce2979c2ad03ae524c1a492f2a77705bc2a49779090e158c2b493bb09e6162aa0fc2cb2e9205bca0f85630ca21ceaba4cd932e76367aa0fc78b07de0b2c1af86f302de152424385631ec2507c89b97a706d22ffa3c5d7490f160b2c1af86f32c8246ec6e985630e721b945b88f0f18b15d263c582cb2e921e2c165816f0ac65e9c39c86e516ea584c62e57499b0e3634b9dc5632f4d5c6e35b852d2e0708dc32c88748f175c9c226878b266a5bf61af82871166462445b867702e2364cb078b5716d35964b0e478b85960d7c37982ad0aaa46ec3c597a70e761ce42b485750c721b144358747116a18b411b884f11122da45ae96f3ac6e2d625b4c48516d222bc5b355638d06528cb2e9563116d5b3e0d0818eacff19ac23683e907c259fca6a5329a6521d2a439c18f037a162c08f8872ad93121c2a496a99aee5976a51856f2eb1594602a813b2565590ea51856f265158ae02a961180a606b2ab1c6b72e6947d62ab978123e94cd60b88d969e3f4d645eb488f8aee1e2e2aa888e8597558c1a3835f055a1bccbaa884f0fb21f44a2e885b06ae3c7cb08962905960b2417882ef042e4cd43c59434a66b070c99a5563868e51741ab8f1f2ac5585e1ea8766ac230d4c58d560da40222ec3f2875d091215b43a586270a6d58062a38590899311b42645563846e467c3418d44a66b1eec3d981f9266a076aaa6c2870e8a52ce3418d769e3f0d4c1ab83471e3e51741a38b1b046e467c3418c3ca95f19a447b4a97846e2a5aa51c6830ade1d2aa2ec6f31d594c6e29f85410d8a4c6aa1dc6830ae21d2a24dc68509353ac61b481ae9d5b0ab41af960d0e563ab47584455a26a50ea066c0cd08aa517254dc553153551760b7943b8e1a47d62ab857702da12742c5815d031d2d8e24e815f0b152a5e33b919e938718e432086a690db1c1c34685d4899319ac52b449d8b1657f42c6445588aa033224dc68317a5115689a816e825f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b84372886aaeab1be4670486b87e615bc33c84872d5a21d443588b706b6497aba8c6770e9109ae11a828f04d5533e243854b299d5d262ef8890ae03488cb6e56678c5e599ab79d7010d295b6e24396daad935bcc37086e72d920c2c66b56c98dce5bcc37082ad2d920d7cbb58b88ae371be475656e1914e213cb7056f386165bcc37380cd194d5bceb79816eae0f0d843a256f386161bb4b6486e70d8a45f4b7993752e0d5c5e0b09704ae0f033464b5705ad3647e68fc82baadfb4f5402f86128d3f1a7c32744b5807600fc25a56f3819a32fab6ad33b05750b7616e9358ada31bb438a48118dde4d2c40856cd8d0615bc3a155ff87e657fab64c6e70dc21b94704830b019a3362a42c8b7116a3b5c427948490d719dc2b783f3245a21d46e8883d116e14dc43581612d8a3382b56c23717255a96362917caa471bb4a4494ec9b4b367c6d585e11b493686a918da09b4736b46d785e71b455a8e43c889307f55a3e2f185df1c115a1e30186ac8ecb092421145f18eca17c2a42c6ed290959fe45294a5277d59061ed83baac6f199c301956b25e216d491486a4ac271124822557187ce55c2affc6832469530633b9234a6bb075c9df935d109615a4a60535d8b1a162c22d84f326b94d8e2ae9362abcb1bdc936519782da465aab1c577259555362b68836aa0f1bb43a154d58cd21cd2a60d261114951762ee908ea8a315ec1f8544d85523d02a1dc749250a22ca277c37509de1632a0fc8b127da4b3a795c2131e5550363c987b928a14f4604d80cea79f1b7439a53cd8372192ca8b53bd8e3a134436d53b5a1e6405425490eaa10f41fc84384a92009395e72b92ea820f041c25091e4a7234e941a781d72d0e229a9c6c62f08414c8e3ae9776a63712242b5927ca4f359346399384a4d721a43f14b538cd62d4a923c3ef10e943562ce90d4a3a30f3cb8b51a78e4a47428c6c0e32bc945f62ab96cca2eb1bdca1d4dbb8e4a36ea2e3c6f50b8d423e32f93d08237046caff461987d2186278fc669278907960e481e49d87197c9e881d7211d3ad633586a69a7b5d3407a81b29a53152c2a78d129a37158c0b68577263533a61f2847896d3121c2a593b50e62187c3108889107645d21fbc46d087a10e4a2683f72b1253520fec1fd10d92d4e23686aa908320ec4208889240218b41a14acd8cd61a9493c86aa949705840c549fb8b1a12743a3c0930e8d272e2f185e118dd149e1ac8526938f158c9a849098ac65dd2457c16d271921ce236932290a319c468d483f8dca0d5439c48058ac23d823f5c66d2ce51fa672385d28f6717d42dc478b811e4e423b7c3ed234d1d1e045847a8e77158c9b146f3a9021ab22fcc2ad10a1172e2bc858a8a5b5cd443745278ac65d42247c16d0359115611d833c873b195cb47439986f60e7219ad189246614b2165c57d035908feb2e8cee83b719dc34a41bd87be0e6a0b8c0e7273504be32b8b4282531a0cb484127912a224c3ac91712819033606681710e762012066c2ad0de60d7c0de8287116a1f642e5884f0fa21cec16580cd08aa08fc0b0816502c6049cb1b8f0f2c520bc438a85ed0bd61234244856d2eae4f3c935834b0b32166c2a389050eaa063c3d9811f03b60b32093c127019a08fc0b1816508aa0ab4379835f037a0a1c45a87d90b9622dc33b873b16c2291cb8d87e91111049e11f816108aa03341af81bd0cee0b2c37982ad2d2e1e2c32a9251025e0cd42a385272c3606440c79715073223845868b3516b6049c09480c5018e17e48c6448d829a541a11fc2ad06be06f414388b323120d1411b823f048218b49828455019a22d43798889091e12343798287116a1f642e588dd0eaa1eec3a385ed0bc607e417747478de658fa22ac0cd037a19dc1af828711660ab4379965f0c5a22140b1816502c2166c2cc84872eae18ac45788b50fb2172c427881f116e1f143df873b05961d1c22a8f0f2f360bc4b3789052da111562cd85990c3e18b422a876f0fd200f4b7389711282151c1b4818f1d86049ca324455920a11523b7c28f10ce09ac3f5825700721dbcad947eb807a5a8ca9e4747850e22cc379965f090e22d43ec85cb103e1524b7387e88b97013c02682f288ab24243f54399819a06f41af86f3055a0e64315878b107e2d621ccc0cd037a1cec1af86f3055a0e640b2816308aa2d844e58da288ab0a1c45988af2cbe2b2456687e887330d7c14388b323121cec1568345046e21cc4578b8a819b11540de835f24a2151c32a828711661d64a3d878b2d2e1cec16580cd116e21a433b8b0d11be23845aa89fb02c20cd40c894bb031e02dc5a98b45024e15c42e58b590dce1d1c1cc8b348e8f0d7c14388b710d2203c40486770de60b9c1f689c708ba586c2ee8453083e2d6c1d28387248e466c36686390e8d27ee5aa854706be0a1c4599189116a1bcc15683450c5a222424196cc938f1a5422e8b4488ab1cec16580cd08a921ce39d8b6087330e6406294c1231920fe1af85cb8de65902296d3cd0a6d14a6330970486a3165432e92f2837b1cec0de85cb037a14b4294835116ae1cec1af86f30e1a0ab45b0945d069604bc59a8b0d0ac211b4a0796d516d21642097c661025d0d460de852d0a521cec165835f0de61c3415682370f16366c1a888b32312524c1a28c4b02c205940b1935917be20fc67f856108da) (ReplayFast.packedGroup 6 0x205c50c8766a937179c6bb53778fd2076437093bb02dd48c6930937697eb1fa40ec96c90dc21b94918854702de21945fa542d819a337a918c68303b21bb491892a897eb2fd4066830b19bd4f9e23e96cca4af1c545d6c4f3110205ba5d1d17d02dd1fa60ec86ed0d8a4f9ca16830b2d224e0c3f486850e8622cc3ac82bb019a45f464147e9a85a0764b4886ed27065b243b2830b24ae4f9c16e86e70d7e03345d18ba9175a0e342bb8689229e526c3f456918616495c16e81d90dca5a440668bb2ad230c2c0ec96c90dca1a143768595019a0d84646874b0cba22dc97983ed193d50b692b93e705ba1b94362942d2d222f7c5ea8bb7106e45f45eb56918d0a0c2c0ec86ed2d921b94a59865b29ae5216066834d164150b692b93e705ba076437696c90dca0c2c2bc94b3285a1a143a188b51166213c3ac93850a8e162c2798714a85b0c2c0668ba6a7cf0764b6486e527ce0c2ca59948504ee4e144509171285952ce0668caca90b5b249f3942d11661d649729385068e151c1719218a85b076437687430d0603341858c8ea7cf05bc0ec4c99819a32629edd33d1ab9495e0ec925702de4f6c92b8d96a7b7076496496c8a4af0764b6496a524ae4b262f39522a4af495c9648cfb1b1a48e46a052c983b25b2437693831a524e14450917127ce1d0a92bc1d90dda1b946f48dad1a6652ccb1a51b382a603bc9644ead9dae47fa5eec6e51aed2f6e1b886ac90cb5214a7647658cb61bb42f09281116e22d44598ed7109e1d64b97938486a30fb41a8462f8cee1a145ed44ef8dda53b49f694bc847b05fc21b4239869a3ab20ecc1d90dc208e46b286e12366076411c8683047a495c1858cce87e30d7c3a5423d8dc2076411c86c50ad215bc1f88dd8847313bc37093ba83b3219437081d91b32347c15d81d90dc22e046cc96c91a3e0e34432854f0cb616544548ed7277e08f46b241d983b21b8467e886516be5a946c7834d2d92219432d854d0e6222a41f784ef0dc20d4416e8bdc83b35b2443286e10d8a076445493852ee2153cbc841d9af16219427786e10a9e08e40ec82dd160508e68d982388ba70d7c5d84239ad92219432d854f071a3b5c9df8595047a47fc2ee84ef0dc20d4c11c835b06ea0a7c0ec8bd084735b24432865b101208e42ca823d0dce1b8436286bf249218bc6b886270ce6174c2118e4704a24422317c87507d60fbc6ad85570a7a49942b493db1aa108f640483ed0eca04a211cc62f0ec9076676b96c9277e47fc10d838d10ca196c2ca86e10d8a1a148be81d9046a5a44bd041d99012196c15f97ab0c5e08f411c841b08460764075942caf57196c2ca85292f4321d41f78d5aaf171b84b6488650cb61654362978b19da1a0c43a83f32f2345f468a578b846e2d02bbdc23522f146ce459875910ca1b848d99789170146ce43296c911661d649729385116e46ccbbd886511661d6415d96c9270a151c27786e12d4a2fd468a577b8dc221941a68b5ea3675b24432865b09de1654370854b2ee213245ee8b5f046a46cc6a15779871a1dbabbbc23b23655dc62a5854d19f95dbe96c854b264d51460cd818a90cb1b84372945118120d84432576b8df21d2abb2c6170d595c06243838d0a9212cab56c6c50d7e15e427848658dca1b84432830b19c1219637286e11af20ab437c86e50dc236bcb64859510ca3744242934122e9219637286e128a230246d796c9249e0ab437c8595116e22cc8c4965f10ca37ac0b0922707d60fe41a88d34a8a31b9437084ef28a213246ff54518dc21b94a288d790ade15c46f58dd1226a37faa28c6e50dc234d4b648daf2d5a2bb457484ef0d1e1b142f89450a7971a0c1f688750fc622dc9e5833c8be30fbc2a484870cba0e342ca967f114a4cf441e883b1dae202443a881f23fe108c20d867d0966086c1e980eb02a217c2b56c6e50dc25ab2a4fc38d293e4efa848c2ad21221f1a435c5570b1913be37084ef10d6363c362917d1b3113be43586e109de5dbcb809765055a5dac5bb570186be5d92277c4ef0dc25a946b244ef89de5dbc2b486e10d8a5dc429e97010aae37eab80c6c52d925c041f886e10d8a5ddabb8c6e10d8a0fe4bb89777a2fa347abb8d6c92ede1b84362970122fa37eabb7c86b0dc21b9436294519bd645f46ff44ef8dc213bc3728dff09de5b24370945125ca5d7e1a68b80a8a35d7c33b86e1114245c43a186f90dee51441858cb8a8a35d7c33b88a122e21d0c37c976f0dc213bcb6494512ee25c046b257718dc20c2c64554518d8a5142bb7c4ef10d61b846ec44ef90d61b84b52975f0cee5b242ca84ef1b6e1bdc2428743116a2224156976489df1b84b52886b0dca37acb64975f0cee13bc3a488b30eb24b941a68b7689df1b9443586e12d4a37acbaf86772d92194c1ad976f116e22cc4348759270a4b942a383470af213babb7c86b0dc21d0c37c976586163312b80c6530a9e0e34b8082baaebf5d7c370886b2d4a379abafc6e11bf521ae370886b2ebe15bc6b2575faebe1b844358d98aebf5d94b64865b0a96533cbaf576590d61b843728dfeaec71bdcbb2545586c24bcc3a287490d6a14aca2a486bad921b84372886b1b5e36ac6a1867907e62d7c2ca834d2e0622a4972486bad9221ac32d854b246e5d7e3708d7506163274bacc35f24a121ae37086e51c1e35e4b6486530b2a)) (q (ReplayFast.packedGroup 6 0x383c4fd8dfb1bcd36ae2b189fb1bce0d5c98b873b2b820c0c69886511b5638145c783ef0a92121c1c6935c9bff19f411b86652c3537ee91c8d749bef08b41524df18a9a4c324fdc5570aee27ea6ecc35f2d6527eeb5a978113f536ee1f9931b2612116263bc8b3171e36ec11b88b3231222dc3df95d10aca0d5c63b830305560d2470283430cbe075c0b0972904b536ee70787591b764fcc5c74dbb869a2e3a19ac56d0912583419a8345116618a43a543ff85ba36ec91383ff2f51370675688b69b330f641dd4d658556171268fc6fb1105333e0ec87250c8a0ffcb914c698e4a5bfc2a24bf9890a1bdcbab4aab868e0d24ae042af82da2aaa121c2431bb205b455582af1bfd2e06a498aada31645d2555c55d26c60d5c31c970f0e71090e121882310161d741578dff1b322ab41ab8ab32376347c6f8969b0cba2aaa556caad1bf60abc6ff85472ee92ab66cc82af1bfe090c411880b0eba2e0432c8357156646ec68f8df10a925a6c555c1612db52aa62438888954f1654bc2488d818a10fa3b0c76106851ae6ae294a2884b1adc35886b923611076212862108391db62cf859d0c2d17e6330854d2de90abe157866317010abebaf82ae8b9351fc4504445857631cc9df42af888a37ec2e4836106be2fe4667876d1bee1cac37a836117f21a2c14f835f199e0d6c45488a110ba45c48d182af04660a0c0f58d650b8e5b3491283a50bf10abe1b08bf906be0aba3b6d72b28822e046f885dd06164b9463488a91dae423a2e4d17f0eda47da222cb81069a1114459875927e511161a682370cee19548fb836117f222346678365069a08dc33b8655155a2aa42e488a911423b5c43491a3154e37dca2086132c7617741ee8445061649b463485690556423c1a18df102c217ec9374aa7846e0abe1578d648b93223466795bd24110abe94086f5199e2aac55396cd055e37641a181610b91223633b835f0df21d144599189170221de1a6961c8ebf0d7ca6f4243848637fcbaf8b81048637fc45593f28b932ab455488771b825e0c8fd857b244e0f6c446820710da1724326875e90ef48946b2424384861db611b8b808487090c6fd867710a60d5c55991bb1a3e36646f886570b2a4efc3b683ef1bb21574ae081d71701175632a872a84872e041218df12f6a37fc2ea93a118d20d4c9ac4243848637646b283f30d062e0442fc595046e4af2121c5d50d16214c5568aa9170246ac68f866b14ae23dc23585dd048637c4847930b18d1090e2ea91ab1a3e19ac47b85dd07f2359414f868b10be2ab4554859d07ea469c6fb8243112237042488877074a5e7492b51ab8baa35943418b81046e0a7c33283ed23561db46f8859707ea37da2eac7e517f249ac66782ad06ba1752935c7e506c249ac2eac5d5170149ae1559209861631a28d5c5950cba0fb43b6517f8d0635922fccdd923f63702134c35d0bf207d48d58268845708ac0f148838cfe4822433c4890ada1bdc8bf47c3815200d23afc36505060c5498a45d5846e524c19e8c69068e0d340ec927b1bfd111632186f9199e1bd46fb86f71b821bac5568aa9088a2fe43098207048609141da966b0572050418444458df2333c37a8df70cb219dc11b86eb0d620d8414785d503d6219c3e187c50ebe45e445b88830e921a642228d648bab196418585d518d21774a49926b0d2d1f9e35d86b306c21f9c8d056c9819a32ea795c04f1e555af61a68b56a6af1a249ab549ba93610dab52c65b299d154e335846d07f2154c21b549b831210eaa2ac6a50d4e03f423c4ba3a1d6169c84a45ab8aae499216ed78323f60f6c44641d983b21b142d58ba305b91b961a392e485c7033464942dd83b25b2406686e505c60c2cb528ba928aa4b94453884f05ba526c66156a586160b8c0ec86e52d92196c066836127fa51561a68b2485c75b242ca86e50cb607642d584870a964e1445488a124c245c48d19455114e213c171856f019a0c2ca4d8c9b05ba2e92a2ac68528a91b9618586e497bb0dacb7e46e583b20b8c5ee856f019a1b9464f4bdd83b21b945ee569197c215c45e5549b8dda1b82a42d6bd18e60aeaa3fd171249d1fa61b1936c8b570c2c3f481d905c603342d547e986160764b5286e7819a3292370c5e70e2516ae651856f191d0b8e37382e303b216acb64865b0fd21b849dd830b019a32a433b94852c4d465e1b0947e8dcf07642d596c90dda1b9c341874311661d649c286e50a8e196cb1387e9069a51dc36291968dcf34ec171c1d902de076437685ab05c61d0c341949b27061fa436295630616324a171c6c50fd20764b6485ab11661d640b79563270a22d4427949b0dda4e0c38a966f05c60c2c65785790dce1b1435f84f3094a129c2738e47203d526e06681d8a6ef15e4273525787f205cc9134da38d8a495a2d5c1d90dce1b8437285ab26ee368ca918daca6ef16ac37287e926ee13cc4398d9aa6ef1fa42d586e51a8a4ddc6c881d90dda5b24b6688b5109e1c442ee85e11b52115c6cd53778b561fa437286c52ac6366a5fac0cd193d16ae2d581d917ea05ba918c0cd19b92fd63f481d90dca1b14ab18bdd861621960668cc68b570764b6486e517ea4ddc2d588651aed16ae37296c903b21fa42018bf5090e1bb4918884b103a21e444996e729361c4427c84fb17ba194c33b86950d2e16ac10c80f108c2) (q (ReplayFast.packedGroup 6 0x51b2036c007072a0e4425583791e71003e035806d0b3a04843c187890f321ec4a9e81dd1d0e3b9400791c302cd47a67988f211ed54666003803f0b3a167c0e185a70e9e05946ee4f2187ce4afa13ac0a701ba09d406d4f1986f20eaa13acf31014e014c020922b0daa1b5c096811d04ea2abc0808f312fde014c03580dd29fe04c425b8d9923320bb478c9543045a056c94d8f20a333040476e95431dc208b4ad34f3181da3bf278ec20b015938ee108821d043638ea765c3c528d53a5608291e49d1b0f149394e4f879249ca720cf1d04ea3b9a105c78500e31e840dd40079e62587c798980b1e624bdc2ce85a12a26001c7318e41000e01c410d8211043a38ec036980d041538ee2ce85a303c63afa105c59f0b46082c12e97c305ce5fbc7428e4f1c3639b471d93d12332545a742c59d0b46078a731c2110b3a168c0f18f9a80e3390400382110b3a168c73181e300e201b475d8f9b2f860b9c17e93cd1cf939060038f3125ee47a475d859d2a22391c7cd817b2f860bf47208e952a223e6cbe182fd00da084410d8ecb1cda55d47424e419eae086c7674007800e3d6a1d0d5b90ec5001e798800708066012003cf3125ee47a475d859d0b42608c97b8f3123d24fecbff800729fa3aec0a983a11c82603c7198763254255e4c0c8e5902f63a32c0cd1e9303205ec74c58199cb6392c22484471c6e067c7304e41b0423cc21d0d2f71e6247a49fd97ff29fa3aec0a9803b3031001ea7e8ebb02a63cc48f480470b3a168442383a1010210d4a8a980f0ec601dc950881b08c23cd471495791d1e02f4ad980071c8212fca978e74b01f00ec01e8039301e384aa7ed809301a53f2c11d5132a2960862ce85a12a255ffebff8f30b03f087410c95111da5607600781f6a6cf18f4323859f0b46088c105820d23a60be407e93669d97167c2d195111f363b2c10684bf05fa39b2c07d5111c355fd62ce859f0bce178c55d558980aa5fd227ec3d108c24a9427e52f79e6216742d095891e62603c97b4e7782a6052c73b581b897e072ac0cd39b1d756026028804f1db95406c048f38a5ef18f431a859125ee090c35295011ed5491610892451f3554a60779528ad7736542f08d929d2b3a547a48e7d2d7654c67ab95311e791236084848cb02f0afc8f858158462476ac09c63d0b3a18d42cf86112f5e1aaac08cf4908923cf2a95c1692a552d366b7834d1699603e1ef88468f37148c261879aa57f16742cf86a3257d603617e97c2b01716742d09588b0133d4c25f8e78b00f121425958058b3a16841d05803869630cac00d2ad25855ffe2cf91eaaeaf3dacbab8f4e8ba31744bff84bb097a39c2bffcf37098639da3bec77d01755e461ed9790955f1e3c55757fd81ce55d2bfdc6cb0daa5fe602a805909d95fde31a86c30e694ec602993b0aa0316742cf9500afeb043c91557f3834a13b2bebc0532fad36662cf85a11b315fc627e816f09fd1f0e2d185a100821f0abf7c22104e64912bf6c09d01d202eabf5c59d0b4608aabf4c21327355f9e3228635031210dca0b572384621c7cb9157e581be4f42bf1c0ef03715e761e097af1e595dee12893ea844b18f431a979d044a5dec3534225afc218d447b8a57044a5c8abf0c3172f855f7e2f085df171d5f76076803b27355f6e31e86472fb3014c02b828aa41b1b0c31a920cafaf010c2d185a1015e044401a57d3855a5f4611b85c4af9f167c2d1822504195f36b7780ceaf970384b779532af9339bc73e85c11ce15f1e03f81e2af8b18f4323837306da0a0a754d7c51d514fee9fd83d507a63d129fdd3fb1ead47a62ce85a123d15f1674f85c11d6d4aee95d8f6aaf87167c2d194f4a5773ba42e08f3e9c9b4aec72657c19ed63cc42d38ed49d4f3a9c75b4eef9dde3bd2bddce652a1a3a62bdcd50d1d115ede3e0825aaf670fa4bd757b184625c8abd7c22f0ed93b1e7668e1b08223b1abd6cea104963a8abd5c63d0c6a1aaa781ce211e061044783534fa69e3992b99c5a30b42020cb9957a984c23a7abd0c22504155e762cf85a305420a7c10557918b3e168426c83ba9d4f3a9c74d55258c6a5492446c6450c6a2232bafc5a30b425d7abc5c2ab06960b22777ce5309523bbabc2ced51dfa0934719577b844a491230ac59d0b3e023c0468614aebf05cc93f57578d263bf2ba6c59d0b46089ab97c2ab046e075c12a92dd059154be08b952e8f171e2cb94c3e508fd5c8e1f3876c8c8718ec32186a6ae1f039cb7fc14f036d5bf62bc84e8a5370f9494d5415a82a229ab7ac655246d5ace940922f0b8d586e0b78242ac1b00cc10283b8ab8b05bc51455a58af25d32ac8c6c5010a022427696ad0a355586b8289aca8271224a0955078cc2178ca63930ca9bf18343078096a8ff1afc3628eaca77f11ec2c294d4a743014c02a848ea6c73fbc22891549feb45848ad84491fe94d76381851aa61701f40408512a6131a0ca8352bd80fa020428b526b8bfa5c2292bc6632ef548260229560a3570f6cac88060a34f088c104517f9b7e15b46eb4ead80aa01642784e0f941a282c01a4dfb89221c0c6344de782da489a129c253017536ae25d84bf209535d62098d318896508a63bc0592b4909a63408268971f090c4fd8de71b56383c5c78237069a198c6fd8d311aea0fcc3418c770e565b344548e058d6221d26fdc2431b56) (ReplayFast.packedGroup 6 0x389c52e8043008a394420b900f095242fa728c043008a011c856900a9c4f021c0428083011209bc02280472166389c0218045082239442c090b709524032728c043008a430425490109c4f0114023857f0b0a42c420890ba93df02140218041008a011c0448f791f223e5c25484ab1f2627bc7ca4e17819a0c2c4d24cd38ada4eaa541c3ef0a9a48d2536cfc122a210448b14a6783ae49e2530c68329ad297652e90af218610442c190b894bb01140238417082642c42c190aa94a3165444445338cc214ca512c55d143f1b7498c49ef8afe146a4dbc043008206524d6c3a923f9255606689a4902326543f589a48e2f196c33188ee8da3198cbe8461b8136037c3be93d08803165491f87bd04a909be1378cd3012e28942b48cd3012e007c1b58401028626dc022804723f60ee4b6b87350d8e186c6f3440184de334c20080968c9f27e42b88a54880327a42b88a1e84df334c04b801f0ad255544aa826f136e100428d8735077247ec213c42714ed10062b4801f06d6050c4db84f30a0a1004909925307721b1ca2085dd035e05b40b089f513de193c54788e72f124cec38b464f8ade5582200c569136e141400f836b028613cc3858045008e081c1dc84f12d5a47ec24186d10daa518c02280470b76007c20081eb0ad206cc0d7827904fa05843278651135a20424fac563263126b69ac94af068e27bc4d6854f0a9626f24d6c731114e228440f9261095a26b44de838d14f926b6b4d856f135927be50b856f1529186ea2086390c9a16f4a37829f0c3509be4aa870b02860dac6698097003e0114023826f0cde59cc2dc86c70dbe5644ac5925284df15a4669809712aa09bc4db84f306d6007c4f787c90a0a186ca2083b9242607ac408c8110ade280450297531421204653e8a8915062a3c2ef881093df15a44db83170a351cd638f9440884f15bc4fc426f936e1c2c0a1836b003e1a2c33589ef0a364b5c1dc84f124261b1436886d50e3e3ad413686a504de1cd421394e693df158496d49b78e16050c27597430db25b5a4aaccd3012e25544db89ef0ae226b24f7ccd3012e25544db8e270ad215c4b9e89f4936f26dc2b48e272e7a29424aaccd3012e5554aac8a5d0fd6100c00f8045008e58e472889ef14e629842a78e1714ce199c438912511ca16e45368e6112a9385e3f58a730cc2153c3418045008e117415d95071152385c5364e51803e58e43f58571140a394450b4e618bba5b849d24e518576229cb8f82ab06162532720ce2714a215c44fa4e278ada15bc4f74a5d99a6025c7138e4113de297453083ed0cba239411b96c710964cac18b8a6c9c83334c04b8e270ae228041c68a05003e0eec0238e4109760c5c28b8a110c2e17848a34e41871a011c8a04e2b8aae05b40c64e27803e58e2711d6d51161385e36f8869297e16ea70ac54f2515384e1c691828fd71b8c3f54e1186b237760ec82b32ef9334e02980550ad20dac0d943d7812a024c1c885a529b604aa1ccc3d7073107f68f581fd26c11fee07295a88dfb1bf4a1c47b78ade5a923ced3ed2cdd1e3632e94a084eb310461f8c492826312a11ec007070e4d3a093c6ed024e1c4a09ec0410b4616849d8405d8d961b5402e84ec80d7003c75d405d87b253ea007c06f000e039c0708f31001e54547088f212fde38c470e806d1c4e0de42e0805d1c2a08f470b810900d604f41d7945b29fd04f60368e27096e130c25f8e2f1c56160c1f2815d0a2501ae00780e700ba3854037951501c2384479897ef1c3a3c84718806d1c4e1704035800706f2014c06e8e13027a12fc71583e5253108f6003806d1c4e0de4beb819f1c2638bc261813dab1e21fa02ec0e7001e3cc4a8a8f211c62038470897ef1c3a01b471385c100d6014ca97805c80d7001c2ce859f008a01ac55c405d801e039c0708e111c2e017471083310346388a035c5a71c35017602e80432b12003c0738f3101c23844bf78e1d2a2a3c84718806d1c4e1704003974d1c36169c1b7859d0b3e388c06c836117f90176073800f1c2e3cc40708e112fde3874a8a8f211c6201b471385c100a6001c2ce859f2e9a386c2d3805d1572068c9158e23027a0d7c669405d801e039c79880e11c225fbc70e8e1b0386001ca8a8f211c62384c082806d1c4e17041bc805d00de00fc04c80170ea6200c3ce81a525820ebc0b3856b1c5d003e79880ef01ba001c1c3859d0b460104113800f2a525f9c76680a71e0e08f4747806b2b12396c16291e6847b001c1c386450c6a08f4064406b81de003c73a8aaf01de003c798952900a60104053922b02025fbc76f806b02620bb4720400f81c2391413a800e872b15341ca427580a6010405381692455003e0298041014e48ac79897ef1e42168c2ce822700ba037413a80db04ba47a4036878d001e3b523c6c101000e191436a86d71cd204747368e6f1ce25f240c281c306f251b42a191990f6d01b62cf85a12b91003e00391e90b4e029c7988053008248acbf786cb0daa1b5c2ce859f0d8656240d2813f18d236640078e611ca21e3472c400f814e1b2c06e80db0dae1b0c36a8c69000e169c12e8053008248ac08097ef0b3a167c00782c500da3c3476d8f050f1b470c2e08ddc80db001c2d380530082029c91581012fde01ac03780dd03120324201806d0ff21fec3dd878d024612ac7718f390386)))) (q (q (ReplayFast.packedGroup 6 0x2af200dc8cb06be00641a3801b2c3a480445d807903ee1fac55e80b924922ae203cc347003e00641ab8ae304da19ac4f0838d064227ba00dc8cb06be1be4173801f0032006c00e8907140223ec36e8321295e02e44f482bd0bba23d42a3867d067e212c8ff88d500f2236447388e5890e5972465c8e50032232c48391b911d5232e0948677140a04a400c86dd0e6e1ce4338875f0fd608dc1af801f116e22cc8c4949312be252434888ca940b44c44b948e58cee0d1c47283552e16241a472c3470cee2394b858a01920e1fac47748e5868e00644728a01152e241cae688ea940319dcb8588d491cb0d1c00f838d06ae27ba19fc01f0b2a0ab41af86f9003245c48d187a90e96587419f8485090e15a40b088e51bf6239a4f7c90712e65874bd2918284731be411c45bd808a011c33785bc93d3006448389b78cd24f3a4b2d1710f99232e2ae895890bf0d7c1a697d28ecb4e9463991828dc31d7442f4559862e006200fc019062e007a27dc1eb25c507de0238acb10e22b8a00fc01f003202140418045008e021c0448983145e1fac43886df2ce2292451e85bb0b7a470432a86770bba18cc31d88df025225448c3834f11525a5c434835b250d04a61908018803f007c514812903ee29249728347136d07de8dc80188253007c5148547270a158c52440b98bfa52ba00fc8a122e2260c37c801f06be1d1200fc68313d1006600f801903ee00642ac80850106021c044826f119622a44508ed722e24a0405c8a368033156400c801f010a020c0438089025209bc4658765114245c498484fb0bba510450244fb803e1bb4a0a88ca8253156400c84fb003e1bb44b282372f1222a4453884f025225dc4f786e1133904a62ca812912f927be023897d0f6e262c2a995c492cb033400f49558082011c1fc855b2a71156604280870ab20cac46588a7109e156400f86ed008a011c0ec89552caa16ea4aac0cd132915660428083010e022413788cb114245c49408087010a020c044826f003e232c4509171261215644aa972b1409255600f8087010a020c044826f119622848b893091401232e00c978909f51566043808501060224137801f29da4c2450544fb803e006427d8347019a259c6ee88d289f7007c06688d30032007c37680850106021c044826f09f61564326c6770caa535a2acc01f11aa23ec26495c489f7021c0428083011209bc00c801f0cc2589c34188d8803f240400c80850106021c04484fb003e09bcb8d899e89f70d3400c401f8032198c00f899f069a1be400c94d70d06284200fc0190cc601040238365003e1cac45488a11dae21a48b8928115ae51042ee830b12de423c562972b171e19dc936963b0d2a1ac4119863b0c9a116c91f843b14220fb44ed401f868e0d3c6ee896e803313ec00f801911aa010c02083570aca065227dc907003f007c575801913c2385c4b980850106021c044823706920aac4aa826f09f622cc8c4834302c2010c020818d0ac22ac227dd309142d13e637c909080f319c4020804700f1007e1ab801e80f30fe42ac843e803f006400f87eb139248843f58ac502de28ba00fc4f9003e033403c8982803f007c0b784f8803f158c00f44f993b657444b781d706ae57444b78349148602140218045008e022484c9009095212ac84e909f006f158c28d4019803200dc27c88cb03b213ea465c085010e0caa27dc9f52c3513e601b8a4303ef03344c14037806e01e205cd4410bba0c2c46f908f12a101e6708895111be0d243f58a2f03ae021c0428083011209bc1738043008201141ab90a12012369ca289032806f021c0428083011209bc3f580371c2201e40fb88a50eba22e4a7680b9157a09261ab93588173021c0428083011209bc452883b103e20f476b84870dda16541c6865d2cfe4cac2d497011112177416180b883ef1fac022804712b229f4473838d03ae0d241ab9098817351044b240798fd62b144b78a8f2cfe075c48040378aba007e021804106ae065200cc0850106010c0238087011229245758a5d04de394400c84f714e6389c00f8a950aae00dc25284a7203d00de0218047204e12a48a5401f95d6292400c84fb09f22a7404380850106022452e826f13de121c1f788a510761d7445c94ed15c6241c33280b90492007c70b8972803f241c17388cb04ba00dc022804703ae074c0e88acb0eae199cb9587b50b722b740fb85dd0cfa471c9e34019810e0214041808914ba09bc4f78a4915d6100c03c801b0032007c7308a95090e22942a4933d10761d74565881f117212bca768ae3224a5cac4b98add05864f1a730ce51153a021c04280830112297413780471cc2105c8a4914f1c4e145a730ce51010e0214041808914ba09bc52485571cc2145c71391689cc3010c02397729ca3586c5244a9d9492586c04380850106022452e826f15d629240218041008e2a7427b8a731c4e3e042548fae9c4f021c0428083011229741378aeb0dda29242ba8a17152a1a0cb1a4a9d810e0214041808914ba09bc5248041008e2a747d68faf24d2145c2ba8a94953b021c0428083011229741378a49008601047138a9d0a9212ac54a8f7f1f0215d428b4a9d810a01040448fbb153a3eda713c0411f7201042bf8fbe94bb255457549ef95d6255452480850106021c044826f13de586c0438085010602241378045008e) (q (ReplayFast.packedGroup 6 0x25cc2518717003602142dc89730aa61a3c022804703ee075c13690b30cd627841c68a48810b021404485528e2f02142a9804101121c5c12683571f411c5e2a980850da7022402283572145022602080451f3102162a98085069202141a380891e3e534c4b78553003a01040228361019a596c1b38946811302141a3801b011225cc6ee89a5064203345754089810a0d242a94085803a1a3c00d86d3010a25cc04481f70947270457542c38556216a044c01b010a1b4c4b98553008a075c04483732129022602290a2810b1b4c2a980850086011402380890fd60d5ca698f132146405c88482c303ae25441c684a91292445c910851a8587257c5628a2f05861bb425484a328151b4e78f85b9803a154c11a85598d0a006c185919f1349154e2a989010036241c46f890902dd154e2a9801b29a6241a2a9c01b120e0d643348347003a1a14468836104760aac8c2885b0fc61bb437a87c512024b5447a401d803600644a1801d1e3e007400c801b12860d5400c801d119a24e433b85531bba5c2c487455380320d1c6ee890f019a0c8449e401d8032247c00c890d0032233400c801b12861fac4978045008e075c859838d1566244a00dc5530036195400e830b0da5007e1a589ce803b0064466855300324ba41a69789114e1f44427830b121a0aac00e93c1125d007600c891f0aa6007c00e8045008e19bc2de97110b7224f42ee86ed1b4622c449145538aa64ba42a980190472243a2a9c019119a234c00d867706c6586406687dd120109be00c88cd249e234a00fc01b003209bc489891f057622848b8875f003e243c4868553062e24f437685588aa7006448f82bb1142468ca4988cc84df09bc00d865506c258c42a989771292033419089da8aa7154c38b8983064203345214717803619dc15d854f11424e1c8b882870642267a2a9c01b128e5b0c4a8426f8036195402180410aa60c2c1b089cf2c620d1c4a8895b04de062cb8b89588c631bb49b64553803619541b093fd2c620d1c6ee8948803f006400d875f003d10261a786610b2a075c38b918308124e9445487bf0aa621d2204c409082e5edc3184717869e19844258855108648fc3e088a704b610349d246d392ce273a2a9c40b04b5007e185890e8037006c00f88de81731a249354079869a47da00fc01b00324ba448f401b8e4e006400d8079017209b43358553003e4ba4489455381720c840238871062e2654469864f128d04a62b7976e8173154c18580190da602e437686f5127a25bc56b812913b60aec45091a3067d04a6335812914222b143db8955151d1b4e45991890eb20aec369830b0032244c19f89488da722cc3ac830b12ce1cb4b0d854725b502e62a9871701720d8436940b98032011c489891926ea02e449446d380321b4a38bc0190ab21b4ebb087450d0624622acc35b06c20aec45092610032156449493832ec65a6c2b4892302c246522acc7650aae586a2a9c019121e267c34286ed2e0e267c37688b30eb20aec4bb897d26ea25544c5433f86c24f2203cc8fb00324ba449c401b803601e40668b8e84df010c0208557032901e600c801b1272010c020924f11661d6415d833f270a4b942a383470329006e00d80788253011402387b280f3006411c88cc8037493c4598759057601e400d872704da19ac19089488173154cb0d401b8472006a03cc2e7010a021c15f832b249e22cc3ac82bb230e007c393826c803f19ac46a401b819a240200cc019064202e400d801f00f204a4473937511b104a603c86f90dea234c47a801f003604a42a580192b861c5c36941298172239a03cc0b90036006433188eb00f21be40948317131504a637c801b003e152c9d288a124c25db42ac897c80f3006c33188eb119601e420180b9003e09bc5448129090e152c9d288a7084f0aac528426f8036198c475834f119602e400c867729ae15a41378a771c82141444c426f803619dc331834f29ae02e4213801b003e4dd42a58487230e021c0428083011219dc331834f29ae09bc45388cb12fa0aa4402888891d702e400d801f12b2152c91b894c9197006c00f88eb11964e9c46588eb0036007c00c8e2523f222924dec54b0cc24c9c45248cb8172232c2ac898a9197006c00f80b9137a153c47582e70df2232c544926d131f1f7ca1f48eb91d602e421348eb91d61a3c2b480b90032020c0448e4108f614142c748eb817223ac544856f141523ae043808501060224137801b003e006402388710e2e232c2a5856f11b225f442f801a9197006c023801910e21c5c05c801f137a262c473854f10bd01e600d872700f200623b2c16d2e29193e1c6854f0ec904a600c8129067f2af44ea86df0b7904a600d87270032011c438826d0cd6272205cc0b90086010471540b980320c8400d804300820074023836902da062cb8a83470a8e04a40d780b9244e050c31c97110e2e1cc445091a311d6256c91d898e8173193c05c412982da010c020818b068e15a42bd80b9803623ac52a89f90cc61bdc53040798cd609b200dc01b00f215644d240798036006436e89f5062e263a00dc0191196006c03c890729a623ea03cc01f00f2165409486f90086011411b80b912e60d240eb909113de128c80440b98252007c00c8045008e1b7439b927b0ce225ac4ea834903ae0e3484c4079803207dc3f586dd24f6) (ReplayFast.packedGroup 6 0x16b2226c8f315b62094540855d06ae5e9c568844d156e287c56a803d0dda521a412c8f315b6209451a854915424c5c4e64825946a2b2c4b182ab007a00ec24396e7104a1f541664acb91e62b6c1ac95d1139a00e401e91bb156e24f451a4ac5890e5b9a167c2cf25ba096a479c8f3069a23cc3318039007a4fcc45487bf046e096a55ec65b25ca31cc5584ab9807200fcb4a48218a96121cb738821101200e401f866127b12ac601e803f0b612a7601c803d1ba92a5e1318922952b03a410a8ec92fd92a3ea8f82c50f621e24477401980324d9a544c0192a5529f600c958894ef006494d4a7380325d7a530c01929bd297600c8cce94ab006463b43ff80320ffa379c0190de51abe00c86ae94a30064b2845db8032176a525c01929010cce00c83328573006415c4a4980325922521c0192cd528f600c9674946f00649374469803211a2517c0192c8d28a600c9644942f0064b254a1180324aca505c0192ba905ce00c8172940b00648da4a01803254b24fcc01927e1125600c849493df006498a49e9803245ba4f0c01925f5276e00c92f893ab006480c431b80320c6a4e4c0191d01269600c9292933f0064915499d8032474a4cac01923ad262e00c91ca806b006401a40978032025a4c1c14d303525f60fa896e92ef3e8412690a28ba70d842e94973ac525264449496f9a3e48bc8ba496b80320f94901496787a246ca4afc7032779256e32f9658923319ec48c48eb80a223aa42dc85b291d097e176825e90bf198c42f40838556020a4acc0e72c4925562b58dba92a30d2c6b243358dee0cd24a6c03d1e55252632e970c8dcf05bc37349478cee507a397d61f0e5d16e622e85b88ff7012c3fd494386925cba3f3c6850fcd0b762bd82dc927b1974a4f49398cba5a0a477c14911dd24be1e18f1883270f6c0c94929842656aa491c0e12a650b960ec82e48dd3076437446c18d821b0c36286bf2855247e2a4930e92331964a5643f78cd60fda489c6f52db1243e073955c921b1bb4b1f42d1807e0b42483cc71000d24061bd958691f7195cb6e48f5adde551a477c103024123ae0778e8c91cf104433846238292040c26187652a1d0cf63ac9189055651ec311833c8b931724986473d8dba1cf23a0c6dd00fa016402a80810d7e1b143a048df8956040c0a4944a91b31afc36284ec91ab25fc982891a91a3016402a88d091a7009403f81e104c92346248870309d9233602c805509225772465c8a5294a47fa42dc0190d16471438096372301097e12f82152819204695597f0901b054c0e048058c024a42400c24f2fd91fae00c91b68fbb0064ab847b7898655d21a2c4870df219dc1af965f0d7a52ac45992010e9614ac1a247b387c250ba1d0c03907411e060708e948ecb1e0440080d100220eaa3adc6530caa33621c9c37907860e4a3a2c2d302310dfe0ae812b03b251941f085172b0a1c64ad8837f28551cbe0ae83e10a36144c38e87190e3e567ca159465092656c238bc0e701de3ed2369c5c3101a114a364c6ed0dea378a05fc251017d19c607395788c430f2c1e9913e8bff00ec01c8f768b7b19e4434880f08ba4dc22dcc3ed0cf2114a2acc26304c243422a9cfdf1fb2097c7f344a383ae229c3e8978a871f0f341c74401807a4f721ddc14d02650d563f292010eba22b429a86210e5d09be00c929884db006491442698d1a570cb3b94f12ce109963338603016507de00c80550d91064e26c806100620eea044c5ff0d49021e00c967506e902163ad93c881070d2c75240478cae098c132839d29ba21e2022c35d2c61010e8728f9f04a24252020c23b04d1007632f840080371b7498f40198036007434280871202006411d919f062e234a00cc0450112006c04389010dba007404281f7032623ec329801901061a140218041008e0d1c16287371f06408433883170b4e2354137841128f10116044801b010e240436e801d010a07dc0c98045008e42cc1aa87370ce223541c688de810f007404281f70032020c044819303ae1b4a041c96b051e234200cc085011207dc0418019010e0a9402080450946234484a8f9f04a209b2251c083010a006404382a50036010c02284a31202425480a82c521ca0db418b92ed21d1128e00e8085011207dc0c980830032021c152804503ae42521aac3570111064e0418019010e0a943f58045157a23bc4af828f212a064c136c35721c9064e021804104a20b147bd401b8dda07dc00e801b032609b41478a010bce0d84b1f41938dda02243f58085003a010c0208abd12d616541b082ab05865d841a388b32312468451e81612cbe064c2ae8a8884db07dc00e801b04da465c500426d81121fac00e919712be0d8478741f7810a0074342801b061607dc37680cd133a204446986530bce0a3ca5a41f7808602241aa830b0642007434280411202267c11a8a4b110902260fb8089010a00640418045010e0a9484a41f78036021457181f70039022600d808515c600740fb826d0036490400d890704da006c0428ae3003a1a1400c80830082011c04382350cb2075c1528acb21d63e7c77d86df011216f443d89e1081645e2136c01b003a010457586ed04da3e7c483823504a2128c16189728947156400e426d8106021400c8087054907de14789068113011402396730b761944b294085803a006c38b80850b72))) (q (ReplayFast.packedGroup 6 0x27bc06b812505024714059400195920004031806900ce00fc9a289df07e2163c2c885770a8e2a4c98d8955107a033c404877f11f61ffc2f943f1807200fc1ef83d90b763eac8cd81e100564752163c6df07020c5c4d182eb14e20b1c9a289df142a19f437a83a90ae20b341f689410da61174a488ae087030bac53885dd0c120b1e1908317065225c44d182a9119200f401d8a1511220b3442c89410f9e27bc42882c685d71b7c2828703064226cc97889710c162b8418b832913460aa42ee88c9007a00fc01d85790b16163c50a854708d228144ef88fb100e1f4490882c725d60d1cb168940853b4774b36406584b6095c03289ff053a0bac4d5838113e620844f3438185d626ac1c0856927010e0622686f50b2e00fc279850513ce27b4242938f103a1ea415682ab12f60c2c4a542eb85d65ad44f942eb8cde23042b4856d13da141438185b50b1e11bc3f5429d889a095c12d806513fe1bd4460867d053a26ac1758a0924da22d418b897b13ce4e0c4f987c913da0ab4b8f42eb8dbe180c14c86050652269214ec29d14120c5c301866712f623dc46b891706c61d2c459918910ed0a7693688b30eb20aec4f3429b8ac21632032c25b04ae1134032829b0ae215bc52d913514f50a6e18b89930cfa1bd41f888b5007a00ec3e883210dca25720dfc487267e4b62032c44d04b60a741d48571244a0c5c03289810dea0c5c45f88b30eb222d4414881f090a5b9c8fe82bb0a8e13cc34b897480cb113412d829d075219f437a9225116e21742e185dd116a20a440785712d660a6c36f8257007200ec16683f700ca16e40df89b1118619bc9a293e923363ecc811842d02b6455434990ef13de24720dfc829090a0bacb8f406580c6019403480670be624dc3ff88490f4620cc1c082ed037e0da483c43f784b611341d4867d0dea489445b885d0b86177412b800100c601a403380390d1e21c433388f70be63f344308fb3255a3b9c0678fec85d70bac266438180ca01a426684cb090a1402166c36312f90a76190829b0cfa1bd401e803b12a60a745328317130e0aa43af896505990a7618b86030cce261c47188f70cc60d3c3f4892085371bd4282829b118623449ba88c485371414381832125e21b7c18b87210bba0a6c3048329064e19f404b829d007200ec924928106b615a42c7858b01f653ac0c38f82853b195445b88b310d21d6434a872908b6580214dc67d0dea165c01e803b133625a415482cd0fa61f3442e87a90b86120c1d2937684b7113412d8a410dea29ac2aa8ae90536207440f9171114e0aec4ec87c9151a5b34507429b94d60194034829b151a1f244ec86610a9e4c3425a88a9114213fc4049171105a2ae494088450ae5096e226855515d2283c91288b30eb25e2447f4257889a155412b865d04b62ba4558885310460e0414e8a40870319742aa8ae91562214c411880b1096215c01c803f1482153c211841d1572189c259425b84ae113412d841f0cba2ac4429880b07ee208c4258857007200fc1c08423083a2ae41f58627096628742d58a228967018c032806900ce00fc01d84b5096613fc35988331032001423285df0b850e062a3854f143a288c282870324ca15d4a6283810b0d107e32e8ab110a6208c405884b10ae113401c803f053a16b41f68ab92e92224420f85470bba116c2c8850f0a1a230c3578a3a8b5b1974558885310460a744f343f7807200fc1f7854d08450a7601f803b0a9e601a12dc555062e268c32e803f007a1f542d84257889a155412d825713be0fdc14e84c915c2194c2d687d590aa1f54412832112e1209601e803b0dc90a764a0829d0dea15a42bc8a71142a209444181f507ed209690888b510490a764a0803d053a29c4282831713462134570846d0b1d0a764a0829d152615b41b0884306ce268c0fa896f1429210e01c803f1f4e449c21a842d0b1920961b092e0853b1f245388577053a0d842d7d17514290fde18b89a2853b22d440f88b71dae00f401f803b2596291c36284830d9a12c49b985ae84af00fc01d865b1562214c4118257053a0fdc14d882509e614142588483090a558c52748258cb62ac42b0884b10ae209434b844d117a231cb178317117d209623685908dcb0aa4166469786520c9c234859087ef196c558856110aa1f042d2891d07ee28ec54e88dc87ef230c1fb846d018e21cc4e4850f0a1a183c357429d8cb62ac44298823053a26c414d855713750a7632d8ab110a6208c01f803b13620a6c4dd85770b1613cc258848322f90a6e2a58ac484af196c5588843114e113412b86e505364d644e9429b8cb62ac4421887d1096177c34b42578cb62ac442188a710aa1f04425844d09920a6c2ef8257104a2a1c428829d234921461a3962c904b13248b887c914ca4894504429d8a9628ea12bc039007a0a3447c823704ad0a6e264865b1562210c43e884b22e22af41a38851118e4a042b4882505360a744e4889890a30d1c34bc6750d2e0a34412d1712492157e1ad837484b711342aa8ae90cb62ac442a87c111fe15545748039007a08dc1a6825a8aab00e401e803f2372271c561855513b2157c428922112da0d1c47f91830cbe215411b97b68aab46e44e38ac3007623cc5468555107e25b447f97272fbe2aac41248f3938e2b0c01c803d127a2902412c2ab177916b601e803f0bbe) (q (ReplayFast.packedGroup 6 0x27fe0a88149205d27ce0a581531ff527b6aaa95b693cf053c08194f893b30144727494b81ee252a4e9c1170289273613197cc937703ec24049b185da4f8a4d5c6df2335049647b829f0249266e073959c9327013401d8757130f1e3c28984b710fd14661ed84d902b214624c0c2e31ab525f61af8361175125ee1e5959292ef18d4322843a860b0c14b0142d783b20b5c36d497585f628c24b7d43d019108860ac8a54841309cc110820892db0d845cc4969ac36365a2e1c2ab06923b0a00ad1cf0952003400a85c28c470f14223862292cb25944b48fbd081e3ec24b4c411082645324b2d1451f6a105c8af49639fc21124877495d9fea112c2238fec92a73f1422490228087010c7cc897692970f7c240494389124cbc98d49418a0a48f249ec0f91bed12d638084b4926f178c7114079846e01e248ec3450485245e6f983452c36364a47fc67711f308dc1a6919e91e7053425f84fe91e3014c53b47ef86f21fbc3fa9445075917ce08483d1091a05bc2f948e380b20f74c0a48dd81f60f7cabf48d782a6519a468c3cb2dca11823bcc8030ef1232608194fe918f0ea47a0882723f92316404938c918715b445242bd80560af2460d18b2c3921464608b6e8fcb1be437a86f7196916be1568c0a896703d404b434586ae0d12237c36110a10af601482bc868b289425991bb068a46e46e943458b5e0d1423792f48b5f12cc36e89f516dd12ce25985ae8f97447ca4e90a2896711bc1a294930fca1d743f182370f961b7439c8547237612cc4fa8ed707de230cbb68e131abd230e6c98d970cee2a9a2d7c31708de0d143e588c3055612cc8dd801b0b2a1b7439c85af0ac61be446288a516ad231641d8aa916ad16be5968b210cee16bc3759328918746e441243458f960c841a28b1109660c8458b846f0cee230c58686eb0e064ca42b68b0e91870c848dd801b0dba2c342d7856f16150d1619083450dba1ce42b18c56868b0c8436e873909660d142b18c66868b0c848dd86dd068a27d4631434586421b741a289f518850d162ca823706421b7439b86510e720c5c2b18c15055a0d123e5c6dd13ea1b74983832108de1f2c61241c98392079a460c56d16c922fe0ce83749133315c2b68c4e91074f04803918290c309442d3801a90b3023c04a82a490af414c82e88558d26417a428c35f174d15d61af8c9488df46ec237832103d111be1af86dd0e72158c1908317182a12cc8dd86dd0e720d6c190831706ea0a341af8851260e158c2378575144a215400d8cbf190e0d241f788a50cee20f4789970290ab250c593485199aa30644a18b2c8aeb0d7c6538b211286303a237c6dd0e72158c98384b308ee1b7439c930723761cdc319863b0ac62894428835b10aa215c2b4832904ba4b4c1ba96930e3627bc139870308de142439083dd0aea21647e7906b20c63e34128861a90b341fc7c7956f1fa115d60dd879f0ffa4ab438b88590aea3fb47f88feb06f257e242ccfef2fca3ed242bc32906b60c841458283282e27bc42b91f1032e062a42bc5690e361c0c28497450e41215631d86332fb1214618b86dd0e72158c424484d807e00f401c8f9090930d841af8baa83d30c9c0f448438df20bba3e5cb3b05560d24a4991a30f965ed468c482ba0ee169c83848258ade2d2a403c3c32b411fa60d68eb101b51f5604a80910a251bce2d383cf27e90cbe1b0835f15e5006e00d83670fd10cb61a5971a8037006c5c5832f17122d641968b7b0fd21bcc1858b148de71bb41a582c30e5a2bfc453884f0de62e1c3ea87128de71bb44788313062a1c4cb378a110bba1bcc5b3432f862e1fa2196c01b17160cb45b8854b16b10cb65bd801b17160cb4b5a8b3c865b153c5ac401b86ae2dec00d93171679006e5ac801b17121bb45bd8563100e2dc41f784870a922094bd3873b170e3d8488d86510cee0cb419794aa904b152489b48079a362dea00dc01b16f51fa65948807104a2e2c3f4971a904b201c8dc8b7a900f2ca40668b888fff11d423987ea8fd30d2c1908b14868308ec1b0834087fb0ff452e47d58bba178ca208b848fa75a2445b47cf85562fe23e4d04508223e123becf8308224092372cf8f20fe1044842435d86ba020a34bc34d1621189eb7c8ad88c4b0b640f041158a860454095425f84be3d92305c42d073518160a683c7097e5fc2170c15305c1180632b88692d3221d22f9c14d09fe3ccc1dd433d86960cf22efc6270c4a5ef22e1d57b082251622dac10902cd16c62ce86df0db516be4659373267916b60ae957c8b57042425e81328aeb112c069455581be5bbcbf2450186c24f82265c3d92ba512d636e85fd25a25364b7c872104db0f9413644b386ae534a258c67d249511be1cc92b92b9e139a226c3ef1be21534a684423aada026c3be40ab8156032220fc1ff0c025d7220ec3e709010fde1b581430c26081c34693d5076a0ae406c979687e30a3cb3c43818c061a92175c3ef24690b1e07d847a84b70f7c23d425788ea1642034d2230e6101962b189b680c7224491792248003096c226855504ae019456482eb14e2018c00040678cfa0ea42b8882a80c7291c24284f3007e00ec18b89a300c620742584063a2e20d7c2d7400184b611342aa806504ae2b241c08329064e0c8436f831713460bac538867d11920b1c50a83a9059a25041b480010fd6) (ReplayFast.packedGroup 6 0x14245438f551ba93cae3cf87a10f1e4a84a138132950f38e40768a869bab12dc6ea8f852aea3e1a6eacdd5096e55d40a581b70f3e1e3c43f8ffe9bab1a3c8168e4f1baa3afe20184769c732fe425b88572aea36ea65ac1092ae52fa608494fe974f5fdc561ca471ec51e2e347878a948f29cc13b48f581de23d21bfd61f06fd23ce0a78ac287ff15ec1ff485b878e23ca25ac669096916ae0a985aa87e319641f8474580ae216a089c1130e8927ce0a789f28c170f7c30546258452189251bc65d2db5287e98e93be939b0dac51b46d38cfe1b4a1d0c0e70741176e38385da8e4709dc7b141c982be07240bc91e103061c8c1ab96090a360f941f089cc8e4707240c1817923c20b6c28487190e3e1c74686872306da1fac07b8ef88e475d5c639829d0e4628d413b49cd887232d21cac68f1d4907260af83470392582428d83c107ca0f846398bf9048606ecb0d978106ae0d4c3d08c431b0e2d5c6cd8ddd0fe65ae41ca41c986da072402984b70a121c7c3f58317068a03cc06b80f71aca31cc6918bf92e1e1e7c3c7887f2f02063455e9477032e0a3c4249036839327340e4815f031a287cb04851b07c210e40b683571c71287e0c681c901fe142438f8c7302da0d1478c87ea839307244e6c17d06da3be20e4c15f07ca146c1a2871d0e3e1c640c6816d03920db40d992a70286291c50f91371f7a40a484490f5139a3fca523c32704ee100c3c18277068e291c5d34abd97d22f620e4c18d0336072455e49cd829e27320e4c68f08ee100ca23818d0342134c267819b02d205b40af83e50a360d1438e871f0e320d1c18b8353148e2e9c77f9015207243bc0e48ebe957b287c55e41c9910e072263bc35323e11c8e3918c769e3328b455a854b14f13c169bd958109e13be60d584d503613b962558ddc8dcf1b9c1214ba78cee2e9a55ed089157a43d23c1d0f728ae1e0a764c45121dd3b0e464864b12b13afe46f90ea9d4b03dcb944ba7a8ee0a3c5f48ba6948f0a049b5933123e647bc52380332b61273604d89cc9bbb45446ee90ea8b6b028c2da4be997d2152c5fd4ba7ae162e9a5bdcb7b0f4d3a3e878844721dd349e8b0944921ed2d665ac8d268c6718cc2b7856d1aa118ce6ad85711b6d0a0e319863b05053a36125824f1f113a0690e86989ce3194c32c801a9cd342247c7841720fd349e7978d2692bb25749b18ff49cc3039c05e4e51a2a210447e04a419ae60fcc6f24a1f943e290255ecabd2091393e0a7814b1ff939061e783c9228138e63478477196938ae1f284389c4f05f41ba4e2581c2559270bc5610a212ade003939b156e0f0c79a4e1181c2039c7ba4a77a1d240e48658a7720292b56310939b15d62b526fdc18306e907260e495b09bbb1a4c8a24dd5836e478c3384da79b4e43e24f0c6c30dae1b544f04dd3af5238e250fc0ed143d36ee82690390d2641126d3d0cb0b8243ba523c633266928c65238a30943b149c50e812a996b159c65a4da38dba1ce207cc0f904dd01c695080709acb3e7c7e086931f69348e69190149abf0414af14d23a0561a4c8124ccf845a12ca55ec14b1f7a2af47f94cb584ee31ce639915e98ef0d6414e4c73a1ea1a4c8b54c71a1ea405425590ea97472e8c87c4c57a4ee059a5c4c0f504dd1566773818c8aa715642a98b8921cd2fe68e4906685ab0b549b440a9815203225dec53b0acd2eae5cc818512ed2e6631a8645086d2e2e31a8645087d2e2613390c8933f1b5c36a899e970f043c8c84aeb8c422bac9cd4b85812a2e12045c08f0116145a5c2c0910a2d2dee1e283d321d92dc60ac89d296cf057c195422f845e12ca2acc5590aa52d662f385e31a452cf61ed83bc96531a4c88c41c98392555c2d84b15a13644442d3910496170d2c5c94aff80762bce0a7939a95d70f3c1e4913c95c71dccad9412f8caa19640974add8caa531c2ea4adbad1e5a2c7014ad780a2013c0258fd695a300ec01f80391ef92ae60f09433157103ae0758ad095ab454c1e1914281d703b40754ad181d603c40748f8c9597001c70f8eed1df2218475f4ac981465bc24cfc11d133d221e2d088868ecf03bc026814b2b524b32310c0ef03721e8c3d2876711d6188255bc03f01de2ada523c0ed148d28c65188a46958b052c8b281b6946303c45184ac3a3be4abcab64abd8136477cbe687a1051e47b20e4c1c903ce2ae62d186da956f0f2c9cd4ab1807e4e6a550c40f1a3120ae4159060953b43bc25b93609527066c8294a8d8136551a527c0ef149d2a1e07790f08967014c2594a81a0a63e7c47390ea94f755540644a7785da369a538d0f7097a40e2535ca6b22c60f248aa4a6b87a60f148ae47839fc2508c7cf47758f061e2495687752ada1174ad940eb81d6039c0778f9c81d73e2c0759064948329047e580df1f1529965328a6b01d603947b74a6b9f1a037c7e74a6581ce03bc0708f7294bb052c2aa4a5b80a603cc04b4a4f81c23fba523d40528023f7251dca3b21290e161ef83849483039c0708f70947754f48654a0b8fca1d2a4f6cfe120ce40543c09052870b03ec4f642b78caa196448542b5856a0adc5058a43070928d631b8649087927fe0a789fe9463038c7e74a25829e559a511c15705fa051212fc14b04bd287e07180e91edd287601480c8941f055c5074983809a260a507c1f7061a0512504c3d522ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e362ee8e669f170d9c7be8191031e3e1c1fc94171f133dcc0d54f87831e0c5418581149f0b0d7c5c04f81a0d243f44b390fa9eff3dfc1a591929eff31ac1a68b128393586cb5e81c89efb05b42be4f7b85561d827bccc6b0a9e30927bbd1f126713dce18591f09ee30424aa14f6f82ae0c5c4e94f65abd64f0a79fc361234102868f881aa813f028404f88749e6b0764a4a4f3381c25bc2798cfa5224644cc43090a6815303ec05447ef8cc61fba797c3150626025a75fcd35019a3232747c34b069a2c22733c6ed28fa1c4a5dfc01f177d394633b96349c8319dca5c85369c77121437b8595055a4d0271cc59505565a148c145318cee14c2543c12b13d10c961928a869c631b14366872088e32984390446b88e211ac04b46f384361bca564c0e1159102ae07d80aa8dc318343704e2b8c7219043554e29819a320a6ffc70726ad37ce64a856f1979375642397649a33001c20b840f1c5133a631e863530261a92552d61b0392583c4e78bd8945b410c82685c1206927be8ad916d0b82437a4a8c663046e1d82476c23712a123367e38261206921964328dea908f0fa41f286ac88f30f84715436f800e0f3c1e18f3c83cb033466841c9ac36366a0dfca2d153e0e344e2400b868a002c32281e50a12142c00586350c8a211c23c81c90c7a23b426a81bf0e3e51520dfc84717162234466818302fa267c0df836f199523b6284800b0c7a18d42858aa50d4e5c8c35541c98ace07242388373037d23360638b8a8ca714ec46642d58ab629ca0f2c57b03c9002e1a2865305aa142c284800b0af62a94b3d89ef1bf9194e1a2865305aa142c28488ed145a2692476c34719d22ad453c89fd0252198c4764ce98ca60b54285850913492e2690095be954b0dbcb3289a493df0d4cbc98aa5068e27bc5bf8bf706c21b425bdc3ef1bfd222e2a5888a95c71bd49a0928095a3469432d977711512a1e191809691171cb4450926122e2222a4a4c2ad0556304a401d18b0a011fbe32d801a85ab0b5423c871f0d5911e61a2800b0fde365c6fe8b7f1a3a153c42f831719990b564018477150e0a1422d83530e06142423c808d05aa25246218b5719ea34ec6c982370d0610224a4c353068e2b445a58b3b0036153c4a4922323492b46568854f264a22a44048ae3186a25246314ae38a9e217c327831719912b466128d190556075c97391a310ee0c5c6424a87900633a44018477050a0d143818509011a0b545c18353068a359c6358d211b3637cc34183ed0cca0e3411b85952d4e460a412c6830cca08dca4993cb24021ac497e42d584ca1b7c43882d526f9200e28585090fde11c4bea81be8dc3180caf08a60837f19ac9688353068e1b844018eb511ee19cc0df8a790fd506fe5438b4b16fa2d5c58988250b2e1bd415581be950f198c11b8a871b2a34ec5ec86f50ade5cb41b088b70e952a1e2a58129179a30d41b080829217198c09448038c06298454f89fd145a29e4476865f02511b8696883450dc223dc6b38c6b1bb6366c5c18df917f60fcc1558487046e1bd41b091af12251b863018a611e32286c567890b149a2a64bb6868307e61b823f7d7d50ca51e2e1af8cc28f070d7c66f465380160c5c3298dd71b2e2dfc666854b10bd194e1a28dfc8c970d846034649800e0e1c7968eb71e9238c4ad18e7c8c374aec55d46198ca652d22ffc05317110796248977e80170dcc0054047ab66011cab641c9a936159a005c1c9001607940c0806b096e3a6475d95751cfd079600585ff2eae07243478007007e587c25b9791030e11dc2018efd1ed63aec7328f3f01da38ec720814f03c917fe347800b0b3e1862217c6370c9210ea10fc24302de33d2005c00b043e057cb0443a1814623d21cad2b51f3d0d6632588c885233e7cbfe9052843f1c7c005c00b0f160a4400581c90312087c02a84d109b613540ac81430a3602541ca835906550e562b3977f07fa0caa148c1c903120a440058519039213540c38d27080612dc5bd8bf8852307240c4821f839206040758e38801714240e4868f0bfe135426c800b17f211dc3478bf91eaa100c215821f20f63e3c846908b210641fc7e884510fde2b8a10fc39517f10796028876300ee1fcc40181e480171a3c54384770d1e14240e48a871eaa100c2ff84d909aa002c75287828017061c2158ad109b2142c0058fc1205645748a8814f00a20f0ca9d821105220a4c478861b1fed002e217842b1356061c2018181001507961bc9445075d002e56884d90016053c7ff8e671f064084811895f0ce20de40f2877320261fd48e8400b843a136472080ed0a16566c720905b1f66450433883a10ee6013c00580090fea435c47891d1043e42d2543c5ff09aa349c26c81c9030e142425b8dd5031229ac691814f007603ac5bd8e51150e3a3c877805103724e6c3cf85e52b3139468b1915d1ca20e6c0dc83770f3e1ff4ad64a8794d62a1a6eacd27080606245bdca6b1a46053c01d8d6501d6375454390f11d1e2dea6ead1632aa64572543c21d0d26566c8aa49938bd20e422ffc1c9030207240c3850b0a1212dc54390310d1e2fe47aa85ff1f16413c800887f0f224a847978ebf2af117fe8288f8f01d217fc7c79005211a21fc0a4821d0f221e544c989d925420f3c84195792bb241fa543c68f150e3754797c0dd2e5137560e481870d1e) (ReplayFast.packedGroup 6 0x387c3cf83710f1e06ac1178e7b1cda04c4737821305da3b12737cedd2a863b82736ce6d042639ba856c007007e1d8c9cd92a11d563a0cacb8e18a15739540c28590a14f15e45c34ef180d639ac8534e9f9d36084c74f4ecf9daa084c7744e898e1a001c01f81c127361e8c41892c71d9e084c7704e1f800e00fc0e0939b0f423af49508e1f1de2239c744509d9d46054c7844e55a156427200acf450e1a001c7848f071c42005472a4e5fa39e397a855c59102fe3bd638680072f763d6a757c0071e123954a868e8a9cef1584a0b4e4da14a1c34003803f24e64e6c4198eaf1c9a4b1a729c0071d7a3bd4bdc8e529cd739dc73550a78e1a001c01f939b24e63abc7598833214d38fe028804b1c7d3d1600383cb079a3d12853c4a5258d278636586cf00ae5fbcc0689e0a14b5474a9350a18e1a001c7a98f471cbe0054716509f800e00fc5188dd31c7a54749cd509d800e3d6c1e6870d000e3d6c7a78e65002a38ca726c007070e393284dce9b1d4638644308eb6847b1fac11e8a20a133408c7b34e6b9d5e05347355091809e01347374ecd9dbe084c7664ebd8432085475e4481810201ec240508f848605bcb5d4a638b82298a54fc243153e1784551508daf825e1400d507b8c7a18d483d86a6a107020403f876ca0f75ec4355502da962418a34fc44920591a6e34d869ea0ef138c5c35071878a0eb49bc8464a0d70f64832409381260254195408f811e5832832c4311e752ca659490e2a0c71ab4a3086aa9e6f0f0c1e68f36a0c31aac82fc6ad0d12185a82dd1d907712ca6594910ea0ab1bb4a548714a09f085c4ec504d86ce0caa5cfc0ef2b512c065808b9ea0772ddc1478bf09ba7374c75050378c7646f266dc3c7079a45022e6c5cd2f4127fe37686f919b527ce4f989fe93f313a402c89f8a067112ca014cdb8dea336a817d7f309cd3fe68178c5e986b050c1b381b293ff27fc61a814d1ff12c6658c80cd160d3d761e88461254a40ca5ffc50b0a12025a4d5c5f713552ebe0a98f5c9603301c5d78bff16020aa49c8503387a213fa818c15f0a253dde2be8f76a01b4034bb649ad8df626b2817c0cd18252e2611b96c6896b1a2425a41c58eba0712378c6f12696224222ac3611712115268fc3691a3d40b61e292a28703199c1c046098dbe18249a24e4189123902811d0230ade15b46a750239ab215c46da4bc9ad2215b42b78bc885e707d41b1867d0b2e0aa437b90231e824d543eb84c305e5255637b8954889b0584226502b8cf2178cb795027846a0fcc81386b30d6e45eca51502787e649f4b2e883d0d6241ca811c68506c60aa49d191aca03f298435642338ad619fc11949558df2255280cd22519251bf611a91c70df9404e33b9000a02332bc0668db6a01f363c0668ca2a01b1d7445c930884b31964147823504b1402e5a080cd163940265a780cd163d2b8e2cb8ae2a00f4d24b71500597022d52801c5952ef1400637b856d26513ffeb648dd095b72b6cb464fbb8366274c0d84fab82ae51c27cbc3611f7525563768cb884670ea42cb848924fa25547d5883d019608cc42e8f9705153ff60668c909ff710949e54ff59836033463d4fe7a96636ba7efcbb3019a30225facbf51af13f760668c8e9fb34f949844fd78dda5d827e7c097134a20127e6cbd1019a2e927e5c5d51f83229c42796e29f7b1214bc34c99993235c27ddc35f175d3ee668480cd19013ede0668c9a9f5f12142134ad18b2a2b42245c599091622227d6c3f31083210429b4fab87e6481498d4fa7900209927d2c8b511665da45544fa3a22e40f425e911c8b7b1a3432b85bc8da70ea43694d1f853e347c44881eb0bba3e7614188f69f331a2c14f956a9f2f07ac68f4d7d9afa489469d4f95a5ca1cac331801a9f270d8490583409f23360c21b4f8b8dfe0ab4444480386c2200c8c24f89816e542a7c3c4250a513df6280918b1e7d3de64798fa09eef1c6c88e4f6f83623dbc0d94d838c72190435246938d264572632c9fd059a24b261ac9f313fe400a4bbc007070e25da400c22903c11dc61ef937a8e0b093c3b888008d4744b485290fb1f462184890441d8e0a3cd20a8c0fd0d461072090c151024125a6b49802b2c09045608a8969068a090c0b78d7d0ae234ea4b4c1152f4e0d1418189688b7330d462782cd18c9045608a871b1b0616e271ac1b1035a0d9c5c34115822a38d488e45b98322063c08a9615267216e45c34f439eee064271ace351efd360e0b6871b022a447471a8d829ce70c8418586e69c6b0c840e44d8382da05847bf8d83113221441558237068648044569187256d360e7bf811522391dde25d83c709fd045608a83452f4e1dda4b4c24302de25a49648d928eef0c0c121816f0ad225a46c98d830eee179ca4447779c6a1d0a08ac57d022a14740b6818f0eee2e1c73983210dcd39ce7bf9055222a41b481d8153037604243cf878f0f3204c42da8fe303520d7c87f47779f0e0fe42dcc191282e063c1b38f88867b196cb9c41158afa3df47c585690dce0c840c78b870dce1ddc0c8833d07f2056c08a433da82e06ac1ad83692e9639cc3a488b3067a16e2739cf79188516e645b880f116611dc6e18d9b1ace37f46908cd118d61bdc242944d0b7211747a184bf1ce51dde0c893591dce06ac1b883210322063c19481150eee38aa7c5cf8b0af9)) (q (ReplayFast.packedGroup 6 0xa5c3539511087e164c1f289bb0479164e2c9843f0c6a02fc36182970c7a1a9c39b9757000e093468e8f0b081e3c1a2c9c3b9052e1516a888185047910fe1dc8297002a0574003803f0b3e1684282850d2c820dbca7e843f00323b6475d800f2736052c18b8b871cfd10fe00a80bf07720a5c28285450d86167c2d0964129fa18d431e86a70e6e001c01f80f10b1a5d5c21f8a73062e5f848538ed91d762adc0a58e791cea103c36745458c6a18f435386450daa05ec2bf85850a8a03c4bab9023030a3c3477b8e931c5e607c38243b98b26005414b86350c7a1a9c1dc83e5017e0b1c0ca4593852e00541dc83e50c6a18f43538585137614b2127c24b049e386a0b9c5a30b42159c0b9818a877302fc1dc82970c7a18d43559757087e2a240c743b9852e0ee4296c2f904790ee647180150d961b0c14b815f2eae18f431a86ab017e1cdc36a86d70b3e168c2d0852d0a1210fc2b3817318d20ee426a8df5133e4aec061899c8a5b0a5c05f852d0642540a296d7570c7a18d435586d70b2616742cf82e5023a367c6b58dc51c023494637801b090a19fc37d82ab0a59238e14b97570c7a18d435580150b4614142bf843f1492426239ec14b1cfd08ae9cd814f0296392205fc3730e7a005405f896107ca08ac005930b0a2605644718007070e2e2c0be888d133d238e00a800b045602fc9858635279e291c471496191c602fc1158015000e0e1c5cc800b068a4c2c52348e3817e3d8a115c22b0e7b0a5c0c1951104791b3e67d8d291a6508ae00a850d0a1e02fc2cf85a10016590400383870b3a1b3c14b822b06de53f400c8ed91ec6399425589b90e47001c01f800f15e51b3e14b822b0d9e05f411e46cf817e005431e86350d56001c1c38b99052e5d5c21f80f10a1a143c2cf85a1001659040c683172fc20c9c1b697c50fd6296c061973302021b3c75d80070376578c3cf8e4b1cb2396cc008e368d9f3e5c792443f800e167451f89d7071a2b0214bc71f002902fe0c380be8017141400540bf830202fa11ec007070e1674846411d800e3f4c76a40bf802a02fc2c283e5001640c205fc0150e3e08ac2cf85a1017e002cb2094fd031204744f08f9b000e00fc75d8f4f1cca3a64719814f12f5047600a871f0c7a18d435280070b3a167cbab8ed51ed6169c70097e1257502fe00a871f0c7a18d4352822b000e0e1c32286d50b3a167c2d085050a1a15fcb2085451ece408c0c4975713c217fc95d895d2f8235a202ecab1000d00d671f97ef3011005600a815b047a02fc14b8191002a0b6c01a80bf002a47c402e8d991c3e39ac0358007070e191431a8297087e49fc08e93cf04ee3d4c75995011021173e74d8ea72f5a006a14bc0bf0c6a00540c1873d006a03ec93f815b023a1b2c361872112c208c43ee88e303ee5fec52c8f192a0106fe08786cb0daa01545c389db00da40ba05fc015006a0614a88818702b6001c01f86cb0b3a167c361872112c23c8499b80190c2a3bf434780bf1dd23af402785cf037e1f7408780f700da39ac70f939b052d173e0278007007e015402c8e6b1c3e4e6c7418e191d1a2a5214bcdd3052d09361908f7e837f1f7407b89da817f001c01f8f091d1642747108ec11dda3b6c1e6824d009e2a5201ac0152a22056c08e8007070e167431a859f0b4616842e7817902225a8415f831129ea1b3c5cc873d02ee06fc539803504ee02647a38ed11c5a3c2c7718411017d1b3e00a817b0b9f005408e8007070e191431a86cf08761c8c93f819105b647c473585cf000e3acc7a38e911c5a104495a4a01800e167484d4723800e0e1c32286350d9e10ec00a9511023a1c8c5008eab1d363864751841104a22cea500c0152a221c8c31a86c30e6e3d1408e8007007e003c19097e11efe3b6c84e8ec1009e5fa2391c18700291b3e00a811d000e0e1c31a8185173249fc9e7872284571b2c36a86cf0b3a1b0c11482d91571005675d859d0d961b0c39080151e42003c77a90a5000e00fc2d1822b1dfa5f847748ebd1402013c02e8d991c3e4e6a4dccea71d52367230ac00f1d4203a470c422f801e4e6a00ac11d000e0e1c7a28015173208bc30a90a11a3233d43e1c4a50956397230ac0070b3a06fc539870d0c6a05f43e1873d020209dc72f8f528b9f0d1413b4015823a08bc1908345030205fc7bf8014845f0474386822f068a0c841b98f7f1d5d0be600383870c6a168c11493b6845f03c4bd58f450e1a1b2c36187210462173c30a83212fc2262ca8194fd1ca63932078c00f1d5603c4750411d823a08bc0ad823d86425a82117d0a5045e001c1c386cb0d861c84790806d29fa387c03597eb2fc2393475e8e9f1dde3a2209ec0070b3a26e4510838d14bd0476117811d02b61b2c2ce859f0d861c844b08231266e11d450881f7027a58442c0819105b6343209ec6cb0d861c84118815b02790476190811c827b03ec365859d0b3e1b0c3908961266e11b453d411d845e1b2c2ce859f0d8604740c685810e422584118933708ea01b4ae581f70ba208f208ec22f01f6540c36a86cb0dae1b0c39089611e4208c40fb811d00da04f4a7e8e1f05f216040d642f98e1a06ac7788e5305f25f3a70fcf37000d08be72a822f02f61642117d0ab1caa0c8436586c30e4254440ad8f450b3e168c8f8812b00d639ac080831729ea42448568e9f0382) (q (ReplayFast.packedGroup 6 0x16745ac8d252fbe34aa05fc1bf0c7a18d4352806d0032001c1c38b99002a02fc06290d4837f017400a97b30d9d047600a859d0b3e5422078c40f08cd031600a859d0b3e2b6c2e889070a9e152c68740bf803229ca02ec0c50032164405f847304ae18f431a805d273e1a9a062c0190b2202fc2368a8900da0314b588ebb1c8a39943c08e98817f001c03682d500ef0054368406d80323d8a02ec0152f61006600c805d002a01f4040851b0032017400a908300b201542ce859f2ff6296454f953080bb006402c8055002a1b2c36a856100ba3ab495e843e80bb158400a80192106016402a80810b3a15fc2c08ce92ff600d409e95312fea241c5634035aff60054841805900aa16742cf8a6915822b4cbef95308033017400c8f2106e608ac02e801906e609b4790806d06de00d4790859d0b46089c07882251f3608bc75d4019803201dca92401980ee017400c80bf045618f431a86a50b3a168c11380f19ed6005400383870dae16742cf97c105ca0a5c63640bf802a001c1c3979d0b3a167cbd986112f5e1a3c1ee8035044a5d3408e818503923a8c00781e680ef0dcc02ec0770032005400383870c6a168c0c2805d2a3202541f493b70479017600c80770516061407880bf0c2a1674a8882f91596607c03694fd1c3e05ec0c2805d1cd63dcc0df40bf8c6a18f4354859d2a222b2c05f824f0c6a18f4354975716fd0be600383870b3a173a145c18700ef0a2c296807700320be41dc86350c7a1a9c2a2975707ca3d522a2c015171e1b5c172859d0b3e37d414b89cb1ed514b6145801900ee062400a823d27323a12145c019002a01dc1f493990ed908be852864680ef18f431a807701e300542cf859d20f6184203bc6a70e09006600c822f00ee03c40c28f210c9108be0c38077803203c42c2859d0b4601dc0368e1f006a0a8411281e3023b429411740f1802a03c483d80150b3a167c308854481e3006400a907b00ef1614382401980ee25dc31e8019002a001c2ce86350b3e03c4bd986a51ed63d3c7198907082217fa078c0770c7a006400a859d0c6a167ca2f86110a5901de0c280190c7a18d403b80152f661a941b8856102fe505c0d5980d051501de00c8635031218f400a8007070e16742cf85a328be184479683750ac2505c1b394f51cc638f408e40198c3600640c3817b01e201dc324d511077101de00a97af07ba00d42cf859d0c225d34112868f0b1e3d140e0806b1cd642b403b8e9e83833dcc8534077801e001c1c390ad00ee070476387a104264a8470e8e8711ce3b7a0f3cf45000e0e1c781909d00ed03c600c818702f6186c2b086cf0b3a5444565981f0c6a18f435480f10b1e0dd4bab81e705f6429a0f3cf45002a16747358649215a241c55f40198c36079c00c4705802a001c1c3934f0da3174486a46cf802a18f42ce86350b3e1aac30841e786e6186c2ce85a306a6079c00a863d0b3a18d42cf86ab0c2208f22e8c0150b3a167c6d085d08c3715842b18547031206140bf861b282e16742d182270ca642947a2980d1c7a08be003803f1d763b3c117465386e206aa323c007007e08ba30dd4170dae00542cf859d0c7a18d4355861105f20b94bab83751e8a168cb1683672cd22c04922909e817f25dc00a8007070e16742cf8f03017e3c442ffcb591a4901de03b8e9f03821e9440c84671d9901de003803f00ee4e6c40d84671d55174600a859d0b3e36922c9c34d0da110fe2e8813c85ab12947ad4173894a260a088c89906922142062c7c3000d02fe0038ec10b4e3c4200cca8903150056062801502be1c7c11681732a2202fc1f280fd003209b452a8007070e16742cf97c10c3502fe19086c3017e18d439b817305aa04440038387173234345614111802a1c7c003838702e6544401f859f0b461684282964129fa044418894f5170e3e6c75d806b0e7a2b52088c0150a1a0b540b980c5017e59b4686811101f2064216ac173002a02fc38f822baa2206141dc4173864218d400a80c5045a1c7c0af8007007e0e1c322941b02e60b54a748b9914aa0f9400c94fd06de07dc7cd822b1d750b560b980c5017e28f20b9c0c5283608b400a871f02be02fc003803f070e191431a817329d22954a7e836f05aa0f94218801903ee28047cd822b80d608aa16ac015018a08b400383870c8a18d4a74871f0c7a25dc352817f054a0dc4bed843f05aa2ffc38d857d1ecd0ee6003859d1e2a3dac71988611da905ce05f86350d86005439b80c5045a057c0b983e501fa16148188a7b077105ce06280bf0c6a1b0c00a87370e3e18f435297e106e20a2c2c983b9261605ca2c9c0c506e20054282850d0afe17fc7b7428b8c7a191ca0b828b127910fe00a80c5045a14342bf85ff03ee06b214bcf151cca0b1476a40c58642005414b8007070e03145cc83e5171603ec21f8d0d0fd510fe00a871f018a18d431e86a7052e001c1c38b9917160f94a2980150e3e057c14b8007070e03145cc83e500323b642cf85a10a0a5904a7e836f023b3aec3918e64818b0a5c0628431002a1c7c29640c5818a0a5c00a871f05f202fc00383870dae2eac17240c5852e001c1c38bab017e540c00a871f2eae5eac14b89770b3a15842ad80c5018e05fc1ba843f064e2ffc08e8ac0887f4c2c4cf81a722fe3d9a1dcc567017e05cc329818a852f005431e86350772) (ReplayFast.packedGroup 6 0x50fc45091710aae48943528d5b04be5102112c2251b6e3c045f042258dee489490a8361179503a61b3865501d235ec2bc830b186a22040a1870b2d8a310405786d9092a0c2400f820117ad03a6a1f88a122e2489469c409f818a155c2b08547287e22848b8809f0ebe320a04fc5470aae19540748579048e0da493192d304ba50fc4509171115221a440486770ebe324c1f6845d073a5adc210821d0bba089466085971712027c14a4247a87e22848b8865512fa49441438ba9198a007c1908c1281d3151ca1f88a122e2155c3af9019195d03162b0854701d203141238cfb090e0d9c1688d070af20c2c61a888102861c2cb628c2b015e1b641848161069627e41aa834104022f02123c66106ce091cbb192372e0a0584b628d4e848f091c6c082d1a826096e18b8b8e818b03a406286550a8e158412d8729114245c4453884f11522174bb196f506ce0b4420d888102860c5c36c93d519da5b8c675441b8a8e5bd42b08ce485a30d9c32a82d10af20c2c61a888102861c2cb6280af0db212542748309074a07ac10285c7177e30a2168cbb906c20c5c1438d0884b75bd467140c58a8e5bd433b80e90aae0fbc0628a8304b65c140b082bb114245c445485690caa0d9c18b96c5035e06c409c82d11792035c6a894850c8e352c6a68613288217ec4c542d186c24bcc358921484b719dc54196f51a6e091e1b38881089a5b12115c49504020c22074c5610a8e03a41158247171e0be47db4247a752091c64d8b2d069a04a2123c35f090e1be415691b12cba0d2c1908c38845715841158ca919f62e3c1af83211a822d74623856f069a2092074c5610a8e1954359848705a20da407496f50bfe50fc37693890ad2163c22d855f03020d4c0d880d70c2903a61b4870d06425bd4a1f88a122e203a43af8c7c81d350fc4509261115221a440497630cee097432a83ef018a5a6c2b481610b1e06c40d7845b01ae47c42fc841b0d321a5412d9087013a0e2c074821d175e0a547ac824710e90b4636196f51f9a50fc45091711e020b42361c6c32dea2ed463e836124a11b0e32a96f5057622848b883210ebe2e9400f8c0c8d67151c33b96f50d53323c47c8b448d4f033463f45f78bba17dc3c68de08d4b356c49b8d568d372ea40668bf08ceb307c63f835d176d192659b93a51841191e7e0930c8abf19dc45488a110d245c434c9215051a157a226c4830899189e3138a568c8b1224b2e45d18df217422efc4870bbe4ca231ec65d0cca006a317c62f246918d646084b08c4f11d42398f2e8c3702bcaed4615812611ea308c6fb0da517fe64e885f169d17461af965c8b9f165c11d8e56800f001c34d45a3800e3eaa16bc00705ad1076003841c8157001c05545a1800e3cd22cfc00728e11676003896e853b001c14e42f7800e0bda2a2c00712bd02c600380b084e3001c138452d800e50aa22ac0072b3d10fe00394f28847001ca1e43d7800e47721dcc0070db50e1e18e831f14210dbe11d931285f315bc80642e58ade4f9c95442e183ea210a16ac22f171d0b4632a92370ebe3272163c665204d0ad6a168b8e852f1f7c7eb428b8cce1aa212fc5dd1c45095e6718c1d176a31f46728ceb090a0bca127c4b114161a145f6423d819a3222117c0cd1985089e80386ef044d08ae0668ca8844f19d4b2b42258e0e5c645218db083cf1bdc7de41e3ad562e3a0ead21f2d6d072e376871283931bb4a0a41bf8ada39020b9c34b1ef504f6342845481bf037c211411d81da097a089c2f5022503162a6921724da0fbc35993230a5d02fe0a9881080f31b6415a4077807a1bca036c14f2fb901ae1e083d680bb0f9450f40358ad6250a00ac66300f1003e25282e0800f00542cf8035001e015c02c9083000e3aa45514007801e005401a859d0b3e2a7c00340198b4e2aea003c015001e420c02c836f00aa01ac02b8049000e00fc73e814b1cc64e6a007c035003200540038387001e01745cc83e52a32006402e8007070e22340078b9907ca00d400a851b02b22a244cf400f806a00542ce859f211e01b400c8035000e00fc2ce86350b3e3d7c75b8f57001e0f3425281531b2628ac5398d87241a366c13b854d28ee01dc0e582d1096e0efc79e40778b3a168c10881d503c63b4a036c019002a001c1c3805d2f622e6202ec019174e00d600a86cb0daa017403680350b0602fa01ac0152106016402a8019000e167436197fb018a00d42368077027a54c408e854f071a5354567411d8046008400a859d145229142f08a32806b031400a908300b2015c02a80070d9618f401a8e63023a1744bfa84a527f2189a08ec36f00d6001c01f8f571cfa05cc79e40c5aff60054841805900ae015400c859f1ebe3b8c79c950114c501b600a805d210618f431a86a500d902fe75692bc80ef016402a801521065fec09e953100ae167c4ee89d1023a13dc9fc406d80ba006400383871732015403580152106016402b8049007e01b403b80c5081e398c7558e7502962baa03bc05300b200640038387173200548418f491c86103cc0889ae80bb48340df80bf00ba01b403b86350c7a09b435340778032191431a859f0b42072482d81c90b061b2c00c8015000e0e1c36a8077095639940ae95fd09e2223453e41c987ca001c0e48417058e38ca0e4c015018a43520dfc0bf2e460172062c0150b3e)))) (q (q (ReplayFast.packedGroup 6 0x33bc5a893290cca097c94a41e38936345c6ae8bf316f231845c0866503c636e2000c0010aae15842a38205201e093c655835f048d093e0668c7f2472323a123cb5f1a8633f4331834d046e15bc7fd4205811e00042b08547040a093c9ac834703020d4c12382570ade04a44de86632015095e1928cd32e363242127c24f0ba60cbc17c92e91f99093e243824f1f9a40243428014849f15bcb2e93890d6a1be42c98b2e840b155c2b085470456260434182050d364d641a3818106a6091c80885712c4e027a123c29f06d215e42c781af14a251a41188f9c840b027c06692e91649027e662885f16ed000604785570ac2151c062809f04ae00042c7847508e60c8412382048003151c2b08557011e031404f822b04ae1604190820500022ce4611897d11d908164a4822b040900064a485790ad2095c115870d10e2099497886032d0e52c47d39581039a1d143758bdb05420a8c000802b005e0ca404b80c901b604ac18083c114ca2b5c0d589f302c20a54175824f116a22cc3ec91890682113c4cb81bb27361e843c282f11c2a2c92178c2f105de23bc0f8834f16e50d0679f8bca852b252439888a711421f448b882c9049e0d7c609425799e6328c5aa8d3917ae0d8c43b8237069a1a0c7c387e2818b4d6414f818906521ffcb69901e813f023c14a85470ac61584047809f0b0215e419080c504ae0c94bb6875d115622e43f786490e620bac8ba43259666217c63e4257890e4bc4a5886eb04ae597419782eb121503162b484870e1a1a3c41089bd114a0d1c3ae88b905d60c940f480c50bfa02e497186ad17b656048d382a30056032479886a3068259748ba86f9069630421a0cb4d12ce20aa192c381296219cc50542eb869a0cba04fc08f013e0a563ff858e813f023c2b085470ad216042bc809f06420b8414a8bb719ee2b4467142958cc20a549d587311afe2f541a888a885c30d341a58b0c852b2f1c647835d1861027e2b4868f25e2180c1c0968729621bac5ed867306e60c84237809f0e96198c1a68237116e19d421285291f0109a6bc781ae840b08144be80830b262c42123c87104ca0e6c0198325100103163f293290d0a031204fcb3516b6027c57c422b8cc6198459c420597762fac57d864f17350316452875d1172282c2588629126617c45fe409f8d0a0fbc2cb84b1116a22cc3ec923324ae4bfc59086bb05c1023e2ab8563013e023c6f480c50cee155c2b185611a2e36441028db904562fcc6ae9295062e37aca76934d116e379438485bc840b0d9c2bc830b186a22040a1870b2d8a0c5c63080af09061b6424a84e9061237ac15583a503d6081437693551bc908ae1b086f7062e37ac14384f729c103162ab856310ca158c2ab8cc706be158468b86570cee36442a380c5064231840f18bf31aba2de41f6823729264bd43f18de12d9609a46f241e39282116c11d8d5d07da400c6f086df136617742fb85cf1bc903162b18557198e0d7c6dc83211aba31845c08b78811f03142b1809f011e36b424385611a660fbc2a3836703c60c2c11296c5062e31e43258161171e0aac29a86ed2d3d078e0628563013e023c6d684870ac234cc6e7856d11861bdc41d875d105222e42808c07062e078c6bb89ad098e5d9c70540c58ac6023c04f85470f0636b42438cdf0df25aa2047c09f0aae158c2b085470cee08ac0478317044a03141238d0b2bfe33ba123d295114a1d7445c94ed289e3742047c22b06ce091c2bc8c351102050c38596c5015e1b6424a84e90612023c06d424784560d9c04f85570ac2158c2a38317048e0a545e28d0b1a6a0d84bcf42958cee0fbc14a90131ba21bb494a9328852b19dc91a836117cd091e67f8d8507de18ba115c09f0ac615842a3822b05d6091c75f8bf52eda15bc3ae88b9052a53b4baa42958ade3942123c2eb090e15842b18547064204bc14a848707de0d0460d8c9f16620aacbb68237122620f4348824686830fbc1af86f9090e597461e8b51055208dc97a89131ade09a46b942eb8ac2158c67f8cad1fce0d7c1908d4518962d84168c56f052f0d244124295991a1744677424799b209a466e423f8df258d2115c09f0ac615842a3929f048e121c11f8563013e151c2b08677253e08ac123865704be0a5467082f917e90a562a385630ac2027c1158677253e091c32b825f090e1be4b2e8bf484bf121c12f8bb30476327cbb6965d107a1ac4923425f86421c0c1f784870df259745e9823b2562244ca558d730b2a4eb46b7424799fe32b45ef86570df23514b2e94a30d6e5ddc45b422ba53e08ac2438247047f323437c823e848f08ac243929f202632ec37c965d1aa508ae67f8cad17be361437c84890ada4bfc23e8500818b33fc1758d84813f027c06285570ac2344c6c685470456091c5f782bb114245c412f82258af20894440425f8aae36d49128d58848f19841b0808318ba0c845c78297057508ae66180e990be2dd204fc0c501d2027a112c6d90e16050c1b592d3045503a62ab854706ce50fc45488a110ba45c418b80e90af230d444081430e165b1405786d9092a13a418483a503d6080410285c70d922fb41b0921481d3151c2b0855701d250fc4509171044a34049128ce6844b151c18b943f114245c4454886910ba19542ab8225048e36dc37694ed1a8e5adc81585dd288236ca123c547062e) (q (ReplayFast.packedGroup 6 0x16d47f081a906be43a204cd0530212419c87a858321ee148c04c8f9f12b2027462b40998b0604b477f8099035e06b4773827b04fe108a04cd06720a643d42c190f706fa03ec0a580c9005a0264ab4879b21dd0df625b8aaf17d1094e1ef90f504a63e7c216817720a64d8487783c7097e123400e854f0a924dec1be83a30a864d446dc4253a1ea054c77d80b701ce10240dc90530f3e1e843d1819f02f24ab43c792a110623f84872809b0aaa56ccab6825301761a1c11a8403081a010c9b0941921de43e442d95430e1e042c08694aa881343d40a980e703721e8423b90eb0f0a1e7c3c793f7013a40542049039021255d4aa18a9c88133bfc853810f02aa151426e84e308111516087815303721e7c95681a721d206947f095451446432a23bc3cd094a557a204c5a1025505a687a90f302d205dc80a84771fc203842044477833e065c87b9039097a0532204d0f321ea05a40bb9015094e05f4ab29039073306641ba4169a1ea43cc0a98f9f01ce06e43cf87a1255a4a84204816921ee162c2a28fe1013655b4ad9955108a2100c875847721de0e641fa91ea82d306840b445cf896e12fc2e3d36121dd16f616f80428a8b1e8c41881972072181425e90ef1e56100c2654409a1e6054c87a80e703721e8495090f10b220f44ada80bf1fc2067c0cb8a7082d343cc87a8f9f01ce0dd40bc9015094e559481c819b0b16007a08cc15f07ca046406e80e701c2147c4ce8f9f1fc208a4865817702fa065c0ce9095202a439481c90e9058a26c208cc3e502d23bfc2de90390332066c0cb90e921ee3f840dd879f255a0464865954504ce026c0698f9f08a203ec87781f72356084417384088233288c17e9469023215122dec15f02d204ac0a590150abe43dcab281b918e21e7c3c788c90b6f12dc261890121dd157e1f285830a7f5bfc29ec9870f3d14d60e390948a5343e410b936113b243ba28fc0ef01c243c44788fe08a1f05fc7cf44fb88061044a0c90ea89a70f441e283cb21e643bc87584d326c112c6070847d834a3f82237c57f0001113e2a78732889b229441d881f2cfe0b14b8043258a0a1c0c19289b30d8a5fe422687ff0d5911362828325045a1c0c4d986c52ff20c5c194800114221642192c579064a183c2fe85050b1e225c50843258a0a15e4192442594fe2a145138dc10961099613288730a0a5612132c46d1b06158433584370b22109403f8027004a59f4132832103c1109614c846d0ac21644287850d1349108620992b480df01bc0dc441ba48614fa204d2ad0f6a607406741c7a38a071c8f9970887ff0424176813087fb0d2c1a68af0873b00042c54381848605bc00f436386c60d2c34b436396f20d24630435d87ae51942db4123820612ac0914355800216221a8c44b11e50d061a793c0864b01549774249879a02fa020c01f02de247200fc01f18860c84373801f0616310a00fc01f1b2e01046cd824906ae2f648dd83610649010600f8d972c1e1c9c1a5804104862a94376947b114e2d5c42784a30e265e346c94041803e365c18b8ca506be01045ec829f0d1655ac192cb5725ea364a020c317194a0d7c37c834b003e365cb0786850476020c9e488030a8e1f8c3f085690f8a010414683251b2a165c9ef88750906147c1f5853d1b0d0c9634485fd07ea3ad46c98b57081233d2020c041241e13ec6ca401fac1e0d046cd801f28f60cb45ec88a1194a0da4192831704850d0633b960f068a0d5c12186e723761bb41b38d9306ea179cb194325a2e253b42b4832502da361c2b78d3a864b06bc0a18d7c860f0d241b088248603195cb5b42dd87fe5e0c16e86c70e6a2f72112c50504490bc624883fd244d087e1a28cfd043e0bac2f38cf50ac620fc60f85c316690bae67a890919f5087e10f83570ac60c0c67b401d85d6342c6818301003a0bc4684401d85d6342c681801d17720c1c192401d9a060bac6858341237634146728683111e58b46808b37051a0fcc1a4823700390d0617583571a150c964848d0685e30bac178430786c23c3c59b43018a4e3082175c30105d60c5c68442eb8602340c376836705d63404678937519c90c06640832d18420c847dc42f1868a342a175c57702da155c0d881af2d6247c41a9857702da06c42ab941703210b468be855709320c540959218858f28444d286aa852b07d437e42838b2a179c90d425f860e41da12bc6f7259e15b42448930829b0534081887f094e50a2127c5030a0e2692123c29f14ae0d941038282847f561435640e9862e151c11f808f0ac2155c07497590a0a19dc1238c7f19462a0c6504247a87e22848b88247195e5bd46484247aec64062074c505048e1be40748d8d272e0d7cb2e8d4081d303a437c82ad06be217c59f90230bbd091e65b8c891986334c1a68b2c806b0ea401a423f847e143c28685850e3e1aba11fc31700010816341902683c719fca5540c586c24f4a000c00103c6158c656856119fe155c6c8808f0a8e3f9c6a280c506be1a0c2b78bdf058e2d820f1c08f0002155c2b185610a8e078c4328ebf17ea121c102835326b24a7cb2e86ed2ea90816bb6883b0ade121c1028c1b19c24ac437685df278e109c7b692311e4e3362102c56f0d0608fa0f1c08f0ac200042ab85630a8e031494f832103c6327c60d8cc7191a0b4459841e389361be40f184872cba) (ReplayFast.packedGroup 6 0x23404a8091133a08c411490952196070c01e90671f3e43a408c8fe101ce43e40a582ed028e43ccaa08795026e0ffc0c9c4bd20a6067c87b4147829643a47cf80e7046243e40468095012226748658229042202640a390150a7a06da0a3d095007a013c04c8eff0e5e43ac1e792730ec61e543d683ff2be2414c0bc8042827f3e7c04e80e72a365544021818721e9046607390cb009e43e404d82672a8a1dfc3dc947503f20b9c17685bf1b4e40e40c990f302a6585a04cc119013243cc0a990668133046404c90391dfe419c0a79015021e04fc08c9067013240e40a79015021e051c7b98144827f136c091c4d10a590466091809920723bfc0fe90f302b2419c09f9053033643dc2c681971fc20384a39879f255a0664874829113a6094c22890ef167a55a438483830b420462129c25301a50a4604c9039027e414c0cc906703fa43cc0cd90f7032e3f84a39879f255a4a9c87784512ada389c7cf413fa0ce048c0fe90f30522160c87b813f15923f8487a852302c2026481c83390a0a52ec0a18980827f048c87a81fd21e60a442c190f70a460f940b080992072056402a8eff1df60b640d180f721d20bbc19c84db0a0a1344a5d813f02861f744ce852d1b4e57dc86590151982378c3768d8b05d21c5425094088673026481c812303fa43cc148858321ee43d429182ef034643a407b83e502b2015419c8145005e00a451795db0fba26746d3960706be330219cc099207207f4879829102b20c4c47842ef82b223c418991aa85b307f487982910b0643dc0b0809920723f840d8845121de0bec8d542918246419c0fe90f321ea026481c90f10b1a03bcbf184d50f3e1e843d292ad0fe6206414881a7034a43a47f089632a6655a49b0825d04ce00cc1bb90eb2196103c3fd83cb0722173423385e921f10a46091906721e25f8c3cf92ad01de163404c9039280611f20fed0670246026481c84f30b1607f480a90a70336069c0d2905321d23f84be5825384ce0bf486541fd89e6048c87a80992072129c833858b096247940828a928247048c83341d1a82e3f82091c561013240e477f8123032e068c82990e903fa405401d814f020a094c1a381891f3e039c04e9505256a5bac8f28665057e0ce4155815725be074c0e8829100a2013c87790cb2b0251a417e93b50a0a1c6438e859e852306e43d0939b0e9e0f041c58377073643aa129c0992072048c105c1a306e907f604c90390246068c0a6c18706e9048e04c903900aa3f840919053029a07f487885810b0a06c417d800083fb06147cf8099207247c40c381fd0afe43dc22585bd01bd07f622d8f9f013240e402a90f3011e054cb9086ad256a13ec021414d9fc2048c82980e10ac240544f6814f03721e7c9569403029a43c4225896321ee56042bf93b4829b026481c80550b02161487b8001276a11440a185c68247026481c8181073102be0a783a08133026405790f10b0a43cc2c090f7097a419c0fe817b030a0a42057c0af013206147cf80af20ce03bc0a5809903721e7c3d0878f25420534abd80bd21d6100cac090ef041643dc3db8122841702640bd857f20a63dc4879414d81320274091c17b20a502be83380ef0132151c0a58efb202a040c0578f9f037247943cf87a10f4a4ab43c792a10f0a1fcc40c94ff2a2e23bc24282e70dfe0aa4a2687a910de21ec40e81231fc2014c00084f3095a0f2c20887672af654843d38467002219644c996de824756ccbf2956d0136101c20a9073017502be80a810320ce03bc04c85471df60534879857f21ee048cb1296eb0f3e55d43db953f23ca4ab426084c521de0aa41ed87a9103a12b43b3821102be296c0574123824602620a6d0670132041c091c17f20a5041e2799015020603bcaba91e5096e12fc2e393b4815f40cc7f04099a1ea419c04c81070b0602bc87990eb0af24d8412990ef202a12fc0a64107820e1642057c03f0132419c0a5804d21ea160c87984a5079a02bc7f080e12aca06e446b939b202a1e8425f821108ee43bc7cf805907b203ec8ed40af8132160c8799067025a3bfc0cf80f720a610242468f9f096e12fc0538ee721de06a4afd868d015e29dc13c859c815f060cb164099a0ce052c02690f521ee162c2c6809905b23f8407b80af21d600fc091901502ba05dc0bc88f11f3e08440738959082e4e6c3d083cf07864a8487c90ef2786482402141238296082c09140af8b6e02bc0fec1bb06b24052057c2d91fc202bc0a5815d02ee23c47cf82110072039c4ac87a503fa43bc4ec823121f107f68f595db1c8e17ec0fe42d9829643d407094730f3e1e8495692a104f63e7c04d95b32ada5544201845104ff43acac090ee84f7052ca39879f0f1e03840bb90152aca21fc63884c32bae43ba083d067029643d477d90f10b1a03bcbf1879f0f421e943c792a10f0a09ec829819f1fc256d47cf817702fa4054872803b020e5594477887f2a2e31c416084b70dfe5614a2687d706ea0d6c29482ee84f7419c0a590f521e216342b480ef02c21084a9f827b1f3e149413f80ef2aea54fc37f814b2fc61e7c95684f31df64b0c2638827055a3d0213fcfe105ce419c0a590f12fc61e94077858d009a014c07984d3035243a417690cb044626544ea8b6721f20dd420082d9212909ee833814b013243c4bf1879f0f32414c077953f0b1a))) (q (ReplayFast.packedGroup 6 0x2847f081a521ee065c82980990f421e8c3c28831015a02bc87993b527ee05bc87a877721de56042018435072902be0508fe1032e414c8338785015a4a8408f800f0132056447890f102de090c057800b0a260f84540818918e102be050820b1fc1028605780a120a6419c0708099019606640d0903921ee02f40c0817902fa40547cf956511e631c4b0d84510016171a05ed0670142414c06581992072052c0d090f7015e038404c80bd02f605fc80a8f9f013623d487883e501a3057c29f40bda0ce028482980cb033240e40a581a121ee02bc070809928e61e7c3c780bd04f605dc87890150c46232487784b707b640c205ed0670142414c06581a121ee066481c814b21ea51cc3d092a10f3e4ab405780e11f3e065404d8d752ada554405e80d121e21144875840307ca43bc26b8f048197028482980cb02f20dd2065c0a120a6032c81c819b21ee02bc833901502361e84950837501c206040be90f51f3e026caa888f321d6114412940cb819604b40d99067029602bc050905301c206dc3d092a106ea05e40af818102fa40542af90f51f3e56d487840d1813205ec0bb85ad21ea3e7c875809b2aa102be050905320ce0384879816902a602bc87b819b2072034425b817b01224052068c0a120a6419c0b480af21ee14ec04c857c815f419c87981530142414c0b494730f3e4ab40578a8d0a1d02be83390f302a651cc3d188310f424a843cf92ad0142414c0b4854701c2026477d817f1f3e026c05e80bb0aaa55b433282350d0e1dbc1e697f1096e05b438d40a1a0ce028481c814b02c2032c0d680e1013202bc0db857d0f3e14743cc85b4815f028481c90670296038425b8cb48143028405790671dfe043c068815321e60c14091897481a302840d390f7015e043c77f91f103b203440c381851f3e51941698975008610fc76480de81a302bc8f880a320ce02840d390f711ea43c40aa805502c2003c04c90f5107e51cc3d08ac92542114487783d9012e106c07d827713363e7a050c0af014205840658eff21d206c40d582672196097c0878290815f419c0709015144a4054833814f1592419c80a80e12dfe0284343901520ce02b40a781612dda034481c81050146032c77d879f0f421e6495081670a3a121c057835b036215a4089896321e2552c87993b527ee04fc93e8f9f107a19c4b9a951a82270264270857c815f028c80a81050f3e1e640b383f3014208ec3d092a10d0e034481c906701323bec87481a721ee02bc228852321e243bc87a906b1f3e19c4a8d86651146524a068d015020a419c0a7803b02c2028405180e10096032c09681ab06b607bc3cf87a5255a1e3c0688be902321a1c37f82ad022608ec3ed41efa02a046e83380e12dfd044e25b81ef03e649cc3a983c1074e0ddc1db90ee8143419c49180a12072052c956879f28e50286050906712464ab43cf8eff03fa0b64089811b21e6054ca39411b821e1b0408d830507710b660fe80a102c2032c0d8825f021e3bfc148c113144613748e683b883fb419c49192ad0f3e038414840a18196579c05041f9878e02fa050d06701c2248c86581fd212a1dfc16c92ad0f3e1ebc04c8eff014207e415f81d914764fac021818521ea1ce44068abd21e65e043979585174502860b080cb05b60db405042d9a55a1e7c148906683fb419c49192ad0f3e03840fe8291adfe40520fed06712464ab43cf80e105be07e683391f103a3589481c41198296501a048ceeb119101ce218843521e22e7c875406180a200fc1e1939a801f0844048808d012a267411482312196425487c81c320ce01cc08c800f21e2018487781d1080607e421a90eb17460de41c887f90fe21eec3fe946d25820974773896283f3369c87880ef212a00f4865804f01323bfc9cd814b02a6053c81c90f3202a043c39786c117465a042dd85d71bd9074687880ef046204641149095007a023404a8091133a432c027821101323bfc0e890f52736052c0a9814f207243cc80a810f0e5e1b048758ba30b762a820e8c21102fe414c0e8814f030a40520e8c0ef007a013c3ab92ad25860742030c23100e604641149095007a023404a8091133a432c0279067001e43c407782112736023403f80950132052c0a9814f207243cc80a8519021e0c6c030400f846201cc08c90670452425401e808d012a02444ce90cb009e084404c813f21d62e8c79d945320ca100c219868f1d6a43d4402868b1dce3f8407081f92b920efc1bb84b70722003c3f990f30ec613640a5903883f343e48778da706f217bc4318390828f05dc829413f8132237208cd0f901320f4c1e790f111ba43aa039d0671f3e039c1149095007a023404a8091133a432c027823121f208440fc90f300e60f3c1e490eb21de0dec04c82310452024404a851b0e3a56c2039c2110462023404a8091133a432c0278229212a00f48338f9f01ce04649cd906701323bfc039814b02a6053c81c90f3202a069c0cc82fb0346043c39790f720a62e1c0308fe121d612dc8778da7027e11443bc83b08233419c7cf80e70452425401e808d012a02444ce90cb0386013c11890f90422026477f90e902323f840a39039032e414c0fc90f3052207f40a790150e5e43ac5d1813f0ee61ebcc0b953c85230f3c1e490eb04a71ecc87741fd81ce49d486541f982a60f549cd41478422) (q (ReplayFast.packedGroup 6 0x70e551833d249906a64e2854f003d068e0b6872500fa01ec0128027010219ac1fc88af086e1b1436686e1073e56c41ae8625031d06760b68cca83272634982892a830f015c02996c0825b05b4096417986c224aa0b4c9b5147223845bd8a26829b152c510414787522b7a0a0c0cd130904fe02c80570d12582a096c3671995048e24887250e0616c208ec191072e065208dd417033a062a08cc0fb0191044e63c83491721041e583834d183502b612180c1015a31ea06fc48707de4d7a060c0c118be090c2bb973d22fa155c8fa816d185a12642c58347189216342a086610a9e59b4227845b07d606347c488a881970ab437c8f7c8183090c624854b2ec6314c2bc92550ac2481c8b440afad6a090a056c5150e750286251947a81331c2cb1d82070c261a34b8c8245076a176c15c814127a9024608781452c06048a03ac075015e3f9203acfd1004a01fc04880ad012201547e3814b00b23fb402b8fdb00fa01fc01e821301423fac04c8d0d1f8a01d43c4838511d63fba04cc0571fb6024402a8fc71eea094454780988143015c7ed8213007a01547e3814b00b23fb400483c301423dd47088251113a1d8c547841725423f147f9951b02f63f22050c0a11f8a024468640a180ae3f6c109803d00aa3f1c0a580591fda01f403d807f010201d43c48a7b11d6100c0508fee812301647f680551f8e01f403d807f010203047e280911c22293c1c280cb14f5028621880a08197100c2188feb0143237c7f94091857e01547e380c11f8a23bc3c487f70076052c02c8fed00ae3f6c03e807b004e01fc040904f1fee032c7ea80a1286e3fac1bc80df0b4a0e4c1c8809108063fbc53d84111ee9037e01297c6814301647f6802707860282065c2bf00aa3f1c0608fc511de1e243d8803b029601647f680571fb601f403f80090426070cbbd81dd11d649cc7ba85a51fde0f0caef8fea81830afc02a8fc7029601647f680571fb6009c04082df1faa032c06f8f7504a25dec4a687af07861dcc7f595950181037e06580571fb60b7c7ea8213007a01547e3814b00b23fb401380091d963fbc30588071fd5032e70880ed02ee003c1b88cca815f3f4402b8fdb00aa3f1c1b683731fd2047400740ad83c23f52050d4371fd502666868fc4812312a42558ff11fe6057c38f85852c1101d616288ee80e7013c9964071a60a034a037c40f0f4d01ae3cb878f106a1e7c03797f0801f026483380a11fc201ac81c800f21e601cc7cf80e700ea43c40389053033e05a487b84bd0122132c215824921d5024600790f300d640e40508fe100e2414c0cf90f7097a419c0398f9f01ce02640fc90ee80e302847f0807521e2419c0398f9f01ce01c4950800f21e601ac81c814b013204243388403099643bc775954280eb01cc03892a1001e43cc035903920ce026403a90531502173c2f94075801e43cc1e8906700e63e7c073806b207202847f08099033e43dc25e80be80e701cc03a90f080e702847f08073096e003c879806b207212fc877936121d601c43f98099099610c4ac3840321ea0ddc252838e80eb01cc0508fe1001e43cc0359039097a43dc0d490e9033e414c833810703060cc48724073a0ce01ac81c814b01221e3c3cf80cb01423f8403980910f2e20d400790f300d640e404c84cb0c0a43ba039c0910f2e20d400790f320ce01ac81c814b013201cc82985f321e204fc87583cd2fe101ce0488797106a1e5400790f320ce01ac81c814b009a02640b4807300ea5fc2048c06b207202b4833407180d640e4833879100e20244056c87f17d2051c80a40918f220244874806b207202b417690cb00e21e8400790f320ce052c0508fe101323bfc25f90ef1dce09e413e80af01975f8c87840af8846132a056c00f21e6419c0359039029602847f08119032604da048c00f21e601ac81c80a11fc2419c0ce81a920a616ac87b4071a0ce3e7c07387a100d60742007c0a11fc2003c03890f102be23c2038d06700d640e40a580ef00e24054048806b207201c480a906701de057c05690f70296026426190ef03720f6c29e40ad80d640e4038901520ce03bc0a5804d01423f840078099033e06a4269905321d25bacb12953f2aea0afc3d282e705da12dc5b3958d2352057c86590f914aa100429a4071a0ce03bc0359039029602847f080991dfe01c487b819f03521cbc0dc87a1254237ec540407181423f84038905302f222fa038c15d20ce01ac81c814b013201c47cf97fd256a12dc20885ad21d501c6035903901423f84833800f01e6296c52a83e121de43ac261955b28b62fa2035c0a11fc2419c00781a3034a43dc056901502aa02bc28f88f121e2053487a807101e6296c52a83c107c20fa487790eb088e0de420788d108c22e8c40b87f505be01aa038c0a11fc2065c82981a3015a4054057906702aa003c47890f1029a43d47cf841300e219c2057c0a11fc2069487b819720a6419c04c90f302a602bc06590f107a2037c7cf92b5017e100c20884bb04fd037e87980cb21e20f440579067015a405404c8185017e12dc0c18114819702bc0508fe1034a43dc83380ad202a0554029800f013203dc04b83c107b243bc05ec4bb017d02be0508fe120ce02b480a815500a6003c04c80dd01de039c04b90f11f3e0f7c0c290eb21ea129400f40ada0ce06ec833814f023e) (ReplayFast.packedGroup 6 0x14c02a857903560d6c1b48367029a2ad42bc801900f6020423f814d00b200946ff857b1e3206a437c8a7913fa5974243801e835325fc4c68999130a1bd49ba41a393520334577414d80322acc3a0835724f612020a3c05900aa459c6d5915a826315a49d040df80b20c9405c807d14e9033e3e98286818301ec02c8081018101f60a38a1a80e3294c0a68a7480bb014c02a8075211245a482480e10ade052c0dc879f255a01c4ae3404580f6011403e805c818302e423f40a58a9a152c4da407d80fa02042c181a2808b01ec04089b72b9a11ea01bc34b2361009e32e80de80472a141d489f6804315dc9d04019803201140118021004a009c7078683006d018e03e807b00460d5c2b1852715662a1a022c0450cf200de0e18063006e15a4029807500b24d6c527814b036e1e7c956878f018206a41b3836902620dc40078261231a033c05288848263052c0db879f0f1e54fc562813112221bdc0858f7c81830bb41449544808b00dc2b4805300ea016402b80550cee01146658161018225fc18b8a132a4617742f185d9140d03061af8885207e41e4120814b1e6501161b3836912fe246c0668a13068a286c32a80450642253a01bc07b00b20084029805512ba59943f4836706d2058446a4019806e00640608361030e246a060c019006e1a3c02c802700a6020403a912f22560f14060901d03de100c0ef839b2251030606082bf006e44bc02c912b078a014c03a80e500aa40fc00c868f11de1e2440c8464818300dc89780592256014c03a80e500ae434c02a903f018200643478049004a01fc0e894b11a1a407401d814903e61a7c10981e1215107ce02c912b078a014c03a80e50d1e0744946866100aa40fc0a4803b00ae434c3c38073286a44ec2a781270c06493456c41ef81ca118c4098815255a4a84a0195b320b205dc7d441d19f8642a402b90d3042600f402c912b00a601d402a903f03a2343480e41df881e104489b81851f5107460728149113d030600c8037143619a49e2807d00ae015403f834506ae49ec35f86c706120caa00cc06300a601d402c80370352099c0608187128a0d1400c41c380a601d402c80550385030601b80c08387584c82140c180c6014c03a80590352099c4ae85690182061c493819d1256332c1f98489119e058429b875d11565e22060c06300a601d402c81a904ce061c060892c835344bc224912a8183061c03d80552b4901de19f80c0806f016402980370ad2257403b89fd0ad20c944f8856d274227da03bc05300b215a44ae8077143606a44f5858d0ad2014c02a85610aae26bc4fb9717035906a602c80530ad22574509816f13d501de02c80530ad225744f58077142605bc03e80810ac6161ca6a81a3a8fe145a03bc06513f9018e029807500b2015c86b844921b100de031835b00ee006450989eb27ae22cc91997750aca15744d788a513ed006633493c503523f0c0408027073e008c03e812b00a601d402c80570092015400c80e50892254c82190d7228242d40a481030796084c3b484a90956455c01b91588033068c00c41a9a78a009401393510dc61594b314019804e02041cf8fc3228a006485e41a380fa01fc09f832a803301648aa805300ea015c03f80810c2e458c0e1801880ef018c03b81a90345070e22485c121b1068e1ad925f11661d6445b8ed70d06016402b81a315de2b1c97281c315b2077c2ee83712c9a240c125800e838701fc04085bf0c2e2f6a0d4d4b100c606a456c8367019a26620d4c66706b6497c45b885d00c606a452b893f06e20d9c35693b3134106a634181a39cce17745ed4169aa7a1eac494407786b6284c50d93d7116e22d44598ed7109e1d6403b8a032962281c46d867d06b6005203bc6ed00b2015c9c280770bba17840ef8a0680ef196c38885a9094a27aa031c35b00b2015c02980b900c625748ad90df22c207bc50385c1116e22cc4f78ed70eb2180c501807714364e1432d85a913fa103c13289ae80ef4c0c4d791ff13d5018e02c80b906b6018c981826503de22cc03b857b1e3205a455a80770af6016405c835b03de22cc91981a303a2289a0d1d76d246e198c470416993ee286c94289ea80ef09942be855b0345018e02c80b906b601540f788b32466018c03b8ab50cd2534c36e89b7278a234c2a3855d02d215f4381800b09da1c8424185dd035226bcbb689be83534bfc212407780c6019450d832500c6016405c8065231e27941ad8027010201dc2ab81c30736259203bc68315324ca4526406380b202e41ad81ef11661d6491988b5105222dc42e807d00f6009c03f8081035207cc0318547270a0e6c438929714065db45194063864a016405c870d0d1e015c013859109e65a7443881f900c61774105907500ee27dc2a689ae80ef177402c805500ae28b4024805326b6293c0fe814b00ee288400e844514bd082e542854d13a107f634189ad0752095c51341f980b207e20f9c32500b202e41ad81ef11661d6401380810aae0e6c43881f303f34e148ac8a5f253a2aea0f9c02701020e6c02c80b906b607bc45a8829116e217402b80630bba070c4b2801d13a226bc4da9075094a26b20e1c07b00420322031c1c30a9e28e44f580631441070e00e89d1112226ba0d4c1a906b6016405c802701020e6c43881c283df4a0492f8a0683a31d6494293af11d1))))) (q (q (q (ReplayFast.packedGroup 6 0x228463f852322e2070caf28cf0849f0d1467f8321003e06a45db836901d2539489b822506be219c63f81c3003906a60d4824f011a0d1467e85e719ee19b4130424f86c202341298cff068a093c67e4253811a19dc12942618e76007a129c0151669093e14388b710d20fc459a408d85d602345db81a999fe4ba459a408d99fe33ec00f808d18fe4d640d183470616199c7ca8c1f04a633da046c08d019a33f2046c01f19f60c94678808d19f20c5c63f8ce306be45d416688b7176e217468f414782da06a2046ccfb04c2023460f8147003d061e0e886a6828f093c67e86ed121233fc1a580cd058631fc0e88bb6811b087c67f8cf1183e338c91288b30eb2461c59a408981121a240a3808d030d022634484730111098667d824f04bf33f418586a684a7128c59a42518d5a164415182a10091093e25a8cff166a0d3405c958110e233dc32d89cf047231fc96b8bb684932c840668b5e844b007c11283570483092400f82258482328c1128321201d0926124834506065e9c6c78d891b1a179c41f8c4116aa0afc1a481d70f95092600f856304920904807424981d23642120c2411b2209246c6865506163104ade88a122e20d941858c4105560d2c5aa82370ec20584b628d39244a35ea124c2411b2209241858c4084931324679834b22ee229c3e881a30cce5e2c6c481d716a909066c88bd725d22d52112cd9118820d2c17386f9201e0d7c00f975b1b1a0c946bd835f1882401469c42138af20d9c0a18c350b1a03dcad2420b80e2418a0fec349100507e6a9d939d0d3102661eb97308033006404c41f3803211ba0f7c01906a9077e00c839c83a300641fb41c3803208920dbc01905b906a600c82f083470064313419d80320e1a0c9c019049d023e00c808e80030064000418780320b1a074c01901d105e600c826c829b00645ff414780323f3a0a0c01908e104fe00c846a8263006479740f9803203e203cc01900f104b600c896a81c700643ee40df80322982060c0191599029600c8a4a812f006419940818032292203fc019139901f600c846880f7006451740758032285a038c0191421018e00c826e80b3006450240578032125202ac01913a9014e00c831a809300644e4404580322692012c01923b5008e00c809680431fac00cc02300320da40c340198032012402280211515006601180250dee030400c845b00ae014c02c865500aa0a34af3405980c6012454c80210089012601180250dee018c060801908b6015c029804906d20a0414682b700ab19dc74040498046018c0608369030e2b9c50688fd0cc60d34bb78a3e8047018c01189450936018c0248ae70102006403d847b004a286c1b09175116648cc45a8829116e08ec40780631436009437b80c1008a006422d805300aa5ad454c83f30912538c2298aa702c201f456781ab06ce4d940d14049804a018c50d836122ea22dc40780c1008a006422d846d13ca0fb422980df00fa04fc0d1402380e2011400c804908da009437b80c10046246c4d7868506c215dc3a5934313ed008e03880450032012423680250dee008c48a8577137e0d8424480a52cb9008e022807100920094060805900ea45d44598023246604fc9808577131a0334548407580e201142bb923902f101660388049004a1bdc060805901720c5c03a850100470fb434180250182011400c845b116e22cc407923308a64c042bb802280eb009437b8045122215dc495835f0a9a1912038c0450032012423680250182116c02c8071017259941ad80751236245449a868322ea0fb41d4949680eb016405c8045003211b401286f701821a143a588b71166203c919807500fe274418b82cd12f101fe01280c10032116c1f6930108a64e840114075804a03044d793a1260227da038c07106b65992038c045003201242368025018201c450989dd22ea22cc919930127422a42038c0250dee03049eb8147116a13cc9c54049809224ec03d807f00e20a940074049804a1bdc06080450032116c02c805300aa19dc32a926d116e21a434c8695043a01d40718071123622f402485832116412c8ad9625029627643d24049804a01640248055268e032c9cd83a71411032e0a58153208d01c60298075004a0304022801900b2015c02a88cd04c2437c86b8583097e436a031c063008900960228063004a011409689f10aee294c53a80cb124e0da40c38a6900e25bd2065c0250182014c02a8361019605840d5836713121be4066850114de22cc8c493c90642255a065c02504760d84022812d0aee294c4f883f301821f9c065928313120d2c1858956825b009409640c1804a15a4060856d025b58ac0b0966506ce0da44c49305124d03062b4805300aa04c40d6966502c20d9c1b48192808b01744c8802514b2011453c805300aa0d7c156833502c20b2a02ec3170701011600c838101822a8c0128a59025a06744c8836918c900960a6805d00b2015401284e90032014caf78585008a30d40d1405d80b2015401284e90032014c0a695ef0b0a06a461a81ad2cca05841b4819300ba152c0a08a44835344d40a6c055004a014c61a81ad2cca26440b08369260a24b2012c01900f602042bc847f0af227f40128579029a2ad40b085690342061c0d48361125906a692f88b32312061c02b907d03520a9c1569253132106a68d088ce804b) (ReplayFast.packedGroup 6 0x11d42398267027206e41de80230f4a443410883c709760012030d06f02a613cc00880bd014644740b7838100b2405cba384a722364d8488683c709761ddc41688330ffa20641d883ab06ee54d4030911280b30ae45c340119e2e0164008910d09ca137c05380d3020a5d1a069c0d3003d029e008910d09be13948378059222e034c25b80bd1e2e029c20180df222610b42158191032a045c29640df82a603bc27e816f1eb9029e0089581221900468378059222e054c06984b7017a0f1cbf8882d105e1ff4950892f075644241bb8011014e444c1ef839b20de100c2168e611f41029e25b80bd00b2445c1e3906f02a6034c051911d2fe220b43fe83b107560ddc497910910662064030c0ef0502119423085e508060f8c88f405980c20162031c0e7014e3e82030c14301210166069801f02de090c28480bd20de066488980e120ae2b247f280f700b203b403190e480b306648898159017a41bc07080d309b2443426d84d10276007c0b7905715923f94478821101ee090c02880592736018488d83c92212447c21580df129503860cc9113017a41bc0cb8fe501c2016488d817b02fe3de480b4199896e13640cc910c82773c5c01d803d05ae405a069d06f0276405c0a780a301a6163c26c910d222612dc0ccc3c5017a41bcbf187a70f3e100c3fe95af2aee44241bb969c8277034c051858f09a2136c78b8105821e14b2069c0a301a6050c0ef40d3a0de05542c2911b00b3056426c910d096e050c02c809182b241bc78b814f0122405a02cc0bd20de028c88e81b90f3e1e9495688450ae6148c82b8199032e440c7f2876501a60f24131911f00b2439205ec0a3223a02f409d8105045a07fc26c8585221a11447f28197031d07fe837822d02aa02f408284b70276028c88b81df0b16023c385887308e6529c8849747079a235a082c13b20de02f480b814f014644740828199032e440c7f280e108961144889910d26c20f641de947322121e7c956826716e2161488d95e3001a0654aa280fb219e07fc110426783be162c0478139083e01c2082c13b20de02f480b80a3223a415c082822d02aa47940c785852e8e062c2b09361282e44342288fe4845b04ec051911d2226163c223910d00be0c5c8d5413b817a405c83780a3223a04ec11690570316063c0828267222603bc223844b23ca44347f2936101e65d1c3ea822084cf405c0aa88dd20ca47941f29746845b04ec0b68f768277050c09d906f017a405c0a7803b0146447400f816f0486099c26c822d221a3f94223911302aa03dc4788ea50372084406f87a513b2447a133c703202e445cba384a72236099c72391eb22e64dfa133d11d221a139c22384932a6a444a0aacf1701da039c07090e51f423f94a0b8ee7085210cc13840e381de099a05ec155021e41bc051911d1e2e47c40ec82db222e0b745c381df07021c0c390852d09be443422380bd2226037407142dd8146050c18883810b1e162c047847508e6283a16dd1f102aa028c88e8f1705b64434223845122263f94478830d01210b6e26c805f2ad246ac1c1841c84cf054c1e88810845b028c88e8451235644320fbd3612e8d069620195e882d30f6c38c85a329ee0bda051c2db20de05a4886819b034e415c88180a3034a3f940fb814f202e2e1c8f8831100bd07debe58267219e0bf48d540a3a0de0b6c0cd9057034e440c16e911702a606e43cf92ad034a3f9405197cb152e551412e90e5219e08b417e94c9144505a60fb819b20ae05a480b906f029e00ec0ac82db05ba06e43cf87a5255a552cac29113223e4b0c475904f043a3f9410890cf21ca12cc13982fd2be905a616d8f17021e069c5c381a522060b9c7f28a2323e20dfc86782bf05be442413395852146447c2d3816883ef0b6c837911702a607dc0d38b870336069488190571fca5f2c13382eb85fa433a0fbd06f05ba405c0cd9057020a069c8f2974720de0b7488b81530336415c0dc879f255a440c0d28fe525862a5c88981f721c90ba6347808e85b741bc16e82da85af428c16b91f085bb03840d28fe485b7135488b84e1221a0f1c83784b70af202fa05ec3c701790ade047858a814f03847f2941701c23f9405380ed21ca03bc88980dd1e2e10a421982b685b34d8488642d3878e0f34886837b22110b2e68a854b1a690b1e16382250a9e3792163c5490a9a36a2162d5f70bb22e1a15cc31123e10ade13880da854f1c043838516854b0b9c5624291a6ba144a0fbc22d07be03f40fb428b87ca50c20eac65703aa0aea067c361051e033a144d39b02a6052c938428181de111c002427f88da099482f8b5284fb0aac1a592e684f7075c2a48e131272214c0b0880b104628da013c5490b161634279845b004d09e6301828a84df59bc99988c284db152ca0941478e06051a03ac3170aee45f403a816d10d6162c24c802b08ea5c4c3f44261855652da12fc4f704a712142cb86fb118d093e8b8875e843f0f5c09541a98e8e16420c3c187049e097a0c3c24f19fa307c37681a9176e023433b8261044a087c0c38cf90b2e338cb6683f3116e5c0c59a421f811a33c410f8253289d09860d48bb7049e33f4046816d019a338c63f81b719e2087c912825399fe22cc32a9794849f007c190824f011a0d1467f865503522edc60f836929ca089459a82e1055651ec19682370ec2)) (q (ReplayFast.packedGroup 6 0x14c88985830b0a447488d81b92bc61e7c884878f10fe12dc26189012219014e8378063000a40f4001901702920f4c88f81b90f3e1e3c43f84b72b09010e8378063000a40f40019017029200ecaa7401381ca54ca008c0112226001481e8003202e004c04a83c107c20f6c1f4805310fe545c25b85110086004483782e7223e001481e8003202e052401d804d00c2433c0e390a304362b52030c03b009a085c5794053a226000c80b878f0f3e010cb7f906e808703bc8374013a0de000c80b8011222603bc00280d12079004600183e50022004c832818a80270044001818e8023004c25b8003202e001481e906f284a010c0088fa102fe10b488d84ab2211010e00984b7000a40f4001901702060524099878f0f3e41bc1f28f3b2e1e3e82009c3e520610046002903d00063b0c80b400d805204aa001c003000a40f4837814b009a003488b801120ae004c03195752a7e06e425b84bf05ce1e843d2910d03e64a843f9911b0b224d841ec9109079a129448795371f42084407d8024802741bc0018569001a004482b8043223606147d0809d01ce00e40218005207a042488b814b009a007c95a96232ffa54fc0dc84b909ea004c3cf939b22121e64205838902ce1d342978237055a07b40e781c48087001481e91170296007c2529109002601ac5f44013a22e001481e84b7097e0b62008c00320de00440bd911b003e586c0bb8da31f42039c002903d029606e40b6819f0f4209dc0d28fe4802305ec8378063001a445c0018005207a052c789911b0b22067c7f281b90f3e1e843fe92ad0f1e4a840bb8fa12b66297404d956d0806105c20c840d0d0e02ec884823507be56041cd876b221a0ddc16984bf2a862b141d7810d02164e8a006d06f00c6001481e801120ae55d425b958520de057400680030b06444c009910907c2018c002903d2aea12dc28b814b03721e940268f17223e0f4c0214013a0de018c002903d002612dcaba9057002305dc0084013800600342c191130afe446c20783cb20de018c0ae8005207a052c00881b90f4e1d9c3d087a504221fcc40c805301e244341bc844907223f942f480de8023000c0068583222615fc88d906f00c63e840c88005207a052c0dc87a1254256d40cf8fe4801b0574002903d20de052c006817b030a415c7d080e72ffa06e425b87a10b5a0a2c950910911ce444a006c01f2c3605740018005207a41bc0a5804d1e2e446c006911301de004426785130b5a0f041ed83e92212443488f803f06f2103c00990a304364d4c8e84011803e586c78b84550e3214b2006c01f2c3605740018f1707ca144c14884cf08aa14b2001d06f223a000c008801f02de090c006911b1b46018425b978104ee100c0318005207a052c0dc95751e56415c0bb8fa080c3003488d815d000a40f40a585130b5a0f041ed83e522124434889844700dd0036002903d029605ec82b81851f42039cbfe81b90f6e12dc3d2800d2219000e0088003096e4474002903d09864434837814b00c606e43d2800d801a014e0ae8005207a013478b805b2b0a447c021c4012146004e22a9464801b561488f83cf07a6442448091128007001481e906f0296018c0dc87a125421e7c3c7801102ba3c5caba8ac529fe415c0808003001a004c0bd8177223616347d095511e564424201969d02561dc424b82bf06fe100cac0910d2b9e46ec2d2969d00661e843d687a3000a13c42828707058e010ca2181dd223e16cc851404385ce08440f8820d219d0046002903d20de3e8c00881df00c60a92008c0051f46445c8378005207a052c071806b22260eec5f4800d20ae05ec0bb911b1f42256407387a11e5602fc9508403082e0f5416980bb2212447caa48151008500160088005170e043c02982dd23e1001602f901720de014c88b8153000a02f40308fe528e61dec8f24061a0de001480b805f1d2a065c82b405f80c641ba029c005002241bc0298b8716e2405c78e905680a7056400880530a2e014c0ac80050022028c1ed83e52226007c069849c80a70014029850d003d014e008906f1e2e0bf438f80530e3a0c44867911f01ba05a48f8804f042e443480b83c915fd001600880bd20de001488b815900be0e048d487d50a2608841e083e107ca0fa488691092226447c028803f01de01cc5b881450122415c01786211592087410b8fe521ca0824867405f800a445c0089585000a445c8378063014e46ac02f911f062247c480b803b029e06e43d180e106f644241e7806081c30044ab440a7a0de018c002911702b2004405e80a3221a014405391130b1a0f140698b8716e20514048901720ae00c40dc87a700762b243cf87a508064e6c7f287fd10325a74108846522120de420883ad1f42179406fca5b07d2447a069d10d078a0144837806302b2004405e80d30a2e58841f49109223e00fc1bc80df2736053c80b82fd021e473486782c50ac20614a3285c11f4216ec838841116b1037e10b82ea81a741bc03180112b0a01ce837831123e2405c0a781b900e61e8a053d06f00c6001488b815900221614afe80d3223e0f24053814f01220ae480b40d380225612053c005222e004483781b90f46029c5c38b71031d029e0ac80112bfa5614039d11f062247c480b803b00c301cc1754005802202f483780a3223a13cc0a980610b1e077c2c5808f02aa) (q (ReplayFast.packedGroup 6 0x149c2c8858d023a15e404589e902122872013c0bf010e08dc0808677020e009c066868f0a4e271c1ab931700060d24055891f0172039a083c027138e39c422d8527017e0d5c98b8003030e043c1f782828203021c2938909020e04340804107956624242b18527017e271c1d18107185604e46374087868a009c4e3801b13ea1b142b1845b0a4e02fc04381490282100c2a4838d074645320a0c9090281052624386ed003639c42f381db128e21f44278427297a2c3c5d68b18810f116c12480870e760d6ca46963c82832acc59f40b98ac60d9c043c357262e02e40438191062a53ac50e413b8b2e1bbc0f1412d8d0604b209cc549264104260ae81a881730d5c41f80b906e902fe29389c71a36042462c8b110cbe009c1ab9317048224243768c2318ba0e342f380be8213346c084835701c62d22084cd1b138e009c1ab93170482242408480e31672522c5ba413590da36c41018a42826708dc155949306860d6cb7b410b8ade042a00bc5510fda005a051c1af036247c42ac4035806a028a096c23707e6524cb8e920111661ae2095c367199e0dd2047c57f011d04867ee8d42823f0aac4444117829e4f3208ac0cd01cd043e00d834918890436623834916b9042eb9688b7250102c62ca838d07de197411b84871c26075c71c884b2cfe1cfc91f4027868a090c1ab83450ac602c4013810b16bd02c61ab8563068a0432013c3570ac6570415583452e762e3c15791bb1566009c00d8ddf046e2aac1f7854918763c4c8368161037606443cf80b7282e4ab448c89231fc5009e1ab85632b825cec15791bb15660d141c6810f16ee15240138569267a11342799107074602c2087c38d06ae158cae082ab1556220a086cab31682042e55580028213038c00d40f19c523452077c0cd1649039e0738cd901e23322073c0e7197e03bc66b86ed194e152c1728c9681df042465980ef19aa0c9466440e78212039c659410981de33546648909199204242bb8cbf091203bc66a81f30ad233640858c870a9a4e240328cd6821733240778cd5021215dc65f826519ae09b46534109999212dc0778cd503be042465f808110d6155c0b6802b08ea11cc03a851702b21fa2084ccc901de33542b680f119b220dca078c8681e303bc4848cd481df03bc0788c170036041e1a4810186ae000a077c0f1182e3364ade88a122e233240778cbf289e32cc2bc810119ae041628281de820333640788cc9182e56f4450917101de32fc37696cd192d03c665380f119b21d6c664801b2f120d34450917101de32fc0948c9681df44d407740f183b227d466440ef9966489464b40e7a26a3322071c34900050386282809a81bf00042c840dd8bce1862069c21d042a4382068c56f1ccd02fea4185a8817b1f8429583428177153c2a6822481732acc51e815b2d41024e33583e107d23e42022c2a100920574022812d07c20fa405d817b030a360c05e8511244e02fc2b38f1f0172024a05fc66b087502f605d817b032615fc71a40bbaeea057402283e907c20a8409682a309e6047c14f80491b0602ec05e81930b1a15dc0e0865302ee5a841858965017d030606088650a923f9a060c54d0a9e090205fc01d030e3afc242900b017e152c9748bba817f061c257881f114e4eba05ec049070102eeb4080c08173057418583672d423be2058c08f0b2102ae1ab91bb1856309c58480030bce1bb433b871312b6226a053c0a708ea11cc01040678a8e01961928329064e01940389585014d0196194807104a100d6032832504ca13cc2a3858501d202c42ab803501760124b43403589e6504437b8067044a061c97f883b1052131c1d280b91b5200d46a24067a82213cc02496870d5a17742fe80ab00ce33bc9ed8d6e817736e400e8d85267a3722058c0e9064a155c94a40ab9bca380c99e8d2e814f1644051c31700010016002845506fd02761af8634813715e415b409599b645241e1915681230d2c00140738bba299a037c051009e435a035c0ed001d018e13c902c80c3121c7d2405984ca4eea02accb1164e32545c08c1480930c5c15082a300b2017c024800100a9017e1908373068a3dfc001405986520dc41b9805f062e0a14150829f068a01c409686a10d3a04fc05880ab00b201847dd4059822a05ec02c81aa80bf0a1415082a3068a0c941908703029a0dcc01083290c1a0504718805f0d421a7409f83d9015605d446c91f100c3062c5de819480bf1c0c15182a1029a0a7c18b8021076646fc306837106e64bc419081e9064a12dc1a2870d1092093487d906921fa425c866910102a603bc01e821b009e56ea021c0430e4e0d2c0834053964e0d3c60a404396620d2460d4011a4623832002c15d2c41000e02f8011222e001481e8003202e040c0a4803b1e26010c029849f00c244341e380630f0e1e4c41895f3024204d427f82a912e6526410d92c480c7000c80b8005207a05243d181b920dd018602180030022014cba39117202e129c88d95810856444c837856101c5014e002903d0006509480b4043a0de010c002903d0006559480b40438022445c002903d097e443425b800303ed0046002903d0006405c08181491e2641bc031801123ca06e43cf87a10f1e1e1443f951711de12dc24282a929961f34ac282c90436447a008c01120de018c002903d0006405c08181490086) (ReplayFast.packedGroup 6 0x85440181da84ab165412a87c10d790f6e1af82dc87b3071c1a58b0e87af071c1a4822087ab08341a481b880a7014c16e43d39a4637742558c7287a301f414d43cd8aae5ad4b5843c9869a2542053c71f014d0d46439800114790c0611b80e280d3195403488fa85fb15e40d742df8e9250ec90b818684db1bb42a5826d05ca2d1a15dc2090239096615d8df104490916066804283370d241ca410d80e2295a084c595021903f64d5936126dd038e1af8aad0f8d02be024887125e25a1c1f084750041025e18b810480ef023c5818309012e02bc81d854b287e22848b891a3249e01dc03a40af811e02bc5a0808f06122c0c2a782bb0b92228403a91a300ef0c2c03b409796be023e0478097051e0b1447f8bb0812f025c1b8800e812f025c04785d30006038c056831d063e1a3c00788591bee24f425980fd20f244bcb2d8fa91fd20b7c3ba901d03160d444779139033640fa071c0e3012f023c1a385d30cee0054b8582c6811f023c33d828f0cb20c2c0568349012e09641b082ab078e524ca0e813d10f21f8c08486990f8a34c49f7409786920f1c3de408f858a19dc00a835b046e023c45091710cb20c2c056817302c2090cb628031244a2f42047d789058900c617e83c916d6198c11b92e917ca0d045c7867711f2005465c835b07a622a476b886907a258ec18587092882184cb8c83cd048a02b42ee83dd2b0635446e3817315ba0c0401885fb02c2116c00e824300fe023c04b43d396d60f249f982fc87a3372c2cb8b6b06822e3c33b97031aa25cd41f9801d015e36da1e6c30b28825174056434185fa2dac9748be5046e198c1e480030682199c14f835314ae23dc1fa80ad07ce181c6e5832d02e619f437a8cb902c2535c2b4807e86830f2417e8dc725ca229c3e8800316d60d4c05682ab06810f2e46288a887930bf41a68b6a8123024405643c784760d84342928e878b0aac62e40078c7618e431b9441000e51ba1e1c3b926d216ea1dfc0492ad50ef60ce8a568777498c969813481f703ec1f28020876f1a3c04d43b5aee234542a7822480470fa40af802287670ab4140407b8aee01ea013c0272859030601380c08087009c02142b5804e0ad2165c0270595044e013811286c7009c1b143b1804e2fd21d7c0271fcd0eae0138ebe874f009c43243a3804e3f7a1d0c0271ffd0e7e0138ff4873b009c94f41e5804e07921cdc0271efd0e660138a40872f009c5de412f804e04ba1cac027161509d601382748727009cb644277804e09da1c8c02728210e3e013919c8713009c80d4387804e4ac21c2c02725290e0e0138a1886ff009c574437d804e2bb21bdc02712e10d760138a1486b3009c5704357804e269a1aac02713450d1601389e2867b009c6634339804e32ea19ac02717e50cce0138c04865f009c5d04329804e2f9a18dc0271aa50c460138c3c861b009c7044309804e2e4a182c0271a690c0e0138d7885fb009c6e842fb804e37f217cc0271bb50bde0138dea85e3009c6dc42ef804e3792176c02718f10bae0138bde85bb009c66842db804e31aa16cc0271bf10b5e0138c9e85a7009c6e142c9804e3832163c02719c10b160138c088573009c69042af804e359a154c02717f50a960138d728547009c5e94291804e3732141c0271b9d0a060138cde84f3009c7034271804e35da133c027180d098e013890484a3009c6ae424d804e37a2120c0271c1508b60138ae48443009c62a4217804e318210ac027163508360138c748413009c2b34203804e33ba100c0271a6507fe0138bc483ef009c68b41f1804e32320f6c027185d07a60138d2e83c7009c4ef41dd804e2d0a0edc0271609073e0138b78838f009c5b641c5804e2d420e0c027170506e60138b8c836b009c5c841a9804e37820d2c027180506660138d6e832b009c6e44177804e380a0bac0271b5d05be0138cac82d3009c6d64167804e36a20aec0271b0905560138c4a82a7009c5b04151804e35120a6c0270dd10526392821e81b3088c5b340ab815a02ac0668c0e8157009c05580ad1fea033437680d91ff24dd460640d9815a033489a8c148157009c05680cd18223fd4bb18ff9015a033460880ab18165ad460a40ab804e02b47fa80cd0a9e5d04606407581562c8c0a48b2d01b22c7c91288b5116620a442787591642009c03a8b2700ce2cbc0558b2316620aec27b88b1163a26b42ee84571655052601380ab16462cc406c95e511661d645938b212ec60aec59296b5163903660558b230ae22c7a055c027166201d45939135164a152c5904075804e2cc403a8b2d0caa2c9c0558b23226a2c9491b8b1e8157009c5988075165a2c7c4c7922480eb01d459380ab09922c72055c02701562c8c5989741163d02ae0138b27166244d459280ab163a48e458f40ab964e132403acb1f164e01d459280ab165e0c9459186f709120cbcb2e40ab85f22c8203acb27226a15dc54d81df0aae0204435816d00ea00ac08c80ab03190046013801080af0dac929820100ae05ac06c81b48283014402684cc8273121400f410f82b2167a086c4851f15042611a87bf0c02096205ec5970dea244c57188890179041e1af961d23164972080c5970cfa491a05fd17127261ea2020c2ab2e7d009e01380408173121c2448c3e81570574afe40879ffa3542013c3572e7648842b18027068a)))) (q (q (ReplayFast.packedGroup 6 0xa7e03a80cd06110a6603b83a3051e0a560668074850b38ec3af40a78f3a513a023c0472fc9009e0538026808b01140134007800e009a086c10d004d02be05780268227044c0134283877a009a140d061004d00d601a802680cf019c013406580ca009a049c093004d038e071802684ff09fc013420b8416009a044c089004d09ee7cc802684cb09940134279864a009a0d1c1a3004d09de9338026848f091c013408d811a009a0cec19d004d09d6831802680c7018c0134271a06e009a137c3bf004d09b67158026827f04fc01342699baa009a133c847004d0496092802684bf270c013425b8c86009a12ac873004d094e52b8026849b4d64013424187ea009a038c071004d08fe9788026847b21c4013422fa5a2009a116c285004d08ae2fa8026840f180c01342058d16009a100c689004d07ee3358026836f199c01341b588da009a0d6c475004d064e239802682d31aac01341498d5a009a09bc69322a904d60478b0281ef056c0a4409387ca024a06dc0f701b5044e02292d0812f15e404b40e3808a0a62011c23100450386392827681731a0414a408d808a08fa039c3c3157100de2b78204804f00dc6a08027006e2d72013c07301721a0c046856f006e360401386630af2025c5c7834d2c4d02e6046856b004e198c01b8683046e0d34071962704b632a2046c0b9011a5c6c01340b9806e009c1a68b5c811b00dc112803719520294039c037003d01061b39736806f01cc01b80270a9e152c2a3808d00820d9c18b8b8f061631741e2834b16ea356433189510d060584b1396c52045010601382d519861e2c37c80e1064236d462e84850696010445991751ab10236b5a808d014a08f45c740a586ce01642bb816d035e029418582d0814b05b463b83cc806f01cc01b8b8f0dda009c4fd80cd014a08bc9ba8c9a814b01cc01b8b8f019a27ec18580a501720c542b08b8f13f6009c18580a5056e13cc3768113026a0d1cbd1872c826b009c001834b18ba31441378c2a82270d9c61a96c50a06060409540b9a11206ec3cf878f062a127425b81432092052c09b40a58dda009c2b493831ab25e6462e4037804e03a401b808d8642539403d857702da0da41b3802b005e21ac15b95db2e2606b201bc32101c20c5c013803718ba330c6da834b1bb100de0138487006e1bdc2b6808d18320aac1a58b68811b15b437b8027055a02345b44037804e32dc62882ad0df20d7c01b407380e639cc6334073814a0e04013834b05560cb43968ccd114e22841e38bf716fe25440b080b91bea570ca2080731bdd02e62cb971f0dea2aa46df81b71bad0296013854b1bae151c5bf9789114245c405297811b7d02969128d6281371bdc7d7408d86960d3458b402785f602e4185802680af15e41b58056804f02341268027013605a424385070a06044c5c780b90dda0bb40528579028630d41b381af025609c40b082ab068e3eb204dc09b004d044e07080268173009c2bc8027056a141415b40a5811a09342b78270811b0bec89a802680b315dc0464027850602e414186f700b2099c013828106160bb4089880280b3009c140830b004e0a0418b828305da009c14082ab171e0bec05c827100b209340b68557210205a412f824080b30a0c5c780b904e20fcc14184890d060bb437b82ab004e06d40898237108205940b180590c3e222445a930880b309741408359045a52ac09d85990b3609043aa8751040e1eec3d181fb03763a72013c2fb014a08041738027171e0a0c0b480b904e20d7c37f82e70d06016499484f3049a15dc0ef40b98ae209c2052c2e7004e2e3c14182fb0dfe0d7cb5a824d0ada029445a882909120b9c1d980b904f24d940b4971f048102e645a810902d102968ba827080b312141af86ff05ce45d445a8829021226b413c93650481012619a83630586085a022c045009201641c04045809201141c0408d82da06c2022c373054201140bc8340808b023406f804503e60dcc1b8815f03260a7c69e82691f7501160c98373009228f40228b62811b0dcc14f804905420c541858071066e094c05280b9011a151c51e8b630b22011609a804481730a8418a8071014a0cdc1298685009215a4319858f09e60d8482a408d811a08ac12a80ad01724e2212ac003069e035c13682e084570d8c115839505620f7a046c33f0d1e14044599233011a09ec1b181f704a2095410b408d811a09d41f3815284f75db4452820284a70a8418a8071014a094c2b482a106e60c54038830b053e0124159832f065207fc16282eb066a076c13d84f7114a069441d94b110520a8c4d6833284a70a841b9831500e20c2c14f8049051a0d442c7833f09e62f24159832f061e0f74194825305d50ace1fe800284d3505c0cb82b3061609a21a8c2a10326163c1a0c34100e104d61b9941702690cde1b98371053e0cda1a0c31502b60d4219fc6ed0dee0d0212ac22504aa073c1c28307066909562a7844f1142468c19f974117c1094e24282ab046e200c12a82a3034a094ca58833287cf0bac183815087c70c1c18143df97e22ddc6ad83071a290e5658892e9173504d60cf819081531634054811c81af04d406b430f8692076a159cb87031504d61a480ac81af0e5405640578566050c385925300ae088c18781b309e213ac06b8a5481b700cc015802f2b92561c09a80da87bb) (q (ReplayFast.packedGroup 6 0x4441b1806b2dd65d4437c8e9505820182004c3170e3a1c641b8857d0e3606bc7b4810e800b00cc004809306420c9c0af81dd00fa1634063811d146a10e41b9800501fe067c0c640338012057cac284f30a2257f402d851707c200fc1a9830b277219dc4aa8033019a039c03a84ef290e179ca5e80dd046e15a40e6889b051a092c553802b162a2ca4885852108860b8a019c0310012057c28b83e1007e56149dc830b0066006c03a8285049100ce018803f061600240af85172bfa0f844aa86772b0a4ee4288858d006615a41a68743075e0b1c71d830c807f057c00495fd0a2213cc14d85690066012c06b403382be145c1f095fd0012052c1b980028013057c019851707c257f4288801700120c2c1a9802f0182457c8a6845d080a021ca6089808013057c019851707c257f428883c100b62e14ac2904d0b1a15a400b8965005e01ec8af9089229a45ac8ac845d03761e7c3fe92c1001231cc86e82731dcd002600b915f08be45ac8a6908912ca002401f837512d2431410d8aff0ece40a48f8904880f713cc15a804b8dda5384a76403f830605f41b982b110ae2fe46398ddd1462357a019c15f062e0c9c190803307ca23c407d8513023a160c1b68fba806701ec1908327062e1c7438c80172b0a31cc070858d03ba143401f8ddd2b9e5a74019804b0c6e0784059404ba6f6221a01fd58517f2105c2078d6501e63fbc01f8f510b460a746dd8e25056100fe2078fef009600fc5fc838b0956348c85380991b763d2c08f8ef281c3561400f903101c20f8414e81c280f70c841b9807b030d052eac28ddd0872031cac28c73007e2fe40af80930536077402d85170782003c09b80ed00a2078c1ba81a71b76052c9cd80d304320874af690c683c7003c076818302fa0ac46af885683bb14340104093ab0a144400f903107c20f9423c80930642061c1b9818307a5070e77282b0830f0e6c0014159a29e3efc2089160827b0a840e0412f867a15bc16b411f82965c9207cc2ab0dda122415b8f29023d03462ee878c80af166c2cc97bf1d2d007611281670466057200cc3ed07de094200bc0d10616034418b80f90032005c00e805706960aac09e8bc3005e1bb40978bba80af03e40e1801d00322e5400b83610d0a0b7a00ec0f90ad200ac00e81591845007615580f90ad200ac00c80d1002e015c5dd8af50ada0f2400e816106ce5b1202bc01706964ba44e08b408033034418b80f900ae15a401580d1002e00641a6834b167215bc1858c1c8033006400b80d101f2015c2b481a30caa07742b7830b0e5633b46758c1d030e229c376859704c1077607c80570ad200ac00b8d151f96344200cc01701a203e402b85690346195433b836500560c2c74785d511522284434917100320074912856d19cd068e1028317008a0c5418980710b1e091c133827480af015c07c802f19ce034400b83171a2a4c24459875903ba09340d18347036e3e520eed5bd0616308a02bc05703ba33ac37a812f002d07760ee80d080af034402b81dd83a200740f1801680af034418b80d101f2005c0ee8057003a078ebb1818683bb005c34180f901a207740568d2d06961bd432694d70ca2068a0eec0170dda04be9c1818681f30e0418b80d181a2005c07c832d184a034400b80f9065a04bc0e1c02f184505662b78c1c825f03e41af86f9002e0344168862b030d03e60688c0b190a03e40178c8281f3005c1a58c7d1116061a078c34b230e08dc33188a91c0a535a068c0d1190a061c068832119161bb400b802f01e24dd463e40d19ce603341af86f9002e0c8406892150caa22cc0c387590e5200bc16540d19ce60c840668017033a037c805834d2c3a48044568187011a4c9489a82ca802f005c15c405989120aac08f836f0916355200bc0d1003a00bc0fb856d0dee03e40f881dd002e07fc0fe830b03d9005e10180f903e20c5c12e802f03ee034434183f300b2005c0ac8315062601c200bc30503ba08dc068801d068a078c09781bf245a530412b816502c616642cd84f7002d056607c81f103ba08dc068801d005e07dc24481a3048e0c2c32881e903da0aac48940d181a207fc1b081fb03da056407c81f10286025c1b3830505fa3c040b08105916646241b740d182b244d40fb810501f207c40e181d1060a07a410185e301a107ee07c830b03e1056607c81f1028615e40228367062a0c4c1ba82fd00e206042c640f985ce03e2082c683040503e60f8835f075603e4190867703da0414bb588b32312524c0ee410587560ae42b4802b020a07dc2b6801c81f30ae4054c03500c90296054858a8103062c73b818e80ff07ec21e407b8a1a03e408e4059874a00740ff83ab0752184c0f4402f8aee00ae89a802f010200ac02c886b2bb6123a02cc02f02da3ac2017c725005e155c0b6917d0d8a1b342c6858b02b20f9408795fd063201fa017c02f0e4a155c8be85890d8a1b34052810e805f155c03d802b005e576c4ba805883ab325400f81d519090b5605d8549074d0b4615585ae858701140a44135a0ba04d400742b789125abc0df42b5876a0bdc182854902e90ace0b68208809f013c02690348563348c0a4428f83ca090a09ac855029101de1b8800f06ce0da41ad8077026a0c841d141358cee005403a80cd064204d203bc367051e01d41b480cd064201da150d70b05b9) (ReplayFast.packedGroup 6 0xd6c02983bb0099014e0238043114245c4025944f00061bb4b668ffc809b011c02188a122e2000c376804b2d9a00fc2f18c98808f010c45091710096513c00186ed2d9a00fc2f185dd050e0d6c930800b0caa011ca20830b1a9a5b1469f8161186e599c0b940478616000c02188a122e23c0402586ed2d9a2bdc00580431142468c001917100961bb4b668f0107fa011c0998b96808f000c02188a122e23c04025944f007e17b42f58287114e213c45488690dda19dc32a896d17aa248449282ab2f36011c554404b80960c2c025804d000600fc2f185dd008622848d1800b005e0154a20805318b604cc5b94055809601340018043114245c4a7691a3001600bc32a89cf17362bec0998bc880a7012c001803f0bc6177402188a122e2002c01794411b6648946ab404b8006010c4509171050e0d7c005802f044a000c01f85e30bba010c450917129da15a4143835b198225f41dd804b202100fe0018043114245c4a768569114e213c45488690dda19dc005865507f6151c01f404d801600bc026836280a30d2c626404d8616000c005802f069a03ba01fc003008622848b894ed0ad2229c42788a910d21bb433b800b0caa533401f83fa8097000cb5f8042808f07e475c4043800617541a680cd287e010c2a5807506160b82021c0030baa0d34066800b005e0d8c18580748007010c02580030062002c01786550e52219c450824f1989010e0258003001600bc33b86550c66011c0218b5f299e2dda025c00b0caa19dc0178003061600c437b80ad069618cca6b4003801619dc001834706a6175405692890095000e001809080970cb41a5802f009604cc5af8b7711162d3a025c075008f23e41a68cab198a222c64e4003801615e41db8507063a0f440058003069a00bc00b8b7724722d3a020c02f001500fe27982e8803f0414143401581760b541d7400b802a002c17c803f04722dba005c01f008200fc37c82e707b6121c156800b0b2a222445a94a3055d01062a58487007e0ab400586f91e3500fe00f961b0642002c02e82dd0cb6007c00a8cbd182a0d2c0948c94802b002c02e803f0082197c00a80a105b90056005803f0082075c00a801f00960b4c02388768097007c005803f008208dc15f839b0b2a121427c4041807e0afc1cd805d03825c6c03a403f87020c8400f805d002a002c60a8c4f05b62c4c01f8876802b002c248816d115e5e0491380170a8e0e0400f838d0082051c00a83eb008a09b412f845b01a100561cd8677009a01a4b8d8c94801701741c0804b0642014402a805300ea30540058677055600541e4835b02c2325402d80f107d60fcc6f38cbc80b7002c36f85691be6498cb0a81231bce0754aab86392729014e005805500a632c437b864d2eb615c42ba405580aa0cb4589405591fe002e0db827b1092002c02a8045045e016c02f86630df20114117806b1b7a2f8c6a4823503ea0212035c045045e2e045e68d6102720bca02ac84900a9017e2dc8b9c80b72df45a58afd059a2d92005c23d04de0114103814911ba18fc36f8703047e0a74285800b064e062c09f816d0575014619080e718c60cb4025c91700ba012c0f283210485012e02e804b0cee01361cd813c80970174025827b051d012e02582db03820aa416e86f9071207f2025c1b700ba0b741c0826f0226190416c82af009609ec154404b859a379c1694047a34609f2021cb490a962d1201fc1090fc100ce11b823b03b500261eb834d07b10016002815f2b0a00240029585058600cc002822d0e3a1c640af958507ca0a2c0bc8513001e01c403383190646088c114916b229a42242d1829d009e4ffc1e78e4f2e4900ce38c800502be0f842898265015e573a004d5fd058500160af9585000a0a2c0048511170a016c70b96210afe005c01982e7007e05ec0bf815906ce1b940dd87170f3e1e843fe92ad2542010c8128fb5225e3d3408b8047208a065c7f740438e2e29b4535845d00863ecc7d88f8300a20de457f85e50759010e2088a8d20423fac08b8197208100fe0048511000a56140af828b170a016c0198367007e2fe483c905106e60cc4001403f801200140af805b0a2256141458b850afe00cc1858367035e51a403791f114d600fc0078d2301a601b201fc30b06ce06bc8f881b106e60202019ce17002e15fc0af962116ce0afc1a98033170e2dc40a2818b00525a4c5fc813523ce348a019c033035e0dc45fc8dbb001e04d469380ed0f6e04da019c17b02fe00cc8429045204a1c5c4f3403388be00cc3e4877d0822040cb748f8e806741fc81089e72081002618b815f000a0a2cac280090aae03a42bf81dd00660dc407a8fba80670e146934009a0620f841e091a906420c9c18b871d0e32057c002828b2b0a0024104872501ee168c02f8d2300660acc24781af06da046a019cdbb020601345fc814f0076377410487250a3a005c1cb853910ae0ee403982bd01923594075817108225baca1081d30526424a004d03107c20f040af83272352295419083170e3a1c64002828b0a8e5614201855b0c1239c40048441085e5c2410f85a300660dcc0c581610006010c088836324b21f942988839116a05741c3838f155100ce5fc8d651a4603ac6dd814f009a3d9457f8293001d00262ad8321062e151c0bf8185031200245fc83750006348c42b835b0086))) (q (ReplayFast.packedGroup 6 0x60439896c51152001442e858f0ad200e401893ab0012356c11588911bc50076001800b00a20afc02180490ac2005c2ab8045046201c4138832b0bba0154019836504a6091c0d182770c6e06dc17f82f5029a0ee42418579007a007402982f7061a02c4184401d8016000c10285570a8e00740a840538016158400b854709ee4c440cc86f102ed00ce001800b057e010c118832b00e2012402a80530065015600585570ad20e142c78c3506ce0fa4095804d83025b12019c00b0006013402480430ac2005c2ab801900a20cd417582a3058a0aac0588033090e04ec0d2822b0665014e02680550dda014a02ac00b0092158400b804307c5014e0fe804d8016010c02485570a8e07140e7830903b6054c2b786ed0099014600580030092158400b85570a8e08c403886510cc219941298089038a06e40e781db02a61bd42b7804d85560184280404b8006031c03f40498016000c02182bf04620cac0388591009206dc12980230426022a024c003001608c403882bf00860cac2c894ef048e01141f4827f002e0a0432880410b1a15a4024804d0036012c5bb819b06122c0c2a68ad0809b000c00582bf008608c419580710b1a15a42c883e900820114140865104fe005ca778247009217741a485c3060e069401c8c008097000c00582bf008608c419580710b1a15a42c883e900820114140865104fe005ca77824700921a0c7c640498086012c02185dd0092170c3768d6c809707145a48af7169e153406240498bba0d2440185c3179d011e1d183a7053e0ec433280368087000c013800a80130afc004954d06c5002618b8043062e011c0048dde808f002c25b93ab0ad200142c740438b86334c01fc00916ed00f60ae819511960bc201dc115061900e60e58e67112a1874a61401f82620e72004c1c922ed000e001800b012e00bc1908009044a007c00b8657007203a405d82591ec222848b8875f062e304c0f38cae8073002401782250006025c190821705e200fc19e835f06c61f3a00fc003012e00bc1908009003e0bc4028971b007e32ba00fc003012e00bc1908009090a00e410b8251070a0aac9128ae3116a0bbc04d801f035100e601780030642002401c8c33065a00fc64940398dee000c19080090ae20d8c32640098012002a00fc66f00060c5c07e40098006025c021801f0a3a0e141908009038e041c01f8338803f011c1f9851d0006025c0218385003e0c8424386770dee513c0df88b7116a22cc0b08829028200e410a837b00ae5c0a01cc487105205040b082ab0676222430f8057007600f401c826306920b3a023c043003e000c04b832106ba0e0c188831b05561bdca2788b5056e3ca45544043803e000c04b86552ec65d3c2a588a12dea45c43af803f1921007e01f801f0cee000c19086a90ade0fcc0218075065a2c32021c8f901e2303a00fc01f007f0c5c001401f8016000c1908097003e0ce4110831b038e00241af86590259007e001832102de05440aa8f8502a5004e080820c8007000c00f8309003e023c12e800b000608dc02182c7007e00bc17b837f06fa19dc181856f07e6042c16481d10c2658e401883a506ee513c91681bf116e166c0b18165101e1d4422c84530efe004a021c003003e05d40058003003e1d7c45a82ad0df200bc17b837f06fa19dc554862d1e52221201fc003003e1964184401f803e00fc32c8294807f000c00f83af0006002c00f829f005e0e9c2438043073e1bb433b80cd048a0e1c11b8f0f017a0d6c1ce8011008e00fc1c983bb076204bc2ee82e5017e151cb5140478006007c066835706aa002c021802f074e0e7c2b4857929da0e8407c88b48087002c001802f003e0e9c1d7829f0cb2010c2bc80488087007c00580030cee010c02388b7116a21a4427804b05321a6422d81ef09e65b42025c043003e002c00183af0bc600442ee802f074e01dc1dd8049814e0e82023c01f0016000c2f180110bba01dc01783a7050e513c1ce83bb0725010e00f800b000600bc1d395230ade0ec200fc0030086007c0238166803f007c005802f0006012a021c30b0086007c376800b005e000c0238049009751040e885dd070a548a024c367005e0a44177820d05565b142438399054a05842b783d51081011e1b3800b005e000c2f19661044e548c0f583a50ad2484c1c240438616002c01780030722007c01f822502aa0aac2b68ae32a465bec0b3403f801600bc00184b72cde224c8b8838529d9007e005802f007e010c00f8049008e089200fc3670016000c18596c502aa05841b0801e809300fc001815c808f010c1b3830b0006513c45a88b32312011c1b084890dda15b44148141116e21a43e2867706f6085432c80cf07e209ac2f585ed01ca0a2483c404786c21224376856d105205040fe826300b1010e01f800305d500fe1b386ed001600bc001803f066a029c194830b2d8a0cbc15581db00660d240b0834324020a8c45d96cc807f0d9c0058677007e0c2c1b08f010476243482a88b70bba13cc27b82e90086005c02383470012496c0a1870b0af25bf44fc81b301b6163a023cf01116646241b083670016000c8c28f932dee0882021c657248e1524791403f8dda002c017800306160122001c0030dda010c4509171050e012cb668047007e0d847e6403f808622848b88003007e1774a768569050e) (q (ReplayFast.packedGroup 5 0xe7c1b283150626043403881b7000e09a42c840118016000c03240098002000c005832f002200240d681930622007c00a822122ea22cc919802f0262085c1cf806726350056001800100160cbc0088009032606b400f80148023000c002800100161a1400780170aae00d410b8155073e0d841b3900106ea01341104009800a000c0058001029216442c6801104420074004834706ea009c0af823120990076000800f002e199410a4009800215a41978685003a1bdc11d83610012140200ec001001e005c1f68310802b002c0018001001e005c13c9135015a085c0aa83110dda590a007c0050016000c0718561036a0954136804b0045003606180d502d602d2004d71d1165000600180450001001600180448003002c001800500020c54189807102910016001800b0152000c005800101c601140a48009001a0014005858303e6055c853818d023200a42e58144800b000c0058001008a038c002800903e6003400580030292160c0c981ad002e096c00785cb0356505c0c68025042208a41118277009e576c0169587037a213404a8e69019654ea006c00b005e002c0018001000a00240cf812501c6005c00a800d00330e74023400d8016000c0228001000a00240cf812503e6038c00b8015001a154c10782410c7a0dd40b08569068e14cc4be8082801b002c0018045000a00040718017002a00241ba8011033e04942b4834707463f347ec800c802315e400540098006002c022800506ea0d1c000814901c6005c12d82bf0056077c2c280d904ee004430d80150aa60e8c7e68661001248e44be40118016161405140058006002c0008045029206b407182bf000a077c2c2836d13d202947a1400d8c662fc49d5803080133f3415585930d0618c458140058016000c0008045029207cc07182bf034200141b6819102b6003408c40058006002c0d081f3000201140a4802f06b6116c0718017031e06341a380b7000a198415580bb0e620f2c2e240058016000c000856901c6005c14f8297076100060058005062a057c0ad800103be00241b696ce8013000c005800502be095400b8043062a0104004801903be15a406f845b000201142ee8375053e0ec41a3801d007608ac00886110b96027419c401d800a0c54021804100120a7c2ee85c28013002c002815f062a077c2bc800b0006010c0048031000a0c540af81df0ad2095400b85dd03364eac01f898106023312004c00b0006001418a815f03be15a412a80170086177415f8009202248e40434009817600e4a099741300500160058003057e010c0248561002e155c2a3823100e20cac02285dd00a200741b38375068e) (ReplayFast.packedGroup 4 0x20024001800b000a001c0a481ad0326008409880aa800f000400480030016001c00780170bba009c056802f03964cec12c40098016001c0048561002e155c006822524720034185832102410036001800b000a001c185800d04020c844ff80090ac2005c330819d02920d4c1ba83690a8e17741ad812700220fbc47284871f9a32746b880b9169d00460058003000a001c0ce81490bba00242a3835306ea0d6c093855706160c8404f400d8016001400180070012158400b8661033a09b413881490616037c011800d06a60dd41b4808d0aae151c1f484f30bba0d6c18f831d064207640b4820b00c618dc15395cf00f20ee42418011024e4c446b68c01003600dc6ef40118016000c00281d9033a052418580df07d2002418f831d0642082c15381690c6e09b41388023001a0d4c046856100c6573c03c83b90906155c2a3837506b6593c112965d024100260058003033a1634185801101bd001e0058003000e0c2c0ce80df00121634008c57901190026002800b0006001c0ce81490616037c27985dd0642003c00b85470aae0e9c1d784872622006401d81b70505001e00580030002003c00b8009000e151c2ab8035042e05541cf8487034615a42c0821525fe091c3328237002620f2003c0110002002c00280030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39215 : (runProg 6 (evenMask 217) (s39215,get4 s39215 0) p39215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h58 h63 h64 h78 h79 h86 h92 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u28 := (R u92 Z1394 92)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s39215 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R Z7070 u80 80),(R u1 Z4 1)⟩,⟨Z954,(R Z4530 u103 103),Z954,Z954⟩,⟨(R Z1919 u103 103),Z5300,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2699,Z5853,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z163 68),Z3830,(R Z7472 u80 80),(R u68 Z163 68)⟩,⟨Z1176,Z4629,Z1176,Z1176⟩,⟨Z2082,Z5445,Z2082,Z2082⟩,⟨(R u53 Z2819 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,(R Z4178 u86 86),Z7739,Z387⟩,⟨(R u92 Z1377 92),(R Z5069 u86 86),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2268 u48 48),Z5672,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z3027 121),Z6533,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4329 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1698 65),(R (R Z5175 u48 48) u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,(R Z5757 u106 106),Z2482,Z2482⟩,⟨Z3386,Z6745,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3712,(R (R Z7151 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4556 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1948,Z5354,Z1948,Z1948⟩,⟨(R u53 Z2724 53),Z5990,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3873,Z7528,(R u1 Z182 1)⟩,⟨(R u96 Z1226 96),(R Z4653 u48 48),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2143,(R Z5464 u106 106),Z2143,Z2143⟩,⟨Z2901,(R Z6302 u80 80),Z2901,Z2901⟩⟩,⟨⟨(R Z461 u14 14),Z4217,Z7770,(R Z461 u14 14)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R (R Z5092 u86 86) u106 106),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2297,(R Z5691 u48 48),Z2297,Z2297⟩,⟨(R Z3099 u128 128),Z6582,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u79 Z747 79),Z4360,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1763 u106 106),Z5206,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5776 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R (R Z6847 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R (R Z7271 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R Z4577 u106 106),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z1976,(R Z5374 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2744 117),Z6078,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z3930 u103 103),Z7558,(R Z254 u14 14)⟩,⟨Z1294,Z4680,Z1294,Z1294⟩,⟨Z2202,Z5483,Z2202,Z2202⟩,⟨(R u121 Z2931 121),Z6362,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z535,Z4245,(R (R Z7802 u64 64) u128 128),Z535⟩,⟨(R (R u29 Z1471 29) u61 61),(R Z5135 u86 86),(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨Z2345,(R (R Z5713 u103 103) u106 106),Z2345,Z2345⟩,⟨(R u63 Z3231 63),(R (R Z6652 u64 64) u128 128),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4485 u48 48),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1818,Z5254,Z1818,Z1818⟩,⟨Z2623,(R Z5799 u48 48),Z2623,Z2623⟩,⟨Z3534,(R (R Z6883 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3793,(R Z7402 u80 80),(R u4 Z147 4)⟩,⟨Z1135,Z4602,Z1135,Z1135⟩,⟨(R Z2052 u48 48),Z5395,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2761 53),Z6158,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4152 u86 86) u106 106),(R (R Z7632 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u92 Z1329 92),Z4713,(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2233,Z5506,Z2233,Z2233⟩,⟨(R u121 Z2976 121),Z6430,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z599,Z4292,(R (R Z7841 u64 64) u128 128),Z599⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5155 u86 86) u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u78 Z2389 78),(R (R Z5733 u48 48) u103 103),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3341,(R (R Z6697 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z911 u86 86),Z4506,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1859 68),Z5277,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2668,Z5826,Z2668,Z2668⟩,⟨Z3593,(R (R Z6981 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3675,Z7085,(R u1 Z9 1)⟩,⟨Z964,(R Z4537 u103 103),Z964,Z964⟩,⟨Z1929,Z5310,Z1929,Z1929⟩,⟨Z2706,Z5860,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z167 68),Z3837,(R (R (R Z7485 u64 64) u80 80) u128 128),(R u68 Z167 68)⟩,⟨Z1180,Z4634,Z1180,Z1180⟩,⟨(R u57 Z2095 57),Z5450,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2833 117),Z6246,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4183 u86 86),(R (R Z7747 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1393,(R Z5076 u86 86),Z1393,Z1393⟩,⟨Z2276,Z5677,Z2276,Z2276⟩,⟨(R u121 Z3040 121),Z6550,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4336,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1717,(R Z5180 u86 86),Z1717,Z1717⟩,⟨(R Z2502 u80 80),(R Z5762 u106 106),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3417,(R Z6779 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R (R Z7169 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R (R Z4562 u48 48) u106 106),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1954,Z5358,Z1954,Z1954⟩,⟨(R u53 Z2729 53),Z6006,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3877,(R (R Z7538 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),(R Z4662 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R Z5469 u106 106),Z2151,Z2151⟩,⟨Z2908,(R Z6322 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z478 78),Z4222,(R (R Z7775 u64 64) u128 128),(R u78 Z478 78)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z5096 u86 86),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z2308,Z5696,Z2308,Z2308⟩,⟨(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z6598 u64 64) u128 128),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z751 79),Z4364,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,Z5214,Z1782,Z1782⟩,⟨(R Z2581 u58 58),(R Z5781 u106 106),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3485,(R (R Z6855 u64 64) u128 128),Z3485,Z3485⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R (R Z7289 u64 64) u128 128),Z88⟩,⟨Z1082,(R Z4582 u106 106),Z1082,Z1082⟩,⟨Z1984,(R Z5379 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2749 117),Z6102,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3966,Z7574,(R Z277 u86 86)⟩,⟨(R (R Z1310 u28 28) u58 58),Z4685,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z2212,(R Z5488 u48 48),Z2212,Z2212⟩,⟨(R u121 Z2935 121),Z6372,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4266,(R (R Z7811 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u29 Z1505 29),(R (R Z5140 u86 86) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2353,(R (R Z5718 u48 48) u103 103),Z2353,Z2353⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6666,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4490,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R Z5259 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,Z5805,Z2645,Z2645⟩,⟨Z3546,(R (R Z6931 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3799,(R Z7444 u80 80),(R u4 Z151 4)⟩,⟨Z1151,Z4608,Z1151,Z1151⟩,⟨Z2067,(R Z5400 u48 48),Z2067,Z2067⟩,⟨(R u117 Z2781 117),Z6170,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4160 u86 86),(R (R Z7659 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1352,Z4721,Z1352,Z1352⟩,⟨Z2237,(R (R Z5656 u48 48) u103 103),Z2237,Z2237⟩,⟨(R Z2998 u106 106),(R (R Z6446 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4297,(R (R Z7850 u64 64) u128 128),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5161 u86 86),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2401,(R Z5738 u103 103),Z2401,Z2401⟩,⟨Z3355,(R (R Z6708 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4514 u103 103) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1864 68),(R Z5285 u48 48),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2679,Z5833,Z2679,Z2679⟩,⟨Z3599,(R (R Z7008 u64 64) u128 128),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3686,Z7092,(R u1 Z14 1)⟩,⟨Z970,(R Z4542 u103 103),Z970,Z970⟩,⟨Z1937,Z5318,Z1937,Z1937⟩,⟨Z2713,Z5954,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z171 68),Z3854,Z7494,(R u68 Z171 68)⟩,⟨Z1189,Z4640,Z1189,Z1189⟩,⟨(R u121 Z2121 121),(R Z5455 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2865,Z6278,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z418 65),Z4196,Z7757,(R u65 Z418 65)⟩,⟨(R u92 Z1424 92),(R Z5080 u86 86),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R Z2289 u106 106),Z5682,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3073 u58 58) u64 64),Z6562,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4344 u48 48),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1735,(R Z5188 u86 86),Z1735,Z1735⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z5766 u106 106),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3424,Z6798,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u65 Z32 65)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R Z4567 u106 106),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1965,(R (R Z5363 u103 103) u106 106),Z1965,Z1965⟩,⟨(R (R u53 Z2736 53) u61 61),Z6022,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z213 65),Z3881,Z7543,(R u65 Z213 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z4666 u48 48),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R Z2160 u58 58),(R Z5474 u48 48),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2920 57),(R Z6333 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4232,Z7788,(R Z514 u15 15)⟩,⟨(R u29 Z1450 29),(R Z5100 u86 86),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R Z2318 u61 61),Z5702,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R Z3183 u58 58) u61 61),(R (R Z6626 u64 64) u128 128),(R (R Z3183 u58 58) u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z4473 u106 106),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1790,Z5219,Z1790,Z1790⟩,⟨(R Z2585 u58 58),(R Z5789 u48 48),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3493,(R (R Z6862 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R (R (R Z7306 u64 64) u80 80) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z4590,Z1093,Z1093⟩,⟨Z1995,Z5386,Z1995,Z1995⟩,⟨Z2753,Z6118,Z2753,Z2753⟩⟩,⟨⟨(R Z303 u15 15),(R Z4126 u86 86),Z7601,(R Z303 u15 15)⟩,⟨(R u92 Z1316 92),Z4693,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2219,(R Z5492 u48 48),Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z6386,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4274 u106 106),(R (R Z7817 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5146 u86 86) u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z5722 u103 103),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3321,(R (R Z6672 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z869,Z4496,Z869,Z869⟩,⟨(R u4 Z1836 4),(R Z5265 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,Z5814,Z2659,Z2659⟩,⟨Z3566,(R (R (R Z6945 u64 64) u80 80) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3806,(R Z7453 u80 80),(R u4 Z155 4)⟩,⟨Z1158,Z4613,Z1158,Z1158⟩,⟨Z2072,Z5405,Z2072,Z2072⟩,⟨(R u117 Z2787 117),Z6206,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4168 u86 86),(R (R Z7677 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R Z1364 u28 28),(R Z5057 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2241,(R Z5663 u106 106),Z2241,Z2241⟩,⟨(R u57 Z3002 57),Z6470,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4305,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R Z5166 u86 86),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨(R u63 Z2418 63),(R Z5744 u103 103),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3373,Z6719,Z3373,Z3373⟩⟩,⟨⟨Z926,(R Z4520 u103 103),Z926,Z926⟩,⟨(R u53 Z1883 53),Z5289,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2691,(R Z5840 u48 48),Z2691,Z2691⟩,⟨Z3632,(R (R Z7030 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z7138,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4547 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1944,Z5323,Z1944,Z1944⟩,⟨Z2717,(R Z5970 u80 80),Z2717,Z2717⟩⟩,⟨⟨Z175,Z3861,Z7523,Z175⟩,⟨(R Z1208 u32 32),Z4644,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),(R Z5459 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2883 u64 64),(R (R Z6290 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4210 u103 103),Z7764,(R u65 Z427 65)⟩,⟨(R u92 Z1429 92),(R Z5085 u86 86),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2293,(R Z5687 u48 48),Z2293,Z2293⟩,⟨(R u92 Z3088 92),Z6574,(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨(R u79 Z743 79),Z4352,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1750,Z5199,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5771 u48 48) u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3441,(R (R Z6805 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R (R Z7237 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4572 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1972,(R Z5369 u103 103),Z1972,Z1972⟩,⟨(R u117 Z2740 117),(R Z6042 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z244,Z3885,Z7553,Z244⟩,⟨(R u121 Z1276 121),Z4674,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2193,Z5478,Z2193,Z2193⟩,⟨(R u57 Z2927 57),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4238,(R (R Z7795 u64 64) u128 128),(R u79 Z525 79)⟩,⟨(R u29 Z1461 29),(R Z5130 u86 86),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2322,(R (R Z5709 u103 103) u106 106),Z2322,Z2322⟩,⟨(R Z3207 u128 128),Z6638,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4480,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1814 u103 103),Z5249,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2609,Z5794,Z2609,Z2609⟩,⟨Z3501,(R (R Z6877 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R (R Z7369 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R Z4596 u48 48),Z1100,Z1100⟩,⟨Z2003,Z5391,Z2003,Z2003⟩,⟨(R u53 Z2757 53),Z6142,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4146 u86 86) u103 103),(R (R Z7622 u64 64) u128 128),(R u79 Z321 79)⟩,⟨(R u92 Z1325 92),Z4700,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2224,Z5497,Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z6402,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4282,(R (R Z7829 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u78 Z1545 78),(R (R Z5151 u86 86) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2382,(R Z5728 u103 103),Z2382,Z2382⟩,⟨Z3331,(R (R Z6685 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z885,Z4501,Z885,Z885⟩,⟨(R u68 Z1851 68),(R (R Z5270 u48 48) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2663,(R Z5820 u48 48),Z2663,Z2663⟩,⟨Z3575,Z6967,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3826,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u68 Z159 68)⟩,⟨Z1167,(R Z4624 u48 48),Z1167,Z1167⟩,⟨(R Z2078 u103 103),Z5413,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2809 53),Z6218,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4173 u86 86),(R (R Z7687 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u92 Z1372 92),(R (R Z5063 u86 86) u106 106),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2256,(R Z5667 u106 106),Z2256,Z2256⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6486,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u78 Z684 78),Z4324,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1663 1),(R Z5170 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2434 79),(R Z5750 u103 103),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3380,Z6734,Z3380,Z3380⟩⟩,⟨⟨Z940,(R (R Z4526 u48 48) u103 103),Z940,Z940⟩,⟨(R u117 Z1905 117),(R Z5295 u48 48),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2695,(R Z5845 u48 48),Z2695,Z2695⟩,⟨Z3639,(R Z7038 u80 80),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7077 u80 80),(R u1 Z5 1)⟩,⟨Z956,(R Z4532 u103 103),Z956,Z956⟩,⟨Z1924,Z5301,Z1924,Z1924⟩,⟨Z2703,Z5855,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z164 68),Z3832,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u68 Z164 68)⟩,⟨Z1177,Z4630,Z1177,Z1177⟩,⟨Z2083,Z5446,Z2083,Z2083⟩,⟨(R u63 (R u53 Z2820 53) 63),(R Z6234 u80 80),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4180 u86 86),(R (R Z7740 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1381,(R Z5070 u86 86),Z1381,Z1381⟩,⟨Z2273,(R Z5673 u48 48),Z2273,Z2273⟩,⟨(R u121 Z3028 121),Z6538,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4330 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1700 65),(R (R Z5176 u48 48) u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,(R Z5758 u106 106),Z2485,Z2485⟩,⟨Z3412,(R (R Z6747 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R (R Z7157 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R Z4557 u106 106),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1949,Z5355,Z1949,Z1949⟩,⟨(R u53 Z2725 53),Z5994,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3874,(R (R Z7530 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u96 Z1228 96),(R Z4656 u48 48),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2145,(R Z5465 u106 106),Z2145,Z2145⟩,⟨Z2904,(R Z6310 u80 80),Z2904,Z2904⟩⟩,⟨⟨(R Z462 u14 14),Z4218,Z7771,(R Z462 u14 14)⟩,⟨(R u92 Z1435 92),(R Z5093 u86 86),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2299,Z5693,Z2299,Z2299⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6585,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4361,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1764 u106 106),Z5210,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5777 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,Z6850,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3749,(R (R Z7277 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4578 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1978,(R (R Z5375 u48 48) u106 106),Z1978,Z1978⟩,⟨(R u117 Z2745 117),Z6094,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z256 78),(R Z3934 u106 106),Z7561,(R u78 Z256 78)⟩,⟨Z1296,Z4681,Z1296,Z1296⟩,⟨Z2207,Z5484,Z2207,Z2207⟩,⟨(R u121 Z2932 121),Z6365,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4246,Z7806,(R u79 Z538 79)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5136 u86 86),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2346,(R (R Z5714 u103 103) u106 106),Z2346,Z2346⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6653,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4487 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z5255,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,(R Z5800 u48 48),Z2634,Z2634⟩,⟨Z3538,Z6892,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3794,(R Z7405 u80 80),(R u4 Z148 4)⟩,⟨Z1137,Z4604,Z1137,Z1137⟩,⟨Z2053,(R Z5397 u48 48),Z2053,Z2053⟩,⟨(R u53 Z2762 53),Z6162,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4153 u86 86),Z7648,(R u4 Z340 4)⟩,⟨(R u92 Z1330 92),Z4714,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2234,(R (R Z5653 u103 103) u106 106),Z2234,Z2234⟩,⟨(R u121 Z2977 121),Z6434,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u29 Z618 29),Z4293,(R (R Z7842 u64 64) u128 128),(R u29 Z618 29)⟩,⟨(R u63 Z1571 63),(R Z5157 u86 86),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u78 Z2390 78),(R (R Z5734 u48 48) u103 103),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3351,(R (R Z6698 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z913 u86 86),Z4507,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1860 68),(R Z5278 u48 48),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,Z5829,Z2671,Z2671⟩,⟨Z3594,Z6997,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,Z7087,(R u1 Z11 1)⟩,⟨Z966,(R Z4538 u103 103),Z966,Z966⟩,⟨Z1931,Z5315,Z1931,Z1931⟩,⟨Z2707,Z5864,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z168 68),Z3839,(R (R (R Z7487 u64 64) u80 80) u128 128),(R u68 Z168 68)⟩,⟨Z1181,Z4636,Z1181,Z1181⟩,⟨(R u57 Z2097 57),Z5451,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2836 117),Z6254,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4184 u86 86),Z7752,(R u1 Z401 1)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R (R Z5077 u86 86) u103 103),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2278,Z5678,Z2278,Z2278⟩,⟨(R u121 Z3041 121),Z6554,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4338,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1723,(R Z5181 u86 86),Z1723,Z1723⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5763 u106 106),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3418,(R Z6781 u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,(R (R Z7172 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R Z4563 u48 48) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1961,Z5359,Z1961,Z1961⟩,⟨(R u53 Z2731 53),Z6010,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3878,Z7540,(R u65 Z207 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z4663 u48 48),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2154,(R Z5470 u106 106),Z2154,Z2154⟩,⟨(R Z2909 u128 128),(R Z6326 u80 80),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4224,(R (R Z7781 u64 64) u128 128),(R Z490 u106 106)⟩,⟨(R u92 Z1444 92),(R Z5097 u86 86),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2310,Z5698,Z2310,Z2310⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z6600 u64 64) u128 128),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4469 u103 103),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1787,(R Z5215 u48 48),Z1787,Z1787⟩,⟨(R Z2582 u58 58),(R Z5783 u106 106),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3488,Z6856,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R (R Z7291 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R Z4583 u106 106),Z1087,Z1087⟩,⟨Z1986,(R Z5380 u106 106),Z1986,Z1986⟩,⟨(R u117 Z2750 117),Z6106,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z281,Z3967,(R (R Z7577 u64 64) u128 128),Z281⟩,⟨(R (R Z1311 u28 28) u58 58),Z4686,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z2214,(R Z5489 u48 48),Z2214,Z2214⟩,⟨(R u121 Z2936 121),Z6374,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4269 u103 103),Z7812,(R u4 Z551 4)⟩,⟨(R u29 Z1507 29),(R (R (R Z5141 u48 48) u86 86) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2354,(R Z5719 u103 103),Z2354,Z2354⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6668,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u65 Z851 65),Z4491,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1831 4),(R Z5260 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,Z5808,Z2648,Z2648⟩,⟨Z3550,(R Z6934 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,(R Z7447 u80 80),(R u4 Z152 4)⟩,⟨Z1153,Z4609,Z1153,Z1153⟩,⟨Z2068,(R Z5401 u48 48),Z2068,Z2068⟩,⟨(R u117 Z2782 117),(R Z6174 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4162 u48 48) u86 86),(R (R Z7666 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1355,Z4722,Z1355,Z1355⟩,⟨Z2238,(R Z5658 u103 103),Z2238,Z2238⟩,⟨Z2999,(R (R Z6448 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4298,(R (R Z7851 u64 64) u128 128),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u79 Z1596 79),(R Z5162 u86 86),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2412,(R Z5739 u103 103),Z2412,Z2412⟩,⟨Z3357,(R (R Z6710 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z917,(R (R Z4516 u103 103) u106 106),Z917,Z917⟩,⟨Z1871,Z5286,Z1871,Z1871⟩,⟨Z2683,Z5835,Z2683,Z2683⟩,⟨Z3603,(R (R Z7015 u64 64) u128 128),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R (R Z7094 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z4544 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1939,Z5319,Z1939,Z1939⟩,⟨Z2714,Z5958,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z172 68),Z3858,Z7506,(R u68 Z172 68)⟩,⟨Z1195,Z4641,Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R Z5456 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z6282,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4206,(R (R Z7758 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R Z5081 u48 48) u86 86),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R Z2290 u106 106),Z5683,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R Z6565 u64 64) u128 128),(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4345,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1736,(R Z5190 u86 86),Z1736,Z1736⟩,⟨Z2507,(R (R Z5768 u48 48) u106 106),Z2507,Z2507⟩,⟨Z3425,Z6801,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,Z7205,(R u65 Z33 65)⟩,⟨Z1023,(R Z4568 u106 106),Z1023,Z1023⟩,⟨Z1966,(R Z5365 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2737 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3882,(R (R Z7545 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u121 Z1265 121),(R Z4667 u48 48),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2161 u58 58),Z5475,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z2921 57),(R Z6334 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4235,Z7789,(R Z515 u15 15)⟩,⟨(R u29 Z1453 29),(R (R Z5127 u86 86) u103 103),(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨(R Z2319 u61 61),Z5703,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R Z3184 u58 58) u64 64),(R (R Z6628 u64 64) u128 128),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4474 u106 106),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1799,Z5220,Z1799,Z1799⟩,⟨Z2602,Z5791,Z2602,Z2602⟩,⟨Z3495,(R (R Z6868 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R (R Z7342 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1096,Z4592,Z1096,Z1096⟩,⟨Z1998,Z5387,Z1998,Z1998⟩,⟨(R u53 Z2754 53),Z6122,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4130 u86 86),(R (R Z7604 u64 64) u128 128),(R Z306 u15 15)⟩,⟨(R u92 Z1317 92),Z4696,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2220,Z5494,Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z6394,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4277,Z7821,(R u4 Z564 4)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5148 u86 86) u106 106),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2376,(R Z5723 u103 103),Z2376,Z2376⟩,⟨Z3323,Z6674,Z3323,Z3323⟩⟩,⟨⟨Z875,Z4497,Z875,Z875⟩,⟨(R u4 Z1837 4),(R Z5266 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,(R Z5817 u48 48),Z2660,Z2660⟩,⟨Z3568,Z6946,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3808,(R Z7454 u80 80),(R u4 Z156 4)⟩,⟨Z1161,Z4614,Z1161,Z1161⟩,⟨Z2073,Z5406,Z2073,Z2073⟩,⟨Z2806,Z6209,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),(R Z4169 u86 86),(R (R Z7681 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1367,(R Z5058 u86 86),Z1367,Z1367⟩,⟨Z2242,(R Z5664 u106 106),Z2242,Z2242⟩,⟨(R u57 Z3003 57),Z6472,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4306,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 (R u92 Z1643 92) 96),(R Z5167 u86 86),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z5745 u103 103),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3375,Z6725,Z3375,Z3375⟩⟩,⟨⟨Z928,(R Z4521 u103 103),Z928,Z928⟩,⟨(R u53 Z1885 53),Z5290,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2692,(R Z5841 u48 48),Z2692,Z2692⟩,⟨Z3633,(R (R Z7033 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z7139,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z4548 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1945,Z5325,Z1945,Z1945⟩,⟨Z2718,Z5974,Z2718,Z2718⟩⟩,⟨⟨(R u1 Z176 1),Z3862,Z7525,(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R Z4649 u48 48),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2137,(R Z5460 u103 103),Z2137,Z2137⟩,⟨Z2892,(R Z6294 u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z428 65),(R Z4212 u103 103),(R (R Z7765 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u92 Z1430 92),(R Z5086 u86 86),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2294 u106 106),(R Z5688 u48 48),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u92 Z3093 92),Z6577,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u79 Z744 79),Z4353,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1760 u106 106),Z5200,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5772 u48 48) u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3445,Z6808,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,Z7253,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R Z4573 u106 106),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1973,(R Z5370 u103 103),Z1973,Z1973⟩,⟨(R u117 Z2741 117),Z6046,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3886,Z7554,(R Z249 u14 14)⟩,⟨(R u121 Z1277 121),Z4676,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z5479,Z2194,Z2194⟩,⟨(R u57 Z2928 57),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4240,(R (R Z7796 u64 64) u128 128),(R u79 Z526 79)⟩,⟨(R u29 Z1464 29),(R (R Z5131 u48 48) u86 86),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2325,(R (R (R Z5710 u48 48) u103 103) u106 106),Z2325,Z2325⟩,⟨(R Z3208 u128 128),Z6642,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z4481,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1815,Z5250,Z1815,Z1815⟩,⟨Z2610,(R Z5796 u48 48),Z2610,Z2610⟩,⟨Z3505,Z6878,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3787,(R (R Z7382 u64 64) u128 128),(R u4 Z143 4)⟩,⟨Z1101,Z4597,Z1101,Z1101⟩,⟨Z2030,Z5392,Z2030,Z2030⟩,⟨(R u53 Z2758 53),Z6146,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4148 u86 86) u103 103),(R (R Z7626 u64 64) u128 128),(R Z330 u103 103)⟩,⟨(R u92 Z1326 92),Z4701,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2225,Z5500,Z2225,Z2225⟩,⟨(R u121 Z2945 121),Z6410,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z4286 u48 48),(R (R Z7831 u64 64) u128 128),(R u92 (R u68 Z586 68) 92)⟩,⟨Z1553,(R (R Z5152 u86 86) u106 106),Z1553,Z1553⟩,⟨(R u78 Z2383 78),(R Z5729 u103 103),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3335,(R (R Z6686 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z887,Z4502,Z887,Z887⟩,⟨(R u68 Z1853 68),(R Z5273 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,(R Z5821 u48 48),Z2665,Z2665⟩,⟨Z3577,(R (R Z6970 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3827,(R Z7461 u80 80),(R u68 Z160 68)⟩,⟨Z1169,Z4625,Z1169,Z1169⟩,⟨(R Z2079 u103 103),Z5415,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2810 53),Z6222,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4174 u86 86),Z7735,(R u68 Z373 68)⟩,⟨(R u92 Z1373 92),(R Z5065 u86 86),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2258,(R Z5668 u106 106),Z2258,Z2258⟩,⟨(R u57 Z3013 57),(R (R Z6489 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4325 u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),(R (R Z5172 u48 48) u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2440 79),(R Z5753 u106 106),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3382,Z6736,Z3382,Z3382⟩⟩,⟨⟨Z943,(R (R Z4527 u48 48) u103 103),Z943,Z943⟩,⟨(R u117 Z1907 117),(R Z5296 u48 48),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2696,(R Z5847 u48 48),Z2696,Z2696⟩,⟨Z3641,Z7048,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,(R (R (R Z7081 u64 64) u80 80) u128 128),(R u1 Z7 1)⟩,⟨Z958,(R Z4534 u103 103),Z958,Z958⟩,⟨Z1925,Z5305,Z1925,Z1925⟩,⟨Z2704,Z5857,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z165 68),Z3833,(R (R (R Z7478 u64 64) u80 80) u128 128),(R u68 Z165 68)⟩,⟨Z1178,Z4632,Z1178,Z1178⟩,⟨(R u57 Z2086 57),(R Z5447 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6238,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4181 u86 86),Z7742,(R u1 Z392 1)⟩,⟨Z1386,(R Z5071 u86 86),Z1386,Z1386⟩,⟨Z2274,Z5674,Z2274,Z2274⟩,⟨(R u121 Z3029 121),Z6542,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4332 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,(R Z5178 u86 86),Z1706,Z1706⟩,⟨Z2491,(R Z5759 u106 106),Z2491,Z2491⟩,⟨Z3413,(R (R Z6763 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,(R (R Z7162 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z4558 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1950,(R Z5356 u48 48),Z1950,Z1950⟩,⟨(R u53 Z2726 53),Z6000,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3875,Z7533,(R u1 Z187 1)⟩,⟨(R Z1231 u86 86),(R Z4660 u48 48),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2147,(R (R Z5466 u48 48) u106 106),Z2147,Z2147⟩,⟨(R Z2906 u128 128),(R Z6313 u80 80),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z464,Z4219,Z7772,Z464⟩,⟨(R u92 Z1436 92),(R Z5094 u86 86),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2302,Z5694,Z2302,Z2302⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6586,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4362,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R Z5211 u103 103),Z1765,Z1765⟩,⟨Z2560,(R Z5779 u106 106),Z2560,Z2560⟩,⟨Z3472,Z6851,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3750,(R (R Z7282 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4580 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1979,(R Z5376 u106 106),Z1979,Z1979⟩,⟨(R u117 Z2747 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3942,(R (R Z7563 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1305,Z4682,Z1305,Z1305⟩,⟨Z2208,Z5485,Z2208,Z2208⟩,⟨(R u121 Z2933 121),Z6366,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z543,Z4248,(R (R Z7807 u64 64) u128 128),Z543⟩,⟨(R (R u29 Z1473 29) u61 61),(R (R (R Z5138 u86 86) u103 103) u106 106),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2347,(R (R Z5715 u103 103) u106 106),Z2347,Z2347⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6654,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z833,(R Z4488 u48 48),Z833,Z833⟩,⟨(R u4 Z1825 4),Z5256,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,Z5803,Z2635,Z2635⟩,⟨Z3540,(R (R Z6900 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3795,(R Z7428 u80 80),(R u4 Z149 4)⟩,⟨Z1143,Z4605,Z1143,Z1143⟩,⟨(R Z2055 u48 48),(R Z5398 u48 48),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2763 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4154 u86 86),(R (R Z7651 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1339,Z4715,Z1339,Z1339⟩,⟨Z2235,(R Z5654 u103 103),Z2235,Z2235⟩,⟨(R u121 Z2979 121),Z6438,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u29 Z619 29),Z4294,(R (R Z7845 u64 64) u128 128),(R u29 Z619 29)⟩,⟨(R u96 Z1584 96),(R (R Z5158 u48 48) u86 86),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u78 Z2394 78),(R (R Z5735 u48 48) u103 103),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3352,(R (R Z6700 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z914,Z4508,Z914,Z914⟩,⟨(R u68 Z1862 68),Z5282,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2673,Z5830,Z2673,Z2673⟩,⟨Z3595,(R (R Z7000 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,Z7089,(R u1 Z12 1)⟩,⟨Z967,(R Z4540 u103 103),Z967,Z967⟩,⟨Z1933,(R Z5316 u103 103),Z1933,Z1933⟩,⟨Z2709,Z5866,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z169 68),Z3840,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u68 Z169 68)⟩,⟨Z1182,Z4637,Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z5452,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2845 117),Z6266,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4190,(R (R Z7753 u64 64) u128 128),(R u1 Z402 1)⟩,⟨(R u92 Z1422 92),(R (R Z5078 u86 86) u106 106),(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨Z2285,(R Z5680 u48 48),Z2285,Z2285⟩,⟨Z3052,Z6558,Z3052,Z3052⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4340,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1729,(R Z5185 u86 86),Z1729,Z1729⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5764 u106 106),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3420,(R Z6787 u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R (R Z7187 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u92 (R u68 Z1013 68) 92),(R (R Z4564 u48 48) u106 106),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z1963,Z5360,Z1963,Z1963⟩,⟨(R u53 Z2732 53),Z6014,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3879,Z7541,(R u65 Z208 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z4664 u48 48),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z2157 u58 58),(R Z5471 u106 106),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z2910 u128 128),(R Z6329 u80 80),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z493,(R Z4228 u48 48),Z7785,Z493⟩,⟨(R u29 Z1448 29),(R Z5098 u86 86),(R u29 Z1448 29),(R u29 Z1448 29)⟩,⟨Z2313,Z5699,Z2313,Z2313⟩,⟨(R (R (R Z3181 u58 58) u61 61) u64 64),Z6606,(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4470 u103 103),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1788,Z5217,Z1788,Z1788⟩,⟨Z2583,(R Z5784 u106 106),Z2583,Z2583⟩,⟨Z3489,Z6858,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R (R Z7292 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R Z4584 u106 106),Z1088,Z1088⟩,⟨Z1988,Z5382,Z1988,Z1988⟩,⟨(R u117 Z2751 117),(R Z6110 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z297,(R Z4122 u86 86),Z7588,Z297⟩,⟨(R (R Z1312 u28 28) u58 58),Z4687,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2215,(R Z5490 u48 48),Z2215,Z2215⟩,⟨(R u121 Z2937 121),Z6378,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4270 u103 103),(R (R Z7814 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u29 Z1509 29),(R (R Z5142 u86 86) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2356,(R Z5720 u103 103),Z2356,Z2356⟩,⟨Z3317,(R (R Z6669 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z864,Z4493,Z864,Z864⟩,⟨(R u4 Z1833 4),(R (R Z5261 u48 48) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,Z5809,Z2649,Z2649⟩,⟨Z3563,(R Z6937 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,(R Z7449 u80 80),(R u4 Z153 4)⟩,⟨Z1155,Z4610,Z1155,Z1155⟩,⟨Z2070,Z5403,Z2070,Z2070⟩,⟨(R u117 Z2784 117),Z6178,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4164 u48 48) u86 86),Z7671,(R u4 Z351 4)⟩,⟨Z1358,Z4723,Z1358,Z1358⟩,⟨Z2239,(R Z5660 u103 103),Z2239,Z2239⟩,⟨(R u63 (R u57 Z3000 57) 63),Z6454,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4301,(R (R Z7852 u64 64) u128 128),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 (R u92 Z1633 92) 96),(R Z5163 u86 86),(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨(R u63 Z2413 63),(R Z5740 u103 103),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3359,(R (R Z6712 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z919,(R Z4517 u103 103),Z919,Z919⟩,⟨(R u53 Z1874 53),Z5287,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2684,(R Z5838 u48 48),Z2684,Z2684⟩,⟨Z3613,(R (R Z7021 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R (R Z7117 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R Z4545 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1940,(R Z5320 u48 48),Z1940,Z1940⟩,⟨Z2715,Z5962,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z173 68),Z3859,(R (R Z7511 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),Z4642,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),(R (R Z5457 u48 48) u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2880 u64 64),Z6286,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4208,Z7759,(R u65 Z422 65)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R Z5082 u86 86),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R Z2291 u106 106),Z5684,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R Z6566 u64 64) u128 128),(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4346,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1738,Z5196,Z1738,Z1738⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5769 u48 48) u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,Z6802,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R (R Z7226 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4569 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1968,(R (R Z5366 u48 48) u103 103),Z1968,Z1968⟩,⟨(R u117 Z2738 117),(R (R Z6028 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3883,(R (R Z7551 u64 64) u128 128),Z225⟩,⟨(R u121 Z1270 121),(R Z4668 u48 48),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2162 u58 58),Z5476,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z2922 57),(R Z6337 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z517,Z4236,(R (R Z7790 u64 64) u128 128),Z517⟩,⟨(R u29 Z1455 29),(R (R Z5128 u86 86) u106 106),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R Z2320 u61 61),Z5705,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3205 u128 128),Z6630,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4476 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1805,(R Z5247 u103 103),Z1805,Z1805⟩,⟨Z2607,Z5792,Z2607,Z2607⟩,⟨Z3498,(R (R Z6873 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,Z7358,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R Z4594 u48 48),Z1098,Z1098⟩,⟨Z2000,Z5388,Z2000,Z2000⟩,⟨(R u53 Z2755 53),Z6130,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z309 79),(R Z4142 u86 86),(R (R Z7611 u64 64) u128 128),(R u79 Z309 79)⟩,⟨Z1319,Z4697,Z1319,Z1319⟩,⟨Z2222,Z5495,Z2222,Z2222⟩,⟨(R u121 Z2942 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4278,(R (R Z7822 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u96 Z1539 96),(R (R Z5149 u86 86) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2377,(R (R Z5725 u48 48) u103 103),Z2377,Z2377⟩,⟨Z3325,Z6678,Z3325,Z3325⟩⟩,⟨⟨Z877,Z4498,Z877,Z877⟩,⟨(R u4 Z1838 4),(R Z5268 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,(R Z5818 u48 48),Z2661,Z2661⟩,⟨Z3570,(R (R Z6958 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3809,(R Z7455 u80 80),(R u4 Z157 4)⟩,⟨Z1163,Z4616,Z1163,Z1163⟩,⟨Z2076,Z5410,Z2076,Z2076⟩,⟨(R u53 Z2807 53),Z6210,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4170 u86 86),(R (R Z7684 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u92 Z1369 92),(R Z5061 u86 86),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2244,(R (R Z5665 u48 48) u106 106),Z2244,Z2244⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6474,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u79 Z640 79),Z4321,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5168 u86 86),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2428,(R Z5747 u103 103),Z2428,Z2428⟩,⟨Z3376,(R (R Z6730 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z935,(R Z4522 u103 103),Z935,Z935⟩,⟨(R u53 Z1887 53),(R Z5292 u48 48),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2693,(R Z5843 u48 48),Z2693,Z2693⟩,⟨Z3635,(R (R Z7035 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R (R Z7144 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z4553 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1946,(R Z5352 u103 103),Z1946,Z1946⟩,⟨(R u53 Z2721 53),Z5978,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3866,Z7526,(R u1 Z180 1)⟩,⟨(R u96 Z1216 96),(R Z4651 u48 48),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2138,(R Z5461 u103 103),Z2138,Z2138⟩,⟨Z2895,(R Z6297 u80 80),Z2895,Z2895⟩⟩,⟨⟨Z436,(R Z4213 u106 106),(R (R Z7767 u64 64) u128 128),Z436⟩,⟨(R u96 (R u92 Z1431 92) 96),(R Z5090 u86 86),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2295,(R Z5689 u48 48),Z2295,Z2295⟩,⟨(R u92 Z3094 92),Z6578,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u79 Z745 79),Z4354,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1761,(R Z5201 u48 48),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5774 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3446,Z6823,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R (R Z7256 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),(R Z4574 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1974,(R Z5371 u103 103),Z1974,Z1974⟩,⟨(R u117 Z2742 117),Z6050,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3906,(R (R Z7556 u64 64) u128 128),(R Z250 u14 14)⟩,⟨(R Z1282 u93 93),Z4678,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2196,(R Z5481 u48 48),Z2196,Z2196⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6350,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u79 Z531 79),Z4242,Z7797,(R u79 Z531 79)⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z5132 u86 86),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2342,(R (R Z5711 u103 103) u106 106),Z2342,Z2342⟩,⟨Z3209,Z6646,Z3209,Z3209⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z4482,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R Z1816 u103 103),(R Z5251 u48 48),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2611,(R Z5797 u48 48),Z2611,Z2611⟩,⟨Z3527,(R (R Z6880 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3789,(R (R Z7387 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1129,Z4598,Z1129,Z1129⟩,⟨Z2033,Z5393,Z2033,Z2033⟩,⟨(R u53 Z2759 53),Z6150,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z334,(R (R Z4149 u86 86) u106 106),(R (R Z7629 u64 64) u128 128),Z334⟩,⟨(R u92 Z1327 92),Z4702,(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2228,Z5501,Z2228,Z2228⟩,⟨(R u121 Z2973 121),Z6422,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4289,(R (R Z7832 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u29 Z1564 29),(R (R Z5153 u86 86) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u78 Z2384 78),(R Z5730 u103 103),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3337,(R (R Z6688 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z888,Z4504,Z888,Z888⟩,⟨(R u68 Z1854 68),(R Z5274 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,Z5823,Z2666,Z2666⟩,⟨Z3589,Z6976,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3828,(R Z7466 u80 80),(R u68 Z161 68)⟩,⟨Z1174,Z4626,Z1174,Z1174⟩,⟨(R Z2080 u103 103),(R Z5443 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6226,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4176 u86 86),Z7736,(R u68 Z379 68)⟩,⟨(R u92 Z1375 92),(R (R Z5066 u48 48) u86 86),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2264 u48 48),(R Z5669 u106 106),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3014 57),(R (R Z6490 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4326 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1692 65),(R (R Z5173 u48 48) u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2448 u103 103) u127 127),(R (R Z5754 u48 48) u106 106),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3384,Z6740,Z3384,Z3384⟩⟩,⟨⟨Z950,(R (R Z4528 u48 48) u103 103),Z950,Z950⟩,⟨(R u117 Z1914 117),Z5298,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2697,(R Z5848 u48 48),Z2697,Z2697⟩,⟨Z3642,(R (R Z7052 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3674,Z7082,(R u1 Z8 1)⟩,⟨Z961,(R Z4536 u103 103),Z961,Z961⟩,⟨Z1928,Z5308,Z1928,Z1928⟩,⟨Z2705,Z5858,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z166 68),Z3835,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u68 Z166 68)⟩,⟨Z1179,Z4633,Z1179,Z1179⟩,⟨(R u57 Z2089 57),Z5448,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2822 53),Z6242,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4182 u86 86),Z7744,(R u1 Z396 1)⟩,⟨Z1387,(R Z5073 u86 86),Z1387,Z1387⟩,⟨Z2275,Z5676,Z2275,Z2275⟩,⟨(R u121 Z3039 121),Z6546,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4333,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1712,(R Z5179 u86 86),Z1712,Z1712⟩,⟨(R Z2501 u128 128),(R (R Z5761 u48 48) u106 106),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3415,(R (R Z6778 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z7167,(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z4560 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1952,Z5357,Z1952,Z1952⟩,⟨(R u53 Z2728 53),Z6002,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3876,Z7534,(R u65 Z202 65)⟩,⟨Z1235,(R Z4661 u48 48),Z1235,Z1235⟩,⟨Z2149,(R Z5467 u106 106),Z2149,Z2149⟩,⟨(R Z2907 u128 128),(R Z6318 u80 80),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z472 78),Z4220,Z7773,(R u78 Z472 78)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R (R Z5095 u48 48) u86 86),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2304,Z5695,Z2304,Z2304⟩,⟨Z3158,(R (R Z6597 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z750 79),Z4363,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,(R Z5212 u106 106),Z1770,Z1770⟩,⟨Z2576,(R Z5780 u106 106),Z2576,Z2576⟩,⟨Z3475,Z6853,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R (R Z7286 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1079,(R Z4581 u106 106),Z1079,Z1079⟩,⟨Z1982,(R Z5378 u106 106),Z1982,Z1982⟩,⟨(R u117 Z2748 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3958,(R (R Z7566 u64 64) u128 128),(R u78 Z269 78)⟩,⟨(R Z1309 u28 28),Z4684,(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨Z2210,Z5486,Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z6370,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,Z4254,Z7810,Z546⟩,⟨Z1500,(R (R Z5139 u86 86) u103 103),Z1500,Z1500⟩,⟨Z2348,(R Z5717 u103 103),Z2348,Z2348⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6658,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4489,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R (R Z5258 u103 103) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,Z5804,Z2639,Z2639⟩,⟨Z3543,(R (R Z6916 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3797,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u4 Z150 4)⟩,⟨Z1146,Z4606,Z1146,Z1146⟩,⟨(R Z2056 u48 48),(R Z5399 u48 48),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2780 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4158 u86 86),Z7656,(R u4 Z345 4)⟩,⟨Z1341,Z4716,Z1341,Z1341⟩,⟨Z2236,(R Z5655 u103 103),Z2236,Z2236⟩,⟨(R u121 Z2981 121),Z6442,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4296,(R (R Z7847 u64 64) u128 128),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5159 u86 86),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R Z2395 u106 106),(R (R Z5736 u48 48) u103 103),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3353,(R (R Z6706 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4513 u103 103) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1863 68),Z5283,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z5832,Z2677,Z2677⟩,⟨Z3596,Z7005,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3684,Z7091,(R u1 Z13 1)⟩,⟨Z968,(R Z4541 u103 103),Z968,Z968⟩,⟨Z1935,(R Z5317 u106 106),Z1935,Z1935⟩,⟨Z2710,Z5869,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z170 68),Z3841,Z7493,(R u68 Z170 68)⟩,⟨Z1186,Z4638,Z1186,Z1186⟩,⟨(R u57 Z2102 57),(R (R Z5454 u103 103) u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2859,Z6270,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),Z4194,Z7755,(R u65 Z415 65)⟩,⟨(R u92 Z1423 92),(R Z5079 u86 86),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2287,Z5681,Z2287,Z2287⟩,⟨Z3060,Z6561,Z3060,Z3060⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4342 u48 48),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1734,(R Z5187 u86 86),Z1734,Z1734⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5765 u106 106),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3422,(R (R (R Z6792 u64 64) u80 80) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7197 u80 80),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z4566 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1964,Z5361,Z1964,Z1964⟩,⟨(R u53 Z2735 53),Z6018,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3880,Z7542,(R u65 Z212 65)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z4665 u48 48),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R Z2159 u58 58),Z5473,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z2911 u128 128),(R Z6330 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z509,Z4230,(R (R Z7786 u64 64) u128 128),Z509⟩,⟨(R u29 Z1449 29),(R Z5099 u86 86),(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨(R Z2316 u61 61),Z5700,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6622,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z4472 u103 103),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1789,Z5218,Z1789,Z1789⟩,⟨(R Z2584 u58 58),(R Z5786 u106 106),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3491,Z6860,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R Z7295 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,Z4589,Z1090,Z1090⟩,⟨Z1990,(R Z5383 u48 48),Z1990,Z1990⟩,⟨(R u117 Z2752 117),Z6114,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4124 u86 86),(R (R Z7596 u64 64) u128 128),(R Z302 u15 15)⟩,⟨(R Z1313 u58 58),Z4688,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2216,(R Z5491 u48 48),Z2216,Z2216⟩,⟨(R u121 Z2939 121),Z6382,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4272 u103 103),(R (R Z7816 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1518,(R (R Z5145 u86 86) u103 103),Z1518,Z1518⟩,⟨Z2365,(R Z5721 u103 103),Z2365,Z2365⟩,⟨Z3319,(R (R Z6670 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z865,Z4494,Z865,Z865⟩,⟨(R u4 Z1834 4),(R Z5262 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z5812,Z2658,Z2658⟩,⟨Z3564,(R Z6940 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3805,(R (R (R Z7452 u64 64) u80 80) u128 128),(R u4 Z154 4)⟩,⟨Z1156,Z4612,Z1156,Z1156⟩,⟨Z2071,Z5404,Z2071,Z2071⟩,⟨(R u117 Z2785 117),Z6182,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4166 u86 86),(R (R Z7672 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1363 u28 28),Z4724,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2240,(R Z5661 u103 103),Z2240,Z2240⟩,⟨(R u57 Z3001 57),Z6462,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4302,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1634 96),(R (R Z5165 u48 48) u86 86),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u63 Z2415 63),(R Z5741 u103 103),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3372,(R Z6716 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z922,(R Z4518 u103 103),Z922,Z922⟩,⟨(R u53 Z1879 53),Z5288,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2689,(R Z5839 u48 48),Z2689,Z2689⟩,⟨Z3620,(R (R Z7026 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R (R Z7136 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z4546 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,Z5321,Z1942,Z1942⟩,⟨Z2716,Z5966,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z174 68),Z3860,Z7522,(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),Z4643,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),(R Z5458 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2881 u64 64),(R (R Z6289 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4209 u103 103),(R (R Z7762 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z5084 u86 86),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R Z2292 u106 106),Z5685,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R Z6568 u64 64) u128 128),(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4350,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1744,(R Z5197 u103 103),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5770 u48 48) u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,Z6803,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7229,Z35⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z4570 u106 106),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z1971,(R Z5368 u103 103),Z1971,Z1971⟩,⟨(R u117 Z2739 117),Z6030,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z3884,Z7552,Z228⟩,⟨(R u121 Z1271 121),Z4673,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z5477,Z2189,Z2189⟩,⟨(R u57 Z2926 57),(R Z6342 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4237,(R (R Z7793 u64 64) u128 128),(R Z518 u15 15)⟩,⟨(R u29 Z1458 29),(R Z5129 u86 86),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R Z2321 u61 61),(R (R Z5708 u103 103) u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3206 u128 128),Z6634,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4478,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1813 u103 103),(R Z5248 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2608,Z5793,Z2608,Z2608⟩,⟨Z3500,Z6874,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R (R Z7361 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1099,(R Z4595 u48 48),Z1099,Z1099⟩,⟨Z2001,(R Z5390 u48 48),Z2001,Z2001⟩,⟨(R u53 Z2756 53),Z6140,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4145 u86 86) u103 103),(R (R Z7617 u64 64) u128 128),(R u79 Z315 79)⟩,⟨Z1322,Z4698,Z1322,Z1322⟩,⟨Z2223,Z5496,Z2223,Z2223⟩,⟨(R u121 Z2943 121),(R (R Z6400 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z4280,(R (R Z7826 u64 64) u128 128),(R u92 (R u68 Z580 68) 92)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R (R Z5150 u48 48) u86 86) u106 106),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u78 Z2378 78),(R Z5727 u103 103),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3327,Z6682,Z3327,Z3327⟩⟩,⟨⟨Z882,Z4500,Z882,Z882⟩,⟨(R u68 Z1848 68),(R Z5269 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2662,(R Z5819 u48 48),Z2662,Z2662⟩,⟨Z3574,Z6964,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R Z7459 u80 80),(R u4 Z158 4)⟩,⟨Z1165,(R Z4622 u48 48),Z1165,Z1165⟩,⟨(R Z2077 u103 103),Z5412,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6214,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4172 u86 86),(R (R Z7686 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u92 Z1370 92),(R (R Z5062 u86 86) u103 103),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2245,(R Z5666 u106 106),Z2245,Z2245⟩,⟨(R u63 (R u57 Z3011 57) 63),Z6482,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u78 Z683 78),Z4322,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1659,(R Z5169 u86 86),Z1659,Z1659⟩,⟨(R u79 Z2431 79),(R Z5748 u103 103),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3378,(R Z6733 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z938,(R Z4524 u103 103),Z938,Z938⟩,⟨(R u117 Z1903 117),(R Z5294 u48 48),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2694,(R Z5844 u48 48),Z2694,Z2694⟩,⟨Z3637,(R (R Z7036 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7149,(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z4554 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1947,(R Z5353 u106 106),Z1947,Z1947⟩,⟨(R u53 Z2722 53),Z5982,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3868,Z7527,(R u1 Z181 1)⟩,⟨(R u96 Z1217 96),(R Z4652 u48 48),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2140,(R Z5462 u103 103),Z2140,Z2140⟩,⟨Z2898,(R Z6298 u80 80),Z2898,Z2898⟩⟩,⟨⟨Z440,(R Z4214 u106 106),(R (R Z7768 u64 64) u128 128),Z440⟩,⟨(R u96 (R u92 Z1432 92) 96),(R (R Z5091 u86 86) u103 103),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2296,(R Z5690 u48 48),Z2296,Z2296⟩,⟨(R u92 Z3098 92),Z6581,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u79 Z746 79),Z4358,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1762 u106 106),Z5204,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5775 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R (R Z6828 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R (R Z7264 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R Z4576 u106 106),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z1975,(R Z5373 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2743 117),Z6074,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3914,Z7557,(R Z253 u14 14)⟩,⟨Z1288,Z4679,Z1288,Z1288⟩,⟨Z2198,Z5482,Z2198,Z2198⟩,⟨(R u121 Z2930 121),Z6354,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4244,Z7801,(R u79 Z532 79)⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z5134 u86 86),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2344,(R (R Z5712 u103 103) u106 106),Z2344,Z2344⟩,⟨(R u63 Z3228 63),(R (R Z6650 u64 64) u128 128),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4484,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R Z1817 u103 103),Z5253,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2613,(R Z5798 u48 48),Z2613,Z2613⟩,⟨Z3531,(R (R Z6882 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3791,(R (R Z7397 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1134,Z4600,Z1134,Z1134⟩,⟨Z2046,Z5394,Z2046,Z2046⟩,⟨(R u53 Z2760 53),Z6154,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4150 u86 86) u106 106),(R (R Z7631 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u92 Z1328 92),Z4704,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2230,Z5504,Z2230,Z2230⟩,⟨(R u121 Z2974 121),Z6426,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),Z4290,(R (R Z7839 u64 64) u128 128),(R u92 (R u68 Z592 68) 92)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5154 u86 86) u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2388,(R (R Z5732 u48 48) u103 103),Z2388,Z2388⟩,⟨Z3339,Z6694,Z3339,Z3339⟩⟩,⟨⟨Z899,Z4505,Z899,Z899⟩,⟨(R u68 Z1857 68),(R Z5275 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2667,Z5825,Z2667,Z2667⟩,⟨Z3591,Z6978,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3829,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u68 Z162 68)⟩,⟨Z1175,Z4628,Z1175,Z1175⟩,⟨(R Z2081 u103 103),(R Z5444 u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2818 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4177 u86 86),Z7737,(R Z384 u80 80)⟩,⟨(R u92 Z1376 92),(R Z5067 u86 86),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2267 u48 48),(R Z5670 u106 106),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3015 57),(R (R Z6492 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4328 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1694 65),(R (R Z5174 u48 48) u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,(R Z5755 u106 106),Z2481,Z2481⟩,⟨Z3385,Z6743,Z3385,Z3385⟩⟩,⟨⟨Z952,(R Z4529 u103 103),Z952,Z952⟩,⟨(R u117 Z1917 117),Z5299,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2698,(R Z5850 u48 48),Z2698,Z2698⟩,⟨Z3645,(R (R Z7067 u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39215 ok39215)
