import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s39427 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195163) (lf 846753701128798220) (lf 90117)) (node (lf 12013838499) (lf 98962086723589) (lf 1153025969352065062) (lf 12013838499)) (node (lf 17047216302) (lf 963886874261880862) (lf 17047216302) (lf 17047216302)) (node (lf 64328745918533) (lf 1144039658134208602) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 7379454317793767374980) (lf 3178833) (lf 140749837549582) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 125353251864666) (lf 140750642348100) (lf 11611234443)) (node (lf 7047159881) (lf 1144008871808794668) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 124806919012374) (lf 1859787) (lf 1859787))) (node (node (lf 5570256915) (lf 3187075) (lf 5903651740395191353366) (lf 5570256915)) (node (lf 97318524526737) (lf 963865983540641820) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134467) (lf 954875276826345526) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 846773493613166640) (lf 2007251) (lf 2007251))) (node (node (lf 85231410240267290920763402) (lf 95666571690014) (lf 140749837647898) (lf 85231410240267290920763402)) (node (lf 103916399648923) (lf 117655797940252) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900403601495359512) (lf 9371900864724097204300) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445872513900345131196) (lf 5903597691702104670220) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597575) (lf 3162407) (lf 828743704826249230) (lf 1597575)) (node (lf 125906229436579) (lf 125353251864630) (lf 999895880608383024) (lf 125906229436579)) (node (lf 13624729795) (lf 1144039658134208542) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 124806918930444) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 3277145) (lf 7010438369321756573716) (lf 42334217805837)) (node (lf 97318390292621) (lf 1144039658604183652) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 7822347324439237607470) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484325) (lf 1022408385213284378) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980840616371656237060) (lf 125353386082309) (lf 7010483406417541988374) (lf 83418980840616371656237060)) (node (lf 12550824099) (lf 98964099989532) (lf 12550824099) (lf 12550824099)) (node (lf 134704738771141) (lf 117655797940278) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131093) (lf 17181376611) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946378261) (lf 126452897726494) (lf 7010555469509138186272) (lf 1946378261)) (node (lf 68723570860085) (lf 1144052852273938460) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389353549) (lf 7896161339924160348238) (lf 8389353549) (lf 8389353549)) (node (lf 140204310257855) (lf 7305577262904345001996) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1613957) (lf 3473717) (lf 5903651735997144842254) (lf 1613957)) (node (lf 127005338443943) (lf 954875280114745420) (lf 999906881764573252) (lf 127005338443943)) (node (lf 125907840344261) (lf 9371756731943835041836) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755017) (lf 1022408384407977998) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370651179753903570950) (lf 3514795) (lf 7010483405318030360596) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 3624124444) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 9371972905825460846638) (lf 1695823) (lf 1695823)) (node (lf 1958063) (lf 1022413883174158368) (lf 1958063) (lf 1958063))) (node (node (lf 84023517546404981246148614) (lf 3624108039) (lf 972878684648833046) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 963872580610506780) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 8412634134196832010298) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 140750105632828) (lf 8523817079) (lf 8523817079))) (node (node (lf 18144022454287) (lf 94566926204972) (lf 7305766425083811184672) (lf 18144022454287)) (node (lf 139100906021037) (lf 98962086723614) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451359) (lf 1144027563506221134) (lf 69825364451359) (lf 69825364451359)) (node (lf 3547567) (lf 1153003977374351372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3440961) (lf 7231844330904412749838) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 963886877416013908) (lf 999902477678149692) (lf 12416524455)) (node (lf 127008023109831) (lf 9298086849239174463532) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 1022407285298987028) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 3539307) (lf 140749837598740) (lf 3288473613)) (node (lf 105015105904783) (lf 918828887084204060) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523156041) (lf 954862083089530932) (lf 44535523156041) (lf 44535523156041)) (node (lf 130857723297968) (lf 124806919127076) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10805780631) (lf 117656804573212) (lf 828750302701420570) (lf 10805780631)) (node (lf 101716906541208) (lf 954876376337989660) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976533143) (lf 1144016568389943354) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264583256) (lf 1044959921408114758) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 52228882882575) (lf 963865986829303854) (lf 1153018272636338212) (lf 52228882882575)) (node (lf 8523341871) (lf 102262634922014) (lf 8523341871) (lf 8523341871)) (node (lf 17181688024) (lf 9371972926716181774420) (lf 17181688024) (lf 17181688024)) (node (lf 3244303) (lf 7969714092754625363980) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3490079) (lf 1153025967607234572) (lf 286731)) (node (lf 1351717) (lf 98964972961844) (lf 1153043561538371622) (lf 1351717)) (node (lf 4228259873) (lf 1135023662652096542) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076771388835266596) (lf 139646433427546) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812062219) (lf 3293521) (lf 855761999895183374) (lf 1812062219)) (node (lf 12550758563) (lf 8053800965) (lf 1044943972181082182) (lf 12550758563)) (node (lf 14564270277) (lf 9297969756748374245422) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 1130507970141470742) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 3416479) (lf 7010456384819777716246) (lf 14161191059)) (node (lf 11879686313) (lf 95665565057052) (lf 11879686313) (lf 11879686313)) (node (lf 5973385299) (lf 1135019264605519926) (lf 5973385299) (lf 5973385299)) (node (lf 2023635) (lf 140749300326448) (lf 2023635) (lf 2023635))) (node (node (lf 102264984453258) (lf 9060139038) (lf 7231979445490303877146) (lf 102264984453258)) (node (lf 9224227824150620029098) (lf 126450683035676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384921) (lf 963882478497087564) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 639588118269378572) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3440941) (lf 5682272792713718054926) (lf 1335443)) (node (lf 125906229502117) (lf 139646903238710) (lf 1153049059767681072) (lf 125906229502117)) (node (lf 1613893) (lf 138546787581982) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 124803965648908) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017453136398098436) (lf 3391835) (lf 5903651739295679725588) (lf 81000834017453136398098436)) (node (lf 103915728511117) (lf 1135033558861054054) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448837) (lf 7896161322331974303790) (lf 5436448837) (lf 5436448837)) (node (lf 16980484269) (lf 1130506870898262042) (lf 16980484269) (lf 16980484269))) (node (node (lf 810731505810817156) (lf 2013495303) (lf 7969714098252183502870) (lf 810731505810817156)) (node (lf 33538661720085) (lf 112155286749212) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098997070630109380) (lf 8053801014) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389566517) (lf 1022421581634715708) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888187405) (lf 138547525812254) (lf 846777895753318432) (lf 18143888187405)) (node (lf 4094074925) (lf 1135001672419213342) (lf 4094074925) (lf 4094074925)) (node (lf 5704884253) (lf 9298113889528636407886) (lf 5704884253) (lf 5704884253)) (node (lf 9445881521099197104318) (lf 8559955859918876213260) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 319495) (lf 3424567) (lf 7010456380421731205134) (lf 319495)) (node (lf 1035920284480454790) (lf 112156226453511) (lf 999907981276201030) (lf 1035920284480454790)) (node (lf 8412634141899923931268) (lf 1135001672419295276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 1130507969604599822) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113811198713999) (lf 3457381) (lf 8191075026037589147668) (lf 113811198713999)) (node (lf 91277957943850287122169894) (lf 116553869934620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 837768490630168628) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 1022421579755667488) (lf 17114718415) (lf 17114718415))) (node (node (lf 963853893275631750) (lf 112155286536197) (lf 8191201127926667378710) (lf 963853893275631750)) (node (lf 6936804533563976614036) (lf 102262634922012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 9371873833230728282170) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 124807321092158) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121431) (lf 1135001672419213317) (lf 8560145022098342395936) (lf 34636831121431)) (node (lf 138551150198956) (lf 113254932594718) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364353055) (lf 963886874530332756) (lf 69825364353055) (lf 69825364353055)) (node (lf 3227913) (lf 6936669403027247153164) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384583) (lf 3178821) (lf 8191075022739054264334) (lf 1384583)) (node (lf 15637749925) (lf 1035944469373550597) (lf 1153049060572987452) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 9371900847131911159852) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 1022424877485293588) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3391859) (lf 8191210134026410508308) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 94564040146972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513254010252525584) (lf 9371900851529957670964) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974965) (lf 1022425978070679588) (lf 974965) (lf 974965))) (node (node (lf 12416393365) (lf 125353386082332) (lf 7305631313796454940698) (lf 12416393365)) (node (lf 12416516248) (lf 1035941170838618140) (lf 12416516248) (lf 12416516248)) (node (lf 8191327264458147414166) (lf 7896134317226884448332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 138003608223824) (lf 1040507) (lf 1040507))) (node (node (lf 86441664369572614550798350) (lf 95666438078510) (lf 1153025969217847332) (lf 86441664369572614550798350)) (node (lf 69823216705591) (lf 963882476215304222) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752388292768) (lf 1144030862041350228) (lf 140752388292768) (lf 140752388292768)) (node (lf 3195157) (lf 6936714439023520940044) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 999876089399083020) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1144013270325116980) (lf 101166881570864) (lf 88253503491431971867082756)) (node (lf 175926021685280) (lf 1135024762163740702) (lf 175926021685280) (lf 175926021685280)) (node (lf 134705812644005) (lf 138001326563388) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624254603) (lf 3408215) (lf 999877188910710798) (lf 13624254603)) (node (lf 26941055082509) (lf 138547391594586) (lf 999917870841004112) (lf 26941055082509)) (node (lf 5302231115) (lf 1135002771930923054) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 1022435872735952918) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 3359103) (lf 7969687076654419230742) (lf 12013756563)) (node (lf 3691421747) (lf 837768490630152220) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 113255738097718) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 124807187726396) (lf 2056371) (lf 2056371))) (node (node (lf 102264984453258) (lf 113258757996574) (lf 1153030366593335322) (lf 102264984453258)) (node (lf 9224227823600260169882) (lf 125352379449372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087635) (lf 1035940071327088716) (lf 6376087635) (lf 6376087635)) (node (lf 14093884496544902398014) (lf 5682263784414951669772) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1089541) (lf 3457327) (lf 828744804337893390) (lf 1089541)) (node (lf 8412526040113556504708) (lf 963872583764852794) (lf 972880885953790012) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 7895990184446622285868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 1022398488803180558) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918813498284261508) (lf 3195229) (lf 7010456383720266088468) (lf 918813498284261508)) (node (lf 6936768500368374268044) (lf 139646903238776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 9371900848231422787630) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 124804905173018) (lf 7449927759) (lf 7449927759))) (node (node (lf 954862087250813060) (lf 95660598853637) (lf 8191102048734865047574) (lf 954862087250813060)) (node (lf 103916265447603) (lf 6040240156) (lf 103916265447603) (lf 103916265447603)) (node (lf 1098995421161226388) (lf 1144039658134208566) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 103360737443900) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214830093) (lf 810742499852582956) (lf 999900283084193824) (lf 2214830093)) (node (lf 8389107757) (lf 927837185984806942) (lf 8389107757) (lf 8389107757)) (node (lf 1567320846086275100) (lf 8486466157483194499150) (lf 1567320846086275100) (lf 1567320846086275100)) (node (lf 2105599) (lf 828744804203675660) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1368199) (lf 3391803) (lf 8191048001141289992206) (lf 1368199)) (node (lf 2751782949) (lf 1035940073541779532) (lf 999917876880851032) (lf 2751782949)) (node (lf 1630279) (lf 9297996777246626889772) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 1022435872199081998) (lf 15638257833) (lf 15638257833))) (node (node (lf 927837190414786694) (lf 3457383) (lf 828759098391920660) (lf 927837190414786694)) (node (lf 97318524510375) (lf 126450682544156) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439694991) (lf 7822338320538517733428) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040927409) (lf 1130512368859136032) (lf 16040927409) (lf 16040927409))) (node (node (lf 1253401) (lf 113258757996572) (lf 1153025968278323222) (lf 1253401)) (node (lf 9002857884217955877012) (lf 954875276826345500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 9298113878533520130106) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 124807723745348) (lf 7986798647) (lf 7986798647))) (node (node (lf 52231030448159) (lf 1144008871808172039) (lf 972865486348484640) (lf 52231030448159)) (node (lf 4228341815) (lf 126450682740766) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 9298122900026426048596) (lf 17114587351) (lf 17114587351)) (node (lf 3178765) (lf 1153006176397639692) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384581) (lf 3342661) (lf 7010555459613533536270) (lf 1384581)) (node (lf 1400875) (lf 1144030862511161428) (lf 1153040264614051902) (lf 1400875)) (node (lf 5436416071) (lf 1026915279752085548) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 1022439171136667668) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 3252619) (lf 7969876226739257507860) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 1135001672419213340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 1144013269855060020) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 124806919143462) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 9060679708) (lf 1153009475872096282) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 963886874261880860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 927853681478058060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 1044959922616074328) (lf 2089211) (lf 2089211))) (node (node (lf 2214846489) (lf 1144009971790233646) (lf 846777896155971622) (lf 2214846489)) (node (lf 69823216672815) (lf 1135019264605519902) (lf 69823216672815) (lf 69823216672815)) (node (lf 811075) (lf 1144031961552732246) (lf 811075) (lf 811075)) (node (lf 3326229) (lf 1153018271025725452) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1153043559793541132) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 116557158711350) (lf 1153024870511509552) (lf 88255274414894044227608580)) (node (lf 4765294659) (lf 8053800990) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 1022405085738827788) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476885643) (lf 3539287) (lf 5682272796012252938260) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 1035953267681312868) (lf 8560289168072744091736) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 7822338317239982850094) (lf 13758980291) (lf 13758980291)) (node (lf 1941733) (lf 140752723296278) (lf 1941733) (lf 1941733))) (node (node (lf 46732801187861) (lf 3473791) (lf 6125039690877872898070) (lf 46732801187861)) (node (lf 3691405331) (lf 963869282075574300) (lf 3691405331) (lf 3691405331)) (node (lf 5704818709) (lf 1026937269984591926) (lf 5704818709) (lf 5704818709)) (node (lf 9224480056518695862450) (lf 124807858815046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477275) (lf 6040043525) (lf 7010501426313609642016) (lf 33537319477275)) (node (lf 4094124061) (lf 1135033558256893980) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825607806998102042) (lf 8486529206778466173004) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358887615) (lf 828743704692031500) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 565253) (lf 3309873) (lf 7305586271203111387150) (lf 565253)) (node (lf 56628540153895) (lf 1135009369605242938) (lf 972881985465417790) (lf 56628540153895)) (node (lf 117111747289283) (lf 7600869300864496861228) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 1130488178395004942) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 3244383) (lf 1153006176934510612) (lf 1171471)) (node (lf 8707709974640019669132) (lf 1144052852877934716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 1035923578652672046) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 1130525562596212762) (lf 7449731119) (lf 7449731119))) (node (node (lf 47830836371475) (lf 98964972404764) (lf 1153018271696814102) (lf 47830836371475)) (node (lf 99517816152213) (lf 139646432886812) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 1144052852273938486) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 999902478013808700) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093878293) (lf 954857684640038917) (lf 7969840204539308245024) (lf 4093878293)) (node (lf 68723570810909) (lf 95665565057054) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364451415) (lf 1026933971449757774) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260675) (lf 7305586270103599759372) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598033) (lf 3522875) (lf 6493974567954688507918) (lf 598033)) (node (lf 7046766629) (lf 963883578881130574) (lf 8191210156016643063868) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 9298077842039919706156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 1022399588717477908) (lf 893027) (lf 893027))) (node (node (lf 2214731791) (lf 3342697) (lf 882806691967041556) (lf 2214731791)) (node (lf 97318524477583) (lf 783720896249823260) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770998051014) (lf 918833288083767348) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248919729) (lf 1022439171941974048) (lf 17248919729) (lf 17248919729))) (node (node (lf 2214797333) (lf 116557292929052) (lf 1153043560464629782) (lf 2214797333)) (node (lf 11437512784544503578662) (lf 1035940071326973980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631495) (lf 1026922976333479994) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 140752723673156) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636696870927) (lf 918829990421299246) (lf 7010510435711887654948) (lf 34636696870927)) (node (lf 4228309039) (lf 927843783054671902) (lf 4228309039) (lf 4228309039)) (node (lf 17248805081) (lf 1135023662652145748) (lf 17248805081) (lf 17248805081)) (node (lf 3293453) (lf 6936696424625011425292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646737) (lf 3260743) (lf 855785093800116238) (lf 1646737)) (node (lf 3959775243) (lf 1035945571099918422) (lf 8560181070686570725444) (lf 3959775243)) (node (lf 5973286981) (lf 9298185928430976794668) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 1130488178931875862) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 3449251) (lf 140747421122580) (lf 1543675923)) (node (lf 3288719377) (lf 837765192095219740) (lf 3288719377) (lf 3288719377)) (node (lf 102157552558725185994768402) (lf 9372080995515052818484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111830139851395718072385586) (lf 124805710479398) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437539397651) (lf 139646432673797) (lf 1153018271965249562) (lf 32437539397651)) (node (lf 94905178124557991190806554) (lf 116556286296092) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882073) (lf 8412670172889455689804) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020088513050675347516) (lf 140753059471464) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805772432) (lf 918833288956182580) (lf 1044936279760633894) (lf 10805772432)) (node (lf 12819316910) (lf 113255738097694) (lf 12819316910) (lf 12819316910)) (node (lf 1859779) (lf 1144031961552978006) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 101164465651724) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 7969840193544191967244) (lf 155653)) (node (lf 11476983971) (lf 98964972716084) (lf 8191246172719034187814) (lf 11476983971)) (node (lf 139650796044462) (lf 116554273030174) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280644) (lf 1135033558256894042) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3211601) (lf 7010609502809062080526) (lf 1138699)) (node (lf 11745452195) (lf 125353386082394) (lf 8191327254005001420868) (lf 11745452195)) (node (lf 13490512069) (lf 9372080991117006307372) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 846759199962005526) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 3219847) (lf 6493947550754970746902) (lf 10134659219)) (node (lf 11879702701) (lf 95663551791132) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 963882476215304246) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 1022424879364341808) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 3624124421) (lf 7010609509406131847194) (lf 85232590831888008332066826)) (node (lf 103916399583387) (lf 1135024762163740700) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900403601361141784) (lf 963882476483821644) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1153060609606975676) (lf 6124958620587021942796) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1204363) (lf 3309863) (lf 7010429358823966933006) (lf 1204363)) (node (lf 99517413531813) (lf 8926462006) (lf 140749300170800) (lf 99517413531813)) (node (lf 14161600707) (lf 126451891093534) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 846753702403866636) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 80999653353768227677749252) (lf 3293529) (lf 7969669061156398088212) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 1144039658738401380) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 7896134300734210031662) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 124806919045146) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108257235091) (lf 126452897726469) (lf 7231844335302459260950) (lf 117108257235091)) (node (lf 12550824083) (lf 1135006070465789980) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 1135024762163740726) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131061) (lf 17181728952) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025421) (lf 8926461982) (lf 792721500716531744) (lf 33537051025421)) (node (lf 33539064438813) (lf 954857684640038942) (lf 33539064438813) (lf 33539064438813)) (node (lf 6107537437) (lf 954876376740692046) (lf 6107537437) (lf 6107537437)) (node (lf 9445881521099734106334) (lf 666609716033650700) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3522869) (lf 6493947546356924235790) (lf 1105927)) (node (lf 127005338427555) (lf 963882479369502796) (lf 140750643200068) (lf 127005338427555)) (node (lf 125908377215173) (lf 954857684640120876) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500754985) (lf 124806918946830) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723237347941498886) (lf 3375461) (lf 7305631310497920057364) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 102258473943068) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 9298194936729743179822) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 124806919094304) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517546408279848181766) (lf 9060139036) (lf 999900282413105174) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 102260621656092) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 9298077849736501100602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 140750105829436) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636831121435) (lf 1026915281966759980) (lf 855771895499833376) (lf 34636831121435)) (node (lf 139100905971885) (lf 1135006070465789982) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418639) (lf 9298194954321929224270) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 5903651734897633214476) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1106053) (lf 3506497) (lf 7305631307199385174030) (lf 1106053)) (node (lf 15637749927) (lf 116557158760532) (lf 140750105477180) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 954857685043019820) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 124806918995988) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3285391) (lf 7010609506107596963860) (lf 5435957261)) (node (lf 105015105872015) (lf 927836086473162780) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513254010252525640) (lf 8412670159695316156468) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 140753462198448) (lf 846766896543399972) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 12416393367) (lf 8926216220) (lf 6936696432321592819738) (lf 12416393367)) (node (lf 12416614568) (lf 963883575726948380) (lf 12416614568) (lf 12416614568)) (node (lf 135804653068439) (lf 9298194943326812946490) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466164312) (lf 140752723689542) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 52231030431767) (lf 95666437832750) (lf 882806693040783396) (lf 52231030431767)) (node (lf 8523341855) (lf 1135009369000722462) (lf 8523341855) (lf 8523341855)) (node (lf 14899937440) (lf 9298194957620464107604) (lf 14899937440) (lf 14899937440)) (node (lf 3260687) (lf 8191075021639542636556) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3522847) (lf 8191237151226128269324) (lf 548875)) (node (lf 55528357437477) (lf 1135006070465789957) (lf 846777896827060272) (lf 55528357437477)) (node (lf 4094042145) (lf 1144030862041055262) (lf 4094042145) (lf 4094042145)) (node (lf 130307766132933) (lf 1144052852273938522) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9597722763) (lf 3342673) (lf 8191210130727875624974) (lf 9597722763)) (node (lf 12550758539) (lf 8926462042) (lf 140750776565830) (lf 12550758539)) (node (lf 15638012101) (lf 963865983540707374) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 1022424877619511318) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403111059) (lf 3441021) (lf 7231817313704694988822) (lf 10403111059)) (node (lf 11879686289) (lf 1135002771930857500) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369477) (lf 1144026463994478646) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023603) (lf 140749300523056) (lf 2023603) (lf 2023603))) (node (node (lf 10403070090) (lf 102263507337246) (lf 855768596964950042) (lf 10403070090)) (node (lf 9224227824150620029082) (lf 8053800988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 9298122895628379537484) (lf 14564368585) (lf 14564368585)) (node (lf 69826438225983) (lf 8190993956846249820172) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597587) (lf 3457325) (lf 5903633721598635327502) (lf 1597587)) (node (lf 6641602578041397330052) (lf 139647037456438) (lf 855787295641944124) (lf 6641602578041397330052)) (node (lf 55530505183301) (lf 139646433427486) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 1022435872064864268) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552835723) (lf 3440987) (lf 6493947549655459119124) (lf 112711552835723)) (node (lf 130304812916909) (lf 1144040758250029158) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 954858784554647598) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 1130507970409906202) (lf 15906480301) (lf 15906480301))) (node (node (lf 954846693886673028) (lf 9059942428) (lf 8191075027137100775446) (lf 954846693886673028)) (node (lf 11363716799950764785700) (lf 113254932594716) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 972894631594852500) (lf 138546787336246) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7852564565) (lf 882808887701962812) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537319477269) (lf 139646903238686) (lf 855785095008075808) (lf 33537319477269)) (node (lf 4094074909) (lf 95661135872030) (lf 4094074909) (lf 4094074909)) (node (lf 8389304349) (lf 9371900865823608832078) (lf 8389304349) (lf 8389304349)) (node (lf 9408965512754617893054) (lf 1153002877862707212) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 581639) (lf 3473719) (lf 7231817309306648477710) (lf 581639)) (node (lf 1035923583082487942) (lf 112159246467148) (lf 140750777417798) (lf 1035923583082487942)) (node (lf 8412670170696942895236) (lf 1144008871808253996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257893) (lf 1022424877082640398) (lf 15638257893) (lf 15638257893))) (node (node (lf 783705509597364358) (lf 3359079) (lf 1153009475469443092) (lf 783705509597364358)) (node (lf 91277957943850287122169870) (lf 117653515780124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 98962086740020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718383) (lf 1130507970812559392) (lf 17114718383) (lf 17114718383))) (node (node (lf 963853893275631750) (lf 112159112134684) (lf 1153024868766679062) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 1135009369000722460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 7896161328929044070458) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 1130525565012131902) (lf 8523800663) (lf 8523800663))) (node (node (lf 52229017165847) (lf 1135001673023848492) (lf 1153025968949411872) (lf 52229017165847)) (node (lf 1135011022429913260) (lf 116553870131230) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12913148743045081579550) (lf 8412679184486756958292) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260681) (lf 7010456379322219577356) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646727) (lf 3195205) (lf 1153009475066789902) (lf 1646727)) (node (lf 12416589993) (lf 116557159006292) (lf 1153030369009254462) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 963864884297777196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 1022425976996937748) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3424627) (lf 1153025968144105492) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 1026915279751708700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513254010252492816) (lf 1026919677798596660) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 958547) (lf 124805576261668) (lf 958547) (lf 958547))) (node (node (lf 14563877013) (lf 126450682527749) (lf 720660608143589402) (lf 14563877013)) (node (lf 101716906541208) (lf 113257751363612) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061571222) (lf 927853679464792140) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 127558583386192) (lf 1007707) (lf 1007707))) (node (node (lf 86441664369572614550765582) (lf 1135002771930857477) (lf 999889283538616356) (lf 86441664369572614550765582)) (node (lf 69823216705583) (lf 112156226453534) (lf 69823216705583) (lf 69823216705583)) (node (lf 17181638816) (lf 9372081013107238862932) (lf 17181638816) (lf 17181638816)) (node (lf 3227925) (lf 1153011673955860492) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3277089) (lf 140746884251660) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 102263507337270) (lf 999900284157935664) (lf 88255274378863047984037892)) (node (lf 1441185969645944864) (lf 1144031961552699422) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 128108474179749) (lf 1022398488668962828) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403045515) (lf 3424599) (lf 140747018469390) (lf 10403045515)) (node (lf 33538393350157) (lf 139646433181701) (lf 1044953867785797712) (lf 33538393350157)) (node (lf 6107537483) (lf 1144009971319881774) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 1022439171270885398) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 3383707) (lf 8191048005539336503318) (lf 14161240211)) (node (lf 3959857203) (lf 918833285130780700) (lf 3959857203) (lf 3959857203)) (node (lf 5973385285) (lf 113257751363638) (lf 5973385285) (lf 5973385285)) (node (lf 1859795) (lf 104465953480766) (lf 1859795) (lf 1859795))) (node (node (lf 102264984453258) (lf 116557158711326) (lf 999883785980477466) (lf 102264984453258)) (node (lf 1548349) (lf 1135032458745249820) (lf 1548349) (lf 1548349)) (node (lf 6376087579) (lf 112158239834188) (lf 6376087579) (lf 6376087579)) (node (lf 14093884496544365527102) (lf 5903624713299868942348) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 106501) (lf 3522863) (lf 6936651389728249266190) (lf 106501)) (node (lf 8412526040113757855876) (lf 102263507599418) (lf 999902483718062140) (lf 8412526040113757855876)) (node (lf 97926681115941660810297348) (lf 783720899202629676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 1022399588314824718) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046280383705464964) (lf 3244381) (lf 7305604288900155785236) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 1144052852273938437) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 963865983809404974) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 137999044706330) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 95666437472284) (lf 1153012774138593302) (lf 1237015)) (node (lf 101716973740197) (lf 125351036895260) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070629994644) (lf 1135033558256894006) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16980549845) (lf 124807186874428) (lf 16980549845) (lf 16980549845))) (node (node (lf 4093911069) (lf 94566925910060) (lf 140749837697056) (lf 4093911069)) (node (lf 8389107741) (lf 954858784151683102) (lf 8389107741) (lf 8389107741)) (node (lf 1567320845683621916) (lf 963883578008715342) (lf 1567320845683621916) (lf 1567320845683621916)) (node (lf 2105597) (lf 6936651388628737638412) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1630343) (lf 3440955) (lf 1153006176531857422) (lf 1630343)) (node (lf 3288670247) (lf 112159112495180) (lf 140751985377368) (lf 3288670247)) (node (lf 56630687948871) (lf 7822338316140471222316) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241481) (lf 1022439170734014478) (lf 15638241481) (lf 15638241481))) (node (node (lf 927837190347636870) (lf 3506535) (lf 1153018271562596372) (lf 927837190347636870)) (node (lf 105015240155307) (lf 8053309468) (lf 105015240155307) (lf 105015240155307)) (node (lf 131406606491847) (lf 7896125296833490157620) (lf 131406606491847) (lf 131406606491847)) (node (lf 17248936113) (lf 124805307826208) (lf 17248936113) (lf 17248936113))) (node (node (lf 1677910037) (lf 116553869918213) (lf 8191246163922941165590) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 963882476215304220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 9371900854828492554298) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 1022435875822960708) (lf 7986667575) (lf 7986667575))) (node (node (lf 17044242358287) (lf 810743599364210734) (lf 999887084515360800) (lf 17044242358287)) (node (lf 4228341807) (lf 8053506078) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 1026937269984641108) (lf 17114587343) (lf 17114587343)) (node (lf 3195149) (lf 6125039685380314759180) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646725) (lf 3162439) (lf 792711605111881742) (lf 1646725)) (node (lf 3154485291) (lf 1144030862041055239) (lf 1153043563148984382) (lf 3154485291)) (node (lf 5973286983) (lf 1035922479141044268) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 1044959918052671508) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 3375481) (lf 8191237155624174780436) (lf 11879456909)) (node (lf 1450033) (lf 1144008871808172060) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1026919679140855860) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 846767996055027750) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 138546786828293) (lf 1153012774407028762) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 116554273030172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 9298086866831360507980) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 140751984681048) (lf 2056379) (lf 2056379))) (node (node (lf 2214846481) (lf 1144009971924451374) (lf 855785095410728998) (lf 2214846481)) (node (lf 69823216672799) (lf 1144026463994478622) (lf 69823216672799) (lf 69823216672799)) (node (lf 811043) (lf 9298185951520720978006) (lf 811043) (lf 811043)) (node (lf 3162391) (lf 846777894411141132) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 5534689832924518449166) (lf 1138823)) (node (lf 99517145063587) (lf 117656670355510) (lf 1153025970023153712) (lf 99517145063587)) (node (lf 13356277955) (lf 138546787336222) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 1130491476795719692) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624369291) (lf 3178841) (lf 5903633724897170210836) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 125353252028516) (lf 1153049062854688862) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 7896125293534955274286) (lf 13758980235) (lf 13758980235)) (node (lf 2072813) (lf 1022405086678351898) (lf 2072813) (lf 2072813))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 6493974572352735019030) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 98962086723612) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 1135023662652096566) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 15235219536) (lf 2007157) (lf 2007157))) (node (node (lf 2214830107) (lf 8926216222) (lf 7010510433512864399392) (lf 2214830107)) (node (lf 8389107771) (lf 1144040757645852700) (lf 8389107771) (lf 8389107771)) (node (lf 6107603021) (lf 1026932873280389196) (lf 6107603021) (lf 6107603021)) (node (lf 141304358756543) (lf 6936642381429482881036) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1155205) (lf 3375413) (lf 675618014800035854) (lf 1155205)) (node (lf 56628540203047) (lf 1135009369739460666) (lf 999903583229689918) (lf 56628540203047)) (node (lf 125907840311491) (lf 7822230229749414133804) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 1022405085873045518) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 3277151) (lf 6493974571253223391252) (lf 43432789811215)) (node (lf 8707709976289488437388) (lf 94560953024540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129756131049612) (lf 1135002771931217966) (lf 129756131049612) (lf 129756131049612)) (node (lf 1958119) (lf 1044959918455324698) (lf 1958119) (lf 1958119))) (node (node (lf 47832447049751) (lf 98965106622492) (lf 846777895082229782) (lf 47832447049751)) (node (lf 103916265447589) (lf 918836583665713180) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 7822338323837052616762) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443416757) (lf 1022439173821022268) (lf 16443416757) (lf 16443416757))) (node (node (lf 4093878285) (lf 954857687928700972) (lf 8191201133424225517600) (lf 4093878285)) (node (lf 68723570745373) (lf 1135002771930857502) (lf 68723570745373) (lf 68723570745373)) (node (lf 52232909938719) (lf 1035941170838716494) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326211) (lf 675616915288408076) (lf 3326211) (lf 3326211)))) (node (node (node (lf 335897) (lf 3350935) (lf 828750301896114190) (lf 335897)) (node (lf 7046832169) (lf 963883579015348302) (lf 1153025970828460092) (lf 7046832169)) (node (lf 98531217821735768226848774) (lf 7822347323339725979692) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007725) (lf 1022401787740766228) (lf 1007725) (lf 1007725))) (node (node (lf 3288473615) (lf 3359083) (lf 101165002522644) (lf 3288473615)) (node (lf 105015240155279) (lf 810742494416699420) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071970524325265550) (lf 9298077846437966217268) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17248886961) (lf 1130525562998865952) (lf 17248886961) (lf 17248886961))) (node (node (lf 5972893717) (lf 117653515763717) (lf 6051252716781923729434) (lf 5972893717)) (node (lf 11437512784544503578646) (lf 112158239719452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976631447) (lf 1035930175722438714) (lf 122609976631447) (lf 122609976631447)) (node (lf 139654554501334) (lf 124807857963078) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 52228882915343) (lf 927837189676056622) (lf 828759099465662500) (lf 52228882915343)) (node (lf 4228309023) (lf 954865381221548062) (lf 4228309023) (lf 4228309023)) (node (lf 14967054497) (lf 1144030862041104468) (lf 14967054497) (lf 14967054497)) (node (lf 3326221) (lf 7010483400919983849484) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384601) (lf 3342663) (lf 891813890819145742) (lf 1384601)) (node (lf 11745468587) (lf 117656670634070) (lf 972885277557784644) (lf 11745468587)) (node (lf 7047028805) (lf 9371972904725949218860) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 1022405086409916438) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 3473785) (lf 8191327227616722354196) (lf 1812111379)) (node (lf 3288703017) (lf 918829986595848220) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 954865381221548086) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 1022435873809694758) (lf 2023669) (lf 2023669))) (node (node (lf 50031738724379) (lf 139646903238684) (lf 846777895350665242) (lf 50031738724379)) (node (lf 105016045559979) (lf 1135023662652096540) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426865737) (lf 8486457149184428113996) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304224719037) (lf 5460875833932270125068) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2617548835) (lf 927840488210939956) (lf 140749837746214) (lf 2617548835)) (node (lf 139650796044462) (lf 113257751363614) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 9372081014206750490710) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 972878683977744396) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548869) (lf 3375389) (lf 1153024868095590412) (lf 548869)) (node (lf 12013854883) (lf 1026919680013271092) (lf 1153030367398641702) (lf 12013854883)) (node (lf 4228358193) (lf 1035944469373550622) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280612) (lf 1144040757645852762) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1006739467) (lf 3244369) (lf 8191201123528620867598) (lf 1006739467)) (node (lf 12550791339) (lf 126450683035653) (lf 8560262135479863541828) (lf 12550791339)) (node (lf 14564270279) (lf 7822230230848925761582) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 1022420479572934678) (lf 2056395) (lf 2056395))) (node (node (lf 10403094675) (lf 3375485) (lf 828747003898052630) (lf 10403094675)) (node (lf 11879702697) (lf 1026916379263352860) (lf 11879702697) (lf 11879702697)) (node (lf 963886882651390098) (lf 112156226453558) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056439) (lf 1022425978875985968) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957989897477251090) (lf 8925921310) (lf 8191201130125690634266) (lf 85232590957989897477251090)) (node (lf 105015911276699) (lf 1144031961552699420) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 8412679180088710447180) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606910140) (lf 828740406157099020) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1335435) (lf 3375405) (lf 8191020979543525720078) (lf 1335435)) (node (lf 125905692598437) (lf 138547391594550) (lf 1153040263674527792) (lf 125905692598437)) (node (lf 14161633475) (lf 1135033558256893982) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1022424876948422668) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000833945388945089052676) (lf 3342681) (lf 8191029990041315360788) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 126452763656294) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 927837186790375470) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 846761398985261082) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136283283) (lf 2013495301) (lf 7305631311597431685142) (lf 117110136283283)) (node (lf 1482805) (lf 1144013269854748700) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 125351037190198) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566565) (lf 17181376635) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378253) (lf 9060679710) (lf 8191147090228696973344) (lf 1946378253)) (node (lf 68723570860077) (lf 963864884028997662) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389353501) (lf 8412670173988967317582) (lf 8389353501) (lf 8389353501)) (node (lf 9445881521099734106302) (lf 7969660049559096819724) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 122887) (lf 3359031) (lf 828747003361181710) (lf 122887)) (node (lf 783718705347707014) (lf 112156226453509) (lf 108863999836230) (lf 783718705347707014)) (node (lf 125908377247941) (lf 963864884029079596) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 846754801915494414) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723245044590043142) (lf 3391845) (lf 720657309608706068) (lf 81605370723245044590043142)) (node (lf 34637770711055) (lf 112155286552604) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 1144009971320422446) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 846764697520144416) (lf 16040911055) (lf 16040911055))) (node (node (lf 118207768879251) (lf 102263507337244) (lf 140749837615126) (lf 118207768879251)) (node (lf 134702591025301) (lf 1026922976333217820) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 7822347331036307374138) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147479) (lf 140754334220348) (lf 8121147479) (lf 8121147479))) (node (node (lf 52229017165851) (lf 1035922481221517356) (lf 7969849211738563002400) (lf 52229017165851)) (node (lf 103916332548268) (lf 102258474139678) (lf 103916332548268) (lf 103916332548268)) (node (lf 52232641437727) (lf 1144027563506466894) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178761) (lf 6493947545257412608012) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187975) (lf 3522881) (lf 720654011073822734) (lf 1187975)) (node (lf 11879653541) (lf 116557292978260) (lf 1153040264479834172) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 8412670155297269645356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 846758100450377748) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3482023) (lf 8191201126827155750932) (lf 3288604689)) (node (lf 131404458745999) (lf 954857684640038940) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396576851988690042896) (lf 954862085102796852) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140753462165680) (lf 1022420480512458788) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 14563877015) (lf 9060433948) (lf 7010483408616565243930) (lf 14563877015)) (node (lf 12416614552) (lf 113255738097692) (lf 12416614552) (lf 12416614552)) (node (lf 135804116066455) (lf 9372080998813587701818) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988264484952) (lf 124809065988176) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 52231030431759) (lf 1026916381478387758) (lf 140749837729828) (lf 52231030431759)) (node (lf 34638576148527) (lf 1144016568389681182) (lf 34638576148527) (lf 34638576148527)) (node (lf 140752388292768) (lf 9371981933915436531796) (lf 140752388292768) (lf 140752388292768)) (node (lf 3326223) (lf 1153009474932572172) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 1153029266142167052) (lf 286739)) (node (lf 55528894308389) (lf 1135006071070359604) (lf 855785096081817648) (lf 55528894308389)) (node (lf 1441185969645944864) (lf 117653784674334) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 130307766132901) (lf 9372081021903331885156) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403029131) (lf 3162451) (lf 1153025967741452302) (lf 10403029131)) (node (lf 1417261) (lf 9060679770) (lf 8191327255104513048646) (lf 1417261)) (node (lf 15638143177) (lf 95663551856686) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 1022425977131155478) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3473789) (lf 7305604289999667413014) (lf 12013723795)) (node (lf 797232803100295312) (lf 1144009971319816220) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972369429) (lf 954876376337989686) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056419) (lf 140754334122032) (lf 2056419) (lf 2056419))) (node (node (lf 12483518610) (lf 102263641554974) (lf 8191210137324945391642) (lf 12483518610)) (node (lf 9224227824150619963546) (lf 138546787336220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368537) (lf 9371909871923351961676) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902529118) (lf 1152999579327774732) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597603) (lf 3359023) (lf 6124994650483552600078) (lf 1597603)) (node (lf 8412490009117514285188) (lf 918836587491065914) (lf 882808893406216252) (lf 8412490009117514285188)) (node (lf 55531042086981) (lf 1144052852273938462) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 1044959917515800588) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 3490139) (lf 828747003763834900) (lf 112711552868493)) (node (lf 130304007577741) (lf 138547391594616) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448781) (lf 8486457132691753697326) (lf 5436448781) (lf 5436448781)) (node (lf 1957999) (lf 1022424877887946778) (lf 1957999) (lf 1957999))) (node (node (lf 7822230218758660702340) (lf 94566925828124) (lf 1153009475603660822) (lf 7822230218758660702340)) (node (lf 11363716799950764785684) (lf 116553870131228) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1098997070630109332) (lf 139646433181750) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852564533) (lf 1022424880169648188) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214830101) (lf 139647037456414) (lf 101165807829024) (lf 2214830101)) (node (lf 8389107765) (lf 837765192095219742) (lf 8389107765) (lf 8389107765)) (node (lf 8389238813) (lf 963883575995449422) (lf 8389238813) (lf 8389238813)) (node (lf 17249067261) (lf 5682272791614206427148) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1171591) (lf 3522871) (lf 7305604285601620901902) (lf 1171591)) (node (lf 1035923583015338118) (lf 1026932874152804428) (lf 122058139484240) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 7822257251347178405932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608659625) (lf 1022425976594284558) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 927820697673220230) (lf 3408231) (lf 828752501322055700) (lf 927820697673220230)) (node (lf 91277957943850287122137102) (lf 6040043548) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 1144013269854765108) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040714415) (lf 1022424878290599968) (lf 16040714415) (lf 16040714415))) (node (node (lf 117657945956486) (lf 112155286536199) (lf 855766397941694486) (lf 117657945956486)) (node (lf 9002857885867424759956) (lf 1144016568389681180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 954865381624414266) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 1044959920871243838) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636831121423) (lf 1135001673158066220) (lf 891800692518862880) (lf 34636831121423)) (node (lf 138551150149804) (lf 117653515976734) (lf 138551150149804) (lf 138551150149804)) (node (lf 12913288357382577569822) (lf 8486466160781729382484) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293449) (lf 7969687071156861091852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187973) (lf 3227973) (lf 7010501416418004992014) (lf 1187973)) (node (lf 15637815465) (lf 1135023663256404052) (lf 999903577189777470) (lf 15637815465)) (node (lf 1646665) (lf 8486466138791496826924) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 124804502519828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3506547) (lf 7305793440084505690132) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 1035922479140667420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513254010118275088) (lf 98964100300852) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 958515) (lf 1022439172210409508) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 126452897726492) (lf 7969714100451206758426) (lf 12416458905)) (node (lf 1531963) (lf 1135020364117164060) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 8412643151291691417676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 17181728848) (lf 1007675) (lf 1007675))) (node (node (lf 1318945) (lf 1135002772535476270) (lf 828759099599880230) (lf 1318945)) (node (lf 69823216705567) (lf 1035940071326973982) (lf 69823216705567) (lf 69823216705567)) (node (lf 827491) (lf 117655797973078) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 7010510422517748121612) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 8191327223218675843084) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 112159112134710) (lf 1044936280431722544) (lf 88255274414891845003001860)) (node (lf 175926021586976) (lf 125351037190174) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074085041039229124) (lf 1022399588180606988) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476787339) (lf 3473751) (lf 8191327224318187470862) (lf 11476787339)) (node (lf 33538124849165) (lf 139646903238746) (lf 1044957166320730192) (lf 33538124849165)) (node (lf 6107553867) (lf 7822257252446690033710) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 1044959918186889238) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 1153006177068728342) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 927840484519739420) (lf 3959873587) (lf 3959873587)) (node (lf 5973385237) (lf 1135020364117164086) (lf 5973385237) (lf 5973385237)) (node (lf 1859763) (lf 124807321944126) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 117656670355486) (lf 1153040262198132762) (lf 18143888236565)) (node (lf 4094124085) (lf 1144039658134208540) (lf 4094124085) (lf 4094124085)) (node (lf 6107586587) (lf 1135019264605634636) (lf 6107586587) (lf 6107586587)) (node (lf 115457101795695841518534718) (lf 6051198665889813790732) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 172037) (lf 3244337) (lf 7010438366023221690382) (lf 172037)) (node (lf 1368103) (lf 1026922978548154426) (lf 140750106329148) (lf 1368103)) (node (lf 97926681115943860034904068) (lf 9371729710346070769708) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394278) (lf 1130485979371716622) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891447050372) (lf 3342685) (lf 693635711844433940) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 1144052852743716988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756131049668) (lf 9298122879135705120814) (lf 129756131049668) (lf 129756131049668)) (node (lf 8523735119) (lf 1022435873004388378) (lf 8523735119) (lf 8523735119))) (node (node (lf 30238650343447) (lf 95660598853639) (lf 7010555464011580047382) (lf 30238650343447)) (node (lf 101716973740181) (lf 8053506076) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1144040757645852726) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 972880880249536572) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537050976269) (lf 837764097616855084) (lf 7010609512704666730528) (lf 33537050976269)) (node (lf 33538661785629) (lf 963865983540641822) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 9298122896727891165262) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 7010438364923710062604) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204817) (lf 3473723) (lf 6051252710184853962766) (lf 204817)) (node (lf 7046766631) (lf 112159246712908) (lf 140752388030558) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 7896125292435443646508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1049465172316979368) (lf 1130525561790906382) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1187857) (lf 3539303) (lf 846777894948012052) (lf 1187857)) (node (lf 97318524510351) (lf 138546786844700) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439662223) (lf 918833286070501428) (lf 122609439662223) (lf 122609439662223)) (node (lf 17248919785) (lf 137999447359520) (lf 17248919785) (lf 17248919785))) (node (node (lf 2214797335) (lf 116557158711324) (lf 999881586957221910) (lf 2214797335)) (node (lf 34638307680279) (lf 112156226453532) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441649815) (lf 963872580879171642) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 1022439174357893188) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636696870935) (lf 95666437537838) (lf 1153043561135718432) (lf 34636696870935)) (node (lf 4228341791) (lf 138546787041310) (lf 4228341791) (lf 4228341791)) (node (lf 140202699579599) (lf 1035944469373599828) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244301) (lf 6493974566855176880140) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253521) (lf 3211591) (lf 1153018271159943182) (lf 1253521)) (node (lf 3959791659) (lf 117656670388310) (lf 1153049060707205182) (lf 3959791659)) (node (lf 7047028807) (lf 1135001672419590188) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 140752723279892) (lf 1941707) (lf 1941707))) (node (node (lf 11879587985) (lf 3408249) (lf 1153029266679037972) (lf 11879587985)) (node (lf 3288719405) (lf 810743593928343580) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 1135006070466347060) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 1022424878693253158) (lf 811059) (lf 811059))) (node (node (lf 32437673631771) (lf 138547391594524) (lf 7010555466210603302938) (lf 32437673631771)) (node (lf 94905178124558541550600218) (lf 1026937269984591900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 7896161338824648720460) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 140752723837016) (lf 2072701) (lf 2072701))) (node (node (lf 2214830097) (lf 98964972421172) (lf 882806693175001126) (lf 2214830097)) (node (lf 69823216607263) (lf 954876376337989662) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876195) (lf 9298194958719975735382) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 855785093665898508) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 5682263785514463297550) (lf 1204359)) (node (lf 99517413499043) (lf 117656804573238) (lf 1153029268558086192) (lf 99517413499043)) (node (lf 13624713411) (lf 139646433181726) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1022407284762116108) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 828744804740546580) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 1135032458745249797) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 918829987535618094) (lf 13893198019) (lf 13893198019)) (node (lf 1941709) (lf 1130491477735243802) (lf 1941709) (lf 1941709))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 828750302432985110) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 1026919677798285340) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 1144030862041055286) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389599349) (lf 124809066774616) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944730714125) (lf 9060433950) (lf 1153012774809681952) (lf 15944730714125)) (node (lf 33539064504365) (lf 138546787581980) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389353557) (lf 1135019264605880396) (lf 8389353557) (lf 8389353557)) (node (lf 140204310388959) (lf 7010429357724455305228) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1220741) (lf 3391797) (lf 8191029986742780477454) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 1144016568860000314) (lf 140750240546878) (lf 88858040197222780681601030)) (node (lf 125908377182403) (lf 810742496966901804) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1130491476929937422) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 43433863667727) (lf 3318163) (lf 828750302298767380) (lf 43433863667727)) (node (lf 1433647) (lf 95660598870044) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1144009971320176686) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089199) (lf 1022407286104293408) (lf 2089199) (lf 2089199))) (node (node (lf 84022336846697872777953286) (lf 3624108037) (lf 855785094336987158) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 927843783054671900) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 7896125300132025040954) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 1044938474623098940) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 85835946946058649289785356) (lf 954857684640038919) (lf 1153024869437767712) (lf 85835946946058649289785356)) (node (lf 103916399665325) (lf 1144009971319816222) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451407) (lf 113257751461966) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 7969669056758351577100) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3375425) (lf 6936696425724523053070) (lf 598041)) (node (lf 11342766245) (lf 113258758094926) (lf 1153029269363392572) (lf 11342766245)) (node (lf 98531217821735768159698950) (lf 7896134299634698403884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893003) (lf 1130488178797658132) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 3391851) (lf 972878684514615316) (lf 5435957263)) (node (lf 131404458762415) (lf 94561624227868) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978770998050958) (lf 7822347327737772490804) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753462198504) (lf 1044959918857977888) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 5972959257) (lf 117656670355484) (lf 6125039693076896153626) (lf 5972959257)) (node (lf 11437512784544503480342) (lf 1135019264605519900) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 118211661586583) (lf 102262635184186) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 1022435875957178438) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 52231030431771) (lf 954858787440328750) (lf 6936768495413189017636) (lf 52231030431771)) (node (lf 8523341879) (lf 963872580610506782) (lf 8523341879) (lf 8523341879)) (node (lf 17248805025) (lf 1026937271326900308) (lf 17248805025) (lf 17248805025)) (node (lf 3162383) (lf 7305631306099873546252) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646745) (lf 3457359) (lf 101164599869454) (lf 1646745)) (node (lf 11611234467) (lf 1135024762163740677) (lf 999906875724660804) (lf 11611234467)) (node (lf 5973352521) (lf 9298194935630231552044) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 1130491477466808342) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 3506553) (lf 1153040261795479572) (lf 1812127763)) (node (lf 3288702993) (lf 927837185984806940) (lf 3288702993) (lf 3288702993)) (node (lf 14295916739) (lf 102262634922038) (lf 14295916739) (lf 14295916739)) (node (lf 2056437) (lf 1044959919260631078) (lf 2056437) (lf 2056437))) (node (node (lf 50029859659787) (lf 139646432673799) (lf 855785094605422618) (lf 50029859659787)) (node (lf 105016045559963) (lf 1144030862041055260) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426865689) (lf 954875279242330188) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304224653501) (lf 5534662810227242549260) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11208532131) (lf 927840488345157684) (lf 7305757421183091310630) (lf 11208532131)) (node (lf 17047216314) (lf 1135020364117164062) (lf 17047216314) (lf 17047216314)) (node (lf 1876069) (lf 125352379449434) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 999900281742016524) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155659) (lf 3408159) (lf 8191210129628363997196) (lf 155659)) (node (lf 8338730055520019054755) (lf 1035926879268028468) (lf 999890383050244134) (lf 8338730055520019054755)) (node (lf 4228358177) (lf 116556286296094) (lf 4228358177) (lf 4228358177)) (node (lf 107598678058756990325784612) (lf 138546787582042) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1812045835) (lf 3260753) (lf 1153024868229808142) (lf 1812045835)) (node (lf 11745452171) (lf 126452897726554) (lf 999907975236288582) (lf 11745452171)) (node (lf 15638012103) (lf 810743596478529582) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 1130506870629826582) (lf 2056363) (lf 2056363))) (node (node (lf 12013707411) (lf 3391869) (lf 6936669408524805292054) (lf 12013707411)) (node (lf 11879702673) (lf 1035923578652311580) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 112158239719478) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 124806381568048) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 3624124423) (lf 1153024869035114522) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 125351037190172) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384969) (lf 8486466156383682871372) (lf 14564384969) (lf 14564384969)) (node (lf 1139548161054703804) (lf 7010402336126691033100) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597579) (lf 3391789) (lf 1153002877996924942) (lf 1597579)) (node (lf 125906229469349) (lf 138547525812278) (lf 1153043562209460272) (lf 125906229469349)) (node (lf 8338874188302428700867) (lf 1144040757645852702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1022425976460066828) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 1153003977911222292) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 1135033558256893957) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 9298086850338686091310) (lf 5167996941) (lf 5167996941)) (node (lf 16980484301) (lf 1022420479841370138) (lf 16980484301) (lf 16980484301))) (node (node (lf 117110136316053) (lf 8925724700) (lf 720658409120333846) (lf 117110136316053)) (node (lf 33538661834773) (lf 102258474139676) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470204565) (lf 126450683035702) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 855787289937690684) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093878299) (lf 138547391594526) (lf 1153018272367902752) (lf 4093878299)) (node (lf 68723570860061) (lf 94564040146974) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389304397) (lf 8486457150283939741774) (lf 8389304397) (lf 8389304397)) (node (lf 9445881521099733975230) (lf 8191020978444014092300) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 188423) (lf 3408183) (lf 6936669404126758780942) (lf 188423)) (node (lf 8486285992611741450374) (lf 112159112249420) (lf 972886383511928902) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 94564040228908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738601) (lf 1022420479036063758) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96216999387275) (lf 3424613) (lf 7969714097152671875092) (lf 96216999387275)) (node (lf 91276186993368266130636814) (lf 113254932398108) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232238784527) (lf 9372080992216517935150) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 1022420480244023328) (lf 16040911023) (lf 16040911023))) (node (node (lf 83573018345606) (lf 102263641554972) (lf 7010609507207108591638) (lf 83573018345606)) (node (lf 103915996881045) (lf 1035930175722176540) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 927843783860142138) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147447) (lf 1022424880303865918) (lf 8121147447) (lf 8121147447))) (node (node (lf 18144022421519) (lf 94566926450732) (lf 8191210140623480274976) (lf 18144022421519)) (node (lf 138551150198964) (lf 112155286749214) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364418591) (lf 9372081009808703979598) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 828747003226963980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253511) (lf 3547567) (lf 7969714093854136991758) (lf 1253511)) (node (lf 12416524453) (lf 1026937272199315540) (lf 1153043563014766652) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 9298113870836938735660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 1022420479438716948) (lf 811083) (lf 811083))) (node (node (lf 5436088337) (lf 3359091) (lf 1153024868632461332) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 963864884028997660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396576851988690042896) (lf 9298113875234985246772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140753327947952) (lf 1022424878559035428) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 10805780629) (lf 125353251864604) (lf 7231844337501482516506) (lf 10805780629)) (node (lf 101716906541208) (lf 1026933971449659420) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061571270) (lf 7822347340931912024140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 124809468690512) (lf 1024123) (lf 1024123))) (node (node (lf 86441664369572614550798358) (lf 1035923580867362862) (lf 1153024869706203172) (lf 86441664369572614550798358)) (node (lf 34638576148511) (lf 954875276826345502) (lf 34638576148511) (lf 34638576148511)) (node (lf 17181687968) (lf 1135023662652391508) (lf 17181687968) (lf 17181687968)) (node (lf 3178773) (lf 828752500785184780) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 1153030365653811212) (lf 548883)) (node (lf 55528894341157) (lf 1135006071204577332) (lf 882806693846089776) (lf 55528894341157)) (node (lf 175926021685296) (lf 117655797940254) (lf 175926021685296) (lf 175926021685296)) (node (lf 134705812644037) (lf 9372081023002843512934) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476770955) (lf 3359063) (lf 1153030365788028942) (lf 11476770955)) (node (lf 33538393350181) (lf 138546787336197) (lf 1153043563685855302) (lf 33538393350181)) (node (lf 1663051) (lf 95665565122606) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 124804636737558) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 3539325) (lf 693636811356061718) (lf 14161207443)) (node (lf 1466419) (lf 98959670804508) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 963883575726948406) (lf 5704933397) (lf 5704933397)) (node (lf 2056403) (lf 103366441852988) (lf 2056403) (lf 2056403))) (node (node (lf 12483518602) (lf 113258623778846) (lf 1153025968546758682) (lf 12483518602)) (node (lf 9224218816401005428890) (lf 139646433181724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 977398781112287384) (lf 1026932871938129996) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 14093884496544902529086) (lf 5534689831825006821388) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 6493929531958414721038) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 954865384510095418) (lf 103366441697340) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 7822203208151649861676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 140752723214348) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 774698310208405636) (lf 3539291) (lf 6936669407425293664276) (lf 774698310208405636)) (node (lf 103915460010125) (lf 138547525812344) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167947789) (lf 9298113871936450363438) (lf 5167947789) (lf 5167947789)) (node (lf 8523735143) (lf 1022425977399590938) (lf 8523735143) (lf 8523735143))) (node (node (lf 954862087049461892) (lf 94567060045852) (lf 7305658333195195957270) (lf 954862087049461892)) (node (lf 11363716799950764670996) (lf 117653515976732) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9002984002601856041108) (lf 1135032458745249846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852433461) (lf 891816086956720188) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477261) (lf 783720902088310828) (lf 972878685319921696) (lf 33537319477261)) (node (lf 4094009373) (lf 918829986595848222) (lf 4094009373) (lf 4094009373)) (node (lf 1567302153985949724) (lf 8412679181188222074958) (lf 1567302153985949724) (lf 1567302153985949724)) (node (lf 17249067261) (lf 5903633720499123699724) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1237127) (lf 3359035) (lf 693632413309550606) (lf 1237127)) (node (lf 1384489) (lf 1026932874287022156) (lf 17181376592) (lf 1384489)) (node (lf 8412670172896167501956) (lf 837764094731173932) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638257865) (lf 124804099866638) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842263877932630150) (lf 3424615) (lf 1153011674492731412) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 125351036698652) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 9297996781644673400884) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248936169) (lf 1022425977802244128) (lf 17248936169) (lf 17248936169))) (node (node (lf 117657878806662) (lf 112159246352412) (lf 8191210135125922136086) (lf 117657878806662)) (node (lf 9002839869819446395028) (lf 927853678659469340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653084887) (lf 8486457139288823463994) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 1022425980218163268) (lf 7986798679) (lf 7986798679))) (node (node (lf 52229017165839) (lf 1144008872278605868) (lf 7969885240535582031904) (lf 52229017165839)) (node (lf 1564735) (lf 6040240158) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 963886876543598676) (lf 14967038159) (lf 14967038159)) (node (lf 3326217) (lf 8191048000041778364428) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253509) (lf 3260741) (lf 1153012773601722382) (lf 1253509)) (node (lf 15637881001) (lf 1144030862041055237) (lf 140750239694910) (lf 15637881001)) (node (lf 4899528773) (lf 9298122878036193493036) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 1022435872601735188) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3539315) (lf 882786896194338836) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 94566053412892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1135006070466101300) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 1044959919126413348) (lf 974947) (lf 974947))) (node (node (lf 14563942553) (lf 8926461980) (lf 8191075029336124031002) (lf 14563942553)) (node (lf 33539064422427) (lf 1144027563506122780) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798002144061472918) (lf 8486430127586663841868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 1022439175700070488) (lf 2072827) (lf 2072827))) (node (node (lf 2214846493) (lf 1135002771930857479) (lf 1153018272770555942) (lf 2214846493)) (node (lf 34638307647519) (lf 112158239719454) (lf 34638307647519) (lf 34638307647519)) (node (lf 843875) (lf 1135024762163773526) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 828759097855049740) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1153040261258608652) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 113258757996598) (lf 140749837828144) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 126450683035678) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 1130488178260787212) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624270987) (lf 3490135) (lf 1153043559927758862) (lf 13624270987)) (node (lf 90673421238059478307651620) (lf 139646433181703) (lf 140752387293264) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 9371783754641110941742) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 140747555495958) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 3441023) (lf 6051252714582900473878) (lf 1220629)) (node (lf 3691405347) (lf 954862082686615580) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 116554273030198) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 124807724597316) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 117656804573214) (lf 1153043560733065242) (lf 18143888236557)) (node (lf 4094124077) (lf 126451891093532) (lf 4094124077) (lf 4094124077)) (node (lf 6107521051) (lf 1144026463994593356) (lf 6107521051) (lf 6107521051)) (node (lf 141304358953151) (lf 6493920523659648335884) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 303109) (lf 3260721) (lf 7231799294908138962958) (lf 303109)) (node (lf 30239724216359) (lf 102263507845178) (lf 104465953325118) (lf 30239724216359)) (node (lf 112713432342723) (lf 6862999537914772619308) (lf 112713432342723) (lf 112713432342723)) (node (lf 8781695141208057757862) (lf 1022401787338113038) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 918828891648401540) (lf 3162463) (lf 8191048004439824875540) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 1144052852273938439) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713499443340) (lf 1026916379263713326) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523735087) (lf 1022439171539320858) (lf 8523735087) (lf 8523735087))) (node (node (lf 30238650327059) (lf 95666571690012) (lf 8191147084731138834454) (lf 30238650327059)) (node (lf 103915996995733) (lf 138546787041308) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587159) (lf 139646433427510) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547861) (lf 1022435875286089788) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946329101) (lf 918828890909671468) (lf 846764696245076000) (lf 1946329101)) (node (lf 68723570810925) (lf 95663551791134) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938767) (lf 9371909873022863589454) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 7231799293808627335180) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335889) (lf 3506491) (lf 6125039686479826386958) (lf 335889)) (node (lf 3288670245) (lf 1144026464464650316) (lf 140753059119208) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 918828888023990316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 1044959917650018318) (lf 909421) (lf 909421))) (node (node (lf 1140973581) (lf 3260777) (lf 855785094202769428) (lf 1140973581)) (node (lf 105015240155303) (lf 139646432690204) (lf 105015240155303) (lf 105015240155303)) (node (lf 131406606491791) (lf 8412634130898297126964) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906709681) (lf 1022435873407041568) (lf 15906709681) (lf 15906709681))) (node (node (lf 5972893719) (lf 116553869918215) (lf 8191327228716233981974) (lf 5972893719)) (node (lf 34638307581975) (lf 1026932871938015260) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 9298122885732774887482) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 1044959921273897028) (lf 17114783959) (lf 17114783959))) (node (node (lf 52228882915351) (lf 837765197128482862) (lf 828753601907441700) (lf 52228882915351)) (node (lf 8523341883) (lf 139646432886814) (lf 8523341883) (lf 8523341883)) (node (lf 139652943757518) (lf 116556286345300) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260685) (lf 828750301761896460) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384593) (lf 3227975) (lf 846777894545358862) (lf 1384593)) (node (lf 3959808043) (lf 1026938371710943318) (lf 891820483728162884) (lf 3959808043)) (node (lf 5436416069) (lf 1144008871808548908) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 1022401787874983958) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 3424633) (lf 999880487445594132) (lf 1204243)) (node (lf 3288719401) (lf 95661135872028) (lf 3288719401) (lf 3288719401)) (node (lf 6107586579) (lf 1144013269855305780) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 1022425978204897318) (lf 679987) (lf 679987))) (node (node (lf 50029859676187) (lf 138547525812252) (lf 8191147086930162090010) (lf 50029859676187)) (node (lf 94905178115550791936065562) (lf 1035944469373550620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882121) (lf 954875277229064268) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389566525) (lf 140754334498910) (lf 8389566525) (lf 8389566525))) (node (node (lf 10625473221738958618640) (lf 837768495663366196) (lf 101166210482214) (lf 10625473221738958618640)) (node (lf 140200551866543) (lf 963883575726948382) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 1135024762164019286) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 882806691430170636) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 5903624714399380570126) (lf 1335431)) (node (lf 125905692565667) (lf 8926216246) (lf 1153030368069730352) (lf 125905692565667)) (node (lf 14161584323) (lf 1135032458745249822) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 101164465807372) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3227993) (lf 6936651393026784149524) (lf 1155085)) (node (lf 103915728511147) (lf 1135032459349426276) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 9298077843139431333934) (lf 13893197963) (lf 13893197963)) (node (lf 1941677) (lf 1022407285701640218) (lf 1941677) (lf 1941677))) (node (node (lf 83418980840614172431630340) (lf 102263507337223) (lf 6936696430122569564182) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 1035926877187244060) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 117653784674358) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131109) (lf 127558584041576) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025429) (lf 125353251864606) (lf 828759099197227040) (lf 33537051025429)) (node (lf 33539064504349) (lf 139646433427484) (lf 33539064504349) (lf 33539064504349)) (node (lf 6107602973) (lf 9372081008709192351820) (lf 6107602973) (lf 6107602973)) (node (lf 140204310388927) (lf 7231790286609372577804) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1351813) (lf 3424565) (lf 1153003977508569102) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 927853682484691020) (lf 972885284000301124) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 9297969755648862617644) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498665) (lf 1022407284896333838) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81604190059559036492267526) (lf 3342687) (lf 6936696429023057936404) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 98959536406556) (lf 34637904994343) (lf 34637904994343)) (node (lf 129756131000460) (lf 9298185929530488422446) (lf 129756131000460) (lf 129756131000460)) (node (lf 1958095) (lf 1022408385615937568) (lf 1958095) (lf 1958095))) (node (node (lf 84023517438318590189256710) (lf 8925921308) (lf 891813891356016662) (lf 84023517438318590189256710)) (node (lf 134702859493557) (lf 954865381221548060) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641372183) (lf 918836584605384762) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 1044959920737026108) (lf 2023543) (lf 2023543))) (node (node (lf 18144022454295) (lf 963864887183458348) (lf 7231979448788838760480) (lf 18144022454295)) (node (lf 139100906021045) (lf 98959670804510) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909873183) (lf 1135020364117262414) (lf 52232909873183) (lf 52232909873183)) (node (lf 3514795) (lf 8191029985643268849676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598057) (lf 3408193) (lf 7010483402019495477262) (lf 598057)) (node (lf 11879653543) (lf 1026933973664432206) (lf 1153030368875036732) (lf 11879653543)) (node (lf 127008023044291) (lf 927836087278747692) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 1022405086275698708) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 3457387) (lf 999900282278887444) (lf 2214731789)) (node (lf 131403519221903) (lf 837764092583575580) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770998018190) (lf 9298086853637220974644) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153052362330144944) (lf 1022408385884373028) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10268893333) (lf 117653515763719) (lf 6493974574551758274586) (lf 10268893333)) (node (lf 93696104730988573316399126) (lf 1144026463994478620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 1135009369000984634) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264583272) (lf 1022439174492110918) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 34636696838159) (lf 963865986695086126) (lf 7010555471708161441828) (lf 34636696838159)) (node (lf 4228243487) (lf 102260621656094) (lf 4228243487) (lf 4228243487)) (node (lf 17248755873) (lf 9298185950421209350228) (lf 17248755873) (lf 17248755873)) (node (lf 3211535) (lf 720652911562194956) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646761) (lf 3490127) (lf 999900281876234254) (lf 1646761)) (node (lf 12550774955) (lf 1135024762768031830) (lf 1044942872669454404) (lf 12550774955)) (node (lf 7047094345) (lf 9371981911925203976236) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1022407285433204758) (lf 1958059) (lf 1958059))) (node (node (lf 5570224147) (lf 3539321) (lf 1153043560330412052) (lf 5570224147)) (node (lf 11215841098488869093392) (lf 954858784151683100) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 1144016568389681206) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 124806919225392) (lf 2007267) (lf 2007267))) (node (node (lf 50031738740763) (lf 139647037456412) (lf 999900282681540634) (lf 50031738740763)) (node (lf 103916399648939) (lf 117653784674332) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691760790363645214744) (lf 9298113888429124780108) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153060609606975724) (lf 5682236762817187397644) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11476967587) (lf 954862085975212084) (lf 1153024869840420902) (lf 11476967587)) (node (lf 139650796044462) (lf 1144027563506122782) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 1135032458745249882) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 140749837533196) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p39427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7602289010fba03029fdc7710ee60b6c1ff53f98d5e188a9fbc5d70bcd1f2647887c900c14fd644581f710b620529f9c4eb277f4efc03053c980c24f2410853f18e4a1a342f6834f069a08241c986050ef24fbe46388f912154fb616b82469c6b4fb472a8e390ac206fc71a53ed838e070473c85611d7139f676d8e9d1c7a15840e98e7ca7d7226c3f9c9010fe52a0e0b68a8291d3242447486f8a7d3131429e8a5aa7ab07dc9ea87f6a7cf22743f4c9030fd14f9623c8582a7c74f3c3e353e181f204fa975c77125d51f4e0b28146830f061c3e953df86b6245c424c8f9109130fe1d583af187d4f7639688eb91f223ac37c483d921220f244fc8f1113d4f6e40693d992021f729ebc89f27ab23c440853b9a7aa4ee46f753d58b72170c6df53d38e921abc2b6856b0b6a11443ca93410c454cae3a785412656188a9e8c883279f240c3e953cd82de2a0e07a808095032a0c5408080a79716e42de8daea79320643e353c78b3a2e1a3e5c0610f9622829dfd3bf0f914f1623e815d0b064f0e27693c1913e4efe4788884a77b0c2c040481b91e2206a551caa1154602029ddd2a3081d063e0b88080831b063c011818ca77316f46da53b784ea0e941ba53b58606216636082ec8a670dd442c85988a5714ac38085328847108c20d8528a7670c8c190934aa6ab1dc4365935490b3216443388aea7631dc43aa86c30f494ebe3b683e926d14e763a9939ca64b1dbc9925383a7061e92449c8f9112521fe460887ea75b219c42c53ab9096234647288d0a64f1db41f49326a7530bd416549119222213c3c7c7690f1e1bcc1b853a7a59a24129d2c2f305d14e8e3b683d1264d4a9e1ea92a68c4f17bc31353a18e921abc3c6539f81de03329cec13b06bd4e6e2298622a7331c0c1908529087200ba9cbcce50b3e33b2858c19b035a42c29cac3b127270bd42095391892e12d29c7c48b01011ffe48087fea71b1f2c030538b89ea150a9bac58526e94e263b983f70f514e1e31786548f871f0c41253858d3a1b729c1c70b0711237e46f866ca7031af43d1537f8d820ba29bec7570f454dee229928e83d707bc09d80bd03d5241e3b3874b0f211ef63de8906a6f30a143455377888a12d29bac4fb0ad54dce38187170a594dc63b9828507ee1b2c1c4870b0f55229e48988a68f271da43c9536f8d6a1e4a9b6c6bd0f514dae483890910bd4da63a68790a6cf042c0c553658216053a9a7c7330a594ce627e84ff005d33660f791208adf15bc66c86a7267115be9a78cec8ad315bc3848568a6c71adc3b4874d07e21e3a9b0c6bf0d15127e24f849d005d4d7e419935d8ed21d24357878ea6b717dc36284610eb218e29acc497266d4d5e3d687a4a6ab0fdc3d2535384c6097430b53518bee17ec12348db8f86236c33648ad8cda241448988da8f7f1efc456534f8b462c829a6c90911514d2e24d8499005d4d26015818aa68f1c649a2c09b084a044c017534387821aa41595341919e245a99fc5f90bf600ba99ec74b0b861e3299dc6a70f094ce69998cf4a66f1aac98353358ed21e3a999cb210b4a33b2998c5f50e621a8430b532f850a0bb2996c5f50d4a4c1a419d32312211f063e08832a6531da41399328919f23e4467462788a6189a995c8d111ca2252994c3e105ea1e5499082c8a64f0c541b8478d8ed21e32992c7330efd45d606980d1012603b407791a1226a06fc8ba532392262412418c8e510614c8641888e51231052606980d1004601d40a4531f848a1b1c124531d8076042409447cb91c61f2a98dc41b08c90d4e01f825d03fa08ba1a4c3490e060d4a98cc05104be0b5c12240af80760aa405753178fd2061e481880e830b061c0038184821304240838718a3a30c6c1c451cf8bba1b8a2a3c5470a9e1c628e6d1cd239e11c48e851cd88e611f48e65315807a05a404052f58c5e121c97a531383fa08b2988c0530842125c231530f84be0974159530d9d9e11c476944cd899a10842315309a6124c2c233841b09694c2e24184b4a613133494e53078ee609fc345530582e2123497e53038d8a4c0624b868aa5ff002c0008519085d4bd602892f4a5fb01441308080a5f7041409452f987f21b2c1fe52f7820a05a409452f5849200b423352f38abe156438c52f182da07e2977c053090e0202976c11303154bae3b983fca5d30abc96e52e7820a0d0409452e5a5ba02c4971c6ab05654b861be8188a5bf03c40fc52dd807602ba40cc90310314b6e12e805103fa092296cc05104be092a439c90110e54b5e3b4874d07e61e5296ac9050f86213c47383710cd21be2969c6590cbe1be41b892d191d623e442952cf820604ba966c913109d4ade34b92b6a56717b4396869125654b2e18d83508c2b17d430a52c984120bcc14b52c78ed20fb40ba83a304ea0dd2432c7c110c94b160bf8378a58704ec0f352c184524afe2fa84450c394af63948695076e1de295dc7690f221e4c37486570ef14abe1b986ed255d4ae648a88519212214295bc0a105354ad618983708f0f1dbc3c352b3841e1822958c36323654abe1ba865f0ef14ab631d875e91bb1f74480888086cb1da435b82730f1e19b448a890911b90d8e1b2807b06c54aae38e86930ef14aa63918760a54f1dac0bf8374a54b0bd435b83e1081e1e3c951c85d2543244c488529f8e661e1a94ec42108d5) (ReplayFast.packedGroup 6 0x1db49db48e182c60d820a4c04f0291237e3b8935691b31da49b44131807604c246bc16925cd232e04692ec86eb1db41ba46038bda180a08dc0350235188e2f78622842f00dc10b4213806e084a10ac0370429084601b8210886300e4218442f807210ba219c0390865029e01980a6814700cc05140a580660292054c033015105060238140827f011c09f4143808e050a09ec0470279047e01a811e817f011405f40c3808a030a060c0450181031602280c4847f012411f423d809208f2090c035024110d601c8434843300dc10c411d806a047222bc04b08ad1166025845888ab012c22a445d8096117222dc04b08b51e463b487908c4b17bc31248279212209a462c90911891f3648987cc9183244c465488f9226223a422c91310891ee647187b890df238c437481d91c620723ebc8e30fad221e47188d6906f238c41b47e391c61f8a43cc8e3110d21de471887890db23c443647f791e21fda3f5c8f10fd5219e4788876909b219c426484390ce210a405c8671015225e46088969013230440448bf91ca237a45ec8f911ed20fe47c883e90b7216c45f48b590b622d2438c85b10e122de42d88d8914b216c452488b90b6222a43dc85b10f520e645e8838904722f4411481f917a207a3dbc9030f6d22c648188b090d7240c43548019206200227cc90109f11ed648087b4911b240445b48219202208237cc8ef0df11f3e47686f88f9b239c37c466d91c219b227cc88d09f101863e780608f8f1f3403047c58f8e01823ddc7c500c100463dd80108f731ee400847b78f6e0042a3bc5c107da05fc1b986f70ed20dd433586f30cca1e54454c915121222a42cc536f8ed24dba1b8c76d06e10de63b6837886e71db41b943778eda0dda955c76725551e563b487948b331dac2cc46058bda1812303c5ed0c0d18262f68608a8cb0134a3247d3809e1f4a8fac77123e94e7e026939ea80717dca0154758d3a50aaa1fc69d287d4ed613d93b4a6db1dc49b653818ee24e029c4c6cb27114df63b8937ca63f014498f40af81e602ba94fc76f253d4d4e2fa9352a637014c98d534384fe4d0a9b2c04f26c94cee3b7933aa67b1ad499e51d18ee64742266c05309994c4e12e9312a5ef00f497b52f584c64bd297dc03d25f509160288244848f0144123424980a20922126c0510499119e029846688d7014c235446580a61192231c05308c511a60298468a53b014c94e47a78ee21e9a3d2c7710f491ea63b887a88f471dc43d147ab8ee21eaa125c051049508b601f822c87231dcc1c847838ede1e0a05ac03b016902c601d80b0840f17ec10344278bf2109a097c03d025d04ae01e812a825300f409440cf809a033a069c04d01a518e62fb8638a59f00f4967414b809e052a0a7c04f029d0536027814c81a3013406840cb809a032a066c04d019902ce01d80b2816f00ec05b412d807a04b20a3c04f028d4d4601e81308c2f17d430b461b8bea186a31bc5f70c6d18d62fb86348c6717dc319422b807e08aa119c03f046508be01f822e846300fc118444980821122223c041088d1136020844c88970104225444f8082113a1c4c77307110e2e3b9838a871b1dcc1c6438f8ee60e3a95ec767257918662fa86188c3b17d430e47858ede1e123c0c76f0f011dfe3b7877e918f1a7c4634feb80a24d42147c293051e3faa3dac7b5002151ce44284eca7e711c49f9547181960254a37c0970d1551b6030811b0fd21f1aa35cfaf2136067488054698d060a2c14487190a031404281802e813b1a0c340809d267d519e01580230941519604b80cca8c7013402882ea852f1a441078296a8c342341609200a8bf51445ae8d7f0b3e3652a2ec6bf28b7125c26e5459835a06c47d35457a18a407c26290c2a8ab3f6c8b3c1b72181448e8e0905f098a470a830d0612246074c8b35453803600740c55451a8a216a42d18dd8a8a32dec2cd8b8ca89f4a8446154498bde1acc3a89448a89b09dc488c3eb1221512e31d86dea89308ec31249118d6e213e3b389108f871f0c42751d9929616844b1506da3b20b0483654478e4a1a343bcc7670ef1511613f82b4a8870f8c9af5441908220ae472882aa87f00ec02084bea87b2124485543b9cbe38640ce8e9aa8730f741f089d4a86f07b4208543588a6481226fc6bf09bd50ce9518410a8630f749af51d787b20c442f686b30ea208ec8eb83590c762134312886711a950be13b93a2a56b09dc95a429f853e1a2aa16c23505e60b22a15c6bf0dc54c8e35d86de92231de4991891090fb239443e542987c20f5c4eb54278b721e32a12d4231fb206748b15423832a06a47e45421921e2194207535f8ece4d7c3bc541f8a921c62a0cc20f283120a61078828a83b0c4c195541ba7565052a0cc6910bda1cb41d483110c0a232619588c911ca2102a0bc275072e4e8a463c03b007e0c0c13d82b490531cb42f6869105ea09cc1d48605052e231c47c8828a7ff0bd49ff541586220d62a09c67f0dc550464188854a5a34b4437c482d922620b2a07c20f1dc950361288efca7c74f8c030540b85aa0b6c1c8540980c24f8c05454078d7e1b72a02c11912e947d635e87a49f5300ec01f86df0cfe0ad27cfc03d007601047d485ff1f3d475e01f804123ae47e42ff91f4a8071aec31a5257a4ae47942ff9242a8034b3442e53ff84e60b229fec8e51191)) (q (ReplayFast.packedGroup 6 0x55fc09f460f88da11c423b91c1296646fa270c0fd030604fc3fb88028507017402c846d098211c4270847d2382471420d84630a6a15542a69121238e131c82f8283291257bc8b242839d963b2423891c108fa4714236841b08c6152423f91c9263618ac30787190c5218bc02980412be245940498111005e0a0c9cf82e88c1f183c290844aabe311c48e0847d238a11b420d84630a9a471c2aa91210a6a017402c95ef81fa075c09f95e90fea3f6c9e795ed834a0292af5c1830ffe1f42af4c08b01d603323c7d2a1259a1e3aaf3c85f10ba2144950878eabcb1bbc37a95e3a66a578695c8370abbf099411755dd84ce08b2aedc31106554e3e020938eabb3184c22748fd912e23f2672c72b0e5a1c7c67255d789ea13c46ec55d587322c92ac9c39b2b25574e38f87410ebe23ec47993fd2542180cae8c6572669573e96888f0ab9b1f3447955cba7de180a379c6f306e1468e06d80d9234557260b495c7867a0daaae2c089018113a607380dd20b1138e271805909d1570e1718400ab831adc13b884eab7f11f47b555bd82d20d4277dcf5d1df618847b855bb8a2a0472adcc0ef05b64fec97255b780fa01fc1b455b5a5ba569e03b95a6ab6701dc03a836aab63058c1b455af8d2a1c9c3bc55adab5a33dc3978de8ab5b1c843918ce8ab57216c3fe45018a0215aaad4c74926ba4d0447655a780ea0da2ad2c07d06d14cae241932aab471d249ae94912b4322f448b559f8b9e240aacec1fb0421566e153822cab3339cc1948eeeab2f0e541d483ab15bd565616d80ef0619564e1cb8c6eab230ec41cd83ad186d563e1d58410ab1b0c6cac3c38f29ae0e2aaadc27f2b0e556aac5c16b26a1562613f838cab0f1c0c1c7558581e202daac1c1610299560607680d0aaff1fa43fa557d8d8a1a2aabdc08d031555e6049818aaaef03ac05b557583a6417aab9c72f062255c608c832caabb0f6caae556f87220c8c0a7556d84b24e32ab5c3f7050a4d543858390aa4f13c4a93556987160e34385867f0f49559e3eb87ecaacb0c4c1ca8372aac70a141c855618e821e42aafc173071d557609d87532aad556e35483c10f015566085814aaaaf0c441ad555587be09cc1655553831a4592957c17f07aa0e6c95755518e761c62aa7c07502555536362875908c218caaa5c20f0e5a1812aa4c3f311b1551e18888eaaa8b19ac1bc554187ea5502aa1c3a111e1550635b8792aa7f1cd43c0553d84f60adaa9dc27b05d954e613d868aaa6f083c19555358d960fdc3d5553384520d42a98c3ad082154be24a86b9099554b624f868a8f83213437c466d8f8219b2a41c7392905222641c8888a8d351a41c754cb892e1b14a65552b8e721852a94c7590c714b5e35a92d6aa4f04ec2ba8542aa4b057c0a3552386360e3aa90c2290c2d547e11d82c8aa3b4d04a24551b8eb218d2a8cc751047651249d5d3ab06b1545e18d838aa6af1ae49ab551585160e32a89c63b0c694b0639b92c0aa2322f43b042cb817a1ae4165539d862a4e723e7c7cf0a85543e11a8638aa1b1a2415b550b82761d4c9c55509862a0dcaa83c1650299541642186f8aa07098412555018df61c0c3d2867f07114d1e3cc8797268e4c1aa7fc6610f1953f639b8483089153ee39b8448a9f30bd420754f789f614b2a7ac16d06d153ce21c8528a9e305d41b954ef86360d32a76c37d031953262e494c8a9d705840a354a189e25282a74c2290d4a1872a73c3bf0f0d53961cb94e384ea0dd2a70c6cd0d15537e45e8852a9bb0df41fe54db84fe0e22a6cc31b0e31535e1428400a77f4efc27354d5812a034aa69c27f23a15346144828b2671533e04792dca9831d04a6054cd843a0acaa65c46109b153261f1936ea98f1d5436187a2a98b1a541d88778a9874ae43c854c187c61e42a5fc867110952f6925853d228952ee05e908ca97318eca5bc5730eb952d64198778a967106c23154b18ef24e9c1b954af817a42023e7c8970f9d52b63618755090a123431954ab89f614a2a54c1bf22a1031e14380c705d9529e2248528a94b098c12254a3885e21c403054a18aea1502a4fc71f0c05527643f8a829183230447944418d46110430a549b8126032aa4cc7bd11e9525e085949582c6051aa49c33b06c5524638f863d0ebd21fe24a84f5119a234c9a6887f112e166426581d30a89523e3e38823047952360b48128a9170a141c454898126034aa43c1090251521631e93998d1e4e62a41c229069552062228528a8ff1edc3ef414182821fcc3dd547d888a13ec2c287370a5151ee24b93778d464ddaa3cc093019951c624b84d8a8471b2c9be540b8d1a180aa04c6a30e6e111430a53f98d424c929f9c6c926f94fc6353877ea7db1b242e987a2a7c31a9c25d53d38e621a843bf53c5a0d6072481f53b784ca08ca9cdc10b028d4e662168602a7071b243d1536981de03429abc273117d4cae20d8466a6531da49e9531d86464e62984c04b27e54bb60199408a5cf1d9c9f841eb87b607aa299c76d0a654b9602694709cfb17bc9954e359c6a39f2969c16726394b1601d92e48cb7196c96952af8ece4aba952c76925494ad607393c495071d3c9cd49138ee24e0a484c6b72651240e029930892031db496248f98ee6502a47bc1ab284523c63b692b491df011c9f048ed8bde4fe2473c05127d923961358a8291c7) (q (ReplayFast.packedGroup 6 0xcac420884327fa23fc30485130ec15976b3683132cfa214c48b965d161a0f5cb3fd3350cca0dc2b2ed1f5079e2c0cb2e8abcacfb0c4c3b6966d0bda5944b3dc83f117a23ac196850d0ec159e63d99674acef1d6431956758d361dfab39c64b2ce31aec36e566f8d7a4df2b36c743160e1d143a08b01161a1744a63566bab424cd2b34c5d3298d599e1b19216aa0b576c1889504accb09a411956638916113ab30c3110f99597e1888af6aca35944b2f56538f664fc2b28d65116161a843d993252ca62bfab2fcb050e3e2c22b2ec17f2ac9596e2298e7cacb31eb43bf565787a2505ca00d401081d595613a8370aca71c8458456518e3a2c22b27c3dd15ed59363d79324ac9709bc1b456498bda2c12960c6ab25814b0e1f992c2ac8f245cb22c8bd0ebd590e385834aac831114351861d068e14c2b1fc31b25960d2c0b4812aac7b08a435282b2ac771814b1cc75f2c6f231447a5635a5424cd2b19c74d15ed58c6950878cac5f1ca41d08778ac5b111429855218d4a5482280c1a503a657ba0a2c02900460514280557d88ce118c988957cac57043c0868718ac53022c07592dd016257a40659627892e1b348e0400f801e001c26280c108aa589643d87e4ac4700a4a75562181da07e2b0fc23d0f75583e0b2960eac3b03e408f44bf897e19d425b53f581ce4fd4272561b86420a241c751bf88de106408e91bf085d58660b3812aac2f188411f56158d4a185ab09c0e7110a139426095e8a603112c22386a3260108f6410823d057a032ab08c6770d1212eab06c16d01da4e3a054c1a90151582e9e7886b014e10d414685fd0465581e07d8195023958161a0812c8c17122c34e860aac071a6432a55f98e72187241cc87b0ff91f1e3e3883905fd57c62438468aaff1bec384852ca39319bc33e84baa3831aaca9c51bf90e21fc28cdd2cd22cf21742084bb182e20da23eec0890fb9183e08587d28a3719d434482b288bf1aa4100c7350f0d016628d85210e310036236805900ba57c4afc91c5001a468410080ef01e6470c82f8fdb08e211dc04291c1237e106c22f84470a0e148c86094552afe12b405287d50fd6047407b80f90296448222fc46d2bf2471400691a10402470c23f91c908e2470436b80f309764c442a686db0bcd0806b05800d234257c402091c308e211fc8e091c904da4bba006d603001a3f6cafc91c508da080422f860f0a9a2ec407591c308ee46fc20d844728ba4c6a5d8d5f1001a3f6cb06803b2c224bba307c2012bf24714af8846d0b1d117e10095f9238a57c4236858f001a3f6c100960d0c5e18a423695f12bf2471401d854d0aaa118422f860f25de1934225960a8c1f44848e3919b05e603ac8e1905f05de0b0426381e117610806afc91c5238608042c2860e8c17182c2244201abf247148e18477237e00347ed960d0b0a4cacaf8846d0402106c01d86510c964bbc22480eb28b90806afc91c50bb2472a006d60d040200348cc846d22ce46fcb0296018c26112a100c00d2332080401480f72c1a09a48e18477237e184cb03828d04590446088871884030804b0655fd81f20472abfd5f9238a017429a854d0aaa471c89080f903c20a0e08e957f11dd0806afc91c504021484b054201ac060a0cafc91c504021c243158553265614c2100c00d23320a0cafe83252c16014c1348507218200fc04f95f9238a017402c8ec91d96146c309841b28aa1c6409082010fda08b401787d7051a020c05155fd801a466413495f9238a3b247659167237e146c3098719040208ba141d5f9238a0a0c291960a90371844117442b8aa6163a141c00d233257c48d5834126a1084612e8244801b582cb0682910506003486095fd04c6466c0fd95f9238a148caf8805900be11b4095935100560414192844722ca08442518087103610aaafec03d2bf24714af8846d25de02048e0801d08de46fc3ecc5230255003604f811728aa0032215c7d5014d0036b068283052257c421581fb001a466c0288263271e14648df442babfa583414182912be210ac8d5826f0a3246fc3ec938eabff046c00380a28fb3016402f846d009a008482f844b010a17f43ec442b8856580aafed60d05060a44af885072c22003421591c108de46fc9c7804f009a448482f80f9010a57fa006c05d00b2002400695fc88570a0cb0695f100a60a44b08938f237e017421587ed2c0110ae02c805f0fae2074054842b0425584613791aaac1f15540a5560da39211fc8e142838506582e8df916788ee470a141c2912be2016402f846d0506001c004808722ca470c23891c10836581c22584470bfa128c109881b0faa02a48b39609820a04aab03c09f2bf2471402e80590a0e148c8609455023a12b43f687d701510a0e03b8291013e57e48e295f100ba016414185070a464304a2a80a30faa1facb00c121064a0d9c8d54283850611b4b02844a85070a4402c96010946029c3ed888b23860a0c2715601852217f4b00846d088e581620d9603a38211c48e15601813e57e48e2805900be148caff9455001a1f660518213103e1f62affc09f2bf2471402e80590a0e148c86094552bfb028cab3d567023957ee07d819d023957c6af891c52bf311f48e155f7811a02c2afac099031557ce02e805f042a1fbc09055f182e246aa3f7c81f0fdd57be04280c1014a4f3c3ef48038236) (ReplayFast.packedGroup 6 0x1fe409f56eb9cd614f472c56e983363adab73c4c30a723682b72c16103f13a4e33c868109b23a4c74684c30a7236b42c98e76adc7059c9a856e182ae14ec9f5c13f27d615fab4bc5392d2d5b7e082812eadb31eccb6c56dda5f6019cb57569182be5a420c3c18703ed5b6e23887c4ad7317d42fd96b8adb31bfc354877eadaf4b3441d56d5804602c2b69c155027d373602580471d19372e2fa85f71b9a18f46e556d18bee17ec12456cf85521b82b66c5f50bf609a411756cb9eb2145c7ba56c986161b8ab63c5f70bf2153423356c585821f1aa0dc75107b2512411d941a927724e449d8080926f24cc49b8080ad870c2413786dead5f00f4b5756c182d24d42b5fc06110e210d2b5ec91510a20dca709c1ad0362384ab58c19b2d615aee41087baad73099c11756b79ebe3dbc29e8e92ad6b0c0c36f56b384de0d82b58cebb035a06c47398e2d2d5f0414b52c08d267d5a6e3988786aa431ce4a905387890e4e1a3e5c7cb0afd5a5e23e84c308aa52fc27256958cde19dc17656938d4a1852b48c10302515a3e0b285550ac95a363f888a50afd4e1e1319386ad17106c225566d8afe10cc43788a08acb12142c7455d8aba159438c5649901e1fa408d563384c20922aafc10302be052aa88c1fd0455539e39993f0a93b03cc96e4b05845e0d4c134863495f70c84144838895eb18e4a52863295b31aac15c4abd82d64bea476c0f30971233e34e80f109751b9e076949a802359744768b0d157a0f8c4678b010e96171c3c889150f7a5944a628ad9160616842ce801115f62bfc1c986e70ef10046b2888ed161a2af41f188cf16021d2c2e38791122a1ef4a628ad90d3e09fc9a6801109ea168457d8b05075a2bd418d838f02e61664247849509762bf405580ad01965172582d651119e2c044768b0d157a171c2d08afb09ea1d2c2ce8aff07c61e4448a87bd298a2b6434f827f269a004449989370ee63cec3bc8b050cba4eccaaf85988dcf195c3734b05aca21a2c25a86ad088a21143468b04a86305cc584c4f50b312c1e1ee88d92a22245a476c8cf160200443d88af7157a04ecb5285bb1605233e4678afb2c662c0a467d4e715fa1afc3bd8b0b092e233c3468695160a4cb456c48cf8022539c57e94cb160e527458688ed119e245cb4d48eda9ce2bf400886bf092e1364228949d161a532c5838b090e821dec585965111da18f4582932d15b20ec4a1856338ef6168458554e7a93a2c343bd8b0b2c662c1c3a4968f15fe5a44a738917117a5944584875f292218ecb4a5633ad2e58ccb478afeac671d642fb949d161a1dec58580112d2216142b594e7122a1ef4b198737160a5a34a2356338ee61c64296831b06465a4ab18d63111e5539e35a9632a93b00443d8966e80231dec58580112d151b9634d8201877e0802008c6e50e760044585869b29cd0046a4e8b0d0b6a1dcc0088b010dca0c6ca878b07274224543de96512cda531456c827f08024742aa8c63d2c8d543e2fb875912691b9657a8011160252743bd8b09161a1d042da965116160eb42e78b0315fa1ad42d0878d108a2bec48b868d117a1b94582549d80221744580540b8d360efca9f493589f65542008c011157924c64798760908b52d43c646e78d3a0e4c3c689150f7a511c5828445257e0abc25f46e5a55a502218cc38f061e23aa0bec6e70cde1b92008c0112d5e18ec3bd8b0b0a6a594458185a115f61a740be8b0d0bae509c2ce891915fe4ff49c884450852502c582417daca21dec58585a115f61a7400896af0c761d9c29a87730d7a174c57e8af7092a1d4c09d83db293a2c1c2fb87550c96193c5848b050d1a1d7c47d88f32c922114266950f06b90046b57863b0ef62c2c3b385b52ca224d449886570cc6198458184f50b425ac42e98afd15ee1ac43a9813b160e192c5848b050b3a1d7c47d88f511e64ff49a688e9111e180c2cc8317063215142378419085e05f44388010ad6359442da8b030b422bec34e86570c7614d458685d70e960f8c35784970f222c1c25a89190c9610a49fe860316095abeb5786ad0ef62c2c29a87731606168457d869d0dba1b843d88b0d0bae1abc24b8b07097617dc98180f3266e0a2c96e56af8ef62c2cb2887732d5e2bf42e98b03161a1684a138afb0b3a246448a869d15fe4ff43de9391281253142148b0515b22c24346827f0c064c0c31e8b06ad5f1dec585853509822c0c2eb85a10f621af49c28afaac93234431d8a83160e1aec3458271117e192cb244a838bde2a0ab56c161029552762f785b50ba62bf455e845329395aaea4c875cad530c443a987ccad4f1184aa6969d0ae218e43e9826300520912b52d15924aa5a8e0b1814cad4352643b0569f80ea051ab4ec4610eb2159ab4dd64f26b9509e3a59426ad331ef43bc56978ef62c2c27d968aac6758cc3c65695960a502457d85a116055a4e0af8128ad2316f4581568f8ef62c2c2ce8b02ad1b0eb457a873b2d172c0c2ce8afea60717dc981568982fe4452b43c4290c055a169d6891d26694afe39b92bea86350c457b56838f5a1e02b1dc691041e58eab40c3dd266959f6132830cacdb59441de94c515b1597e2ce965d8ef62c2a460c8c10c451dee3d9877b10831a6c3c2477bacf22c243bd966d07261cc4582873515ea1ccc57f86fb2cba2be41e08b0515b2083c34896512cbe)))) (q (q (ReplayFast.packedGroup 6 0x2a0ac1dc10d0fa559ce34c9672aab70f04aad559b84ca566a8d1c0dd234513a607484e8a5af172496b48ef82a623ba473c25f11cd237e35e88de8263059c09848d7807a235a57cc01115f160660759818b0731ecc177575581165d52c1bc1672c115a2e241968aaddf03acb7754e98e7253a2c1ac6a7253d52ce24194b2a637120c98d5313807e4c4ab42c3e92d0a4c9ac19c27507d20dc2c18c75515e960be0e381cb20fd5fe618f97f8a83b1c8ca0e582da38212c415a568d82b65a32a00c3d3280223c2a9ec3032a7960ae96683708883194c220582983de1042c13c3c32a7d6096bcb8632b04706b4208582187ae05ecb4283748997195c32f95e2859f02f435c83f50b921e5448c883110fa0b3c33584ca831f09ac0c7581f91d2211c1ac434582d24d441a28108af97111cbe5844a8f7711f407487ba8c371cdc30d581d8d4e1e1abf9c3952fe55eb624597acb037147c2938718b033022caf486cd0195605ea3c86cd2935605602381570f9154ae115952b0459604e03f80790d820c32c08c6bf0dc2603e33a84dcabb3122caec55bb81f6056c0d095bab01b131c272580b8d3e1b82c04c12b26a2008cbbb822325b9601e07997e0b00b2374272580385c21a2ac00c1c12e555ffe337867f05655ff604d80990d155fee04d84a0a6a74d4c12457f9863a00babfbc02d045908460fe8210afeb1afc24b869d0d155fce18988f12dae0cb2a7ed57f0a5a14aca7e856ca9b31dcca6c57f1875a511ca4c9490acaf0e5cb2b57ef8d3a125ca2e8db785aa304e07792e497ff36dc6098bff0b6e30726dbd7ef1b6e16fc6f857ef8b8a16ec6e057ed82ce07e2bf5c52b0a521cec97d42ef8d364c92173c2ef0cfe0b9ab4dc6a12d354b0e2e392c2896f12dc25d86a32d155fa62fc85f508955f96bf281e8afcf03b4a3c52c3aa924b0cbf2c80912355f8e07897e1811a4b72befd007036e43a2beec69d04da4e3c25a57db8e3a211273ec4530c7a39f2becc4770832130cbc255fd82a657f2bebd2f329655f56095950f02515de6bba84c32ef116069c688a10b015f4e26f932b2f2e4c4436284dcafa3111cbcb841d09b15f3e34c8616aedf118cbb784668223044c08857cd895a06dc04297cca57f1a8c95f57cd81ae0292be5c6a30c2d5f2620c978eaf8f130cbc745cb8b26172abe2c07b00ee07e20c3c18701495f0e2428080af83066c0fb576581125d92280c4ad0a015efe0ec9764af7b1354af457bb90f60182bdcd38d102607da15dc1712d650ac6158867705755ede39d852caf6b14d42c7483990721162bd9c16f2ea55ec61928362af5f14f42bf57ad8c261952bd5c6990c295d4622c975108655926b2481f6af530674bc857a78916112abd2c48708cd5e8e0b897a1891a163abcfc0f101615e7629a814caf3703c496e57998056105c0a5853508a95e5e20d8483088d5e5607184ab01495e4e25680a4af23021c0525779910a220c43393cf2ef25e3e2388454a7ab05540df93d5027d5e3604280d701815e2e2428462af1303e4b975787811603ac05857858a7e1152bc1c1052af55dee9e7886b2ef55e062728885110221b49ec842f00160302bbfc103029526b64d689ab01015df636487a8aef712bc0d8842f2ef3002c05252c5811a4b12bbbc015003a0202084c10902550d0e1a183330e315dd623884c309c957fe9e795feaee712bc052577184de1952096c12d066a0d1438c576f8d8a18d2bb6c33d2919581e0ac9606aed70cf497b5769811e024434557678aa25d62b00c48b2c01544612e9510aecb1314060576383a60b0405f576183a65712b8ac0352e295d7e01a815b08fa5c523ecc1050fb15d7604284ab014d5b2634f96c8aeb71ccc3c1575982ca5562babcac7159a16f456b575581d64b72ba9c03b01e20202ba8c86b10e95d3e36487aaae9b137c24b84d923921b34b8748f1872a0f4c47853f38e3a1de22eac5d527e55d263a683dd27764cd222fc3c308bd107e20f844ca8bf517cba4974b0b56169c5aa574bae922dcc2d68d76ae9316942ce85a116a10b5616a82df0d1546fe07d81a10a3246faba3c53d027d5d1614880a6ae8706b428a93d783ee4f5c2bf57418c220d4ab9fc02d045d04f60aa80fd037e4f5409e573d81f60684b9dc15b0a2a5a36b46811cae731354231573784a207ec10a573584de099c30b573389aa51e2141c15301f2075c0d08282ae6301d403c858eae5f06b498bc1f7262e0472b96c48309aa52cab95c089017d23de47b8f9103323e6ab94c7350e6208bab93c2b3057203cc05857258a7a3a52462c8c5119902a606f80a8ae4709ac4705721880e3c52b8fc0ab267d5c76049933ead4b5be4b52571b9dc23c441948e62ae33036472756fd82a603e409e540dadfa3d5c23b8f6a9dbf3b7ca068eeeab3b0ca4ace571782ba05647375715a71a5c4e3f6811cae2303acb87c08b01955c3678881af1c415c2e01f803b05715c2606f9707810e028ab82cf1108163bfab81c15f020604aab80c5f70bea09bcad28654ab7b0d8cade83689dbf096412a8edeadff00e401b8ee6adfb11fc23d8f50a79307ec9e455a1ab424d72b7dc0df01ce38a2affc7e92bfd2d665ac863d16ad373e0b483689b97372c6e756f98036019405856f786825ae2b7ac1692de709ac1b456f1808a3902b77c08b019d5b1e24296c6addb) (q (ReplayFast.packedGroup 6 0xc549d1827910a64fcc45e865b0a121d82c9cc6b9117d64de02880530c7115f634482b484f3243c4328905259a242c45e88490e8e0c54c8c93a3312610443b0835b04f215f40df84e0b26b0f6cc9559338eae1744a9a592f8e8e64bac98c0e50f8d64be188967ab25b16742d58b8ab2570eccc14592983fa091ac93d89318195aee2d38d3e862f0d6c1ae831700925aec11f53dba7b607da0c3c08701be065c0c3564981f60564b245925910a21b4218592382fe62e2c90c3d304ee0dd2220c7390881647e3488602b23b4d2c25a591ba82e537cc1e591987a25422c8bc39507a263f4207591583ea1f1ac89c66b06e9624e3909892b2071c84c81541d872a5072c88c0230255643e36684d8b21b20ac14c590b8cce23aaaeac3952ba964260bd8c1cb20f18ecc1e590589e635829d2c235274a103aa89c2352a25640e2f7874330f9081e18e8206b2031b0c3aa8634b1ff1b24a2d43798eda22ac45788eb275a19a41bc58fd8e8e0e54189876d10c2217cb3d88510cd24e8ab3dc7212cf563ee244844690ff114c43f8a82b1db167c69558cd87322e32c65d8cd31955d3e2e9974e840f09f410358a38cea1a2415c582d84f6628c355827b0bea53a4114982cb14717d435294e9314663b2c01c49730061372c7cc1ef23365422c7bc4bf090612dac7ac03f00760ac2c79c17502fe2e32c75d5f931d6185ac78c399072e2bc2c77c4890bc563b6a74952131d7122c22358e9892e12eaa99c7392a65551e3a39546b1cf073c8d558e58eb2500ac71d5b325e163861ef81ef0825637e05086970531637603d80750619636e6cf859b1c1563668d2915f03ae446ac6bc697117d6356135830cb1a71ec43d9988ab1a3417488f81e12375633e25684ec883b107425058cd8a2a146491f588f8e5e04641d5988eb19363248a481cf206563260e581c7210960bec1798c8b197436428990dcb19346c488e81e120b560bec179143039e40c2c63d1612362075c88e58c5a13643240f0901eb1873f8c7c081e11f5d63060b49608b17f0eac5e158bd84fe0c6c1de838ea9a70ef4a6958bb837e44f2c5cc4f30b7e62de24a8598b16b4bc403b94f4b1670ebc5d458b1850a0e32c57c0772b6162b66128bd504762eeac55c4b109661a2aab1c3f72ac562a61e0827f0d520e3c3818786b14f5da4058520da456483420591aab14b5c9c04682b8b147107434558a181e602dac4dc66f0cfa12d2a2ac42909693106c4d83af07563102855d0ab035a5152c4fc221005d4d260139348b13b1074223589b964a0ea4579589991161392c4bc079312b01f40fc5455a15606848af4f9da8aa06b40d88f9ca15742ac0cd90bab1271d142ba8760b12318ec1048616b11f07bc1968411107a217ac46cb250b3e33c2c45d88b17412306460875eb117167c705525181ea07e2923d251228214fc923588981224b72c43c09b011a12ea282c4250a0937e67048dc50b6e37e2c42c7d30ae1620e01380ccb1030c84b2a8390b0ff61fc1ec83db177561fe5ea83df19215de62569778af9700acbe5587d8ed613cc474587b86d20d3a483c3e30b8e241ac3cc69d0d7e125ca2e84d92eaa61deb4584b8b0eb0f8c2e08790b0e7125c34e945d2eaa12eac38c3e30b821e4ac37c08d016958fe18d963f020a4b2caee834cac7f0c6cb1f822d00f6099c095834cb0db026c0c5586b8d3e1b8ac34c277062a08ec425c359059220c4425542d8d761b84a169402ac871becb2154cd84fa5332c33c3e907da2f2ac32c28523a1618e84096a3207d0256a4480d3012a0e3a0afd6a3029a057c1a6466d8d720bd4139866ca8471744a1158618e9a4a8496693350cca4e8ac2fc68d0e4a1812c2ec69105ea0a640cb8412b0b724744328917109210440aa835aaba31d0438e885f10ba1ef495095d10ef10d2601f8071007a01bc1b48348b0b356f41a54207843a081ac2bd8550412181431d980a8cdb125433682cab0ab1a7cc29c27f05656146b2a961aadaf0e54107839d2dae5072c27c3a905ea09cc14b584d87560ea4572584b873609dca2393a72745512631e9448b0930e6c3bc8905259a0f5c3a693a30cca52d2c23c6c104f60c0c34f82e906a60acac15c9050cca60aac22c27b0d3e1a2ac21c5c102fe1e4c3c886650cc61bc42995841890e118ac1fc77910665522bf2c6b70b9202f4bf28794abbf1aac56c95df056d5956012802903153fa605083b51fd152d6a5a9334aa8758bc9d39542a9e30c4c1cf94f0873b0c4c1ce9654b07b1d1c3af582187326082a34c77328d14ca62f79328a63b1c5c98e54fd89f653f298bc159262d5d0e0ae9742af130554bc4577981c65de2bebc4832fad04b60b4812c960f1d04583572f82b25cbab1dc72d2c7521fe2df887e83d717140f55175809a45d2b42c74d2d0950061ca9400b01b11f4c0653d581fa4f52bdfc0dd2f7d5f6e3a097da8a030374280577b81be5deabb1c0892ec5003e06e800e828b01bc0a2552582065492b20c7392c81579633095e4aa4f1d4ca935833862a60cac18c6c330615d9606e9764ae8b0384ba2574782ae5d1abaec0dd2eb95676128959cad4b00ecb5256c38d3e5b0aaf7c0d72bdd5836137960cac2f0954b0b565f8b3e597a215c48d085552463a19490af5b09a4bd6481b84d2206a3ecc16b0fb15c260cb9708ac0b05a4b024a838d62) (ReplayFast.packedGroup 6 0x9ecc8ac3fd05d1512e1f4839330c2217420883150e8e667c424835b137215ec6d29833275a2474ab081cb181136963a3871d33513216be0883784a6204c41b82fe98b713eca254a9d82f654224dcd83907260fa44dc98611b4e2174179840e937336944dc87230af60e4c1f4874718b61ad499a891510a2542454e83c315ca05ec6314a9d8e8e15ec4dc87230d360e4c18a94c3190a2a7436087b319bb0c0c3714c5b98b60f0c66e4da5872615ec4dc871f2cae0bcc13a96850d6a1abc3569839322a36946d3c69b0f6650aa6d2cda70c963692c8ac69b2d7b1ecc36f44f98afe1f2c44d800509f1512e2c2969c937360e44dc4c33ada60394c9d48239046207c11f9491042526e66198393137260cc966885d04ea5a14356869b07d20c543a3999f137b22f4ca949b987260fa418a8747333e22f442494c30af6512c1e18ae5137226f4c309967307a0d6c1ac885d090209540ab840f322a1042a25c69b0af60e4c1b18c3b0f66512a619c3930e8e0fa418a86f9333e22f4424883f298615ecc1e832d06561d841ad835904aa03e40a984810a6e07ec2bf968d1146226c41187f3047e04fc35796bc953b3374d058c3a8af70e4c1f48747062a0db43908c3330c21be4ccf99ef1186217447988490822103ccb3983d06b60554072857b0a1618ec1e48a0b862a1d1c1f4999f10920d6c023835904a6132ca619a05051a1f1c01b8a0b0c12548454e4c33b41a0f0c1c9869b0e420fa43a383150f66618437c94c310ba23cc279840f307a0bcc31d86df0d5a1b04b428275186568361b1869b0e420e4c3d99a0d28970fa43c4836d30c248f447983fb307a1b04181944ab41b0db41e25a0b84ea1ad4b42552988c254a2d04c3e92a1260cc0bd8c74b40f1ad42de8794b3c32c54cf08b1ab40b1d1ccd4c31507d266a2d01c27b05d5680633a867d0dbd67febc382ea8c6f1aec31b59fd8ae617a2b1ec27105e658f2cdcc759337167b61f499ed073a2c8ace2c3f33389438e86081b321c567ee2e794cab3f316745a1443b8d464d2c017843b096967de13f830cb13f1a6439c989ea47f15d491f5677899652d2af1c4972bc552163639676a8931aec3ac864b0c652316a2488c5290967ae34f86de920316ec48059c5b3d6171c44999c4b3eb20fc1954437886e12d2cf9c3f1334d67c64798762b3df0fa418a87410eda667caf2992eb3db0e8cc1957ff84ea5a12b61c2672ffe5b0acf0c3e9062a16f4cf059eb8b8e549a30ac69b0e621852cf4d62b029d679ebc382b4b3cb598449859e3846a607ac6bcf212cc112463b682750922635acf0c4f30d6a1e5448a998133bf0e4c3c254858e425212ceec5c11201676e131824a92030f9c18a876d09e605fcced85990cd6199c9688900b3b70f9c18a817f06f16766046979eb3af0fd499a55e38d7e6574b4584b4a9870fac35b82772bc54b1e1f692c70b8e530acead7fd03115af60ba83ed2d7a4cd2c85d90b0b3164e624a9938b3a719fc15b59d18d3e0ad2ce7c43b084d59fe95092cd2cfd673635a85c90f1952e6aa694b92d39672e34f82b692230e9413a8695122156be1d295aeb39363ac04059c781da0332ce2c91711b1670e0ba9920b383628437159bf8eae1c62b2cc69b2cb166f635a9998b3431d04cd0589fb1d6627aa8fc27305ea547acddc695309153e69b594f8b3730d6c099856ab36f11843ac86c515e944d61f099a6a0e3468489a81c720e1555617a95548c2b1aec30a59b58eb251a2cd9c7350f056096325954c8c2b192cc128614b3631a6c3c35663acc61b72cd7c26b29e966b645e886532a566ae35f86e0b31313cc3a087690e4261f4c0f88f5046a6624c1e46f98ed21be2cd4c4cb3091663e278998eb1f30e641e8817531f1663ecc799818eda2144cc059a78d6e4cd2caed95d32f566960f797e4b3470ecc0f791bcb3430ea4952567b87ae1d043b48313072a5794b3d999f90a6667a37cd5e50df223ac9d6999f922e59faaf2c6692bc966761d792a4b3371b049bc59998d2a0ec4a5a40a7810a035c05358458d826112ccbc25f06196656bf79474b32715d486e59918ee21b2c9bc598f91ea624acc6c5172485662eb3d890ab31318eca0159878e6a1dfacc2d267210e07848a5598387061a2acc0d95111d165fe32586e0b2fb0f6cca9597b8d3a63a2a7cc3b129f165e624b84b8b2ef05d48b1597590ca1042a6fd4df323165ce0da8fc2a9bf537ccb35971b2ce5984479596f87ee522ab30c7472cc157363b683150e8e5734cb3596d8d8618caa9cc6a92db254e2cb5c489089d63ae020803f0c39627ec4f98eab2d31d5c2b359678e8e1d82b24c1952c91643634a94c505ea09ccc86890cb2cb1d742898602a5931a6437092c90c2d634e3d8993f31a5658e421890ea9f30f64a7c59618d821002cadc4970d7e1a7426c945d2d16656c25c595f875a0ecc592595daeaa136acadc0ab015a032acacc7eb1109637e13982f531bd655ebb480b4b2ab096cbdc5953b07a103c31d82f30dc14b561cd876707a20c543a9865b25aa1de2ca8c6690dea0dc2ca7c17f02ea2e3aca6c3d91451652e1c8838d06360f32ca4c5ff0861651e1ef8cbcb28b0f6c696594382322842ca0c47f09c964fe2ce85ab171d64f69d394c4b2770bfc41b87f884f316ac1cd8727327609e432f93f2b27716ac1cd87270e8e))) (q (ReplayFast.packedGroup 6 0x13cc2cf83d10e421d1c18a876d087a6604423885f11ea0d6c208840f32ce07b4072857327aa0de41b988530bca23ac2da86670b3115eec698395072e15ea302c39907362e822bdcaf3274a2c92221cc77274a33c221ec721331d0fa65bf98f9181903fe3a3831507d215ec07f93350cc210f4302872118761a6c3d994070f0218ec39a983d06c623d491a987d088530ee302843d07d21d1c07f93350d6a15ec34d87b30f021cd41b1967b246a0e6458a4c3386060baa302c43d0af6181434d87b30f021cd41b18c852469208e24093ea8c0b60e421ec43d10461c841f4874701fe4cd435a86ad0cc24d749d783150eda30ec3028c3309e616e437c981f072e564c11a952918f9181618a83e901fe4ebc9ae8747266a198441199f30e421ab432b857b1b4a181465d85b933121d6465a46058d3e1c843a3827b06060accc05997f041218ecc1e88fb11ea4ff4c3e86051bfd369670199dd184930ee6df93b91b861d64cc44c3381fe4ebc1f48747062a31d4a0b839710a64b34424885d06b610440e58c1a953b12043e54823887a03fc9d787470d1e684ccdc468f9bb217046044179ac6e1a3a080c303301503fe2bd83e90e8e0c5448b8915109222f442880ff0202505c1ac8235104605e4b4d8a9c82f3245c42483e9062a1d1c1ac88bd10461c84c1e825531260d6c48a8851282e247443298f90732530ca84840f082205e46194a9d8e4260f431d98930e8e2bac57385ed0c7a6394c3e8b88904703fc2bd99b1122a2144a0b810101fe1c6c3998735153a208c61d4a9d922e21241f483150e8e0d641ad891510a2505c08080ff06be247443288bd107e1c6c3998735307a659c61d848104aa055c54e49c98d361ecc3c2410181fe15ec35481010e361e1a080c0ff08be1d1c48b8101117a60f431d967b01fe1aa42bd83630f66501c91a839933c1040607f86a902021eccc134101922e22f4cb3983d09020c543a383e910920d6c4e4891d10ca24544288c852a12104437c8101037e14dc9f54c8587320e5458b4823922e22f442483e90e8e0c544114a9d872a559420784110df20cb408080e52e29282e1ca832a939303fc354857b253d13e6354929e88870e641ca8b1a81ff03fc21ec39b1b4903fe18a874707d2245c424835f123a219448a8851117a505c1ac80ff087a63c44e48c672986103cc2d84110e42094c072983d32ce12043e3443d81fe10f4221871f0e42377a221c917117a21241f483150e8e0d6411a80ff087a110c48e88650732104420780e504a60d6c48a88512a1203f4c2d95e50c523214192835f12324ff43b6983d32ce23ac31d84810a6e13e42858a0a88872e4c5bd871f2922624cc1e8b99170618ecc72443d81fe321448b88bd0af65484b1e863b073260f43908b7a81ff2454428941701fe63c4d048af081ff245c42483e9062a1d1c1ac8235122a214407f843d0c522e4c38f84428c530e6454e4443917a60f431d8747062a1db45c985ed292223acd0c84f5170510f618a874707d2245c424835b0266321445e857b2a4258f431d83990eca15cc21e8b830a7a56a43258b98887b4b044bb94e90082548431d8443087a1a9411485f50e7613eca7e94832c861c44bfc93290ada0a045cc86292ed20ae2a7ed5a72e6a4c54a7e40ff81fe1c7c6ff8c850af66334b1ec91d10ca245442883e9264e58f420740ff922e21241f483150e8e0d6411a8c850a0e0d6c45e876d307a659c31d84812a4237fc2f6949111d603fc29b9a2534462e0ad12c5353432688ec7c93eab3db09f41224c85923a219448a8851122e21241f48747062a67b41ad83593442530ca84840f30b610440df80e5190968861cc83951645208ec1e835b06b209544115a1f88361122aa2c851269a5512b49c7372d2537466e8813b18115ad634f86c12d69687636086de89c3074c2705a1b8d7e136ad0cd8e5173165fe35d997ead0f1b8425a863b2d0d685e39b9409088a18eca5b8528aa5b1afca9653eb82ae4faa1afc049008e0d7ac30c73b0a5214b421f98609047245c45e8761122a214441f839f29e2530c19586f9065a208c29b87fb11dd685629685310b161122aa2d5450b31684e1f493af26ba681c2da85b90b8230445fe8c5b18496846391983cb41f06ec0d98fdab41b22f4ccf5a0b983604ec6f75861824e0202347c71f0d1e1812c21c5850b9e1782c19c63b280d4e963549826937309ec159482383f6208a2bdc39307d20c543a3999f10923694a6189b90f120db42bd983307fa66e4a3b8ba917766184366827b06b221749d25477a8ee4ae4c2159b9983663e45c6583393720db414683c8906f171c6f7457b87260fa418a8747333e21246d2857b137260cccdc891510a25424d0598f307260fa448e8865062a1d1cccf88492986616c1ac840f0822039441b5a0b872626e42bd8da507d20c543a3999f109266e448a88512a1205ec0ba8c1ab3730fa43a38315266a4ebc9ae86b50b6a4ee4cdc8dc2b0670e4c1f483150e8e667c4248da50af626e413a98332d0a4eb435786b5123a370c9d785b5277266e627d8585337120de41b81f6b40b09ec360830305d167be9d6891d10ae1efc27a85b90f2a198c2cc593b8ad61d6498d544b8d820baa2bdc9b90af60e4c3a383152986369465783e9333e21243c4836d0d8261841ac885d046a103c179944b18ce) (q (ReplayFast.packedGroup 6 0xc5409d87530f9d21fe3a7887eb25f1d34cd454f9a9f25312c90c39b32424e9c9f94ddf8e761ce4c978dd3325e377c39c873b0b4a2dd2a5cc71b0e0252e2b53c6c52d4d540636b868a867f540419f923cb2931a74c06593daba21042c97cddf0b3a16ac39c8b86a57344d495c99209bff1ad42de878c9bbf1cd439c8b930e76377c2cf8dfeb23b167c5ce591bb07a346ac8bcb4304f22cc2c85c48508cd64161f194332ac1358e84b81c722b1356e391875e968f1d043c642d19ab62d1c1688d62968f60e45a38d5a9a9f0c4439788e8968f353c2cf8b46b2074a8489a56818e9a5a02168c5a5168d080e12f820305a20912c7ec4dd093a5e92c6bc3e316994f2612893c8b1230aa4c03588d81de304c35f80d0b0531224020804d01de063ab84d22521a6145c90e55d58e4620fc45e95db3122684227cc3c109f155c61ed9828a9c3059c97d54df86460e42a0cc4092479210e31d8f248d432c94350884319f13c9634e86e09087169467846a18a1260e467446179fae06dc85e4509b11a5754a6f83930e420d8c0fa83110c2e18ec35083c10a125384aed8af30412083c9988b948a130c4439087471076210c47f996731a63c9479085090f991a8618887210e8e2d34ab8883b31a63c9479099050f99185e3908393307a23d441e95db04120c44a7081f5169a0f045799419172a1a8439886170c962e6cc818b8eabab575467c85ab16495756aea831131a61c841b1876b09e616745d094e131ae20eaaead93f1c15537ea6f98d306c648d4aea83ad2c830eac5d055d5a9be657c67c54e1875655c2a6fd8d31081520618d8773050a0e3c9f1d7fd03154ade0118075025129ce369976891930ed44644a6f850a4c0a4bed9f5121525e635f9384906b0a14a7047658d3660d495f84452c82088427f991c8c531b0413d830314e5188e9f1970886bf1b0413d830333fe0ada0fac3d101fe0db41af83632baa188c1e3922b07f607d4391871d19f107d607f862903ea537c7054629857a0f4407f83150e8e25e45d0897d304e607cc498303108e217c47a920b06b60d64208983d01ca094c17f8481302a20d2311d83914dd0d7e53780ff0e7660e41af8623323603fc302897d03ea382a311c0ff0c0a0f4418a874731fa1bac38f871d1c1a2e8464186990c5205ec13a885510a6215c41588d1109222f43df835b256e18ec32587651c1e188ca408dfa8c4714ec29e85990cc6188a95bc6172812082495b8d9ea9035204c8558fd81fe1814a6f897d95e6624c5d0435f81fe29bcc1c860512fa645c705871d03eb63e41e8831504f21d1cc13981f108e217c47a835f06b60d64208840f307a055412981f5090263f4c11497d851a03fc30283d1062a1d1c4bc897d17421c74c13981f108e217c47a835b06b21044207983d02aa094c072863b09021f1ca90984b1729646e38e8e0ab22f03fca6f871f0e3a3834960990b8b46367aa6fd8f907a20c5413c876d0e8e18a40bd885310ae4b34a6f8849117a1efc42e835f06b60d64c1e841102aa120412a81f5304613d429d990ab0474fac00187caab5b0e641cb8af294e7679c1754a6f84f203fc5be8a6f1bd663c467495ad1bb60e641e883150c52214c966883f10ba608c1964a6f873203fc13c8a7314de0f4418a87470e3a607cc13884710be23d41ad83590822103cc1e815504a607d424087cb31fb14dc96a58f18e6a59e2c75c69d0dc5637e29584fd0891633607c9714b03f0e6cc0f5893b27a505ac40c493117d616e27a92d4b05b4cc4a888634b04f1c74cb388f5303f21443de93a30cbe1de2a3bc3ed28ed5b0e18496c2886f126421b580d8ee6666abeec3af31bd5efe23d9948aec70a24c405735873663c2b2bc0dd3019591e04497beac7b036cbb1400f88e2003a0a2c0670289316e2e78c5aac6f1a64cbf561f8d3a65e2a9cc76f2a714e663959398ac1b0134b0655d78092587a9a3c773268d55463929550aa971c7cb2341798c7a05e4a4848c98d22552c10788c8ab9b192ca0455938d2218f4aa59637292155960ac9714a90313ec2c29480918b2fc460f8c25118a2eeaa2cd459219206dc7f155298d820c0cc16537d8ba24df2a84c75532d953f625d84bf23921264bd3938486ef22ac45788eb275a19a41bb54ad8912163a9d7c69d0dba5f7437152f9a5f2166c2d48b1aa5f333542cf8b12a53f1964b1750f59bde167c5c14f738f464be43d34da58d7a4e1266ec2d7332d138635098ea8887192c30c443d8a2643d21f4c08909c10de63d883e886e7173c2f1427999ba0dcc18a874707a210f422180ff31a60fa41bc82791bdd33766d2839b0732110c07f98d307d20de43908507062a13cc5c198930aea23d4ae699031e423dcc66e8b989b4b0e5c1cd8395088603fcc6983e906f21c842838cef18ea37bcaeb85752b9a17b47908f731bfe5e8ca904cdd82e252b42c74c858d3e33721f4c5d12cdd0de66428373062a1d1c1e8843d08861eb41bc966f07d1321622187ad10071a6ccef457b81f2200a221c4430af60dcc1e880ff04f2382a221c69b0af60dcc07f98d30e423214179844305ea646c65e863b3439110e2bd837301fe634c1e8876d08860c94c7e836308223c84c978853171e066ca844c858af60dcc07f98d32cae645c221457b81fe18141cc857a987709dc1b843798ba20fa21b9c0ff31a6) (ReplayFast.packedGroup 6 0x64743a087891bbe1cd438d88c5179e306c1ee80ff0d1a2f7c6548bb7050a330c5d3869f1b8652d41d98acc9b871cd460d86630dfa1abc35a8c1717f24c0c2d38bea9987377c39a8c1b0d1a647433182030b6a1d0438d83b1298a66649af890b0d6a305c45e8bf91086649a654cbcf057a53e420094d3174d231633182030b6a1e24c8e87390e6a1cec38086fb0b7a16e465482bd0802330c07f859d17fa30445f196a729a661e44624ca98cc61cd46548cc38b3a2f52654d91d040616e42de85b51bbe1cd438d8ca917fa30445dd8843184a32b631e8c9498cf1a3415e85b50e8217246338919122e4ff445e85a732ca18f46dd944f1b21304e10185b5323a1d046ef87350e361c0437d8c1b1c06171c1fa8c670c7a304c6f74ca98b3a198a650c59d0b562dfa64ac3dd2b4260f263ec3dd3379319e35b99d6982756a422889170ace22f4a5b48438d9a1c0437d969d08c255342c385890c724c9c13197770192137a347c68f180616e4600468f8b82171c6e44663ae96080c39a873b0d1e080c2da991d0e82377c39d871b0d1a210c1cd83d70cc652d435a8b0717ea17046d14b078e721cec37f86fd2c4e61e2421c2030e761bfc4218c13160e1ad434e8c7d0b8235346338da298fb1a745ed8bf518cf125cc064c138e760f8c1ee8bca9087080c2da87390e761bfc4218b0707c60f845d948438d6a1adc4218ca0960f377c3468203323a1d0439d871b160e52d41d987892eae17045b94b07892e377c346991d040616d43a087390e761c6c37f86fd266a24649fe869d30f25fd435f98e905425a1a421c6ad0d6e64e464a46638b6a0e6c1eb944d296a4d7c65586b5195a16e465094cb195119762d38d048c671d041cd98568c0f1a449ab42038e6a4e84101873b28a1080e39a873b28be181c101859f27421cd432e8633166d19769d0873515a918ce319991d0c0e167c27993a10e821e246ef87350e360fccaa499c51232245c48a93fd106222f49a68b070c7618f432e88430d3a1cd437f86fb0cd6123c3318495301a100463394d3285a31f232ecddf323a1c6c39a87410c0e4e84319954912324ff448b88bd122a4d34583863d0c7620c4ce283f30d3a1bfc37d865d0cd6123c3318495301a12d4633942d1826370a633cca7196a67ec661465db23a181c9d086332a921c6c39a8ddf0e82245c45e8915269a13cc2f687890b3e197448e886507e61a7438183650b3205ccac3965f07261b04ca94b078b3e13cccb2865d8cba1a44421c59902e662f457846338c0e167c9d08c670e6a2d2a101d3a118ce1cd46af93a10e6a210c6ca8ddf0d220a349d0991d0c0e1d0439c87350e761c6c37f86fd0df61a746958c1b2a92246448b93fd117a659431d863d1c061aeca018f250c66080cb45868b097e126ca4e4843a74264743038ddf0e6a1c6c3c48d2b1b2a31d41ee8b0729a6144c20095d30d820c0c42153a198ce647430387411bbe1c6c346859d2742169c2d5999b1232245c48a93fd117a1ef4cb29447298a18ec1c98b31160e144c3048209168664b46ef871b0df62e24c288ae92806534c98c9454b25b64b4570599b8f22663e1f183dd1581646e1f1986787ba2f3a9d0c68d0e8218f49d08919122e4ff445e9964a6530fd41f88ac0859f1aecc728633046a0b3a633d91d0e82377c633932930af511c48292a107ae1e42994cc67323a03fc39a8bd528ee34aa6f1c0ff166d33ee07f8bd498cf0e6cc8e80ff0e6a0e6459b46078e76377cc8e874118ce181c6f183a701fe1cec596460798ce181c39d8bdb19f60ecc59f4cfb9bbe1a3439d871b307e33ea6f1d447120a4a84c33879098cf1cd439d991d0c0e3544484c0ff1a35181e39d873526522424604974b323a1d04a6983cf0f22245c45e891927fa1a7cc5e8173077a09fc39d87351bbe1c6c37f86fd2fea2dec6d48c6730aa082430392ad0dc1181e33e86bb096a378c214863d0c0d5156c2a82090d3e615c33e94550c11319e18199a5195d242639d873526523024cc7891d10ca319c6f186bb12120e4c5bd95711a35319ec8e87350e76663c48b88bd1bbe1c6c31e991a92131cec39a932918ce66c40b98c09323a663c48a934d122e22f442483e30e821c6c38186fb121232bca458d1b307a18eca01823504864c641ac8f250dee666c2cc8dd8921364743a0871b0df6242411a92ad280566c63c487032b0d666e6bf84931bb1621617998eaae971cd439d945ea6531cec9948ac90b4a300a994cddf0d1a1e2439d871b0dfe1bf4cc78919122e24549fe88bd269a1ef4a23839307c65d2cc2894c507662b945b9895512b2534cc5e827f0d5605cc9a497f5310e00bc5b0810b092a166427a8b7126522ddc35d988530ad4ca6c8e87411bbe1c6c38086fb0c7a1d742b99328b31f5304c8e598987662d42167c451059d66061ee88d8b2f3532460c595b831a57dc13f82b6b25b09fcc965939a6b261e2379c7930f221994379592d8d3e62f41de98a4b23f09dcc9c591db23a1cecc969978a89f656cc3c49018ea62402609c4970d7e1a746ef87390e761c6c37f86fd08525a2c26d8c130dc218ecaa0944f323d65fe2de936eb10b0c0c20053278e021becc428566a5a31da418a92d1264d6476c8e87351c0d65b64199446b23b1cd439d996d0e6a1674c8e596db2da379acbccdd732db16945bc47cf8eda))))) (q (q (q (ReplayFast.packedGroup 6 0x23d4479934d111e150422884b9091e12642cc97a70b3e05cc25f80f30cc60c349aa82d70c72310c69984531a29198e10181eb0e6a62f45b68b4b32462b5225cc6bd270a63ac136869d0df647d437f86fd0d1612e416997a7091600b457a865484071f3c0f5884304061cd437d8cad0cc636fa656c1eb0f9e210c37d85ab1a1a4fb45b247cfb23a07ac19f85750e8a210c38d87cf117a1d7431d974b11ff1ec46d247cf8e36377c0f5833f0f9e1a3448585ab0ef20e4c65684c10a6a210c101870331a60e6c47f996f012a2be44318b3091ff1f3c38d81eb1bbe1a3448588ff0ef132b60f587cf0b562b32626c27917a91f3e42186bd0e36377cc8e81eb067e15d426084f10bda1cd437d8aff1836171469587cf1abe0fdc39a987f03d60cfc278991d0e8a15d429a8ddf0e361bec60d8dbf197634acd0595270d7222644478e7d109a23cc701835d2a261d8a621c7450aea09e45f18d432a164e14447863b33e123fe2d5839b16850cfe4218379067d1e2e13f83bd25c50cfe0f58ca11a1a1cd4c8e81eb189a348c62182bd1086377c39c873b0df60f6419f86bd182223fc31d863d1bea5424a01968b042232b4583825f263200a40a78d4531ba0c343c596f301ea352e8409145038e46ca6a2c8430d7a1a7c36e4cad85e60bd436f869f18dd23fe39a8843323a07ac6918c4307b2304438d8ddf0d7a60f447d88ff27fa21949cc8d8b310a10540f78b829887210c1bc86fb0e6a647442181eb1a1a32b42ce8c429a1b07ac10198d299672f7c13c8bce989b31346914cad996a348c9aa8c4d84f2355a621ccb31a3e4d5413c8d54982701249e44aff8f6247d2471c39b304d229e31e8a8283d707ac39d88a71a9a229cc8e8c131bbe1a34421873b07364fcc485884918060de41ea8dc90e8a345c18a813b06b5229e38d8c131bbe1a34471991d0e76210c0f58aff18860e6c9f98905114e313448588490ece17b45e583790e8e0f4418a982718020d6c29b87cc989b0e6c24a83d502fe16fc65694b098871b2c1bc87b11a961d142d08d3b270a63ac31d83030ebe383c6264aff83d61cec6ef991d1826238c57f8dc2985f13d40bf859895ff17b43b3868d07364fcc486991f0b4a2bfa471c8e310861cec37d93271b45238e47188430e761bec9938bf491c7304c39d871b26064a9c27a8d4502fe238c96a8d0c91c713d460988431bbe1ce439d86ff0dfa1bec36485d32e9e0f3c2d088e3188630bc6e88c989887304c39d871b0dfe1bf496a8d012c4e310a6a2c1eb10861cec37d8d45264f1ec49f652a783d6210c39d92a706f2352a953cddf18261a3439d871b02fe4a9c1cd83d529620c5468652a782fe377c609868d1086647439d871b0dfe1bf437d86c92e9e0f3c471839b27e652c44828315259a4a9c13885a11a02125c34586ab18854c0e6ef8c130d1a6474981817f32414c0e15e81eb10861cec37d8d4507f25d3a6e8c49728b61aac26c962930ed238e1d288e3274e511a6e1c5a5167d304e39a873b03d6346c6a88c13181132b637b8598982763e45bd4863817a04ecc31466da98a4dac9ca41eb982607ac421873b0df61ec49aa8aff0b4a32aa0f5cc131086377c39d87030df60de43d891f527da19b45b98c031b92345c6d1993503d62024431466d879e0af434687670bda16945648b71165a2d84336813b017a2b94656986298271cd439d8dc3182632ba6e1c8430df61ec49aa4c1390861cec39a86bd0dfe1bf437d82bd1a36517c34e83790f621b8c6048dd127da62346d480bd30c5210e609873b04062df439a8deb108664746ef871b0766511c48588bd1b85383ea4c94c49b8760f468e46078bda181a661c69f2a7932b61de80949827080c39a988b040664fa421d74b1bbe647431e863b04061cec4218ddb1c0a1aecc6993849087210c101873b182626f2633c6890969304e2ce8842897323b425c4b07a43a17fc8f044b98dfe1bf434584b92ed20a8496e49bd8b4a2df2462c7452941210e1018735323a377c31e8e0f0d7618ec39d8deb31a64e14c6d478b81de0b64ccb46638ba6634c9c1465d84f2340a101c65d0f161adc3c48401040623142e485c1323a1d0439a871b0cc636fc6e194d31379198ec8e88430e8219743c59135122e22f410188c50b8e170433185b50e721cd439d94b91bde169ca278d82908719743c58203118a1704331991d1bbe1ce439d871b18ce304a32ed91d040623142e485c70b8216d46ef87350e3619746958dbf1bde210c6568e028f17080c46285c90b8e17042da991d1bbe1c6c38086fb191a329465996a7195a32e232ec8c50406170433185c90f164d5c10185b5118a17042e3991d0cc61c6c3a0865d0f160f8c58386af26052c1e2d3999918ad1e2e32e991d040623142e485c10e821c6c3c58b07137b34444de8c5e960f080c2da8b06937b0fccccc478b8cba647410188c50b9217042da871b0d5a1e2c5838d1118be1a741d894c52ba226f4485465d8cc6080c46285c90b821bfc37e865d19861abc99396270b562d92993c2030b921704331932726af169c6b553278cc6080c2e385c10b6a4c0e2d38d831086364232ed91d0cc6080c46285c90b821bfc37e8dc32c4e5aec07f865c9b87344407f8d46998764746ef868d0cc61d0438d94d3079e4cd448c891727fa22f4cb28ca98c7604063608100918b) (q (ReplayFast.packedGroup 6 0x31046b29599b1b664e26b2c2b9333d33deb6c82b90bea0ff4610837d32263a8c0f781d31d865c047404c359982083c61a46a18d4233da620c5f70bf6098c12446058c0a0ae478846058c0a3594b6c8c409acb657cb208cf88c0b1bfc15c8715069617d42fd860500d208b4b6c95988c0b1c54ae386832b4a0e3c30287750e69181638a86832b8e56941c785f70dfe0ae41a592db0cf2181464b8d652db2677cc8a55a5b0d25694302d5ad2db21812ad2c7150d06569464b991f88020e22ad2c2b90e2a198c37f834d020a4cfc04985f706964b6c33c868305d6677c18096d917425fb4ad2586985721c5437f834d2d5e0ecc1d88b0d19862bcab86c20f1dc15c060b09250ab8f0af4adfc2b908023c52ad2cf111d8606acb8696af1cc50d863a886b307ca61a215cc2b906c256dcbf4436186c65c0415c80410e2617d42fc95a706c267141b4807d00ce61842244f798bea19c42fc86ff264a4fc42264f3f973e3bf659c81f51699373e6e78f5a9d2b130498d4e759cea120423f8f649ceb56fc7b84dcf9ed6188477c4d1d88f612047a94c338bee17ecb1949f382e25bca297cf4f0bfe3ba215cc9f305721c4c37f852f31a614a4555452f93e60ae4b8086790e2619c437f86df2de605a42978e75155717d42fb991f1bc127ceb80836182e219e4338836085735c0433c8671057205c41b0d6f30dc10ae61b095a505710d86b80826b32590ae6b808f571ee211e401c85f70bf6092477e80491556373c14682b913e630cc1c98d1d06c2571c192833b1ce63bbc0ad8517279229c406a80809a3b012423c80392e0217d42fb815102da05a40b18edd1ce63a5428b8de11bca34746f599e704720d5cc98991c986717dc2fd82492e023bf44f98f3f1ef205b40b48edd1ce606ac28b8b7c93e719e434185f7009a30cc4f94f798ce21a0cb85867901020c2cc0542b995565c0438986830e2a19c437f852f02d2571c1b08f3f06821cd4acc82b92d5e0e3a6e7cdcf1ef15666cf78ab89ef35c042fd85f5045a2aac7b88f791eae1c4c37f8e730a5e145cacc8deb072666e2555d7010f663de24f9ca2b155608ec4f955999e7e1c5437f83512b3239cc28b8ce8b3e70cf4b6059f1820a55e2cf7c3b312fd679e6f2823b1a392ef664983db17796786246992184da4e0a63dc5f50bee648463d59df8bea17ecc3b59dd9c4a12b47a859d78f7a511ace2c6790bea17e403f826b1e4a1122b65c5f50bee09bcce24c7f8bea17dc6408c7b2d9631facdcc5f50bee634ccdc59c589161952cdccde11bca37a4b65d9b9288d39d6b658e74b37b231c4e759b9a9325242cd8ce191d820a4475e571f807666c45d0988b1bd6168c092971f1b3d66c601d993f0b4a16845be8b5f024a5c7acd2c7432fe1667e36d8f22b32f097c7f5596580e201b41865943b1a637aac9cceff1dc20a44710592d8cf219c437053bd8bea17ec01f8265277a08b2c93c5f70bf2155423359238a4661eac90cc810c7a31fac8fcde50c7a37a2c8ed421288d644e579820f17293836706820f1905640e2d28c1cb1b75d5417558b784c63faac3dc4892fd161e638387130bba177c2b342a58bea17ec152987784ca08b2c31c6810e2617d433885f90dfe122425d852d0899188e7668e251d5a037c0ac8622ae3b042cb8e58578aaa1362642c6c119096126ca1897ab0572e7c5ca863d17351e9e2e887a6b04f609c8b881a51fc9609e0cd81b11fa1603ec0790cb03623eaac07c1ad036e3f92bf2c69527e5209e413882ea19f046410790ceaf8719bcc07574f876e0eec49d574b89165f42945d90311e5424e84984c925154a5e94b928f098a425a166c6bf00a601341664b478d6a2d1ab5dc4c522d15a9e3618755326d59de242960f0aaa00ac23153a984e64ea2b1ac74d07ba50526e8c3b10d2a0f84cd382f504e6374448c882b03620a62af0c3dd26b951fea3f80c0aba71aac9c855a185aa4b92a9ec3f52fc954ce05880b70d3e5da2a93c4ad098e57baa8ac0532f85544e24b841b09b5538e0799610a9731aa43c354b78746538a1cec3d707391f0e47887c3309d0b3624b84da858f0b3433282c685931acc16454a187d6520e35b884ea73b0d8c91e43e787ce4e72a2ac0cb29365452a28c1c12115513e27a98b6a85f20fcccf542d8e96171c3ca54118c762a0a3a7c6ed0ef1189e3a78626a7431d243ca539587ae16e43a584f5073205ec2cc99ef322522b62f6868d115a511a9c1c5f70bea195219cc3390a614d5e3929848a6330f5c427c84f26321bb4af05319a66a1ba4427530387aa53c2971c7bf123622bc9d692a787ae1bca73ec6390c6a1084c2042c987ca50bc11d94110591383e134822c9bbf5da40574dd18d6e4e54336885d0dd258d26e1c4993291355e84191b5038e451a6a2c34b1a670984ade4d0d83d60d441a6826729e932b68a581c7210d310e83b81c722752f760d6832c8c4f1ac4313484387b654c23e7c3bd317a0c6ca9994832582630239dc08d005d1ce637b86f10dd60e6c265c3d7099659dcc1587788e6b18145a683b31ac9198e0f5803f007a0d3a19fc1eb00e200fc01e806f30f5080e5ee8279179907ae0f582030b3a0cfa25cc7b127010cfe42187b12e96210c37d871b0e6a647419f873b03d6080c35e938123ea4fb42da859b0aea13c43a2873931d64e14136863b0eba) (ReplayFast.packedGroup 6 0xa940d48ee704a21f2440881f7039a3d1c64181c11d16525c75648e18152392c1358163103230cc77a89ab009228ac01a85f50bf6566c0798ee704a223841549891061a3ab415e808925e23b340ac81c10f921f8405f48e18bf617d4acd8ee704d630cc77a816310321fa408b87150dfe3cb41a883292b3a0a34a4e808d1d5a03ec0cf811b02a62384745488981f62222054c163103230cc77a89ab0fd201345558ee7335e3b340ac80a90076022c99f80f711f23cb419481ab023502a66198ef502c620644d58aab145666bc7668159279e3894625828d33ba02a2625cee704a203bc135830d2b2a0af47a38c4b06ae324c7454aab809a09ac0b193cf0bea17ec01f96b9045a566c19d8325051a389479681b52bfe5c1c0a98ead2e3a3a2a4d5cf510bea17ec07480dd01c63c0c7258e2511f2566c4d58f2d1dce0a34ace4163986600d477a804902c63a2c0a98aab14561f147a880e901ce3c0c620d9af1d9928ae23685f50bee33020b1c16319263c0a0b1cef5009200d433c86830bee17e4179825318820bac515816300f2032407684651d9a3d447a781592db5058e0b186830cf20bcc62082eb028e008c066814d14563bd41298049006a33347a9815b0f8a11f47a84ccd8b9e19e434098569883310406a80e101b63894b878e4a98833bd412998af1dea012401a85f50bee33343e2846d18825dc47ab4ccd82c605640fc8ecc99835dc4a064c9382c65bca555c25304aa3c0c5558f569907320c72580ef05b6526c75681bf25e23b32641c1c703c23b347aa85dd1eb131ee02482550f89312e0248ee72dfe07eca474c4188da347423a99271e9d30ae07c946c977b177c7ac4aab8db63d62515c0e91ea126ae045949c91f3022c057488982b2046a152c2a533be3cb414681af01451a86b908f1085ff071c71b42b99e9a08e60df81c11c6508c61188c41190664b2118c231079e19e434182ff177a0bc4350823905721c541ed82e913560e44b8e8e8106ae3bc2350c6790d061816026805105e10bfe11c83d904610ba61ed83d117c908e63028d3904620f3c33c868305d2320c11c8c9305e228ac15c83031896677c1d882ff0bea34c415c87150dfe0d2c35042ffb3be1c5437f82ff0e2a569447c83c88c0b0ba430286db0dfe0ba4b6c8c4b04620f3c33c8683190608e464982f116725d5471780a127e2342a302c60505d25b64cef8c4b04620f3c33c8683190608e464982f1145617d469882b90e2a1bfc777820f199a0d3c59c97552b4a38b40d28eba8c0b17dc69a85f5155634c2174c5f71a6a17d469882b905d22aac78f42e984620f3c33c868318820ba4649823984620f7c5eb42318472222436d823114561a0c33885f51a621ecc69c88890c7618141c99447121a4ff4c2f820918560ad463d96af16720ae46608cc583363a8a660c2310bea34c43d98d390c0a0e4ca239975121d31ee1188b390bea34c43d98d39111218ec3028393288e243c43282b90e2a1bfc97383c71e2a0df47518411032a398a615c2310bea34c43d98d39111218ec3028393288e24349fe985f04120ae462586830cf21b6c6208c2b05ea56646494c2b91120ae436d8efe984f34e4610c5a51a5922262fb82311a6a17d46988889155718f469b488985723c7a350d40f19990bfe1a783cc846308c411cc2b91e4508c611c860505e608c41c995c7057217d417f88891e2a103c1be885f1d461ef415c82a51dc2634c2fa86db06063c7c63d8aab18421a8495e8e0c98430a9415c87150bea17dc37f834f024e54949288e811d8606fc6158c270c7a3082615cc2b03de2e7a641c5f70bf631fe12f824891130bcc1c98cc1323a331a17fd5c705fe325c0fa8cc485ff181411c823106060f2211cd5bf111235241fe86052b7e22243418679057208e417f83930bea17ec35083bd1e3e310470782eb2eaa0ae4c9c8c7e85ff08c411c8cf92b7e181415c82ff19060df478a4c83877a320c5d082b90cf21a0c38a85f50bee17ec37f8c2d03de56b41a792db045a0bac03b807b2eaa07e4a1d55ad868e5494ad697553362590607697ecab5b19e434185f70bf60bac124807700f607e47518f4d9cf6074c71d42ff8d0619e4adf9463046208e467c82b90e2a1bfc30282ff069e19c41e482b52e3e382a17fc6830cf217dc96d9914847317dc2fd86830cf256fc11c82eb049201ec03b8f4d06220bfc0fc87510d0619e4adf82eb046a08c43028393057217d47218ec306b207044238c2d33ae308211ccf4d05fe08e4444c63b32590bfe2fb8b9b184e05dc7024239864a08c430295c72b7e56b41e682e3064a0ae414686830ce23bfc78f8ef12d9a08e415a97872bd2128c2608f1b01d2138c44482feab5b3d340b9832504621814341871507220f1aad2c03d0bf617e40498105005d3d3619282310c0a0ae478a8ea31b8b0df41e34d65b29e642456b4d498cf21a0c1748c411e9933de3948778986b19e433886dc8463181411882b90cf219c478a87b30dba1ecc1df8c4107f60ae433c86810d0630d472182eb32423c6c24384db1e3213146a481f51b8930d616d8cf6846308c461a87b319ef19e433886e2986b0ae4ccf96d9057231ec78f42318bea5b6415c85fb04623b84ae386a1186a3c54302970d1aca569416d8cf71c85569633c86712d7935962fa85fb2db208c415c86790d06))) (q (ReplayFast.packedGroup 6 0x8c46df8e158d1a1c949af47dd81ba02e433c86810bee4c6c99584c109ba13942b0888105721f726daced3017219e434085f50bf2112403c8483016e136c76796d91c6d0a9674d81a51c31027608f80a9054a02e402086810bea19c42fb85f91c5e4c6c712806b08da1224c31809d097603dc081844d0a0e3a042ee8e0d1c2a3abc7588eb7098a36d270ac1a51c2a38ac0e993ea9d03141c338868109761bfc3bf8e81034a38547138e2b03a614f49f54e819d5e3ac471bc4c51ad5389634085f50ce217e47124d7380821c4c2fa85f900fa01ec033807502de5fa46b984489c5f1a0433c80b909b61a042fa86710bf2120c71242a5817202a433c86810bee0a946d7d31b2656173c26e42a5823e0a9405485db1b5d35cec308d729b5f03c46d798952fd136be07887130dfe5fb42964d738e261bfc21f852d02ce5ddc0944d6b9b5e35cc2d28d6a9b5f168c2d68dbe854b1a0405486790172136c5de8daf1c6e648c6da8e2f09460a92717c7130e0e159c34086790172136c7408f5b1eba38bc46e96569d0339c47b285390b2636b2738c1db01ba5d943f2888b2ee936d638987070ace1a0433c80b909b63ad475785391b5a16942f087b31b6938de0548daf177a03c471b816f03f138de37f87070e26159c2968e371cde068475a4e378d0219e405c84db1c6e3abc7588e5b0a2a5b9a71bc6810cf202e426d81a10b2639ac29c8dac9b5f3adc6d781a11ce136be75b81a71e763d7c7b3847101ba1c1c3898bbd0bea17e4c9185671ede38bc3f2888b09ca128c224848b1b5d38be06e97612abe3a4a6d7c0f10cf219c4b6780b6977b17dc260931b177a36bc2ee8f6c9b5f17dc260931b098a17747b14d1d8e261bfc296411f817202a433c86810bee347408f8daf09ba4c6c5de87071c5e33e438985f7015219e434080b909ba4c6c2b897e32db238dc7068e6982de4b7a725c5df275d38de33c8681017213746d685a51b6938be05486810bea19c42fc98631c4b12ec2244bbd977a3d9c2628f5e9c1b5adc70685390a763a32706cf5d0a7e3a426d7c11f1a3a02e405486790d023b6426e8ed3098e17dc98d8ecf1cbe3b640db8e1919f239ec29f98ef0e261bfcbf4852d0b0a36ba67cc04f02161cea08fcd1d015217dc08f8cf92636173c9954cf999f21c4c37f85dd0bb614b4bf4806b30c61cec0858e9899f31a0433c80b909b61c1c38985f50bf204cc67c97e9089a61ec23684a30ada17747bc8f631eda037426284e5110a227c7ba81570a7a15fc2d58db499f31c4c37f85db0a59139e244852c823f347402280a90d0217d433885f91cbe3b4c06e8cf9091261ecb6397670892141c9868ecf1cf6128c25d9887037213140a980f91d8e02bc760811f110a139a08fc0350bea17ec3f587c9023e093c12b8325045e3af26d7c5f71b6217d46d78db30c7a3b746a4d6cb1d8534c643c84e699f3347405c80a90cf21a0438985f50dfe33e426d852d2d1533e67698ed71a3a33e405487070e2617d42fb931b1d9e1314698873b021615b473d853d1b5e36c469b8edd0c7a36ca69bc7130bea17e437f852d2f4d34c668e8e5f036e386268ec0a93246330467c96af1c3206ec763976b1d8533e67698ed7017219e4340804f00a6333473d84db27d23b3a660c6810bea19c42fc81671896112496f84ba9897059c03c81f8854b1c4c2da87070bee02a498d8567054a17825dec4c709923d6a152c5f9015217d422682a51ad616b43d98dbe854b19c42d185a51ad235cc2dc964d046102a638386790d0219c40548e6919f20a947258bbd1d5a041468e8f5518963b34c1b85df0b0a4c947a884b509ba1e8c26396a5046267749dc8d6b0b4a2d3a625cbbd1d5a33041528e4b1a3a3d540e780a91cd2041434086711ea212d4a938c4a9a3b02a47348bbd1d5a04141528e4b19f21a0433885db2ece3b3425a8e8b1982071cb528d30977b33e468e8bbd1d9a066c1528e4b1eaa164c34086791ea213742638b64977b2ef467c4d319c4a0a947258cf92d8e3d44cee8f4f098a57ba152ccf9054a3d5468ec5d91eb10a9668e86710d0212d402680a91cd2569475681a50549347602680a91cd2569475685930ce21a0425a978733ba2d52685c59b0b4e306a67cc6ff0e2614a467c85eb0ce21a0425a87b328bd33e63388681096a02a473486ff306e5864a2f8ead00465b643bf80b50bba3894cee8f55034a164c5aa4ccd8e0e1c4c02780530ad933060548e6903663cb4bb58f1698975a947124c3382064cfa5acc5f50bee2d62555d91125b928ae011961893570134ad240a981523c5a39dc5fb0bf200ec39d462384be0b647f542a5af0e38920b1c2db293502a60b18819006a30cc77a8049135602a4781825315563b340ac8c4b057a0b04725971119822aac6198ef501523c0c1298049145600d471282a50c4533060548f0318663bd401a804902c620644d5825315563b340ac8f511456312c1608e4b057a1f244429489190713042754c4b94561f243f086810ce21f1c14682a51c4a5d5472598011d5a12d4c374aab95564bc407881b71c492aae0b680a91e06058c40c8c331dea26ac9e78aab25be3892620c0f125e12aae15280a3010a392c470c0ed25e10a962fa85fb051a0a44aee8ee6815331040548e4b11c238940428163103230cc77a89ab009228ac9e7803502b2) (q (ReplayFast.packedGroup 6 0x38bc341815d1c1a3d94027970318664c54c30808b0906394426d8f5d098a36ec5b246838cf219c437080f30e2a1a0c19e838f0dfe1e1c19296f71a62394c6b9808b2eaa0c0c0654d739c7e39046b98e469ca709acb684e2f84d61c54341838f0bee17ec75a8e9f1d4e05746b982491d4135ce01b804927920ec41cb8b4a9867013c6194cc586e6394c662809d1ae619e438a85f50ce217ec37f86e12b360d2c057808b1c5d394e1b98e3b01524d4472581289c9b06cc7534e4b8046010433c86830bea19c42fd86e11c9602bcacd949d087e5c9a725c023003a19e433886e1293a03cc18480809c7702a41b980410e2617d42fd85f90dfe01f403d806700ea0544bf4844930c214b4091948d2dba08bc017808b198a38be73a8ea31a62390a662ccc501390dce054848b06e601ec9c14373815202740f685f706e638ba71bc47d09ca4f042bf4e2f8152122c717938304de3c62717ce2f015234dc054848b1c6e4e0c1378f1a9c6f11cc025809d02ba17d42fc80a90916112425197a70a0e17dc2768885113e1954bd6857f049e14d429e87c92abe00dc73f4e2f9c6e38bc7ae4e37813a07b405485f706e74c6c1b9932a9c5f02a469b809d091617d42fc84491c4a5abc75a8f65094611c4276888127b238b472880eb271e09bc78e4e2d83825d92712c069270538666a48e2d1c5638740ae82590f9538360ae81551d2136e602580491ded36d61f18e149ae7057478e4d49806e00cc70e4d31808a027405485f7038233240fb82bd101a204c9ec95c509824c6c698938d006e3bacbb28ee89a63093c7f58ede999307049ed98009983039cb8c4ca18bee17ec3e28edf0d42239cb824c359c6239ac7368bbd898a4fd25b3c035006e398211ecf712e4a3d8204ec0a9047a02746b99620902f2cbc07f8b40813b02a404e8b67047a33042738e310cf21c4c2fa86ff0bbe17747278e510a5a394ca2d85152d163934c3c96e68747328487a438981fa4faa11ec09d015238ec6a4992d047a5bd4761423d9dba3b4c23f8e5f047a3864071992d0712056c76198291dad0e265de8ebd0c463afc0fd80491dba096401b80410bea17e43e293cf0fd20e8c74d97a9071257ea1d1c6231d7e03bc02680932e3a39ecaeb835702c63b221c4c5070946113211ece5f0cf219c411e815b1d863b5cc1486e0847b01342fc85fb0082022c01780f71cbe3b4c76e8bbd1d7a096438985f50dfe34c40748ec10c463afc0fd9711057a0b6c11e971d1d3606841c4811b0fce2084b0b8c351d9d0e2619297231d8508f67648ebd0c463afc0fd80f7011603ac72f87130d061c5437f8e7b022a0d5cc48823d1d8e0d441c487e7102e0ca4ace811b07463322698d7871dba2ef475e8259006e3b4c23f8d310f9222142518daf88fe13b2698c7130bea1bfc02580471d9e39ec61ac4832d16649c2964bbd9d8617d42fd82672dee08b433c86810bea19c42fd84e70976566cc054b6984de4c525b3c0a9186a122c061c6790ce22d9a04ec0a9013a030c5de80a896cf64843714afd9ed613147b0457b928e25c407f8942823f054c2bd40c38bee130498d8ecf098a3b4a04ec09d018602e4054811f0d0219e405c84db0bea02a45b3848b0bee195405c86790d0609b41318f051dee0bac1608afc96cf02e433c86810bea17dc08f84db16ce3d8208fc6790d0217dc6d740c3813a02e405486790d0217d42fb8451023e3b4c06184db1ed62d9e5b48db916cd0ae60a998cc8187114406180d7091602e433c868109b638a46b989512ea609b413182b91e0e0b0477c40c388a202e46988db50186021415c40c3817211446da8d310bea17e424584490946030c3ef93cf014a0ae624586790d021a0c26d8e2912a235cc57e82b92ea536d624599209a63122c15e98b71df20b04c908f06969f14d4b51411f88a211c404e80a9023e2d3c69844e78e2617d42fc86ff089a139c2244b4f8d02114433c80b909b602a42fa86710bee17e45b38b691b6a12ec2248b4f091612b46dc8e2c9b6b02a434084510cf202e426d8db50bee2da42fa8b671d462dacb65863d1d7536ee5a780b70b425b645b64db98c7a2daa6dac0f10d02114433c80b909b6254405487070e2633e4b5795f71b6a34dc2b68b631c1a17749c24db5815235cc4a886790d02392a698c6810cf202e426d80dd0bea17e474d8db519f239ec4a896af1cbe36e4244987b0892141c25195fd1a621fb26dcce5f0e261bfc2968ed70a2a2d826dac0dd1c32021425680a531321f6a15cc26305d5047e34084510cf202e426d811f095a128c15c85f50bf2112403e807916da5b6405b81f91c310ae62d08b64823f1a040b984510cf202e426d847101ba1a0c38a84e511024f64bb29647023e0e4c1c78b3d02fe2d92152c0f12fd9047e06e808909ca22049ec80c3057a076cbb088850fd605cc34086790172136c3418715023e0a941c78f3b1d0a3ca479b83ff2b761744aaf8e66854b1a0433882a509762d3a152c2a501e235cc0fc42a581720ae476b95bb1cbe5a4419e8ec2823f1a042fa86710bf2122422484bb1cd20ae476c85512d463b0a04ec0b9015219e434085f50bee047c04e8e9b054a3b4c06e81a703423b1c72f99231dae11f46da84a30fba136c76784c51ce2139476c888127b25d94b23817502ee0ae46a38db91b765a44aaf83bf0ba2) (ReplayFast.packedGroup 6 0x11b45a2873709cf67e459f446d83d62c441d687410e361becbf8944705a2242c42488bd0ebe18eca0182352c6a2c9a17fcb4d03d62c4437d87b123ea1af45a183cf08da2d1417f8b3f30722d2c1d685a1323a621459d42ff83d61bfc37e85070b361cf459d869b05fe4cea236c7310e6e2d2c2ce8b3e85ff63ac6ef94fc8187177c24680c2815302a4b7d4239907223ba054c58101ce035466088f901163ccc05484071e9102a616d80ca813b106422a40438cf219c411c86e101525b2c2c1809d05fe056401a80a9008612242fa85f70caa01a4127826308da4c6c6dc84e70f923c642388f1a89cf160c05480433246139c25188851e3613b42388f188b0708e404e858181ce0394783446d8152010cc9184e709461304236888509c63c6a236c6710152010cc9184e70d0212ec04e82ff02b261ec28380410cf21fac23684db01164cfc07b8581023911b63f586710152010cc9184e70d0212ec04e82ff02b261ec28380410cf25b1c26e808b267e03dc0d6811c85ff02a40219923047219c433c8e632d961b8211cc0a9008619c4c9184e70d0212ec2c19891015211b4021992309ce128cc3d8507013a010438987150472039c6608e6d1d6201340459607267e1fc408a88b502ca16bc2c982ff1ecd08e62c19891015211b4021992309ce128c04e81ed047239b472d85fb1c62070431187e527b2222c40681f700ba13943ee84c51cd5188e04e81c10152010cc9185f71c5a571474a8e6a8bf702a40219923047260a473142398b06624407980a900861224c9180410cf21a04389871504720134045933f022a0594c9380cd09b20bfe2a8814c8473160cc4880f3015211b4021987b0a0e122404e80410472063c72182ff0152010c07980410912063c2c198911d450bfe07d81c1262d08e604e81590152010cc3d8507009e014c35085fb01f24c5c11c82fe8bf702a4021992309ce128c04e8e8d1c6639dc23886828b0703cc2fd85f52b3602a423680430912648c04e80410cf21a0438a86ff06a2160c3119829031e3304027805100a6136c350873b1d1a38cc73f8e85098a0ca44fe473b813a02a4021992309ce128cc3d850701f257f498b87ed0fe2071c40e88b51c7e3904723959d076216ca350c09d198202a4021987b0a0e393c74781c72f1118fe238938c8c47027431180e71e35188e054804330f6141c2c1846d013a05642fd85f52b36648cb8d81210fd21fac2fb86a111ce3c6cccf809d1e3e02a4021992316ce139c251847f18f63284b0996f08b0702a4021992301e612240208583009e063c73145838152010cc918e591cc602740aa80a90086648c73680f308da139c2518489008260a40c78e3100a6071c7358471186911b6054804332460274709846d312216040d98e668b0306b404e446d8152010cc91863f0139058e077816286e703bca3c423d832a03ecb8a412384de4e3a021c043013a02a434085f50ce217e425d84490916048c11e8f710c4638aa11ec09d024602a42fa85f90ce2010c34084bb0892120c245846d089a141c273815d047a15fc450887901ce13b42568e270096160c70c423d813a048c05485f50bf219c4021868109761124241848b08da01f4226850709ce14d41b9955f04790dce338868109760dcc12c85810c4706c42568b5916b516062c18e1c86e714d42c08373006635242c1d6f71c411606bbf8dcc86e714d40ae80e70ce21a0425d938d1142160c1b980e703da178c2f587b1261213042eb43739c4e06c42568b58824702a42fa85f90ce2010c34084bb0892120c245846d089a141c273809d1eca38a47b58f5b02ba00cc06f804b06e6048c3e5437384b23c6cb7b8eea824714d429e955f1d1d010e04e80a900821c4c38a85f50bf61bfc02180d501ce03946608f651e0e0134045959b267e02bc7758f3303660dcc091852d1cda0d4428a8329162d048ebaa96d9009a0104045933f0c4617d42fb81232d16373c49141238246392a1b9c5f50bf25e9c69b826d02464e3a021c09d01521c4c2fa85f70dfe0dcc73a804309ce14b425197e92d1601ac2c089211ee23dac7b08e730a2a2ddc39d823d08a633e42728ebb110a1facb03473b8a2a5a34b9e80f70e763aea490c5810bea02a438986ff008614b427385f712d22484491863d16f22e2c2ce8b9c92472e644918b76924324845ba49698dfe594a491c59d171124869e38b928d0707045de458181521c4c37f80430a5a5fa403c806b0bea5a2c1b9809d00825ac42c0863f833606b472d45818d065c5c38986ff0a5a39d438385f50bee33e4bf0856d1b9a5b644908dcb0b5637cc6fa8a7d0c7e18f42c049218d0606b4b754683835a39ba021ce3b06e6027433c86810d0626acb048cf92d5e141c0298ccd2df2136c25189690086395c11e8afd14b5010e0298cf91c1a39d46198043111622942768f651eb65ebc7474043808617d4491863d0c8624840304923808617d42fb8a991246191c0304c3380a633e47068e751866222c45285831eca39447ae84c509c930ce33c8051008639d433886e119f238342fa85fb2b36624476f8061036600dc7724969999a014c02885f50bee25b44b489611df6373c11e863d25691a0e6628363198a027419e868303363932341c6710dfe331419e8787064a5bdc389868101520dcc73a809d008219e4370826b01e6)))) (q (q (ReplayFast.packedGroup 6 0x1d0415e80310c360f74c1e996711ce4d7c208848102ba096c17e8649062e22dc02380608c3700fc0208a210d324ab430c45a7918e064c1b3898b0e3a00fc02085a70c36270c30c863b0c96271464a89b28c370d9c34685ed118e186c0c9898b0e3a1d043b489b304f226d44c289b1075a0c44cc587788b4f231c30d83670d3a169c4db461b873a231c4dd4511877224b21b3c39d1242144430d807100de0dac39587dd06ce0e744dd85110f66286a395c39d06ce186c3958901118e26d2480c19301fe59ec50c472b918e26c230dc51106ce064c1a483bf078624044da451186ce231c4e5436783260d9c556839d14da0a342888a392cf6325c506451186ce14444c28a0c8a230d9c556839d14da0a340378071064a0ea41b583cd0e42064c3b4803d00823c3c91690d5144a145c288997086cf0d9c30d807100de1cac192836b041e0e7401e803b007e01048f190cd1fce14640db895493170e74490ca6b1516167c4b7472b8bda0e740c9892114d628243958349077e0e4c51b8275151613cc51189318e9a4b42490c06f00da01c40398921069227e43538931075e24ea490c193124227e41df8a2d01fe2852490c3930d4e2484498c1930e3e1d0401d804113ea0f74360961f13f61ad499a8917335a2472490c1eb2ca5186e2708367287e29321b3c61b06ce1384037807106d2248454d8a7d130a28143ee89c312ce00f401d80a102323e62490c367085a01c4037836900821ecc921436789c20e740c9806f007600fc020807114d6299c50c80ff145e26144ff8367118e26ec1078fe7095e478a30dc39d14da2ab439081930e821da4037803d007601040388a251532261450683670c363fdc7cc8e1f0a22145ccf2461b873a29b45568a99130a01c40378367141a00f402084af280a43621cec98f0c360e74490873730722a7c10781eb126225d4050806f007600fc03883671fcd0e764c581930c3607ac38d8931131e1a5c14695910ef2241496685a114660e74501498b8c3607ac381898f051a60e41e6898a93370bb498f82e693170a1400a801303160e3a30dc98b13361c744c7861b2989266ec1c89311522168c4ba461b8c36064c4c587412c8a242a30dc9a7131e60e44c581930c3629d4548871d298a241495089071335186e020803f0c76186cc1c819313161d044988769135616e427a85a1153e17b438f8a2501fe0f7451c8791130a245caa38a0c935760e449885a114fd269e01e80410a61263ec1c8931131e231c2d089ca931f231c4e0498b92622a2c2d1896e926324c4a1f8a52926324c4a1f88af149924c6a1f871f0bda064c3a089270ae616144988a4303261da4950888f148e236c27a938b0f221f341aa8a148283011c0a0498586360cfa493c03d008214aa490c1eb0e662832480c0ff1365239e1ee840e832724040c988e7287e295a473c901032666f40378071124e2ad44908a1106ce239a493c9010326168454a48af807e010439b86990c3920e62f693dc832720e40c9806f002a268c6198147130a262c5de899b0ba64fb49ba87af132a269c38e985a9073064c4c78c33107226544cd84950b6e13d449389ab0b3222bc9d68a7a992f0f241a4453189f614c2518c03d008214c2412c1db03a644aa3d5d06903ae40aa0c9c07100de20941b48ca1002a051c5de86cb0f561e8c01e80410a5630cc00985850f5e177c64b82db032628c41e398f52e6a46a491981cb2275325e020803d0a561b2c5de88250f46177c64b4ca1807a01040f586630e2e14c264bc07100de0da400a8147305d209601e80410a5630cc365803b002600642ed8c970a621c5c2e985d9097e0cfc25088252eb654e41e24c97807a010429585db00761ccc2ec84bf104930d61cd9a20904b209401e803b301d30ce01e80410a562ef49aa85d92a692ef601e804116b31bec384853094630054037814b007a00ec5188a1316b225125b3d1652aea44825acc1ef027651aa53dc98b130a0e64c8c49ab82f605dc4c549238d560ad2480c9ab1202248a50dc03d0082264e8708519248524fe7cd90bf032e42ba480c9ab120200540098190920326ac3d88901145e286403780152846052c530899302765a245314901927e28dc511942314f6268c4808aad0b3a2a2a480c4e115362a2c3958900927f01bc03994230b1e286c13c893e943701bc00a814b007a00ec5098a31131615d409d90a31f7a44440ce8944927f00f401d8a1b0aea465487e9017033a24fa54cca2504f228e253ec9fd04f2296e51a84e1147127f651084e1144926ae4d58a5b2ad61eb44fe8a5b802a004c0c549fd87ee0a14463994a8fbb0f043ee49ab94e225a65148ab112421422491ca2914e22ac413c8a3c92432ac4514833f03ea0c6c51e48e7807600fc2708aa112f6083c0508fe691b7290c2dc8a46904b47644ba42978bda236c41282968ae311942b84839807a01042c2852a89c31cc427047dd84f61aa4b85473d80a20134344867d05e1194e0f586990ca6672239dc483343d1a8698f953b04891a0e1f183d5192d188e0f583628bf7562c0f581088b0701ec03f9351025607acbe545818ede1dcc1e3446d8a3a149438c42ff83d62c4438d8b4905fe1d042368b4b0e661cc459f8b450bda2d0c2cd8581167652443af86a705a218ec3d996708b0323d43b484f31a9e2c9a236cb4905fe) (q (ReplayFast.packedGroup 6 0x1c4039829907260ebc1a4893a85330fc41f0819706ea1d0489a89190bda1a441b2869b04e60bd448e88651056104c14c81b1091e00ec02084bd094e252a1bac36707e2065c1f082730536269c89a8919122a2474415885110ca2ab42708a9b14120d241df839312de28dcc2e94b686cf065c146819332ca0fc417a83e104e61adc14d8769007e0ea4cd083670e922ab43b784e10d362a6c55286910f86083c2fb86bb052e28dc8ee91df091e0dec345436787e2065ccd0829b226a2464415984f155a138454d419787e20a6c0cb83750d360d241f584a531ea5c2c179827f146e27dc3a083e1226a24744328367081d12960cb829b07e20dd434d81930c36271c38f874132ca14421f5c19707e20d241f589b1138e0c4c3a094c3073e24b21f5c19731ea0d2442782f328020fc21bac9cb31ea1a7c179970b069209fc50694011471065e14d84a513962ab434f839307e20a6c01d803f0e82065c51c827f056a0f8489a82f32775065e3a0839307e21adc14d803d007600fc02083eb04ee530c3c795e7334e1bb418988f3122a283442894e906ea2a7c4ba8175081e10443af82f9032e592448044a5894a1e4c3d983c107260fc437482f3115a28dc3a083e12776669a456c3f10d6e09dcb42884f0626530c3a08a22909f0fc413b86b711591ba6038806f06d61a6c1f886b7007600fc15a8fa904e218ec42786e9115b24e450487413042280a374c3f10d6e0facaf3803b0626530c374874112de5fcc7ff81a90821213e1f8829b146e296c3a0871f25161d7a3c9c9c707e2064ccb2829b0c3612944d8872d0d361d04288d135122e22f43af94910c76271435d96bc894b0e4c1f886b707860efc4da82772d0a26ca1f8c29b032627b41f88349078626bc14d819313da0fc41469965094a0efc4eb85110536064c4f686b51b4e276a2d3c17b13c51446bff89d4894b07ac0c9803d007e0e4c96589d513ae03fc4f443f18536064c4f689d30d360fc44998193076a12944d743f18326274c14d89ed007a1444c1c89dd0f660fc487345118326274c14d89ed00de01b403880730a2226bc49b85a7307227722d3c19309c2279401e803f0f66433a288c193053627b41e085a70a2227722d3c193124227a2288c29b032660e44f644a583260e4c1cf970b04fe275a1f8c11912650ede1f588da8537169c3498793032622dc427898f053617f4457896314d627744dd83b70e821adca5a83f114310a6e42788b70b4e064c14d89d3135e27941078193135e274c3ba803b007e24cc1e68fe8853722dc427829b138626c42889447120a4a849b189b28537213c3c9829b12c64af448292a126c6288214dc06f00da01c4039974f04e61adc2d3876900de01b40388073288e22b448693fd0536028425292b312750a6ea23890525424d8c486882b0b4e09cc349829b041e27d2427c8b70b4e128c0c98063124e213c4be89ae909f22dc2d384a300c6249c34986b71222270c51a8273074a213a488c8b70b4e128c03189270d261c9448889b507365132488c7251222262c1dd894493171c944889447120a4a849b18a1280c7018c00a8013003222bcc4f49278b4e064c49381eb007a00fc96583930b4e262c4e18967254a0284374990c93170f8435b831b03d600f401f92cb07261dcc2d386930f261c9470a991d296a0bd43a589bb138a543c4df48b7807a00fc45b81eb13160ef4965498b916e0104a7485a70d26064c4c589ab13ae28d435b83e10e4a52d43a68a1293570104a7485a70d26064ca1488db13ca4d5c4ea498b87260d2245bc5a70d261e4c45b898b131e26ac1cd95c093571a7c4d583932e1609fc1d689f693571e4c4c7898b0d6e22dc2d38693296a1d044d3c74d1445263e392872912c5262e2d38193124f16844f148b7832650e22d3c7930326169c49388b7287e27644fc89b707c229044578a4d0d1a064c4ec86b7007600fcaa18a2d04fe0ad41d682f32e922852493c5a7032600fc02088b72bf250fc4ec8a4d136e0f84392868d06920e4c1de95c11459236e13b94828b4f1e4c46d85a7115e07ac0c9803d007e262c9658393287e27644938a4c9317262ca1f8a2c93171a541d282752942262a427c3eb109d262e0c9803b00822764a14961f109e1ad44ed497d93ca275c4ea87253375169e0f58a410b4e299c0c989dd0762249e17a83e13239236e3c9819311b627744ff86b7076e0bd4ba48a1891b7236ca1f89f891b70edc34a8193287e294c4ec89270d6e161446d97da92c727fc4578a0488871a6422149218326275cb3d89d2920318ec7cf8f94888700fc0208442918f08ecb1a48b78d3a1a7c4db47938b3a16ac4b14663929604644fc461b939613844e145a7807e0104351861c8a1b1d341cd99a8873b4eec3c943678756251215cc0470571064e0c9839d06ce262c38e85a70c36143450c80ff145e26144ff92bd076e083c188897c8a1b14341b3859d143d14362d3836700de01b403880730a1a5d3c286898506ce169c1dd898b032603fc4a2450d9316186c1b38193288e242c45e87690e82169c2f688b70e3a1d8428588eb061e1434331859d14051436037807106d1142e037803d008201c4286850b06d2436245bd2bd076e0c44cc547dd94ce288413c8a348e571a6430c461b83260d9c4c585a70e3a53144878865121622f442483b10d2a) (ReplayFast.packedGroup 6 0xd3e0f5834e8dd31544a8346df82ba5f02331c6512645022e045979e8c9f0a44ba28009042501be23a806e88db05ac23685fa8c3706fc09f45a781b23322288c03d173a381c2d18d9c807b00f42d685a11715142e1d683b115b5115654689710b4a2aba060c7e310ee0304005845489c310642378432894f1dcc18d950e894b58448e484bf056a184cc0544438e3a1c9c6eb4421959a300c2d58c1a8827170c2e48c0c86cb11dc23f9278869305ac28e85fa867f13fc0c5424780261c449d99378832f0c441f54193a1ce06a4802407383d60ef41a54071a83246ca037c0372ad901b60f5831f06a1018e0ab813e80830ac415b81ff045d00fe21097a4807b2d6c2d28d9280631a7435d864f0db900662e984628027064c0098019007e279200cc03d0326004c4eb89d5062a00c400c839b0d1a1c94a5885a7126500c601e81930026275c1e889d4802700f4037806d00de00f4020801300c626d4a748a3500320d241c99447121e219448588bd1092241451b87250bda247c3b38031067e284c187874706b60d64c1e99670f9a103c0ab8253090214dc28582f90f9501be01e8019002601bc020807107360f4c03994e9032e0cfc1b4830f18764eb4487944719421f720cbc0730082004ca748a9b0032612c5114073807a004c1b28c9680c700f403183d300db0f645094063807e0bd400c83b10d2a50849f99447153500fe01f804100261a64afc403d930a004a00cc013130a006201dcfad038e3dfa00cc3651472006401d803f007a0e4c1cb82b1139500f61b28a39144a00f40c989ed04ee4e8c966885d07ca103a01ec3651472064c4f68a2504ee0064a1f8197156a004c17a89cb00c663d454f839327462ab4429871f0a210066009801906ca0d241de8aad03d60cfc54c8717146229b200cc19332c9005e83c82c123e500560e681df2235004e0098a0900260d94506803b0082005434984bf13f10056009801913ee0d94506839b0e3a005400b93f280330d940098a0d0e3a005400c8017921622f400b401980260d9450694c513621a7c13f970b0726511c49c85ab12c5005ec1e89f4802b004c50480130c76005450281971422064c00b80710c7a104c503401386ca065c0c9806f00da01c4039836b002627c455a83ad007a18ec00a8aa3094e511c4e789050d3e4b344788a3d00320bccca6991c807b065c55882471542110c01e8014848f0d940cb8ab5075a1ca4a23890b117a60f4514403d832e00f4020807100e619544578a7131a6264a00cc03b007e511200ac03f00821caa009c03f00820054395807100de0dac2708013002a129455280170326091c4f48a9b23ae288a00ac07100de0dac27080130c76006400a8a9a8033064c4f48443154a506c51140158326004c4f483ad00e201cc2fe84a70caa271ca23801512de07bc4d140158d3e064c4f4803b007e241448792cd10ca23c451b827f056a0bcc36d840d079e4ec2009c3ad0e5201c403980150bfa511c48588bd003218ec32a875f0e8a064c03680130f620de4b3489df019e2964a5789948033005401f80410f62495a00ac03f0082005439580150d7a00ec02087b1270a490c7ff84af149900560c9806d002601c403987b106f200544f286552cd2033c52f94af133d005601e90e10082490c0378015003201cc45784430b1e119c9298517029652f453044e186ca064c01f804113da138454f869908861864554863b283627f2270c365155a1c8c038806f06d6064c4f684e1147223c44298511917a0d94a488aa9094a18ecc1e8a2489c31ec41b2819313da129c4e5869f0d7a005c0388073048a28948eb8aa90bee1d5457a94c7260e0de426644a7832600fc14682f5041e65948ed4295a4323fc414a91e0894b064c00b807108270914c8043f18efe1aa41e242c984ee0b221f5c72d2a6d0dd685d81b71fa90d962708775032e01bc036803d00e201cc3d9836515462a6c4b3943f30720de45268a6714ee163c2ba83750142186c9d28a0506d6046486e437589c2299c01e803b1f4a0464502940b0fb90d963d9819300de01b4038807306ca24dc4f1837513b2539cb2f89dc86eb064c2d189e286cb0d94545943f3072294c2cd8a6a86cf1becb2c43658f66065c0c9806f007a01c4039836732ca50fcc1c93a506d60dd452b8a4106ca0de42c7999314850dd6038806f0f66064c1b39965274a0dacc1c8197008201cc1ba897b12aa0de4216858f247e25721bac7b303260d9ccb293a52db260e434d8197007600fc1ba83eb0b3629c451786bd0782628c98343ebb072065c531842d12d260e4531806f007a010403983ea86eb1ecc0c9836732ca4e94c1c871f00de00f402080730b46298c216837507d70de4501858f14ea04642ba90f086eb065c50898492fe50d9e1b382f50d361ecc03984e100e20dd432a86bb0dc50dd60cb86df1f521af44e743678f6601bc02080710d3650fcc1c877f03d60dac907803d007643447f784af06c90a5e348829686cb198c520429b83d64b2a14cc3132985065e0cb83f105360bd41b383750e8244d448e8865053228341a4839311ce289214cc3f107c21adc0cb83750e8244d448c883127522474432891510a20d9c146819332ca0bd414d803d0076138414c8a0506920efc1c9896714b6104cc7081b129ca0364b248f9685330d9c0cb806f00da))) (q (ReplayFast.packedGroup 6 0x2a36546825b04a647e2546d1ed04aa4852545d1fb04a6485a542c2d914ff097c12248f7927e06bc47b4a7d8eb215b253dc35b02ae1d8253bd05d22c6074c88f49b1ab2e2c441cb8ada8347067c0d18f92927f509449f4911a21245940e3904890fb21f40ec81c303aa40aa43ecb67038206fc81a48258f5620940df81c520791eae43e88250f5521f6820910103c245ba38bc47109862442388c711095a12a48064711a50212bc8094591a0ea131490f4295a52e131c261908e851f0a5414789b089cf1c0cb3c4339967207d45cf431f86360c7c5a587032ca660e459d8b3f0b362d0a18fc31b09ce29dc18d87170e060c7c5a292bf088a0ce218fc31b14ee2d2438e831f128e0c744e38b2710fa2d343b38a71061e17b4346859111861a7425a842908721c444ee45918e9a4a843e688d90b222d0a388c7150e22180c31e82d10d3a1aecbb484ba94ef0c6c59d831b113316845a1487d86361c2c43e9327167921f63d8831b164e29c418f870b10fa2be4365942315863dcc0a78b410b6a2d0c3a984f5027622642a284510ece1c2c1878a7705a22d2438e86391d2e678a44cc30f113221344c98b4894ef21fc31d93850b422cea43ec31d06361c2c9c082bd164e16d42e88b4315862d0405e8753027621f4228845330620b4253ac6b12cb529c653883d507a22b02538c31b15860f6c593481d866a4bda3a7c1bb1fc90e960d090ca86e3174cbbe4247874a09d434a874f06e108664e39336842f0f0499d40a38e2a091a02bd51d26c5002649087ed0fae207410c821700ae00240514a6d895211dc07184e5110a220c43693cf25fe5dca535c4712f0929a6340867909b50bb6049809905d9299e076973909aa620a531c15d27ad132e18983950e52132a530d2e32729297e208815502ba150a412c1c11049296e821915f038e440a52cc75316710816102824894af35945f24a53a312462c2558fca949b03bc0404a478c265992521c4ad249929065208fa703423f3a520c1a5036e42da51ec05104c6020251cd7570b8217245b246058cee19bc30243598e9a0d6251bd113038e4142517caeb18e228bc2cf8c64945f28bcc1c8c78945f28bc6384a358e82356a519d36522a128c609d899287cf0c541f3817f1461187e06980d1004a01dc1224147857a187c11d950320de522406980d122e6008c03a80ed028e46740df9132946355144234a2f8b4a2baa516d31b32d128a612d87ca944b1c642948a238852010a510c3db06221dac27a813b11d2211caab4a1f876209d498c4a1ba626285496d4a1984d209bc1a74839862620e250ac64b2f55284e6728cf30e5e3772115c33b0455284613d99ec941b1a6c35e87ad0db9282e1a5831d0489282607197a8940f0f74a199980940b0e3cb0d87150646278a32fc3a10cbd060e07e81d30305280e07e853b0c35031626380c493ff09941a549fd8d5e4e8220fc73b083e65ac2b347a38cde1e8a4fdd45d2e2265ea4fcc25d325118b631692da93ef1dacc404427805600b421389c5025527d605a80b70046553a4f8cfc1202e14f480749e995064d0499e43a7874e670a4b5ca8513d229a42cf896a93d327a4c1c8aa68f9f1ca4aed42298d4a09fc1de98bd04521f3cc5249ed8d1a511c9f7803700721c9430449e9950a16944b54013802654524f2c01330c1278e009952c8ecb004c3b2443b802610ea4efc0133369277600997f8831f004c0c749db802653424ecc01328d1275e009934693ab004c9a249d380264f32472c01311c9273e00993b29397004c98e449f8026127a4e3c0132695271600993389387004c97e49c180264c124dfc01325dd00be009802e8103004c04049bb8ee606324dbcaf905ea2b824dac9b50b5a168c17a8cba936b16b42d18c749367326c17a8c549363401414891e6935f1af4cb0492db42224b447949ab8ee266fa4d3c5ed0e5a0c4447449a38e261c24387870133d11e06b9487808b074f140ef81cd2259089e2c1807b00fe04ac9a8802b044e112a4cfc1570a7a131471b48dd898e078427288dd2f1918fe025863e8c9f095c32745fb82d617ea4cac0371825264e3a3835a91931cb4464498fb27e622a314c69f0c510d7e34f835e92ab1afc4aa406f809601ba1a4c70f069120d63b9883485d30f74174498b8cfa39f243fc6b110fd26162dd950a9243054c490409d88de0272444c195111101ce18d807292fb0ec4bf247a78eae1e9a4bdc5f91b8510de34e843692eb07aca77496f83d653621a5c1eb06950d460f58350869b07ac1a6481b83d6206a4b4c69d2d0d259e366980292c707acb1f495d8d3a53f24aac49732b9252e34e95e282bf07ac0af49458d7e5fba49cd7e9260124de1898a0a92671d2c963492d8e465982493c013091a09b49e6492181f2046a2d9c5b30a0e581248fc1eb2e8118fe073863e922307840a980f90a7e0304b76450b8766142a32fc7bd10a20c4cb17865f06e12406009844509fe4ce49a580ab0979132e3a584ca90fb13d42a2952f10fa2252478c1cd03be449a46dc6fb0e0215b245bc15d0ec122be8a984c522a922b60e681c920791f8e3f185ea909f51c426f981923911f8e152852a8fbb25e4a3a826d0d7e125c26c9995090e4e0a3e1c97928ea09b434e86bf092e65ec25a80f30852010c9ac980d06191e4e26b84d10d151cae1e483cd0702) (q (ReplayFast.packedGroup 6 0x58b274dc1ad1d353bc615792e900ee08b26fcd213247610248d84db39b6637e2172c42900860b9417098aa9b673bc42de85b91b653bc66de85c31bd93bbe39d864d26553abe7788eaf1dde58a277dcefb201612a48084efb895a12bc93e4ef99df2039c07292209df3469407491d29def056408e4225844a38c2757ceaf033606c47e74eafa2de06947f140d981ce03648484e7d9dee3abc73e81a721513bde7578e7d217d3bd677a916f0342432277ac19b035a42da778d6e91db13bbe76d819b1d713a4e108824d063a0d2a736ce6d1d253ba6c038e409dcf12a42568ff69d3706c47d04e599d3639647e181b7215139660d281a11f25394e7298e592189394e0d68e52986f068461b4ee59f863ebc0eb8fe29d7f3afc8b8912d03ae475275fcebf037e07148ac403b836200ea3d1d6d52c311e0e3c187850df61e8a75ac1cf039640fa73fce7f234d1086210859f0b4a302214ac29521264a5a710ce211d6a432a710c1ad1c41187610f861c9b533b846d4859f1b7d3b865b08b6d0b3a2d9276fc0dd01d241d276bc02708953b3689691d503c241aa764c5ad0b4634aa763c37d1825038607080e32445064e0c991bc87e30fc41e34a6b898629aa761c1af03563eaa75fd1150396465a155c2ab31b132b64b7818c93bb32b48de435193ba0d4275ec6ab260e063275dd1390392486a75bc7a11c393ad60d990e69c4306e48de493f83523fc21b2c3652f7224fc7104eb18a4652b2757c1b91cfa06848b14ead95a62b24560827915853a664d0823b13110e9674c83a5033642e2753c4bf0d4e4f4c25d849908953a8eb9a8adf07622d2a750cacd0b3a2b2274fc1950356461a151c6ab05461a2a74dc1ad033606c47c84e99835a0e961d29170986f06dc0dc8fc896b31c1c5ac4b2797620d3a274c4e9164d2846acb83af186d0ad6508821105693a2e1ab923c956b3a2c74c81c115693a6682781bf20753a5e0e991869ce339c42d68e710b46306a74ac2db26d1304e60992169d273f7c0dd91b69d233a448b8912d03aa472a748ce91231e072488a4e91838652a2268c4d12b413a3e0e0908c9be741846f981c1037e40da746c51909522d42742d0d30a32487272fcacd1592166c5624dcd9d0a397c8624d0b855262825f8cbf11b9933066608e8d20a6071c88a4bf19a162fac685859d17e12c1e58392289d1b07040df903e94b7296c74681c1037e40ba746d05903a6446a745d12720ca074c8b54cc5998a45e2742c1ad033642d2740d94b079139fe869819522f139f60d681b3033642ba73dd65528a624460c5849f122139de24b93e09ceb02340594e3ba35a38ec9084e73834e06ec7e14e4d83663932738cbf10b4a2faa737cbb10699081696d8205069d31461cc83b3075e3142736c1b303624002735c26f17610dd61ba81b1035a3e5a734c6710d0212d2733c50b15e20ea45914e6386fa0f22730c7710222062a72fc1a122d5389e4ee834c9b9b2f9c60185a1181136760b59608927f0d9471397b891ef2a346ce87c8855737340e581bf22ed0a7e155829e834723dc49f81a332e642a272dc39907662f8a72cc1b71fbd394e0d88fa29ca30d1c15a4e4f811a0cfa12fc25f04090a8615082ad0d1506460468105032139360d8819b1f91392e2d08ac49c8f19d4a864e438cde674a720ce431c8206e40dd8f929c8706cc0d681b11f3539067ec81b7217d38fe242846896b362ac5ac4e3b881248da719c2e9178a0f5c5eb4e318e6e5852717c6cb05d538ae89d922b06ae47c22bec6750af9389e23d847524ed08f60ac823c9c434a24237927e9c3f07240e390889c3b0e1438c49118126137243ec91110f9386601a803921dd319e33b8c669c2707548b14e0daa225a4c1a94d73808e35ca6f9d04b038e442a478c1cf20512046917840b242118fe81d88f12299127626e84df093a119a1b2c0e703ee204440987c90c7e0d926cec0471b392d9e264924489d30394274487d96ce21f482081df22012c9e59384e89bbb039c06c907c9b9b440c0e291369b9706fc0e481cb2319370e8a181c522092c9e0748b269b7700dc2ff847b2d7d36e639d841b2af936760258049225d35ce02480452059353e07381f699e7011c6794d4980a2097c0404d37a0f207248184d31a0ea45e40e9913899f3469c83a81c7227133168d381bf2271160e2c1908d2396071c8a84be5998a2f92679c0452055339623b8432999b1fb43eb97a8949b01345264cc5998a07040df901a998b426c0e9901e922321f448881cd039240a206bccc51992035a650cca120c9332607180dd1f01035e7ef80d720c9331606f80e701b23e222d7c5930b5d33068b8906b03a644b2650c8f123852a9602680eb010113a68d184e920e52a865528aa1203531e663c91e0992f0994135834e98f35cdc8f746858ce61a1425d4c71a88e1c94ae54c65a13a42f40e390209827304c91a4c33a28a46040e990809827102c8d94aa982b22aa25f2d01d2152071c84c4bbd850e51bc1754b2781b6419257ac05309060202575c0fd03ae5b8255ac1c7221d2ac63ac92da955b073c0e390a49553056c0a99128954f05540ae90a2954b071c0e690a095470b8c1084aa18392408a54fc69d27212a6e01c94a29533128c2839796952b23bc0cf87f5023e20041d08184952312a48df409d8a6a1314bb296250139) (ReplayFast.packedGroup 6 0x3f568bf81a51ff93f167ea81b103363f127ead15f034a3f5290ad2150362066c7e35215a42a458285ed0bd035a066c85650bda2c2068485e46178c2e06b40d88f98a42b06947eb52119cb20df47ce520fb1a6376a8fcc3e1334e4c849ff4f938d7e5d54a2e8f92a3e702846cb51ed8bde1acc4fb51e387b2103a8efc23b07b20c444254dab8b4a36aa8eec71d29f138fe71f842308d5476ec0a9472a3b31a7425d51d78606475636098eaa37f0f849c94bdd892a0c44cc08a07122e245441f934d22221bac5ee47138c761c4a8dbc5ad1b2d36ae2d68d8299bf634c6c04c61b1a636aa1daccdf076a31828d6c30318a529861cc85b914c14696c078abd304d00fe01f84dea34716a46cb519f9bae03fc68b4377873e1d141bb50eba01206dc875465d8cba35d229bc3d10a6d4676181980b340658dc9c351978e3a1d728c5c5a50b5635328c4c5730bc114de38e8536a2ef4afcd0b821f11bd24264848de68edb1db4189872f2b9d45ce3a099a6a29b0bcccf551418b4a37b289bd30b08d143962d28d288a6f0c5429b88e29a3f03fc68f4f879f0e3822480c1a121c91c4ea048e0086ef13d40bd85b706ee1c4a46fc6ab120114de96a981f0a6e211c4c9436786ce237a413c3d90d66209a897c303276a6814c22978725b615f2896d61f2656213a895c7372f55189e3a9823b07b24eac3134115824a0452893c4fd29e5449606e98052b89446e932914b0a76499a413d7dd104e547a888c19b0b310dde18987230eda0dda389c17b289d1c1e3838712a21f511c3bc8695145d44363999658a21702dc96e98ab0d3a440e04884b4a1ff00b434c82210d164afc25050f58f7a25f2511c69b0ede342c05782a929ce02445398a23096943be14299f6a1b3439c8de8195230d43461e09588a19f0f04a5c504ba096401284cd0992361433680890f70352474a862d187033646f2063d31f018d41c68b181d7223d40be8179071238d426684c9232978b42248b281e322012eb634d95b897572a9c55490c6944b2f145d683d117551c56c6f934e8e271bfc38a8713144942fe39d822515e942eec589454977317d439b811097672ecc5dc50b5a16a422c0ea903c83ff07fcc3b5073a0e6416a85ac1d92115428e33a867d0dc140be838902ea117422c8c681d3229d1a0e3418e32947b122c51e50a182ae056c84e50998816484a849d09303865142849d18d039a4142838d0711b96444c0e89108a11f19dc33f86e0a113075c0ee9120a0d745c483581d9239541ce8b081d92355101620291a8a0e3070c0df914ea0cb07040df9032955b2ab48125063938a53cc0175061a116453c0e391c6a0b30414017504f81f24faa7eccfd9034a458a826c63b1fed1876352861ca09706c48de50438e3a60fa81dd9630ef11136227844d00fe5cfa81cc157223940de0aa9140a05f45bc0ea912aa05b2a7c0918f66a0471cecb1b932aa0371c24294474f83661d3a40bc817170140363a5874d165d080e6008203181d29ce539949c9ecb1a547b2500b8e463fda6f1cb4b1bc62e72800c67705d53fde3a096310ebd33ee67d8c289fdb0eacc824febb09a2c5a7f4c3e11d470f7c56b48398eda20e2422c68d1089287e34a8a1e848f21443de824698a331447514fe787622b827f1c2652a553f2613e802e9f530414cea4405a41a10148cf4fa78e4a2112454c4951152681a7d0cacf15a618f45684f9fa0d2077c8954f978d3e4d825d9cbb3175609e45d64f958cea19f43714cfb99f62f8a7bac6bf1eea51d27c9d755016a024426e4f879a5a07d46b04f8386a6512496d4de39bc62e82160c3e1286644d215fc2c1057e0b0c7c142c185823e1a714c043095e12a47144f918e820f5c1899a0d25513e2635e986a9eff441482281c722c13de6246817c9eeb36dc26d4f71809a014c26f4305860a0c1c0404f6f86120c2c0404f6d982e619c9ae4f678d3a66aa7b2c68d145d0b56a3282d48ae318d42b842df85be4da216bc2dd05ae18e2169c2d305ba1a2a7b1c1db20bd3d76a3082bf058641ba7acc1e303ca40fa11cc47104713d5e7ab8f5903aa076481f4f59a0a6077c88a4f57a11a45440e9918e9eab106423784589ea7506490b493f927e434a7a8c49f321d28de412906311e344940e99168904b209482681c7221920960e081bf20711eae41287ab146e072c4784f4f892e51927a6ce551d72073c71c4e558382071472a461b81fa186a78ecf1d1db63a740ee8eca9d9b5c44af482e326b5358e6b18ecc9d6b5494c074d639d6a358a7a4c10b2af53d1e5698ad7158603fc5604f3bb1926342749d5031d2520960b9882498e31a3463840c581ba0312501c15d1405186e0aa861a882716f42094f37875655ca799c1532c391e8e07887a29e5b174cc7f4aa782b22a9a664c0e719913ca624c99ce8457099c11543498e120d224ebc38513ad3c8e0ab9822859f1d641674f1f8e865542252c6a50949194e13686529e3b3c740e281d11d553c767a581c31d7100568388015205e072482c4bc587b20f4c5e2468387be1a0a151d76905453c5e1ea98d69e2b2bbc56f80ff15b901c603892169e233ebc0db909a9e0f3e040db901e830702240c142c185823fb2666c0e319990a8e15192dc9e0b43ac0d0918e9dc34f4c2448ea732d536a67708da90b5616946d14f03a1fe06dc80c4eff8e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4da402180ef05a920de2e088369b332cb407f8b3e9ae32df46b7c5091671031e05b98a100ee031a5e2cabf075a2b5253fc04314fd1d0e83881c50396441a173d02f0e862f146e59108840b098c10240c7af0e02d405b82e7004a031a6b6c7410ebd2d660e88bc495fb2bf45ac81dd03a207948204b5995fa424c8b781d920d12bf657e8b591ec645925acc1c5039e412257ed093238d29fec5082ad250129ee432992a94db3c5c534c3d7158529561d998be94a30ab4c504a4fb1a62df2216c477085928fe1e7906a8cc729fc3314a21872a459a508c6b723f1281694e9136936305cc85a499fa17e5e5a46ec3d92a3d218e7b88f50884f009c21345ff895a17fa3a1c1c521111c361ca8f908e0f28444d8429d8e821d0a0ffc29d03fd1bfe29a88628d031d1c53d46798ea62882338c7731409109e01084268bff038c46e45f981ba267a2fbcee91cf917d63828b588a5f539c75340a9836e29b2021c043015110b625580e32f2a030e9e884ec8087010c2148e68815302a433c8671085a177c06186dc885b1bfcb3c87068187030c054423196b610b45c840a98152010c2148e69046214bcb7c8e288a5f17d42fb8a5514a218f45274231809a014c5348043085239a47128f6b1cae12a457e8a3e81531bfcb3c870d0bee17e4054990b0b0a4c52054cec1008610a4734870d0cf21a042fa86710bee02a476e8ed31d9e12a436e85d909b23b642618d6f1ada18f46b840a99d82010c38686790ce202a478c85e7262a141c2c2858d0b161ec437093bd060a665c1188e29095203cc0c78f1a84631a0433c84d9008610a4a068e690bea17dc1188f6b0a5e3baa118c043264e2214436842f046210647b0452f8bfe373c6cc42318462010c21485f51b663d7c29793cb1b1d36ce021841925a25efc7768db3098618f486c4f199d8219e4338870d0bb21b72760c70d0bee010c2148e690bf23b04c85858528bd3b06386848d0bee17d4cf097711d82010c7ad93150a0e3c6c2549327110a21b421784191e314c56021842926294c9e25484ec9c2b35e470a8d7aa64703e4b46470d808610a473487078e1a1c1ca2f5321ade60d2a72dce5b15aa0e6c5614f5b808611bc23b8f5aa63f15840a64ec181523b4c0748ec0a63b0f74596531984d20d2a98ace6928bd08ae157822aa61b0a9cb3e5309803a019c09553058d365a0a980c18d2bea4742712c06b1c49354680b8d5121f94bfe35e90aea5cf59cc857508fb4364b9cbd2908e8ac71fe4031455b8ac6156c4b752fd83d659d2368c6d12a010d5e1ab9144a5d31a64989460b8c1605f27d4c67f0d0e19dc7d45183938a14b2835d06b039a070c8295129af063882721ce430562391c996822ea097412c0ea81c922c1412e88e81c322093dfe7bf904b20b6074c88e504b838206fc8184c398ee643bc36c868a87771d3c82543b5876a0ee41dd8c389f3b3c1c7ce81cd03be3c4286cc47108ae52fc27550ad85863c1e8568f069c27460c9748e13223d432e34f86bd2d92629a5f0c17b17c1419e83381d322513a2e9008e8b22a11b5e36886d72ff940e662191a89d3f539c81c4199a1b23a7c0cc90caa5df441c0e39046a5d307240e19106a30746d48a381bf23054ade06992b701a142be0be96030dc53e6e841914703a6460a61bcc371f36069485751af8dc6430e0be8fdd8d76195274dce9b218606dc7ee50398e664f4ca535037a07240dc8d752e7a11e18acd0d4fe1a5ce2f827bad61f092e4cac7ba4fcd9fc23f340d8916c9fc3066c0d28fe0a5cf05ec60c52e385c21e4a96ac7412cd61d82968c477324a13b2917d22f1bad1d0e3a3874286af0d5c8fd52cb850a2162963d6911cf94af687081b71ffd3f967f292b5837606e47d54ec39d86069c0dc90b8a56709fca674fe5a00a06dc8734ec3a30e06848734e9f9d3e067c8b841b583263b0c7f281b5219506660cc90b8a547434c0d691a6a52f06848205293834245a27aecf5d243647bc16290748cc7198c122528b8cee504a331c66304994a262b6873b0a514a163b780f331425b64a994dbb84b236ea93dd0d7036e3fd286ad0d5036e3fca93bc27f339543ce38094f6a15b06c40d68f7a9fb31a7424d84ba939f584425d89cf07213f1e93b90de9a6b13ec2b647438e8634d2232c5690ad61d642324aa98ee6660a553caa715511c0637d87010ad53c8e79181a503423e62791cfc7036e42b2739c0471e45346e7398d170b4a346a739c5ab31d9323664885a5191939367268e731fb142ce8b281a12181426e2a9941e975706b40cd90b295532aa45d581572135092e12590f3252611ec93d527f89ca092e23e927e819f0934125802500ee033a0a2d375028940e60ae9038a50303cc16e98a6a4ff11dc23f9284a1e711e4240927ea13f00d401c90f29f670f743a693df2d0130fe2858c3e833b427c883819d1f65333e1d58ccea4f346a40d690d4a4ef46c40d48ffca4af11f43e54145a6a204bcac5814494230e645084a2d945a14aa8efc3632351010635580409a3b3474c55852a999f0e641d98ccea37f1d4435991de9997281c66551678e820c4c1eb967f22cd431e1f091bf2546669a6a8c19d232924267f081b7218d1e0e4848d5087e30fc43c14d1f9a3e3552922c71d2d5547ce8f98c76a47f0d8c8f2522f8b52364a916c3631ffd457e86f81b71ff9) (ReplayFast.packedGroup 6 0x9e6611827918092bde09d9360953b441c832911e8fa743643e940198ba20062519c04d009e40e2340c5370d011e0610b8780916f22dc20849b387821ecc99d8780919303e428c811c907349144be4803a1b2053a3f7c3a9309e51041f5465d8c96500ca8897ce8a1f28ccab543ed88020e3214bc32d1b161ecc1968d8b052e63c4669429796a60cb46c598391aea340c1f68d69052e36345f492d7122e20fc401957287db0fb41968d8b0a1e1b94669450f87da0cb46c5865d1b0a143c3c08c548cbb2d4c1968d8b27f235d42cf8d828a1f340c5a9832d1b160c44464869b30650fb65a98d3d052e36345f483ed1b121d041968d8b27a636142878cd329e2214c41c8d83307213cc6ba450f865a63c46c54297865a362c3d7850f1a7a340c3c08c550cba326c4d9829704e635a4b348d87237e502c669465d865a362c3d7850f1a7a4d5437d9678852f0cb46c58d83092a1ebc2878d3d0f023154681876b193626cc35c82732816334c8df83a9052e361c6c2875515ed143e6c4832d1b1660e432e432d9b0616945a9413787e61d343b3872906220eb454e8b01298a511c3bc86570cb24cd47d98917123a04dc41f884911d62194aed832d2c6a55c4a98825703f6084c28787ef1ded2c061f9874d12162414487884925422194aab9549039654c254ec3ad0e525d2420786572d32217a336c3df0cd91a061cd827727464b3442e8853117a212418a83d323c61c744718279307a1a0417c82f71539025ea6a809701a52be6c1c965331d61cc44ae989b02fa1aecbd3848b004e195403b92dc95ef1aec325982c8ef760e434d876f2ca64cecc7587311bbe2572286c77b0a1a2c023bdc5350ef62c0a286c50d06f22c32286caf92cba59442868af6a7531a543bc4a59a01a29645c24b0f961e2c429a7d34f1de94e860dd81b3318544b62e9966922594c2e0b3816121e536e634e8a7312d119eea3d8497109e1374be1930b0cf619fc6dc989aa72b1bf4387852ca72711c49fa4fc985023f22864d3932192407c0ed90a8a7274e4c81281c1216d4e4e0e781c52039030606e84c5018140be29e853b2491295e6b28b4d14ae358272ad78b24bd36b635f84dc97ff395475f4b59969a0f4459c449d8d7e1272173d02f16b20b9a209cbff1b5a2ffc20985b90b822fda6afcd2b1c0e09e46af532183d66162834c69f20d13686c6e9877264130066d08bf50b6e30029c5c6550db94e1e5fc8c0d1506305a163c0bd058d1cb62f6872d0cf11f063e0955ca7070f6c1d68311065a4d8409b968c90c7140c1218862a6f30e6c1db4da18b7616fc6d053618e8e555a8cfd19f1a99025e04b868aa6bf2c84587c1f5161d4d666be81f51a01432e35e90cb33811c1e1c9953f0e0d3fb60f78feca6af1d34560439983de0e64cbb4d6f96fa35bc5cf478187821e025f0c7411bad1e06c2886a904fe556cc52878100ee0994cad4bdb82ee2f82585c17702f62f6a581cb0b16022be4b288af730b62c0a76dcb81165e2dc413c8b40989b2f8c6148c4d18113956a4d8d629b33366472a8eda9b5b104c6d6534faabe1eaa9a5c5c1268f16f45fe52e382ee05ec5f1404380864b8a2adc0430ab51b4602186d08daf010c36b4f7580863dd2865c04321953ea60218fa89873010c61c4aa980862aa284dc04321354d160219486a1ff010c87f510b8086442a897c043225d2eb60218bac94e7010c53942a180860a827cbc0431f2d0b4e02182d28547010c15153418086629a75ec0431d7932b60218cac853f010c14f44d18086134299fc04332ad36e60218db89cc3010c7304219808608625dec04317794ce602198aa8f27010c3c94835808620d299bc043329126ae02189aa8693010c1a4446d808611b22fdc0430bf5377e0218dde9b6f010c6db532d8086520298ac0433119278e02189e2a60f010c9ac52f380866032972c0432ff94b4e021999092cf010c4b352d18086589a940c043308947e6021981a868b010c1a251c180865fd24a2c043128925be021896ea2cf010cbb4411180860442084c043021144de02197d68687010c1a1412d808604b22aec0430ab924d60218934a1b3010cb1550bf808658a285ac0432af9424e02191c080b3010c02c49d78086275a844c04325c941c602192d2a0d7010c97945478086151a834c043260d3d3602193e28d17010c345471980861c626cccf4d1d3932ce6cc8b7897f708a46e94bd9983232cc6014bc997b22fec5fa8279179136d66e98db51ba9258e18d958730a2258a53dca7b12393e461d58a071a553dc6021877329a6589c2004f6b87c2593a7b1cad10b822e227b0c7410e9a2cd27afcdcb1b662b5a7adc37300e13d460a7814d004601d40664f1b83c6447270ec0430ee21e5c70e4f1990925572776c1f517ad3bae5e685b9179d37ee1299256906f20dc6fd4ee982ee63cc6af4edd839a44f275bc0430ee23ada44bc89711893b665a68537167136ce6d98acb0b722b32514c75f14521d8272bc90f10ca395a769c3b331653b3e12b915a9ca31a7c13d83031ca2330a6fdcdfb0b76382a760cc110b72306a6d6cdad0b8e2fe2488d65512213a9e09396f29cd30f6c4c94e57b26a34b2714cd112d3a349a52bc17714ad3896021877312de521a6e7c13b22012ab655698c49b9736cc5c285bb171d36ce2e085c716fd00469aa801085ab)) (q (ReplayFast.packedGroup 6 0x1f9c3f693d90fae060c91285e108fa5a3429a853d243e082c90e84a914123fc407897bd1dbe21bc15c420bae5a52cc83a8edf09825d820c1c153001645e407e81a1023a1fc445a87e70ffe488c0b785db244e075c2c982830b5e16cc0c185350a7e128c2548ff120ea487cabb921d01e2064657a8eef133d002e911820b086a41d400584cf21a5002e2d3843520ea082c005921d244660dc3ec851f244a17841528ff1095a17e490f94b30abe06422d3d223086a3b7c83a820b0016487402384c10b4e434c0b398370fb2147cc21922503225e0c0ab847d1fe200cc25685f9277e487c127932b15ea18c4ad38a8a8b4f488c21a90750416133e0a980f90d7110d610592231e1a03b485f97e71fe21304bf680e121a6054c07c8435243e11c425bc4ad036e1394cac811c886b03b4bf690d301f2054c78690bf1fe25f9c6c5820b0016487402384d5099e489c21a84b701c2488c2f09843036e05bc009811d049e3bbc3f6938d08fe48a225bcff1308606dc8968f5e886b002c90e8483096e5e5a105c00b243a3c34283983721a6145491285db0912082c85f86e72fce1b34be88497096e213a105c507306e434c28a92250bb6489c005921d244641d476f8717243e5e5c251800b243a141cc1b90d30a2a489424485db0836082c29a97d32f15082e283983721a6145491285db244e41d40f09223098e23bc3fc887909c5002e214820b1d0a082c86980f902a6488c7868753001642fc0548ff08017488c10590d302a603e43a985a708ee00e40238edf09ca4efc4428883049e1fac4368f33086a10bc192820d00164784b0586468ea71304bf390750d731804323cff110de4b7a300c1b72ace5f32105d2230b4e10a40238167306e0414a70850703d6180491385db2fd64894a5597832caa13f40ab95791fe241d476f85f9243e082c2608c4b08c5082e23b803909ca4efc4428883049e21b49e78435014e17f4105828d045a4782300d8370a0e488c2d3847733e241d476f81e1098e5e022d3c4a30956165ecec8ff0830317ac8d3811b234e00240aa80412446179c2da8f0d02e6061c3238ff10b2e16540c08541a17e41d20c0c0e727aa04f43a9853501fa00240aa8d4f101e21ac40687ff27b215cc7858f091c5a02242d39761243e15040c086b904ee130424294b308c622544488315243a105c45f88e9095211dc30084308c8f469c0aa80412446353c40687ff22f2039c09e81871fe2179c0c1818520ea57a42e98c1901fe30722d9c0e1034a021c25695eb0149042628385e12e0644e42d992250a6a173c91185eb08fa0424c1b921f22f203f403187f50ff24f3c0609075338e57a40418ff101c20694bc945b38b66549489c45b38012469cc1b91790266075c69892270b9e28acce34109a44611f42b091390a6a16cc08490d28b6714548274109a44611f42b091390ab2157c29a8f0d02ce06448bc83890a0e5b8c2af81eb0211064665694e0823745e408d828f02e206440208009157e07ac45990d32ed6235c40e87d90b6600240208d3d0c8d22ce08d80410322525c89c80091a7a24843f4880f0c8f35a40fb45b3901e20641b48d3304de2c1c63c428f83da17aa0c8c32506c6046e6c18f52808307b4951819b22f206cc90c976b03623fc47a9837d032100260f68f0d1aca331467c8009217e67c449f400999a63fc46c681ed1aca331467c8d8b2272072c91392231b0e35a40238ebb1a7a12b402090d300124e349df87ed09822484a3c83252b6500266b281ed198a3aeca768d651d7607b467c8d8d227234f466280470396489c6b48cd30082434c07c8ff1244612b46c380090c8e1fb477b40419fe2488c2568d8b1b0e024c082976b3182235ca46818924320cfc8f081eb1d6e010412895c323dd01063e492ed11660a3c1d885b28013291c91490d301f23fc4283804102361fb432384a3095636d490e91e1051e122c22785fd001136d625184ab2bb24872523c25904aa291c8f04041a432093c869832923c201049148255148f2a8c8f74041a432434c19491e1064a141c15d97090c26291c02095d899a735940f68cd319f136366b281ed198a360c75d4d8b9e1a00cc6c4d0bf1fe1361e23e847108ee489490f921d1b0b13542a694b29acb359491381cf038a074483a91792436042ca4a809303da3b1c0c44d65a42e3594a4a4d8383da53b46094d659aca07b4015802301ee040c0858e7f22f207040e19075243635a46c184d709aa488c90f804b0b9e5a8c0a690d3244a3c3403e807501960b8c1708a8b2ebe141c49c97089b07042c8bc81c120ea040c86980231aca48940668075244611f40a685352e7935963748d649ad3039c9114d6582ca489c0e2939b22f134f60aa81592272340ea9290d299a73c3485f486f82da485a323c87909d90ae60a980f90572047412787ed0fe226fc57a886f114a48a490e84350c8e4f925b3cb6720fe4934262924896cf2d9c83d84c320f92d9e2638b66993740bc92348af915e40f2121c24308012fce34d92f2865b0cb42dd8bf28f831d4c3e04c559806338409b8d16984710044d782ea83cf17040f34c059bb2300c5b983b31b690a8634e84970d7e51d48b382a129392fa634e989b1cfa377cc754b5381e64c32586c6cb0f49061e2568186960714542bf4b019aca3582280c4c70a011b1e36686c72635) (q (ReplayFast.packedGroup 6 0x2474432958f141e62f44e683af140e289a010c01d09a6006c0c4806500ce07e43b7801f004201ac3d9983927a64c242258e5917d25be24a3c6bd0d15134e4a383bf03d64c1400e801b0316134a4a3d453128e019c00e801f025201940fc801b21a24b7472c4947935e019400d87b30ef602c4a298067003a007c094806503f239621b5c04d009e0daa4a1d15703a6425249fc04d009e1eac4c8493ba232415c0e9915c925f09ec18186c128c518161fb8604925726a44d28989132e14dc4c64911847650d239eca8708a62972302c73d0c0a4b4a458ca1d13c208ec53c4637a4de1314935457b84e647b2273c0bd1d310dae3d58996803f019c03281f90c6e25dc1b5801f0d521e1431b87b312ed007e497836b00ce0194034806b06d2007c49d83a9146624aa00fc06900ce18dc4bb836b06d2139c31b8977003e01a41a5969b04590dae458801d00364b84027892b009a1eac458836b12fe1e6c660436b8c6e25dc495836b077e15ea1b5c067009a013c034836b1efd22c6495804d009e2254a29887c8c6f013431b804f12562254a2987aa912b019c03281f88c6f019c03281f91256514c2da889512fe0134027887d079e22c44b6863712e223cc950956091630134027887d079e16d444a897f00ce014c00e89fd122a21443de88b112c225c44b2859d198225642ec88db29ee4abc4be8129128e62f449748b380a601340278a368c6f014c02886370c7625c438e983d128522c629a889512ca175c16685a1129d2256033806500a6007400d804d009e5a9c4b6837912c224ac0fc88950ba625440c58453146d2256032806703f224ac3d8804d009e358a2c4c6b5143d159eabf94f70a56159c39b873a874717242df8e0a856b631c131cdc3039606fc8bf40c98eb21b149ad954d326e098c2468c5b28e2162404084b909be1364ba580c901d603b40778675056a369c7ca8bb108022fc46fc8e3b1dce337c2e08d950886327462b94f91a090d8618a836107465462448c64b320121be3d7933a903b103c9b592aa8edb13cc3b647ff8e3a1d141cd865f10be23d445b840f0822356c95480e5090265523f5cd070b4234a23ebcb310b422ca23a9cc350ea51f4e35b942c8ea71d4c6678b4a8ea7333c1d6839b16211c5e34f8303340607f4159456fa66633d438b856f16421dfc39993968e2f33b459085a50f6633d235cc85512321bca333c5690e0213ecc9d94aa8c8f45ec0eb913a8c7f328470f863e8c631aec2d9c7b30ef516c624d80ab0975169e06e80e3208257a47e14597aa4a21f22c8c3e319fd15968e58e8f231d152ea7b952509f64a222a0d149037e46ea28fceaf269d134e1df958c899f1eaca9290c8835f45bc8c281ab035e42dc7e79525217e1eaa223d4eb2b061d5c86c44358fa6155ca8343a38c76453215cc68d07664fca105c667161106460cd93d48083040c020814a830f1bec80d418388e65cea0c0c4712f7105fe07c81ad2ac904b626994b2823f2d5459d817f1589046e51c9757171e16fc5b7410986825442061c2e303fa5292005c3370e31002600591390012030c912815b1a05030e00591393076030cb5192168187002c89c8f0d0aae152c38c81eb2ccd01062ab854b0259002606191a70236030c8d38009023e489400591392446179c0c385511fe201042608165029657a4015978b0b21010606191a7008200249118d4f101a4f640c38ff101ce3c34ae285408187047c91292230bb6489c00591390186155490f84c308e2012c2c3804f0212164c8bc95250302434cbf3803520ea3b7c0c184e5277e220c12793cf2f665f347f84109823e489400591390212183c8bc41818216013c26f80ed302e2442084c11f244a488c2ed9227001644e40618555243e130c23885870b0a14d40b281810b962fe445c884f10ce5f240844181801644e408f92250186155490f854b0b0e155c2c285350bb6489c9118f0d03b660ec83a871901da07ac96790d303422a4490e97791fe257a4c0c974d2fa1047e00591391a06047cadd91790302002c03f91388307128c2568596830315cc2f5411f822e1fa44078181234e4a8c6b4811e8303002c89c81610fe22294911847d2f3a2c0a08fc00903ed0426bcc84472439030e0059583227101fe08594ea801706049118f0d00163b7c0708d888017002c0c192250bc2047c869807f244611f48bc80c30a0e04240c8820b1fe20694052c0870149082e283816701e204c455593a50745064625184ad0f463fc2061c47d02ae45e407e81331e1a4fac69880c3095a3622061c47d0afe22749e78e37098257a4ce38ff1010657b203fd22308fa45e403f8ff101c2069404384ad014b030c052407f8a7a487c29a816722f204cc07897bd20ea3b7c698807f094612a405b8191243901fe29e921f0a6a11f40ab8167008e449426094b3243a144c03f89bf245236ec8f0820b04aa485c8f783411c1a5b8a105c03908fa476a03fc07f049e118c20b8a9a8307047c8698167001645e407e92230bb6489c0eb85930b664b7c7f8411f801645e491181830a2a48942ed922703ae047c90f84c30a7e172cad588ee823f002c8bc81830a2a48942ed922703ae164c0b781171d0a141c0d097972d16128c9e985650a6a23bc08f87f5064a200445881850b620db454a83c72431060e00591790342054c07e9223023a) (ReplayFast.packedGroup 6 0x2b04cc793632d024d7428686b515a24a0456399cb0afa0ef47af935b08c23e0a32dd98f26b9195e32b83030a19190e25e8ad5094a2414950803f15ae190c3b990bf0b8616d425e8ad5094a2414950803f15ae2b04cc7968126ba1ab435a8ad1158e467426f4657897a2b542528905254200fc3208ad68c871434320d3631581170e25e8ad5007e2b5c25289052542660456044bd8b8612f43d9967927a61bec55d8abf159e083c01f8ad715a61d04b1d863b1f42500c989923e8b871aa425e8abf007e2b5cc1c87b315921e1456983c12cf62b0a25ec4bd08be2aea25ec28d007e2b5c25e869b0dca60e43d98707158629a456482752bca2b342798931158112f6569872130722b22252c9110eea12945678725288e53141c98bc51cb62aec3b9827f097a470456344bd959e1a3439286411d4262f40f58acf0536082411184bd1596129c7d044bd82e61aac01f8ad7267a170c48c891527fa4d3430484290c8612f42478b091599190e0568e4f0a52162c2c68066853709fcc5e829b2f062b62320d4d3079e1dcc18d803f15ae19045688ea12a1e2b2c3a5933d2a962b4a320c03f15ae4d7478f8ad2894b129455d83b111ca4ea2252c65b0ee600fc56b877504fe08a455f8bc50e521de432b91c115a619041e793290a1a0c0c9da95e90949190601f8ad70e821ca4492892925aa57442089335081e0574072891705e622f4b1b875f15a2190432197b88cb700fc56b8775158629a472d873912262aec4768abf0e5258bc18993570cb5244e01f8ad72b5e1624564947b158d23b69608ea091cb1c7456948a7b17a07ac3b8869f0d874b94730403f8f6200fa2eac06b212500fe01f85d3158223b456a8ad30e3a229c56585d50d8618ec56388e5307a14dc47d88f5158623443de805915062f1456894472b9a2b3a453c5d1007d1b0e36185d58baa2b12361c03f0d86174456546c395a62394a0488a70d864e12453cacf158e2b4445388d111f652422eac8ed124e2b5201fd66f159600fca638ad111ca24ac56384530baa4a3c94d932b122524ae4768ad50ee21f7448849278b422b32489d12b1f4124467258acc8bab2b2c5688ac72be24dea01fc03f159617543ab88e509f6531c9ba85852a4a28b201fcac111da2b54569871d0d7a531c3b8853715864e2428694f9157641a4566869f0a6a16dc56396c9280e422401f48e595922394476c7ad0d7a60e43bd8e5e91cb2b542ce8acc8037006c8bb48df80363f2246dc01b230522ce00d90629163006c816430580360c1244ac01b1edd0d4600d83508433006c10c4671803619c2091c01b02451d9600d88de8147006c051473d80365eca329c01b124d181600d8b6889cf006c32944d38036279224fc01b13c5126600d87648877006c21d44558036277a0c7c01b031d110600d975286d7006c4ed42cd80364e3a110c01b13ad081600d89d48313006c4e9417b8036239204cc01b1395020600d849e80d7006c4e3406980362712017c01b005d019e00d808080cb1ec402cc065077a1af434e87710dc61b74136805901ea0c3487783f72ad647049d897e72fda53d410282f080b30c6c0f587710bd601642a3966e80b317ac03283bd28160c6c00d86bd0d3a1b7424686e304da1dc46ef8bb100b24ec432a89cf097e184c3ec872a80b31af434e86dd091a1b8c3b883f731ba163c2f384bf0f420162032c01b063607ac34e86bd0ee2019c0328757135627642818f4c80cf1af4c754065863665bc35e869d00ca586cc5e838f0cc663746d086892de622441a58265061a23b4bd686dc80cb01940f5869d0d7a1dc497280670eaa3982033c01b0ee21af434e83870d161264972831b32de07ac7498067040e0864184830b1cc204143d08e2717624bc42f2406780361a74c6e96f3069a0d2c0828265005e0c3411080792715019635e89132ad247d438493b1063665bc3b8809929a6527457d831b0d3a3dd400d8da131ba1104b798469069a3ca482c405385423dd2028c77515822f542d28bce809f3964720837d1f39013646d85d6803f3efc0e98f8a803b077c889401b912a006c00e818b003d00860e5905e803f0134027806700d201940358051003e26b41b48f7e803f0134027805310fa0f3c3d585b500a205ec16685d700421dd400f806700ca01a403585ab0b4a1154532956128fa245454087bd057105ee010801f0b5a1694525405386d60082028c0512d4e007c029801d003617442e987b10316134c0c489a1132e26444c6899d08a605ec8c841898312134c00f87b100421dd40338065125e07e41e499a283135a9c02885d10ba60622269c0510ba61744b5380210c0a06241b5c01f0b4a26720c4c065003e019c0fc801b003a062c02788b303de134c458873d031205dc6e78a168313006c00f801d0316134c459804d0e7a114c0bb89e709ce4102028d6a70042014c026804f06f21ec426f936d112a0624302836b06fa358c00f805300a226244d0899713222604229823b076647f21b5c05300a2013402787ab06d624fc4c489a1122226020c4c89506f201340108775003a006c02781890f5624aa269c051009a013c49d40218042007c00e801b009a013c2698a3b112a06244d4887d07320f2449783f889a7019c03281f928a600844d4804d009e1eac43e85b5079e3304010801f03de1ec45578ab92982)))) (q (q (ReplayFast.packedGroup 6 0x12946294505843e0b3c64c8d811af61acc3a483e1266a246441888dd1a01129611499891c29110e1678c991b020f8410f8d7b26ba245c424844308bf33444638d00888714146c042c985923402167c2cf1aea0b0427a876b0886334410f8d7b0bde34046be83110e461f045f3444388be0b0437284431afd117e69d93590afa0b3c6ba8d010a6e35f2167c2cf1a760f0c22f42cf9afa0b3c1bc8d81043e35ec35787731a025a0448b8915117a1ef4a488d792a52314c4be86e51afd0b3e167845f86f23602167ccd10d82087c6bd8be707c6340409b8d7f0d3635f43918c9526ba18ec31e89171af21cc4aea86e1075246b2119c1f31451087e22f86191b020f0c69d82cf19320a1410f84a50eb2334435d8d0106c62f9c09b8d7f0c2a2fcc119830307824d0c7239847160a3b3438b42339af2334409b8d7f18a608cc10787b323c90b3e30c8d811afa1d0410f8cd1226a245c45e8d5b0c762f9c6be87412a9a0b3c6b3461986f2087e3208d810c861a7c3288d790c965424bcb86190f62087c448864b0d3e5ad4331465199a235f468085ed1aea1c8c160867917cd190e62986411b021d546ba8cd11a022f9c6be83a92aba211c3de883d12fa065c6bf86151af119066688d751afa2f9c2e38fed16a115f66bf81eb2cb1117e22f8d7f0d3615f46c087ad330d15f622f8d7f0a0b1a6c1e182011a75117e16084438b4a2d4214cc71f0e820f5c1ca831314421c34b6b82992cfe19440ae885d11e608342078d5b01ca19143e343c38f124d62160c3bf1bb20b046ed837908850efe6eb8b7308be15f467083c318c614141df8d168afb117c1c9815f1a9a300c287c3d503de466c98145058582376a22fc15f1a9a14146ec850f18c652e422f86a90e3633846eb8395062615f46ed8741298619446558209060626e22bec5051bb2143c63186a90f5a1e12287c5051bb2143c6ed87ad1081143e0af8d4d07ae14146ec969b1ba6057c6a6869b1bae1e1cb6b81eb19c114162828c631a2e057c6a69417275a243c4be8dd68a0b057c282919f1bb514160af8d4d1a2e0f4434f839b0ee21ec41bc925b18060fe46e483032502475c09d942b28ce053c8a543eb841250721dfc15f1a9a0c541e8941710a621241bc8993180604ec6e442c1a33e057e0af8b7285731af4453415f82be0fac6558dd70582376c3a09135122a1ef41df8dd91ba20ae45fd8c62877f375c1608ddb0e820fac6559135123220ac0af81eb077e141463197dd303a35da282c15f03d6433a160c15f03d60efc98285051bad057e1df8ce118060b046ed815f1bb20eac0f791df10de1ebc3c08d7718c602841b195851fe5057e6eb82c102be376a160cbe107d632ac67083ab0582300a1dfc3eb19560e4c1df8ddb16e6375c6018741058307bc16043bf9bae345c1df850582be37621dfc3eb19560efc1e087af19c2318c18887ef27a6374a0afc15f06f237221f5c3eb1bb60fdc1b3850507d664cc6ed45059bb2110e6e4815f1bad0fae6018d170a0a0e4c5b9844318aa37641e08c6318aa3764670831107e6190c430885d107e4a841f5935d0f66374cb398dd4888714141c98b73077e37642218dd3288e243c43299348a0b1e245b9850f0636561c0b981ef0dca376422183b312c63014961857d0a0a37222bec1eb0ee6044450387590d1d143e5b98ce118aa0eac6ec83630f6648d2282c6c1063607ac14287730d3e41a41818cc330a6533404082052bd21c6455882ea82bf057c6ed8d1707ba300c483891d10ca15f20afc6bd0a6a300c38e8d170a6e0f6c09d8d4d0a1e32aca7c8c630c8241a46bb865b0d5a33840f5831b317a0ef40af87071c3a044c2824707877a62f418d81eb0d7a41a48a296c32b4e53d4ade8bff043a081475b46ad875a5574a1e92aa8cb71ec432bd4d32739143e6018d17027614d41fb87b10a1d194618983d7072a50bc49b464399c20eacab88c028c8319043d982168c8319046ed80650c82376c13f87730d56300c3d886bd2382475c04b83631b4652bc65546419bb231546ec87731a2e08a46e98b730e4a1a34601864119564b446d185c9076660fa320d4d30f12170e15e84008afb64ac5b94443a33e315468b874d18060f8c1148c630d2a0ec42be8443333115f660186af0d6a37546d198250d1e410c6eb44bd8f66594c3bd8af90a5e1c0c33f9807072103262e780c8894b1aec32882412a3512462c2849106f22df2248c58516f215cc3a0931d092232cc25288f325424cd49ae879116ee16d435a80c916c112963a092a9232e2c5c3728b7a8923161498e8b790e8215cc31d841f266a129448c8917122a2dec45e885125522c5c0f586e5167e1ecc34d9653274a1c1ca038b5115ca65442488b60894b16145bc871d0c76107c2b992d4883f1abc35a8b772a9a2d82064c461019100fe01f8ad7083e143425e8ad5094a24149508640883f170c56884bd15aa129448693fd007e107c2da97571ebe532cc12954d18b62b14567863b27322b2220fc4bd15aa129448292a1007e2b5c20f8ac7168e2b4a20fcacd0b862b442be86431596173c3ac98252996316c20f8f931df62b12321c4bd15aa129448292a1007e2b5c3a585a1158a125c3c8933714d1170e25e8ad5094a2414950803f0cb62b5a2bec03f1e8e170c25e8ad5094a2414950803f15ae1dcc13f86430cae) (q (ReplayFast.packedGroup 6 0x145c73281672c120d0c752410988de21b43ea887110d200e40258e83008e016c2f985f11e62138406a80f501da03c40308f011c8a388c0ae82572eba02147798f0f1dc60a343da810901f23992270cf3102de11bc43488730072012c741818f1e5e5f642ed8f38831f21c40258e83008e016c2428013049e01840748f01031e3c3a237c4771e6101b60368818868721a40258e83008e38442f985f101fa1ed404480871c8a42fc711406d80da022e79c85dd1e8101b6435889d00963a0c02d853b0afd012e02d85f10bda01b4795804b1cca040caaf853508de3cbcb078f3508f259b40258e650206022c1a1446f8686012c732955f0a6a040c0368f2b0bde17b47aa887510d61384045c5072c31012e1a1806d1e56016c2f795830a6a012c43a889d1eaa3cbc2aa8f3508f2145c2bf404b868601fc75280fb00da3cac01c85f30be217b443588411e6a1554797804b08de1edc2188089010e128c722808b1c451926289843286873b14a928e6506863cd430786e91d4a224479c4343aa4a39940368f2b00b611e428b883510d621c444e87f10afe581c29a93651d4901b6a928f3110ba3c042f785ed10a60584ac194eb0686221c0368f3d04b611fc324406d9c2201b21a1c85329d6560c0b095251c2220bc79e806d9e1e140cb59806d06861d64bd6482f8fda214cac188dd1d4a5494732803510ba3c0479880e904b620bcadd8f3490a7237475295251cca3b1442987ed11120c941b18f0e90a73cc42f8887710a6541c37485350aaa3ce4be38f2e90a721dc79885f10bde3cd423e88531e5e11645a78f0e90a73cc479a847d10f22374a92885d1e0203a44298535190652ca46ed4971e1d22460e281ad007d21be02d8b0290bb324c78748539cca3cd4b9e8ea4908311e441ac5f10bda145c219482f8aaa3cbc025805b105e11d4bdd483381ce3cc2417c5f10bde14d42aa8f2f08ea11620aec25304aa3c043298f3c80b7016c76281551d06056473281031e1e057479a805d02a238442f885ef0bda557c020960f0a6a141c2918f2f2ea23caa02dcf0f00b639941b181531d06056c79a8e11066b07ac21a405b80ba38442f885ef00b621d44178e832abe5a4429a81eb066a11642ae8f2e905f055c40ccf350bbe3d0202dc05d00b617c42f6881910d620bcb4896c11d06141c0ab84331e6a148c795482f8be617b41928341042a3b8a414d259228e0784841481795424302401d0e3035a06e48da47ef8fde200c0e581cf1f6a42fc81a4803a0c242fc80347efa38e44847ed81e1217e417a3e3d23b03c241e23e0c70b066e4d123dcd08b0f5f1ebc0ed81d720691ebe82481e12211070e83981c3039a41122bec57d12f91b0e3b881eb0d8662f23d6c8bd307a2ce23bdc96f07f91dd6a55931b1a6905360a68cc08e2f342c35380af0936009c07982a9299e1b4451184b52662112a340c7171706205c5c28b4112b6257c59787b117021c743409893303e143457388f5320e5ad238bd8391db51c3635f84971cee288c4b446c98d924c1a383c5a116fd1b961d68d5b29324aaa359c69f0b1a162c44a86e08d5b0c0c13d99d08d1f6144117450fa18663aa1cfc39f0b3e35ba1cfcce90d1e354c5be8c0b073e143a347c41f137a37aa33dc7b92e2516ee2dd8c2e8cc7173c328c0c92d39190632088028c8716d433d84128c83541ca92957e8893009c7ec84488a5313fc1918718897b2c6c57499a11715107e37283bf8a52107c4d98641043e0efc2d184bd007d19063d993f10ef62be4398894b0d82189c9fb44bd8c820f8c20f8651162e2dc45bc86432ac1107e32886410a6a12f458b895712a600fc98e8b7929821c8c3a08917123a22f44328d5b255218ec240841f13662b947f58411073a22dc0f982fb0f9512f6328869b0a520efc3d989b306c612f43608bf30ef6670410f8663280e173c926974b1ffa12ac9204663a8ce04bcc368f22897b1ecc20085a3043e1dec57c98130979194632083bf0ede16d42e085bd0f6600fc5fa89b31f261f745d1821f014248b2321cb2d1e32245a320c529077e27246f48b7d19d20f0463485a31b021ecc9f8877b0c621cc43608de51bc232c431e88288a530efc3d693d30d7a0de43bd821f0b4614a2313d8dd24a114a601f8b1716ea2cb43968b708943125c41a44258e421c8c38f8ce2883b107425084250a51186634d8bad0dc5053eaaf9507029e05344d1852d0a5600ac03e94fa8c2b1c74b5094c48afb20cca604505a4223c1c0f29458894b2f642cf8bca88bf60e4ac54145ad2205120cfc19f2375110e7578ef5022e133a1e1caad03723cea1cbc3ff2aa50d8685890b284bf3a4c96d827b05664c3c12f9320859f3504b3d8cd685930b040c68b0b2301087e1e186bd059e326410f8d7b0f62110c69d83d30592314c1b08d008593110c69d82cf1932087c6bd82f5072e0b22221c3c30f62087c6bd82cf19321acc680823b07b2110c62982f504e64ffc8df882f19a21ef4a058d7f12fa35f2221c21f1af60b3c64c83c31a0208ec1bc8d750d7a1a7c834844319a207ac1de94d3317a3a4c9b282c1040e2f9c2dd820502763adc898444387860de46ba87b1059e326410f8d7b0622506c313863b280e359a1e1c21f1af60b3c64c86b31b021d241f09335122e212422f821f059e32646c084431afe0f0c69d83e10a0a) (ReplayFast.packedGroup 6 0x28f479e408580023cd40368f2b0006399401a84891e62012c741804700b6384439e90bf33b212c41278e4501ba021479784712f760cca042d4b326561b142ed84dc800f01b479580011e6a12240258e831c22001c29a85db1e7214fc797968b2f2e52cc35197d3217e63a2003c04b1d0601b479580011e6a000c73280f9006a3cc402385f30be2001c47787f50ff21edc0308f2f2d165e5c351808b013a388cc7480852fce391204ec06d1e56000479a80031cca00d42448f3100963a0c023805b1c221cf485f824f1c8a03749c6408b80da3cac0258e831e62000479a80031cca001c0308f2f2f2e128c20d88ef0fea4f3c3fd881f0be617b402f847f1e7a194cb008f011dc6084c327828d2fc6388a030c5f10bde08e2003c0011e6a176c0368f2b00023cd4244804b1d06384479c81e103c6391479380ed2fce1b9c17086cd12725f4420d974c8007148cc1b40019e62012c7418573000e3b140008003011603e407e81391cca0184752408b800e3b14000804b1d06027472281e10115027679880071d8a00040c780bf1d4a016c04e8e651c2242fc71197e70982038c23e8515096d02fe04e8e6508fa5cf204ec5730006012c74180611d4a075c045406182ce11f402d983729c2141c19280610afd000e0368f2b00963a0c7088035006e00cc7328ee31c4603c485f8e4503a63a94c1b94e1020a676404688cb0a4e134c10d88b28003001c7628f31017e39940b3847d00963a0c02d8001000603f4752983729c2141c1928061028615fa030c47d00da3cac0258e8311362284439887902d23cbc241806108822bd471180d5319d0186451881f114a012c741804700b617cc2f6824f00c208540748ee304ca3c02000cf31000e3b1405f8e6502ce11f40368f2b00963a0c023805b01863914076809d00c64fac11b87f90fe6141c0008877306e05a47528f2f010e2bd4b458e23049e04c43dd822709ce3c0204ec04b1d0614ec04e8f38846f059c0368f2b00963a0c02385f30be2018c9f587f50ff2141c3db8877006e00cc0b48ee3046e388a061cf31000e3b1405f8e6502ce11f40368f2b00963a0c061812d006e00cc7718e2301e2063c03193eb0ff2141c0608237b012120c797418f800e3b140258e83028714ec045412d81ba01b4795804b1d06011c02d85f30be21edc0a187f50982131409f8f2f0a6a52ca061c0bf1cca11f42b9806d1e56012c7418e11010602140448e231d4a60dc08299d92fc6141c29388b3094610fc21c84b327d617e413e8535216a3cba05fc06d1e56012c7418047006a03e405f8f39018614d429e809d1e5e391424194b3025a133406e84c1028602140448e231d4a676475e97e2828717cc2f8947e8187012c741847d11de1ff4452886e817f012c74180f908fa14ec28a93ea800f3cc423e804b1d06039c0038e65017e3ce429d81cb2e8502fe01a80bf1c46030c28a804b2f123a0a061c04b1d06071c0618e4510f657a40b484d51e5d02fe0258e83006a016c0d480bf114a050c0e38e45013a2c0a0a1c1a900963a0c07c8035008e016c2f985f103ee20343f987b511de021404e8e44817f016c40a80c303ed001e0258e83000e06fc0e38ea533e2391204ec06d1e56012c74185350a7a5cb479740079e6207b42b985e301ce11f40368f2b00963a0c04e8507000e14d429e8f2f2e5a52cc72284c102861f949ec888b101a139436f84ad017d050e0258e832ec25e3405fcea52f06388a003c04b1d06016c70886f50dde19843348a6327d615fc73981b1000e226c71193d90fe642fc0a18e45017e0bdc11b83d91095027604e803e82d317c42f7853d08b102760cd8ea531823c3a036c5f10bda01b404e8f3508f2192204ecf310be217b4036809d1cca1464672409d80da016c70885f10bda05ac04e8f3d08f610c421984a30a0e05a47628f0f1e6212ac0738e230256562c2fd89f50052008c1928341051a02c4b988ee3132a01dc3ac82491de505a62f685f100da027479e847b0866141c21884a30f4612bc711409d9e6205a479785ed0be201b423784330a0e10c4251816b00963a0c2558e230f4658247628ea52f0e06fc722809d2f4105a62f685f100da11bc219850702d6384421585fa80db11bc03641098c0a3c3a036c06d1d8a20cc0b48e65007221c40848f3500963a0c023805b00c2063c780825304b6095c7878ef31e7a3b8c4e083412b65063e0258e83008e016c438803900c2093c0848f3502d239940b5886b1e62063c7228a4d091a3cf463d82591de63b8c16c8210831f042479a81691cca05ac0368ec510da1f54434887300720ccc797818f01e6388c04281b12f290cce2f885ef098a115a0b4c06d1d8a21c43f8804b1d06016c0d688c882bb3844129825b04ae3c3c7798f3d1dc60aec0fe891f2f4618b419980690e31030e0258e83008e016c0df81c703923a947228f2702c63c04072806104a6096c12b8ef31e7a030c771410980da3b1443887f100963a0c0848e6501f2145c0d68ef6821304240b48f0e821300e4434806d1d8a0424752842902ba0d0c71185731c9e5faa1a1c03910d201b4762810902ba3a9443687d501be15cc21481b12ee65fac041833e82bb582475241098fe6012c74180470be617c430d80fd140614f43da8f391e5e02240438e452f7a388a036c03908de01b428381091e6a))) (q (ReplayFast.packedGroup 6 0x141cc1b8131155666ccc5e84211d5902fe05985350082452c1c493eb230e03dcabd40b38082452c7a290bf210e5e0c74b408984b6094c934862f23fd010e0218507237a020c05990050bd6148c92e871124c611dcbbd8088816746f404180430a0e01048a5815524c617ac291858524ba11dc2549783230e43140df93f50166130420b84191ca902ce23b842f10d6022644184ec808717ac8de816b011205ac8de804324ba36748c38489010601048a597b50321010e2f38f450166498c2548477007210a48de808302d601048a58155008e3d140958d9d0bf600ac01491872f42010c0df926906ca497c9fa825b04aa131407440b38a9e17ea021c4850086642a04ed7a32469010605f804101d602cc8de816502860274aaf814b21ce03dc041931681d3421c90c8a8523fd010609e92650a0e5a3c05991bd010604f4932809d0286141c074925f24c611c402081f7102621e4275409d81d602cc8de809d24ce0714bac9186828703ac0599759218904f6059809d33f904e6256900481d702cc8de80eb21ce056404e85e90aaa497c2c292630a6a499c09e8139038a461ca4b9234827b027405985e90c1e431209cc47101d202cc8de8d4f27ea203425188732f925e3c92e841731f503ae04e80b30bd216142ab8f450bf501060b280b3237a3d140ac92350082439a074c0b30982027493392630bd2130c07540bf813a1794059c0bf02e602cc04e958324ce03a493281232a4a439a096c1eb2955048e2c981170a2a56ec16087f1000e22d425185ae8213094c8ff40e9aa0e498c0b0809d24ce14d42c3855524be11c4261923502f600240749525021203c422089c304de47fc934862109d652fc22d4109a00a3f94bbc40ebacee497a073d00501c6498a061d08701ba498a04ec09d246902cea928ec2813b02cc04e40bf80fe461a059d5b100ee4bc204ec09d2d4648d204ed235013a14d42a8856124be4994239952521ce499428a968d01ee525204ed52503323d240da408b88fa498a042c09d0116021204ed26308fe11c4934925f0a9a5e8a042c0850bb63882042d14b010a05c48738037091202742ed91bd0106173c059824f04ae019c90c80ef13ba00fa059d1bd2296054c02397b913ba569ca3c409d8bb6461c29a91bd01064f52045c48902ca15442c74089833658248c34085891248d40b8858e8107039c931406d8c1a383a030c62d0221016e66695fa809709a430997f72c01001e27d8566800301b47958e110bde000479a8489000e00d44b58e6502d6148c2fd80438eb2163a003cf31000e3b1407380011e6a01b4795804b1d06016c2f880431c4602240428f3900c2399407c81a9262e07dc283880d102621cc3f9887914d65b4c79785350139018604180608113001c762804b1d06072c79c80858002022479a404380c202140498f31000e3b1407380011e6a01b4795804b1d06011c70887d901d6399404581c90396032caf48f271e720b8c16d82e500865ccc7798f011cea1a94797825332d611c4283817e81173cc40038ec500c201b4795808500023cd43ec8e65035a012c74180f90126039c02d8d4f2e5e203440985070fe621e4b6996fd0a6a022c797809da9665e5c26084a332823cf4bd18f0e810b01840038ec5010639940d6804b1d0603e40038ec51c8a071c79880e700da3cac0008f350912016c6a7972f101a141c43987f32da614d40428f2f29665f4c044c5d91e81021623883328107000479a806d0fb23caa030c0071d8a3cc40258e831d4a03f40df80611c8a02240964061800e3b140258e831d4a06fc79880e700da3cac02d86610cd2021404180871c46066c03088010322353c09e8535101a22340458f2f2e5a52cc79c84c10b261734b42818481173cc40038ec500b6353c406887301ce01b479580011e6a12240258e83008e17c42f784710302115c127815d09822a9478096ef02e20b6c16c8e2a80c3001c0308ec4810b001c762804b1d0603f402385f30be21edc030c80f0336001c762804b1d0606fc798805b1a9d001e0368f2b00023cd42448f3100963a0c023805b0be617c40b780071d4a03f40308e230066038c04387b70f6a1f9c3e8808b1c8a03b4033824f010a1f1473284712f5257ec54c8f2e8117012c74180fd03a604b2042c5f10be6012c74180071d4a03f40308e230066011c04387b71e62038c0368f2b00023cd4244805b00ee093c3e2810908fe3cf2030c0011e6a05bc0368f2b09123844078873d00c2399429181313012089c2fd81232c8501860368f2b00023cd4244873d01e2012c74180071d4a03f4023805b0be617c401a81a100c2141c08e867b0fe2020c45a80850a6a176c79c853f0b5e3cbc251873b01663bbc112408580963a0c023805b0be6068407e80350be219ec0448e45023a1f9c43980830bde0a0c79c99c72f7a130422e8f2e80c301b479580011e6a122439e80071d4a02142ed81a100da3cac0008f3509123cc40258e8300b63ce40eb859311de01841f487fd1e5e391442d841b2d16172c260978b2dde4c6c2a485530d8e19341208570810b05bc0368f2b09125ed2003c0011e6a001c0458e230b0a0212045c0011e6a01b479580070a0e012c74180031cca03e40b784891e62011c02d85f30bde038c0db8601023a39143f380ed0dce208403382bd049e08fcb8a8ef308fe) (q (ReplayFast.packedGroup 6 0x125c983909304e215bc588850d0e821c741eb8c350d6e4de43c7859d0d1a23cc58b801b163909962d08b1a84731afc6d389c90f6616ccc1c93d31a16099a05bcadb0d7e02dc5918265163608e434e98732b3e2552132c56f04ca43d448a426596360954592827d162e316c58c85b9284e558435b82650a1909f62ce8b1a816f59e434d87b30b6660e439880b704cf598c3888b1284cb2c6c12a8b250b422c4c24b933702a5096658782558f62014a120cb1b04731684589423789ea0f9a029cb1b0ee20de411b8b150472014c589823f8b362c5c2d098391645014e34e8052847308dcb348b14846f0de458c82371646130411c8b170ade1c7401f85a116261d1435e98eb270a0bcc31d887f163e57343aa803127622c741e7868d047e17ac92881670a5610a421c94b30c06085416b88c3046a143441682c6847f15cc2c68839112a2b6a11cc2370b3a2c8a11bc6bd307216cc97c8b16844f0eb41ca82ff0f0e2d2a112c7b131d5086e10d99791b79086e5a3956107c62fe210ac639308218d2109c69f28563e242eb41b58b664edcc0987168353063c10f86a70f0a4bf41df83c525fa0efc0c7821f0d4e1dfc37d876f03520d1416441a9a5fa063c10f82c1077e2c2c0c686a70f0a4f4c1d290b92f8a625c0db8fd10552143a0c9d2fd08be17aa01dc19b0075064617796de831f168c2d498390581061697e812926a200ac27f8e9e816f628405b99c102fa01e403b8fdc83031b64169417f829642b41ba417b8e9a31f20b4c15b160504ce0998c9a82bb1dc486541538f1229b20a5d2111c81050e36c8a728187135c061413f8e061f0209ec7232bb504e63b88446826305bc985412d8ee614a208ec42514250426344908e81d716f45ee40e9a72a3472073c2a32681030e07784d081831a7425a40bf86ae3a2a059d4cf221502a67f08bdb02ea357204ec1e303ca40ca045da03299e0baa042c6991b6e58da02fcee900bd020e0b58eb080c70984ae4405fa5c6306a02ac0ed2dc9010e0b6833d008356cc0fc40018002030c7a290bf01ce00060008063246a00040018c411fc9000600092650006439c021851500024994020914b0006439c07c808b2d19010e00092650082452c00190e701f2011c02180552ebe498a02ac0412296000c87380f902a6010c08e87ed10f20004932853d24be446c29a8055237a48d402f824f02da020c934825b243203d457a925d264e498a041c16d0082452c00190e701f2054c243926314ce110484386012009015602180412296000c87380f9262e07b400092650082452c29e925f223627740df81c909aa461c92d80b32911010e00092650006145487340018082452c00190e701f2054c7a1800100aa46f40418043013a021498b81f70a0e203440787f30fd223bcb7e89210a6a13c439783112d5248d441d97a306560964934409d80aa000c710804300aa46f404180412296000c8738153006a011cbdc9263008601548de80830082452c00190e701f2054c23f9269010a4c5c0fb8507101a1fcc47785350139021602a806380063882021c055237a020c020914b0006439c0a98035008e27740df81c90396010c8c3925b24ce058c931800900c602a43e4938d02fe48d444287ed0a0e14640b8892124ba0c9424480850576479c93482671b5e2a9409c40a980aa46f4020914b24c6072c93389dd08e211dc92f8d8524b9018e129825723fe2a8c8f340558082452c00190e702a600d40238f450bb6498c9338055330a075c0f1918724b61b9c85f97e702c60b8c80284c1001247fc07184ad0152094c9df925d08fe49a4b06923480ab00fc0b7800325be3f92021c0031e8a42fc0c9402d88e20302001d263000601548c3806301aa010c07a800901da421c0789005006602fc932847d01d2130403c84c524be118c01680412296074c03b80eb2e5658f415e824523fd03ae021806301e2401402a918701d61f7a074c0412296074c07e97610fc21fdcc0a974704b6094c92f926925ea47fa05fc04300c603c480280ed210e01548c38041229602fc2809266817f176c02140a5895a038c05240b39d2a0b8c08480088113108401f405580aa018ebf6804280ab010c02a983729c207ac001807901aa03d407680f10012421c8028033095a176c28380412296011c932815708fa17e492f842308ce118c2608089277d01562f080432f06401493398370082452c291925d08ee17fccf890868007010c001805500c65384096983680c7461c001925d00aa499423c80412296055c29a85130afe02fc44e80eb200901562c28f450bf6010cc1b91870006497429a80412296153c2a9926724be075c20c926314d6130c43388b90b95000e29a80430082452c03185230006461c07e85db24c6499c0eb80b30aa6497c26185cb117222ec43387f710f25f1c09f841700aa63ec25197748167018c7a285230bf5018e2f08041229649940ab85350086011c05990050066018c931847d01c6495c2bf9235113a66bc9e7800901d2095c8c388d723cd018e0218507306e461c0599005006601048a5926502ae011c03181d303aa421c92d808b0b9e03a493195811d2a1f5407182e3001204243e440638082452c0218507306e461c07e80b3200a499429a80630fea03ae9e780e9810e498c25680e32bd902ce932804302ce03c404580b3017e) (ReplayFast.packedGroup 6 0x4a49a88107005600a406d84df030a119c38094ab07fa100412482850d8e0baa0c2c5dd2f8a1b1426e868907fa60e41c783cd2c6e08bcce840db8cce104a045c7b1312e5f14220808b0bb6036c297818527a6063c38a821f054e625cbe284410116036c29785db030a4f4c38a844f031e087c0c6878104f9036ec4b97c50882010492880db26a23c8c9a4818d28be346c0449611097e0f6c225927b0d460df415b8c3f21a9036e04585d30ba2176cc4b97c50882010492880db0a5655fca598f23031a59549aa983125fd036e04585d124a2084c1e68c3f0005022ec4b97c524a2531c97f40398cde4002002c27f000a0e3c385927701e207e40b797c50ee61c0cc5e90712c3662a49b98039045e614c355945e807309fc002838f0e0649dc3b998bd0e1641c407881f902de4dccc5483232c36517c055843a800b0b6493b80f1000a10043b990bf04fe4b14620978312ea26bc078808b05ae58dc96d400585b249dc172934901e207e40b7815118825e0c4ba989733b2128cb72827f258a1dcc85f808d051a4dc436487990f2e084499c80e91cc235cc16b86110e025dbc01c907f000a484a01cd8cb05dd001606d824b006a00e4002909f1c3243c4b4b90ec8497036c1258a8d11ee2214b6291f724fe1314263920285df300416042e5a4ee03c4170c1f902de178216cd2772b12536c046832303150b5ebe2868e85030a041968d96859f48cc89d81e120ed0b269d08f3a84f309e416842c78ee2251a0d7c1051cf5067e6cc81af099e06540cf42b3906e3b04616427d84fa0aca0c8d2fd304e0644c0742bbab0a5e6c3539102856743f40db81a1202e5f8c8ca42a79aa214547d581a521710a8e1678d9a85071f1c89e4281852e171c2dc8bea84cf02fc133427d8a2a10f2133cd391a2a54f464842658c6e423212cc265082616d47af82591f2637bc73b9839052e16a41604265981a099420986bf1be216d434f986b0dba0f8c7af82591bde60e44d985b3250a0ff4ba58d55031a0a5c0ba8a5284b33d7c12c8daa84cb096414b8c0d0f6620dc2d68f5e84b337c420985b51bda125c4fd93371a3d080661b979b1cf902b6abc80932caa041446d409981322bcc12c80ad088a080212cc5d330e502b604c8af3015a080635e8771097e089407980b2815b28bc04c8af3221a2bc435e8429087e1ec41bc822511fe52cc136863b0caa31c43aa863927620e4c98982d719ba142cad38a0a813302b41008099145e5024ae68aef0c762bb4357825915e21264805823884b302645178445153e2b8c57787412b9a2bb4a04863b015a080438e8b4713d2245c57388bd09f6685a04cc0ad013208062da85bd30e62b8a04ccf1501322b8c54f843f087210a44aa997b0d7e125c57787410bfa1a743b993370d1608048b380b30a1a0a241b5814300ee1adc017878d1ece0c8c48c863b0caa18ac9fe8719293e1ccc3468af081332bbc2fe85ed0d3a02b43b584950d6a0264c1c84b515e210a47b297db168e24649fe88bf293e09c431e8aed0d761a2c3b98c5081331a2412c86b5015a1254577871f0e8217f42f6876b30722bc47b297db168e0e4c48c8917122a22fc9a6809915ce13d458488eb06de0c3c1c78ade81330e4c24d86890a0e124478a8099071d096635a80ad092a2bbc2fe850702e6096424d983915e23d94bed8b47122a4d34584859915ce13bc248818b020a14b40f5850a84b31ad4577871f0bfa1a74c1c91d9096a2bc4bf084291eca5f6c5a38077072624649fe86090a1608241cd831f26410806150997a82f71a447d340ad84b22e3c5c58ae902f6125c9bb8b870d2261cc2da869d040209940568b43097a1284286420187260ec4c1a8b8c815b125c9bb8b870d3a09945a18201015a5f6c5c642658e3e18cc1eb8b8d0d7260d49fe870c82f705ecc1c8b8c82f72ba45b28259171e2e2c38e817b1661096634e8ae90f6259345c683b1000209561e48065079902b63b986b70d5e1ad42868b8916ca1a74537406983d6449c35581eb299a01a414088df024a236a034c6ab299a0acc15b8223015602b403484d2847f02dc12c4239816e08e458840b78ade08fc132850d016e2c5458d8255164a1d046ff8917122a22f43de826716461c74360897d15b60c0c9568f2484cf08fc132850d0d8216ca11fcb13047e2c6a132c0b7162a2c6c12a8b2507c20994591997f122a1ef448b88bd0b3a2c5c2d08b130ed215bc3a0871d12fa2b6c13f801b163a17b4a23839304ce05cc2ca831884cf02dc58a8b1b04aa2c941f08265164665fc48b88bd0b422c4c2b787410e3a167458b89150f7a25f456d801b163a1254a23839304fe1a749a685bd16122c642c282672c360e3caef80ab0131099e2c282bd310e0264c8f426584aa2c9458d80b7162a16f424a86b50ed20f84cbf891904ca2c5c27c8adb05ea181c58e969b07260e72132c0b7162a2c6c12a8b2507c265fc48a934d123216f424a876909e616640b998a915b6181c58e82418f664f4a11cc25526bd02de11c876f1646090454f82390ede1dcc58886870ce602dc13383c70a1a0c0c132426784721dcc5888a9f32f61dbc34386730dfa16045918255164a09941538c3526f2000434686db2c2a2c72132c42916461afcc0582b30c76184c58e8c3518e108e605b869f0d7e2c6c12a8b2504722c8c1328b132382))))) (q (q (q (ReplayFast.packedGroup 6 0x4e9412083bb031e0fa21ddc3bb171d0fa65228d8f1b2e33545248d3f0532364a1ddc3bb16350f9ea3b8b3087c32e5c5a48b790bde1d243b643bb97160b04b3d8b4284d709ac99042598b8e170412c42bb875e55c213ed79b1dae0aea0c8c3c103225f14c4b80f50c4e0624bf6869b17e64c94c4e827d035106461e098a103210e8e9dd8790873b16fc2e08c60872b0e541d18dbf2696371a1cacc1b268e30b2118c23116f10e2e200838d217619fc34484dc871300fc5f785a31831082e18887230ed61d1c09d84f526c2211c9a6820b11d10dd644b88d2809b178c026852c85df314417741cba27a46ac0e5923a86df0f7496a43659482177472c435787361c7418a83d10e8e14dc471981f108e217c47a835b0822103cc1e80e504b61204739433b95ba1694623433182462f7a18ec5a50581081e18e8207043a09861a5826126410c96a04863b12590a9e1ea916483870a9c01f401d93621ee400e9050838341cc0e1917d038241e2099c133248e450c29c913e85b3101490684070812482a128d04b22fa62ec8d5423d98fe0bc20e3cd37038e3b720fdc1fb20b6071483f41fb8382076c8d84171863634320acd07f03a6450a090d525021655ec0a540dfb2ce23f44c240d98d821b84c0592e9007101260ac90f723a63da4090832503d6493406c817106760cc48f589f32442095cb258bb12b6e4a5413092070092037c2c7847521364a1a0acd1d302b207ec926400b83d6002a0fdc1fb24c25dac19e9193033608e20fdc40b13e648820acc32502430d8c92640dfa92647ac12880d91cd64a540d6812081b307b406f80d91df104860ac803518f60b643f491551112525c8c940498092056408b803503da141c0fd9291090231ec11e87e923260d8c192833b024247ac8668995011a0a34ada41fb8a0e056401a81fb18f61fa41b18325035a04820fdd49323d6141c7b4847508f64a1c93e8521035a5ec40fd81712be617f4322873b0ade0cc4ad396f3213622c4a5940d981b223e4808434dacaa383a04cc09915c90d160e58fac86870d0c1998d2e86873494c1c8d190b3e2cca1a0c5850bad0cce59985a51a4903262e78461019266dc2b496230bc507fe36786d50d1502063b98093013626bc200818105d5004e2f5831b002605f47bc808102d607fc03b8bb10026304a0ffc0670c0a4c62040c31b002605f450c8e6e802707fc19985eb02d60c6c13581eb0ee6179c2a380830026009436b8d9d2f56162c1a1806680270ccc2f5831b0ee607ac2f3854703fe004c135940b17620d2c10e8083293a0eec25f80010e223f9c5ae401386360d048e8877303d6151c082802f002608140408eb70bad004e18d826b06821dcc0f58547010605ac36897ab0686004c2134343860e0c2c6d04341820a57d20ffc5eb06660c6c135877307160e3c2368bb1069607fcb3985e70a9e1e843ad43338bd60c6c1a6826b17610cb6116932086330c6c0f59069040a08746a2820685cb1dcc24f828b005d0976130825d069509ae13589fe82db4bf41b1415382a60d8c1e78a7102da0b94c32833d0632325c1b4431982da0f3c17282852c422162177c3c90001054e0a98b5885cb14347b58ea285b3011c01a8c2a85af28fc2b242b7aa4a0e92075c0eb049760e43d9859f035103ae52a824b0b4a2f0c5fe80eb17a9092e15b85a504961d046088a6117c6125c35f869d25e641a45dd999d17510ade52a824b0e8267ec2e785a51786309439186af109e1144460863b0c7a3d9c60f82f3128a51f4ba487730949092e12582a78b4a30a2125d8390b3e301a109d639293d0616769803e82d35494a7b41238b4a00fa062c3f90f5101f635e85b2808301f40b3816f024601f40b9816102ce05bc03a803f008206840d38c371f4611f40628f7b02d229042c98aeb0b5216ac2f08beb18363d3c3be84ba818b059c0d08fa308fa0584020817300fa061452084c7018a2baa0c2c16702d317747d541239f4a068401f407d8246075c03e90130bba404203ec07d0246075c0b685dd1ff901f60b7901702ce01f428a8faa80fb048c0eb81d302ce3e347d595bb0fe2229480c816102de054403e847d0afe14d453389f0824705840b3816f00f63e3c7de80412b7614543f888a5116a3f040c285dd1f7e07742d78fb5024606dc7dd84a308fa12a40b48fb70a72408c7dc41859efa17740c241b7a7f6565416d869f262906160e981db1f7d03162d49124808306847c7402b818a00acc4b97c50882010495e4129825206940d08faa825342e40db8fd0818b00acc4b97c508820104a709181034a3ffa045c1850f5d00ae0fc80ed0bba04a406294e12d2200ac04587b9030b078c0f281dd2051022e0fc85dd01da022c2ef8129018a5a449a880db2f86625cbe2844131d260e473840c5b12e5f142208041018a3fe40db90da818b04a42ef808b03f203b4c4b97c5088201040c284c7018a06ec0db84ad1e46437486a965729ba220493d93d903ca5e32062c041312e5f1422080c51f31084623e93bf0b52495a062d2510082625cbe2844103f203b40458129030a177c0dc8f2321aa3fbc7fd94dd08fa49ec16181e5018a1f8444f81690a6a14ecaac8fb0830b3e140db902082531774c4b97c5088201048af85dd312e5f14220804129c23f52015c5dd0bbe022c0fc80ed312e5f1422092512d22) (q (ReplayFast.packedGroup 6 0x4bc44cd86a10561099e13e807f29da59540c685a50b3e099c87582cb31c64af215bc053056d0b2e02981eb29ee0ade1f18dea84cf014c1c183812fce07b44dd8173306e53840b3976b094e24d4928873f2f8a266c124826684fb09f400094ed05963ad4c0799f10b0502b60bd80430b9e0adc056827d000253b416591a50bd50b2eaf48f490b0509f61c9827c815b014c05682b70ba2382c2da805303da3e4467742b780a6173c0568dbf0ba2382c0bd8043031a26ec0b985b503d60c6c83583e303de532448d880903d202e415b800129da099215bc05302f6173c0568dbf008616d40f781730ba2382c1f194c9123620240f480bd19760ebc6428c7484fb44a43a740ad82f6010c0c685ab02be161427d827d03d6156c25380ad0a5a014c08295f5031a16ac0af81272caa0ecc00094ed067a160cbe292510492266c158cf5d017e323213ec3b3008609f40bd800129da0f8c9ce429999d63fb46fe427d808606342d5815f0b5a05ec2e88cf11b2e51f470083b9288e243c43285d103de210c610417b80a603ae0bd80530ba216940758c2c8087014c2e8804304fa640c616427d80a6010c075817b98360a6402983b3183503ae029842109f639c42d28cfb02f625bc075404384fa173c1588043056e609c0948167034a58847c642b7b04e04a40b3962120a5010ec138129056e06ec0d280010086460215bcfc103a63f42158d5e9198203c414fd2f1053e4602151c0530b56167c547429f83420a9485381d3204d09f615b85d104f90a6602985d10b9e16d42d28e710842306460e8bf928fa1d0438e86b5108a305213ec161312e5f1401584410ab6064ca9283fd21d505ee0298c290ba230b43ac8bd5184a0f74ad18c1f28fa39c2028c26b02f601442be90e5166905ee135817b09f6161413e85a5053106be0d78006853316d41d88695179e172471494430e3a34a213ecb310b8200fa0bdc17b1dd609663c4825882f705ec5e6857d1a4105ee0bd86b70d6a09f414c8b350afa00fa14cc5a50d3a2f3c2be8933191e33f42508d1284fb1fac2be82990fad05ee3a583b10d2a5f6c0bd834304fa1faa14cc5ad178d09f6a04947b0c762cd42d28d1113d25734693426b80a60cec624424b8cc64d6c23085cf10c509063d88000846309ac15842218d821a748eb98eb097e12d41839888843f014c177421780a60ffc774818d072e17748c640c58d7e1ec42e98c850189083e7e1916305220d1c8ad41fb8d2e15ea04cc09915c1071e1fe8360836b0d8c84c41a996de2e6c2298b8483270ba471983d50b21063e0f594d3044262f20b6c5ef0d5e27da0b2c769254253fc3e6415d83f645fa08ec1c7223a416c0ef91aa823352f4929407da4a6145487040538f664f4c03e80530d4e4ceca7398972f8a14bc13e82a9235d014e03e811d0f66014c2ed816d2cf1014e03e87b325fa60e4b7193d331c6625c22780533196107a029c07d023a5f14c4b87b325fa046401f805327a61dbc0ae85d10ba61a0434d86bd2cf227241b391af05fe0e4c1e283cf05e60a7c1818313091e143461d827710aa215c41887bf059616ec5b2415d823a1ecc97e83f10df612e203ec16500fa04743d9869b02b901f603e811c82cb1ecc08e8165031e1a9c9f8933b0df653b425d867d0f49063e3d9811d0bce174c0c693492ff61a6c35e8aa913910596c1c816482db1bec9c04165831e05b43d98119023a17ac2f38ee10ba200fc35e8367032618640b28ab51be63a345f24193823a163c2468a0c831f1ecc9e994e712b905b63d98192823304743d9869b30720de435e85b302ba63c40c7967913920d9c0d482970df653b425c824b1b2633542ba811902da4854b608e588323501cc7e84de82db5b8cc7185db21b90476c1c839f31e206443d9811d27e24cec1c9816d0b3e08e410781b5042e0bfc1eb8631190a0f8428641b5b1e2047412081b4841f63c40c8839f023a05b42cf82390f664cec9f882412cf60bfc1e081b482db60e41cf98f104821ecc1df83ba823b087cc788299041e0c9cc1c839f032209043d98405000208e408e816d06524794226924304621d041514405b1e20d8a0b6c16d21c10c9ec1c98f10f665b8c0c942a39e420c9c194987d23ca23d4226998d0ec10a660c8859f043f60e41cf98f1032209041df821f0b460a62107d839073e63c412087b3041e0a8c1ddc1a9053308e459f8b7516f2254c4ab8298854706442cd820f073e63c40c882410546167c11c8b3b12922d6c4a68298841f0e4c12098f1307204741cf81910ed60f0420f84f3080a0eec05b8ae116ae2d6c10785ed0e82541459443bb832260e41dd4405832260e42cd841e873f0644c789839073d0eee2cf841e83231ecc97e83bb080e101412087b330720b040da840903220002204d1a3171d06d6c1c87b30ede06d2203c3a9187a0eac57443a9875e0ea411c41918e8260e4160869b0f660f142048407145e2e1ccd08191196d10261e283930d361ecc58d8c3d178207bc8638c8703231b042d981910dc5101e2038ae9174e0f8cc478311188d101e3a099a12c76564c31d86dd0d761b0465c4405877609043d9876f171660e491781b5a6762be40da895c87d3104c92a43bb8f661aa4992878104820eec99d895d23ae16cc31882a907fe626c0be848b235e5dc4be2807087771ecc35493250f02) (ReplayFast.packedGroup 6 0x40c72685350072011c0ab80a71f8645ac01980ad24ae094c8b0806322b902b60298fc51c9a0e4c28385ab0b3e517c9a89611068e083c4918c74814f014c081803902ae39341c980f70a6a05dc0d281d51fbe3f6c23e82e31fa6094c053898f0546281c0a040a782ae011c29a82c124ae04941228a011fda2a22051c0a31d3a069470d404d8b9e010c02680150b6a57a41b285dd1c9a5db490a404d802a010c2ee85d90ba2173c02681ef014e157c2b08559156a02ec0d381a117ca02b405cc0b920b902ee29a916d0b4e11f405d887d0ef652347bf40bb80a644040ab8cf310fa39f45f280350a2a1dec3e583cd05520abc7678a5a814f014c29a80a7208245a48b5916d0b4e13146b58da90946141c2fc8e372202056ca9290a8814f069c0538e7d20ba549405cc1d31539029e0d080a717ca02b6bb68f7e814f5494a4a90bc80f71dcc382870f1c6a15b405380ad1d3a01ec0ba81771a8d02b60cd81ad2a4a3972053ceb303363b52026c053002a010c2ee85d90b9e16d41b28fcd009a38d43428d6b014601ec76a40a38336094203dced1098a38f2026c0531c9a549455a803b04ce00e40e98fc3095a002c6d4945f025e131425f81eb066e44dc148400b80a6055c23e85350a0e13ec2bf889d0bf24f3c14880a70abe0a3400583cc807344040d28fae802b014c00680430bba17642e785351376595400a8d6b1b52128c2838039009a5494bc1810525ee4724abc90370baa035c1da807b1c6e02348dc81b12005023602983cc80f718fca768e6c809b014c2e78da909f6141c6b584a3031a0a1402185dd0bb2174429a852b00f6042c0268aa70d8e03a472980ad1c6e0354a3c8cc880f7062c0468fd8807307aca7b8125031a0c6c4dd81eb20d61b041429655031661b4abc813f05da07fc17594ed290a09741244015807216942d582c10b5a17442e785b500f600546cb407b84360f8c53d403980a6010c2ee807b02e617442da80391c1607bca6483e312362474404886503d202e42e8800d008617640298d2b1c160f8c0f7818d050a26ec2da8e070d823fb45038cef082a0aec1c981eb06360bcc63a9865063241ac611869f14fa097a03dc5611e92042ca928e9b1ca655e426281e68073014c2d1800d008617742ec85d10b9e00e4ca18d9f002b00340c69655008617742ec85d1002a0f6c10b403980a612542cf9655031a26ec0b985b50a6a1ad401c945f056e61c40f78915123605ec9a688090b3207a437580b91bce1b0434e93371fda028c0358ce7020a07ac8358d1b239a515c165836e807316d402985a3031a0a149a49655137605ccc3881ef07c6246c40481e90172005428897fb1fda4bcc0ff8cdb0db25a5401c80d9063653b41304015850a1b0499b806b020a03a40a5400d80a6010c2ee85d90ba2173c00a827d00f605cc0c6965529120a6465d8cc70b3e168c6578c9f28fa10040298cbf195e13ec4f789eb0b6a14d40f783e302f6471482f800d2246055c05d87cb0abe093c4b7822f191208348cc42998b9e005413e85d10b4a16ac2d68cbd05823274a3e8cb7076665b4a64427d80a632942d28ca682ff100443e407b8ba209f40bf840100f509460d88e1680f7010c2ee85cf0b6a01ecaf483652a4a4adc19e825080f7165c03d417f808617742e78e4d1cfa57a4a92817e84fb010c2ee80b904fa05fe0bf887c852302e441288f084fb010c2ee85612a4a02e46e684c517564a4ca2b41e7aa4a079a133d041034a3e0200ac17f002909160298a930b4a2aca0bfc5d10801005602185dd002a05fc12283df06c1091602185dd031a0914c4883df0295091602185dd0ba2200c1f783f5042f014c613417f8b9e00549b480430bba549443e89bb2caa4d24082802f027f1b4c36c92e4802b010c2ee85cf0b6a005409f818d2a4a0d848558365058657a403d413f827e54940bf8f4906c242ac161807b84ce06b494b40179d56066c7654015808617742ec85cf0b6a14d4158954107ea245442887bd002a16942d585ad074e0b0403d947d002e0ecca238d58802f16ac2d282c10ee604fc43e8017029612fc082843f0892062a03dca49148a09f200bc5ab0b4a0b0404697830316200ca7b957f17720e4c0f59447053100562e780430bba0ac41fa80150bb217442da8535042e04fc43e80172f06205c01a81ad19e6471428a827c802f21f4bb1814b341e04146ab818b2ed60a4403d8245002d0a460298381020a1dcc97d97d529a60d1c12689b520da0afc7ec829118b104fe3b995e901a25224a6a8e4d1cb201d409f8390842f014c0c6821700be21f40d895e91f9500568ba80148563014c02185dd0bb2174429a898f05622acc55b827c8563014c2e8898f008617742ec85350b4a2a5c549827d83de0f7c8d091212386471417b82f902ae495a0b8cc850d820c6c0b8832d02ce0c149734267a03e066c80e41e79e923c1a0bdc49503ce201c405934d123a16643789a06815b24240d681b11f49010e2e885cf008605ec056827d0bb6099c1588f492a4a3f92158c267056209f2165c1570afe4f9c79942b180025f9c0c685a30b3e06ec0dc82b1256a3e347e09013202e60dca7081670bf213ec25397eb2636403a158c5352f0603c487e90f9204e4bc4850847d01ba4f0c2bf426780a609f4bf39655031a53b41c1826731225f8c7a480f12f8a))) (q (ReplayFast.packedGroup 6 0x1d443b98141225e0f3c11f823525b65054c2a83bd047108fe1af862907260ef410487cf0471087618186c117361d445b786b102820874d0195e919860e4c1de8239062208fc5af86930e5218a4104903b065508fe0a08729007e17bc5c7859d0cf22df45c28b9f334a51f45ca421d846a32a43124125949e050436786db173e092c1c9839b055e0eb43b9985504fe41a411f821d339607ac18f98bd171e08142d0871916be17d4092821884972e7c31d81410e4a511c3d6890a8193092c06440d59a7e03542d28b3a81d7029c00040b18bce0d042f5409f971e000e04f80b10006002c2f140b181d616ac16085ad1b2e000c04f8c1d0766178c2eb947b1c02395ca23409f983a07bc00180b1241e17642c2858d053e0a9c3b983952ab2027c55e808333e25e0ca6984bf23e6630a04fcc1d03de0a9c3b9839501d60ecc1408f3b1f3a027cc4887ef2596651a140cc1d0ee60e5407590bf1c8251641c18280872b2bf417390bf2abe3962153cc1d1ac2063452b82a6853f30740f7800301d60ecc14f8d61031a295c1ff83990a3e3a7413384130b5a4b446cb429f81d61dcc14f91bb0b5a104c6cb869d12ce27ea14fc773183a03aca76837b0a3e0a0620991c1236d02c660e81ef000603ac1d98001016231dc14094ed22e22c041de92b085033074ca291ca800703ac14082992f8a625c14f816f00061cf42ed85df03f203b42d68f030c86365a14fc299312e5f1460e8df101d634b4ac194f507b604ec2d69145227a365c2ee8365262204ca14cc299050230740b8ce0901d634b47c399350b5a21846cb88bd02e10a660058281026200aa140c0eb327e0b020b8c0eb0e3a129c6968e05307a524438940b1983a03ac1d886951c12395c9f940038bbe5fb42ed80b101da03c403b80032b92557c291924f24aa490c8a28fff210211dc2ff4003afda01e40b380b101e2148c25f851d0a4a03d403b87110006002494599cb043e0a6471298510e160e3ca708bb102e23ffc0dd89b681635fb403c81670b1d010e14082b2800f04a41d280f10162008cbc380072d5a0a7c1744007872a010c13e8585000d0e561cb839504f90e5eaaf9787054a330417443958b0a0d9a010c1e100410e0614294d486df067c164978307850d9e02185e086cb0ff499b8400868f1d0c2a0918480a7014c1ca42b380a60aca12ac05304a90d160298e66830b014c0c2405f80a6017a1a1c0530ea50cee0298de2866f014c6af432980a61e0a193c05318990c660298a54860f014c72d430580a630fa17cc0531a350bde0298c8c85df014cca142ed80a633ea175c0531d910ba60298e708597014c6d442c380a63a0215fc0531cc50aee0298dc4856f014c39542b180a61442157c0530e690a8e029898e8533014cb9a429180a661fa13ec05328bd09e6029897284cf014c1e4426180a6348a12fc0531821095e0298cb484a7014c5fe425180a62eea127c05317a909160298b9c8457014c6fb421b80a630a210bc053171908460298af0841f014c59b420d80a62e0a0ffc053169507a60298b7a83cf014c5cc41c380a62db20dec05316b906b60298c1a834f014c6f7417b80a6380a0bac0531811055e0298c2c8283014c5d0412f80a634e208ac05317c5041e0298c248207014c6fa40f780a6367a075c0531c1503a602983ca81bb014c5e140d780a6342206ac0531a8503360298c6e8177014c5d440b980a6307a057c053172502b677280ad038a0d12056cfbf037e3f3a053c053078d003629e800c811f014c05782a9011e3a02051c05318a102260298bf080f70c4c3b38917122a23ac3de929e80c71674c8b404d8eae1ec42e88f72808b1af4112826d11fd00ee60c8053038500dec4b8468806b014c044402d80a61af41128bf0802b09e45e8400f80a662b2005c053001603aa006c02d001e158a005c1ef0b9e010c2ec85dd002a002caf4804d0ba200340bb81a7034200ec01a8103156a00dc833403b9cfa040c05c403780a600340d081a702ee173c02185d90bba005400595e9009a008c2e880af09d200d40818a5b007633cc02283cd055e00dc82a404580a6010c2ee85cf001657a402685d1002a16d40068177034e068401a8103020e140c08a8d1b140e483a01dc053009a173c2e880430bba005400595e90b6a176403d800d02ee069c0d08035020e040c281803b03d604548358da9098a0a4201dc053001a074c02280430bba00542e7800b2bd201342e885d902ee069c0d080350206008c0578a5b09d20f341579117006f00dc12b8063001a069c0bb85b50076332a031c0530a6a263c92b8363206d00ee5038fed1a5100d62da8be50ac2515c6888a071b8100362e7800b2bd201340118029002a010c2ee85d90a6a41048b5916d008a03740068e7d215202bc01a815b0a2a42ac92b825722c208ac8ad400d808617642ee801522da45ac2e7800b2bd241042da800d00f6013401185d10a6a040c083803b00a6018c8b18c3f199e09ec1c7406380a644040ab887d079e045c82080dd008a027c1c980af079a06f452d82af100a456c950803704ae495c108936f131d00ee02981070206140c0f5811520d65aec6d4400b809a005400680430bba17642e885cf0b6a0d947268fcd0206018c55a803b0146099c01c81d31f8612b400599f31efd018e01180cd273e01d406a81ef1f8a) (q (ReplayFast.packedGroup 6 0x7fc5a4871d167a03345a68741339a172448b88bd168616842ce80d5167e15f456f801b02722d12066c1ff019a226459d4139922a1ef434e82ff03fe03345a68b490e82511c1c9822704723c7caa582d10c761aec79286b306120c2c26984ff0b62081c45940cd801e1ec410f91d707f1004605080108133197c48a83a10de64e9c95d408995d208442ce80718b420262037c19f02420dba004c3f90011005600a8b80805b0fdc0074015a28208aa007c0090f6232145868071043d003619b82c080131ec43d3813d15fe0024066814929125604748400995fe01c437d87b127621e9c09e877102f2003400a86411c7e00b493591cb22a20554004936925b2480400785a50b4249bc1329392801300343d8802d23962bfc37d87710f4e1af400a864122a2055409e93b11c7e49ac03881790012089407282e903ee204c044920113f2676c8f4806f24e9022600785a1178e2ebc11d8bec805b2bfc0388a24802b1ec409e87a727622bfc038801504062f242298a2524d611ac2348437011100363d8813d0f4e4ec457f86fb00e205e4006802d064e00545d992d9144a480411d859d1795003657f86fb0f6204e49b685db027a560403893b10f4e38fc512908d24d649bc8a8800d24e105e65ef8bd9181a305c5db8bf9179e38fc22983e524d5051e2d28d04826709bca7a40cd8f621e9c0668071031904662d28ba6818f04ec8a240bf86fa004c97d40a180e21ec43d085e700e21d5c3d0879f0f6202843aa97c5312e02fca7a9583215e06dc24e8469026502fe0c490ae80e304f43d8870b00e2558c05f81032ec6031a081d7e71eb5031e14286cb0eaa08f499740bf80e21c2cab182850d9604f43aa95a728f25d8cb1982f080e301c405f83632b4e534cc6a40bf8f621c2c09e80c7017e1d5403892d9247a42048fd91b305220b140e6850d0b4a2eda05fc13d0f6202843aa87572b064db42ed989708d20462038c7570f62040c03895830e1604f40638755028e3d7405f4147aec6093205fc0bf05ee1432081c7b10e1604f406387550eae569cb5195031eba4db43ce92f10f62160c1288bb70b4208945d740cfa47a42040ef9144819b0b5cac18f5681431d5c05087b1019e0fdc64280cd188a2e9463583db0b4248f414b805906c5033e3b887570eaa02843d881030f42033c3cf81470d3e41a404b929d02f20a5465141798eae1ec408187a1028e1dc43cf87550142033c34f809720d24a740bc819120de481490484c917ee07848fd96a32265064614a8db10476343a0bcd9db25b268020a3c7710eae1d543d881030f3e1e8405080cf0d3e5b248448190819f03345d280cf0fba0a5c2d68ae6819f31146368c310476317405e814723f6033c84041038f6202843ab870b027a040c063865b18622e94a5d8c5c827b1ec41b8410382060f7c1ed8c8a82072ed41ec8bcc818f0e04a44839081431d543ab80a102f2019414b80c7020634841308b2f19161c740f7866c820704f41ed82f5020608345c083b11039040e41385ad020505e6146808d0752090209ec2570b5a1432063c25f179a2ed48ee8c0e814304f43d8828d07ee031c3ab829701421c1c10640a18142402417583db05d104f6385996f051a095208bc141171e045c2d08b5e822f293cc698b9f022e1244a3e813d047207aca5584291dfa05045ca868d173e1c74253829d3056084a09eca4f022e51f45ca803f0d3a05045cf871d075a6694a238b9b1216243c35d88bd10ca65f459c4117807e1a745c78a4f173e2e147af8b3903ea0f6c09d8b4d0ee6045c35d95cd172a1cb411c81eb0c8204f44b781791ee24e44c7491c108725d548b3949d021105e65c78b85173e2ce40fa8b4d0ee6293c01f81172b9a2e54396823903d6190409d83db1ebe2dbc2eb914f228610041b295a72b6e25ec7a78463115d04f635d87730d3a1c2427f84fd06d6470434585d7042a01ac121914e822f1dcc01f8b85167204ec7af869d02822e7c38e8b9b0eb617bc33c823903d625bc320836b2382175c0d48a0522a501ce09e81eb0282045c5ca868d173e1c74253982b16720a74c1e821311f610a49fe985f041214c40398ea70f1504f608b8b95173e2d7c19c8b4d063e09fc25398bd077a2e6c0bc820900e608c4c5295a714a24b1208bc117043a2e1208bc141050208e41d6824b173e045c31d940916be4aac485883f047e04f45a6411782820eb439b87450e3a356c37288f516be20f422292bf0c3a08243b2832f022e3bfa140cb9f028208a476c424b85462df211fc21d170a2e7c1148d71045208e43528b8f09ea2ce439b8141075a1c743b395d512161de49558659064a2d7a10ec6a502822e7c79f822904722ce41d6850916fa1cdcaea890b255651f45af413daa4238c41f58238824b049409e8b38824b040418186c1024a61aa09ec773047e4b4409e821c824b58dc0928b94847f05045af869304960d7c11f8393077a20fc11c890b19ed092e18186c10ee64a0434f824b047207ac1de98bd0a364cb4030810084971a7c0a08b5f0d260c0c360827f0e520eb43bc890b121e20fc45e88652bb60824ce89787276a0f3cca98b9e827b2e6c3b9824b11aa2134466883d06061b043a8803f07b60a04d0190bf19861ab41c983bd041208e409e8b9e850308d496d94150f1608e2125c8d5109a233441e83031736) (ReplayFast.packedGroup 6 0x32e18d834a80d701ac99b40c3a17e0d1c0d19641072642fccf88e4c8183058c93b40b78aaa541a058c0ed016101663d88058816353ac01180ca813f030c16a4095a47211f491b4073a4e6425c0ef915880cb05bcb7985df1cd605f202bc05f02ad011601780ba806f177400040318e3a003400887b1183a1d0401880ab0d6a00dcc8d94b4806f307405586b50e3a1a4c3468beb182a00fc030947d2812104c82640318d7e00c434a8693174e4c1c5f54031801a1ec460e871d00221de448292a1006230340648f6c806300343d88c1d00221c743bc89052542243c432890b117a21244cc8073179d003600684a301a900360d68c1917d600c460e800d006e610c0494037801a307401b80b1012500de01b804531d605f436086bb0c762edc60b8057179d011604980110b0a13ec00084bf030e0aa408c4037806e4e14c75865306ce00fa01bc0ab0d821aecac0931b016e0a52006cc1d0d3a306401b800d0156104c2eb94b31eee179c14a82d523aa5602006cc0d18321d0434e871d28ea25e431d826d31d203cc166800d0bce17ac2da85730b1a1d7416088f309e24a8444781650a861e441aa8bce801b1a74c74947512f2194c15287c305424e540064037953e303460e87410156175c99e85e7122e22f4022863b270a05f435d82df006e0a52022d189232d00c65f5871d0d7a4df40078045044a36940db863b1e5a0044000809501821d54b39803100ca2574154809e818302ac60687450c76305c22986b1118102560558c0d085252cc6388295182a16d4b398445182e4e1c160845306e9019606084bf131603cc6a4858d0fc5017e1bc825f006a086c3a2803f001e0f3c3d886bd035a1dac27a805f049e03942b980d500ca63ac04a85eb01ba0c6417980b903da269c42f840c81cb1ec402f81ad007e1af4072938505d1039631d837904be13d43b5821b0e8a1ec400786bd01420fdc9f684b9049e094405585b5092a29d4083864b01721c7c3b188fb11ea181c4d380bb114e037202fc00f079e0de412f87b1022a1af406a804531d606b40db84f51e5a02ac2db849500be09d413b80bb23ae094202fc1ad022a00fc183805f0a650356174803e816f002c01f40ab807e094c2d28bf880e71d1489a80110e3a57841ee983d32ce66044738073116e120412d853b01ca0c5a049c061007d01ee53b906525dd01c6049936680c3003401ec5a50b56057a006c01b001a0c7400d85ab001b0ca42cf800c80671694001402f816e2ba401785a500c100be03d80110b5616942d682c10006315c0178c6b120e246448a88d10f7a511c5178737088a5024a3d863b18be2a0c50a8c72805f00bc06a807b04d60f6c28380110066217c3de9447145e51f4044803d0b4a57440b84033806616940384033b26a2ba2017c53501aa141c03d8011005e1c6c39b910f145e242c482890f117a4a84432826b002227b41ed991d082207cc0f8803313a232043a3983d0c8a28a2019c74d026e61d461e402f80220354017836300f609ac1ed80ab0e16161428394f7011a54941ed8535245648c489d95870802011c09a94e12f0640e48d48ff305c60b6c0f98811006647c46fd920a815703a41fe922a805f03542c284fb29ee00bcb48856b001602aa017c585295613ec3b9812d02d21c642b5856d0642173c2118483005e1dd414586bb0cba152c99c84488233099c4b7808c81ab018405bc5a50111027e00887b104aa000204ad2bf088a08845a984be80f7046401f4073802264f2030c01100c21ec4034c08d000101861358ae9174e16b4c7c8c5700ca313a02cc0a127d9004603d83ad07660e6c1c980b7063e018407f8059013e028401693ed00220de4598803f012a2d9437f8b7e80b30ecc1d880890d3e16841d98061076202241d6807b016e01645af80a10d7a1b0a02cc39307620ecc04483ad00f602dc103859d01aa018407f877700b22df459c8073170a047c2868069007e15cc06f411f876601ec1d680b7076202242e194d281ab0ecc03083ad00f602dc01e8065173d01863c4807b075a0ecc05b83b10112534cc5e827f03d61dcc1c984010d3e26bc66192810606040499690bf0a3601846114069a9a662f43b986ab053601a411182d306020814269407b8766006a036c17d00da1b8a00dc0ab00c6091400d80d50386085c03d8495001e0f3c01f85bb115621241078315146103560558127018a02ae19d806380c603540558c8501ff1ec408b40ab8156006c1cd80ff07ce00fa055c0ab173e006c1cd813d171502ae06a806304f6006c3b8800f0f62508c36583cf0d0200fc59a96c906064a04062946516d638bc2e28235046e2e2a03dc3790d01018e004801b0672143409c80630e3a006c39c874107a645cc03d823907364ae400d839b076e1a4c08f801b0736035405582c1027b51dc01f40aba58202aa09cc01b0736143400d82770d6e5a1459a40d581aa049e3d8821e81ab006c1cd803f01aa2bcca3b8ae881ab00fc10f801b1e2e091c48a839b022e51dc2c4890726ba1a045b280cd81922e22055c39b04ee4de435b868d2d0a0cca00dc0cd169a04e401f8b4316921d0435f81ff0e3a17042ce98750afa2cfc48c8917122a168456f93fd117a1ef406a801b2ba6125ccbd8b45085210e421f80ab0d1a511c304896907260eb410488950472049c1a84139807e)))) (q (q (ReplayFast.packedGroup 6 0xaec91d40a9813200ac0b383630bba02a405ec773217e4af2054c09906c6003413f869f190a3e541638401018101be04c8363008e00343b9806f001602a406380bd01aa04741be9039037606e47eb978318c9035685f99f10c2d031e0068f7f217e485205ec0bd001a0414abc811d06fa06cc62140bd801a1dcc30b90bd217e0474632837d0356310a054d69126ca42f2037c09906c6011c0068773236201bc0e681c920fe450c85f96911f8d01be04c804706c602a4006923b06fa02ac03740a9a362003415a917f2d22065486f409da722175a023c00901320d8c11c800d008e03fc7b0998f0f22245c48a883f109222f405487230ec235b431d809d090214d405e831106b208d4c7281010a1a10044638f1303ce2e24c3e8114817b1e4448b88bd0ec235b4240891d10ca083c4a0893d16620044c8283a30b3a22dc11940a9848a04dc59a409d801202641b1827f0ee6027405491c10177053c13e40a9a6ca560c00685d71ea2057204ec04701fe663c7b080090f222474432800d01320d8c05485d7247610044d78303013a0e4c15d8263082102a602380ff0012003404c8363047209fc3b991c10152450c074813702bd02a635f827f0ee63e5c34f800d01320d8c2ee879301763dfc200965529ba0c0c0544047801a002404c836304721dcc92a80bd0a1a011c96885cf02be09f40a79145018e03a409b8b84808f02641b19255001202f4286809906c600343b985d701aa42fc7ff80dd230203ac8a28047037e075407e91b30cae176cb2082e31d2a494c92790e100fa2a2c070975e81d714d4b4886e90ac24384929924b01f6060a06ec77301320d8c00485d701aa42fcb2a947906e601dc72182bb0205035629a800d210203546a586e90bd503562ed9253249e11f406a918103a65cf48a2969121c10356929807f29c24514870807d26450306840923d019e07640e6918100fe46ca05ec2bd1fd2100432b400981321dcc35e802d00121ec408f869f012e0034286836304723c8484080bd1656070c5b18b6502f219e205dc00d023a042c0e040b9800616942d180f6800f00ac0b38075000e57dc1be8fe48087003422182b30b5a010a055c37d0ee642fc060409d84fe672c04e80ab071a05c4cec82d8815709fcce598550ee602a40fe90bf184502a6c2a980b04d202641179637103609fcce5869f0ee642fc9a98c22813b0d8c04cc27f0ee662f41de91d101321a7c05499cb30aa53340c790bf015641a4c058205013a1dec316944a815709fc1de89af23a102a6181809d84fe0ef48e88165080102661de8099013a029ecd7925102ce25d204ec0992f8a625c114869f235d02661de8012812722b47cf406385ce003202fc0a127010136414809d2292077c8424001831a000201dc02103a207948154001814e000401d83430036003402692c71c25013602f800d00760d0cb48804d068d017e01d8e7d003501363cd83fc80770d0c00d803b014e01348c2802b02ce2402026c34300360034026804500af0584015404d8686006c0268ea9208e42fc02b8167186d015e1a1804d2c42411a026c343003600340eb802b02c2059c8198e87217e0672022c1db03c2441a01fc16f005500ee05385dd00030d0c00040358016175a018c5852956061c29581eb0289003602b800d0662015c01f803b0b4a00c2006c0570022003401a836d00890036006805700c60044c9780b8801b00d4031836d00ae00445df8313001a064c5eb87390996026437c8bcd0b6a1d240498bd109f6194405585bd179d00361b6800d009a2f32022c7b101d5003601a8bbf1306261c02b80450156003c1e787b117a600341bb87fe808b017c0628044806b00d402f804501524b0406a40a980c602ec02b831507a2141c1b68011007e037434694b106ae02a206ec0570b4a305205dcbcf0246015a031c0570e4e1c7460380570e4a018c0918c1480c7018c02b871d00be0114960838880c705e402b405f80c61ec402f406380ae00ec0fa8063015616245eb406380ae00ec4be8905259a4a84146836d002202e495385b500c63e4ccbd82e881733bb401d405f851a0db410f4057806a093c09e80d50d3a062448e8865122e22f405d80b90ee6017c02b83dd0e9a086c38f95a332ce1d7c0838573090218ec35d86e105e610540f685e3013e03742eb91c132f6538c95940dd8ae607b42f185070a6a129c0058a6306c6377205dc24f01ba02ec02b874d02ea09440c292a482eb093c10d813d0d32062448e8865122a4d3448b88bd1092037402b83dd0e9a4bcc2478175035a00fc0c2841122221bac37b84f709ea13cccb3875f10460d6a0bac6c10b6a093c10d8189123a219448b88bd00be015c1ee82b303221c840ba8585030a50dc2f14191830a654a0c4c05f00ae0f7446c935d0566014c064810681bb04f412782290d4a037401f83ab031220fc79b81750e6e575410d418980ae0f744308917081e4d741799637020d05e638e87290add042e085986c82e32beca6d8323043101a62858068818b016406241698b7a22a20b2c0a10571057e3eb820e82af0044a21402183c60082004c0590011023ec48808e82ab1ec41774149807a462a09ec2ed00ad04e61828344826b0fd43e9412780224fca08fc7b126f90456394938281e7038c25b4025804a43fa074c20d0276083a072cabd0bd5) (q (ReplayFast.packedGroup 6 0x1ec401383792b060074619800c80670bac0a380d680631ec400783f9190a087a013d9af026605f200ec059005a0de43d886bd01a24da430f80d300f201dc013801d215d00ae1b1903880533304006401d8eaa0852003c01d000d007e919922b03c644ea004c675013e3e52001c01f0052000c018800300520034004801f03ae076c02185e1066a40fa001c0030f6200ca001c02b01da07e40b7964100aa010c85f80450012000c00f402980020034004801f03b600acc7180050052023409c80550c8d00a600098e3000a023409c9076800700346e5825902ee000a00fc02b003e0584a9298972f8a1104520802b003e00ec025804100aa5f140b092512b0653ac2008029021a043c142944b000a0e3c12487590231010600d802b003e5494c4b81612f8a1104520403b803e010ca928041007642fc520403b8082007ca928009001a068401d40418056007ca92804700120104874926d08fa5cf429a9582808300ac007801f001200340ec815320fe0124006401f8082015c0238009001a016c00f805d08fa029202ed09103a6455202dc0090056003407892f102b1015e0208009005600340d281a1003e0a9481281d3214901060158043217e002407681f900822384b20804721be4934521851500f901260248f16808f015c023929080af00ac0048043008e015c0309015010e038c256842d2f224a0c3ed888b09da138c02e847108fe1304946929929664c6c20d864b2f4e141c333805b2a4a43ea030d7c5312e003422090bf02c2250a02bc1a1034a43ec1529014808f00ac2ef806524a9002601580092f8a53d48bf4009801200acbe294f5230100ce01580ed05c10026021802b0bbe1ec400490bf01da0154b208033008b15a4879805704f900263d8800d008e00241fe8031000a0112018c7b1001a011c00483fd06da10041e7802b0bbe010c18d80670ad2018401886c700c5018613e80610d8e626a033c7b1006700340198dca80c707ac3d885df0ad2114403094f72a1e04c406d82a532f64944c08863b00c6045cad48f6280c7003405c85c12b5236442d6817a80c309f4a2d811b0292014a023c02b0bbe010ca92958329d6043402381eb29ee15740304047a9d604343d88001008e561a030c7b1001a137c08d839d00a6018414c40579e9e63da019c00d05660964019404b8f62017c00d4045811a04e40229046809302c4142805680874bac3b98771001a010c7a58eb907c6295a021c02b001a010c0ee81db03ae3a2402a8e48808700ac0068eab03c6079473c80551c7100ae006802b0ee61dc41fe8f1c8057178c006802b0f56010c015800d0f5602dc21a84df0c462d9c16540438b0a541a015c00d0092549402585e3008616142fd870b2b16154c015838f067a0ad2021c04b0092549400685e306920014033896f0142003402495250096178c00290bf01063afc25f82b1008603fc6e580891df615f40de404b80925494006801b0186099c0008063217e0ff435e80c51ca21a7c04b4049a17e012472c801a80930124002804b0bc60cd40458555011a00ac1c7404b8092001485f800d00c6019c0f5831b0bc6426c2c2827d097e213c8ec804b1d2a428a025c04b14322c9a033c08d00e1012685f800d0092000404a8063015a019c1a380c301320aac93b82930111026674a82db01de01641c54095aa0e178a033c047000101262f181eb086a42fc04a858d0b160034024807706d20ad2024ce59003662f40068089015a15cc18d8067192e0aac149834701260ac417a850d005a372c52c8615009212b40de4095a17e5cc413e80939e9e4762045c703086901f60ad805a80e304e41a34047800a023201dd0e9216e0764812402b8cfe1a2426c838080430014000401d8076008481a81cf22410026045801c800f024c8304005800e02641b1800504fe1dcc006802b008e42fc038800901da07e40a8816f00fa44f486b8ff52472075c07c917d2fce48dc04a84c10a2a03ca03ec363001a002485f81dd03c6441437397e725a21ab4d02912f0202192c1a9407184fe001404c8363000e011c006805500fa07740e8807122c101f613f800501320d8c003804700aa00342da91ab038a45f430785e2808f0034023805700fa639c83c407d83ca074482d405780fe537ca7540478b6a0a0c0f281e3206100ae006969100125384b20808a801316d40e581d11e35001e04c8363000a16d40039691001a0024b2080ab056900260068099000e5a441b180050b6a60bca708167005608e402380ff1865001e0068099000e08e4002800908020494023c5c1042e04dc5984007813200341e78363000a001c06781e100fa015c09090bc800f02641b18773217e02ac7914005813209fc02380a900160d8c0379897007e00ac2ee958302ce02f406080050d3e0b1c2668006819f40840d081b9208a0aec83b407da13a06840dc9105057644ea003c02b02ce494c8409145249e01f4003924b094617e2002c0c100de0264023802b02ce02a42ee83630016001413f877308020b7495e8007055a027699c809c8183011c04c836300de00ac0b380a90bba02f40059583019e0032054c099008e00343b9836300de00ac0b3816121be450c06a907f018206e491940058132011c006877306c601bc015816702c202a40029143018241fc06ad0bf22bd03060e981df22fe) (ReplayFast.packedGroup 6 0xe40228025002e30dc01b8138808b03c4a674039802e39f401c80250cfe005c133808d06fe0a241458045069e011c05a808f1de23c943098c66808f005c72c40458d1219fc3438677002e569c0738e588073009401a86890d0e00be0029281001e1a0a012c00f004a535c00780390d121a1c00b83fb005e0a1c10040258d121a1c002802480730dec1fd827b04cd00d600b803506c2177400140359e0a005e00b82a50069005e01a800d2a4a005cbaa887d00721dcc4d780b32b4e031a021c00f0d3a027201cd525001a00d400b975510fa003c1fe4017801a003c00283fd032621f400b90be806b00e4cbd8003001e00d201cc0030016549400680390bba01047e081a5222900e6001800b2a4a00340208039033606c47d64041806604ec14b85a30b5a069a01fc58509f6119201dc193038d00dea8b80a280631414720402f8146009694083fa80331b9c00c401ba6ca55ba00ad45903a2078c7884011802209140088217005e070c00781410e82003401882110076681c48c8831002a55542864015805e00440078141042e070c3a0803b340e24549a68015122e22f400685c100361dcc01882110d820a1401b80af0d321a2c0128239075228d41d1863b05e6428a00ac011042e070c24a800d001e05042e0820d0bae005458440258022085c01781c3007600dc05786c100361dcc142831b007e07a401281eb0d321a2c007800d028217043a0849128fa129ca339353265a0e4c1d182f3177a107201fc011006e02bc34c800f001a05043a09a0700360a14360891d10ca24549a68917117a62e43908173008500de007800d002205043a08495340e246400d82850d8224744328915269a245c45e883f0d6a1da401882110bda1a4438f88bf006e010418d803f03d2166cc5c81bd02e61a74021c38f041e0e4cca94041802200c410882390752065c107403f801e004400d8141094e568c0f34037801a004400781410b820834a18803680770034008800f00760502017c00d0022003c0a0802f00770fcc107402f805e05cc0018011042e006c006800f028200c410885cf041a00dc01d86770d120a1428686b7026a246402080af0086079c0fd803f0379010e00780030d7e006c3b9800d006258dc04298dd0c4e136c98f817e80834ff435f801b0ee6004401882110bda1a4438f89f7037a65ec6dc87c28077004400781410e82003410b85c10f220044018821100361dcc8e081bd0d2e085c01781730006173c01b820d09ea003c0a08741001a17043b482791232245c48a891d105605b4424889310ca079c13e803b015e17b438f89f711d21adc187838f0726083c07480df11ce297c2bb82fb05fa0c5a01dc6bf0d321cdc325867107264b2201bc011041a13d400781410e8200342e0801b0062084413c82710cca09cc3ca8917123a21244498865041e03a44c28af70a8a15e42bb823906360e3c1c988e71cd20bec17e86ed06ba3fdc3108316805f1afc008800f02821d0400682170b82006c3b9802f04e2199433591c10f2a06f448a859b269a07a4584820d0b9e12440d78002805f0034008800f0282085c2e0802f006e004400781410e820034018821107520234c8283a30b9e07b417981b4806f00bc11c800d0022003c0a082170b820834105820e805f004410b81eb005e004410686bf001e05043a0800d0b82006c3b980313336245c48a8893269a2c2424981bd0d3a65ec4aa8a9f0f864704baa81432a261144144810905ca231409681e8805f004400781410e82003410b85c1333624641078011001e05043a0801b0ee600c4108802f0a1a0a148e081bd0d2e166c0b681e918b6079a017c01b0022003c0a083dd063607ac018821114224a9411d839303ce1d64064845512de070c0b984ef02d1004600d8005002100560b98002802300ec01b8db3201a666c0178041122a1ef44be80110029010601d80371b6600342be8b8a807f240c4aa4015806e2cc4028859d165900460088037007600542dc859d33022de41588919122a23443de9447172251ecae6940916d650445cb403b801a006c01d80370f120014044869517161c742be8157019a046a01dc0371ec2006c0028089006e00342e0859d333600ec2be8b78807724543de80370b8200442be9447172251f41584037801e00dc00d803b29a60494200403b801a003c59c83db011203fc008803b1216243c45e8865173e1c74cb38573051e104201dc695001e049c5cf40378036001407f80688063001400d402d870e3ea2014c001001e00d40148005060900a60008773070e470435f9349005200b4a70803f0bba473c305852b04f900b60008773070e4704002986f06fa0f3c006814b2d224bdc0829579207100a6000837d0b6a00ac03780010ee6601c7208029020a6374c36818101c900ae015802d000200c403f8323006e0034abc804c80630004a4594db0c4d00b6053818c805700dc00680f52dca4bc40b182ce805317dc97d8e4c804f059c928401d992e28640be401980e63d6484681e122a1004e1f183db025d003e00683790f6200c40168005003a0064007801331ba0532009c7b106f21af4c7580bb0f62003c00c8031003a00a2007c01900620074002800d06f21ec400794ed26ca004c09c802a803300c400287b100be00b4c4b97c50c4e4bfc013965526920064c1840278062))) (q (ReplayFast.packedGroup 5 0x1140f5925102de1b0400180050ee65d8c11686992ce64d4c34582f10012178200ac00b0002023409c802a8017005c00d800100060014bf1800b011a003609c90d48017000c002801302fa005c00d800106360d3c1a680170016003c00986992856175c1f4400b801a004c00b801b000201fc001800b2ec6001400a831b069e01b43608018802f004c00d800331c60c6c00e94f48027005ccd7801f0db21b4c36d85df01ea006c000807f00061dcc00692512f8a625c002800f0bba63748778c392fc600549a498652ec60adc7f182051272119420997df007a004a00fc00100061dcc09f85df003601fc0068005067e1774bdb8014802f007cc5a801b000201fc0f680030ee60034002800f0bba177cbf180152afe07ac4ba976312de04441c988db040a008c7ec8dad01b6005a00fd8b50036000403f81ed00060034be28005001e177400a81eb063625d4bb1834f07260e0c11686992c6e4d4c9bf827d007a0be44fd815500a6281a00dc01b001e00049a49897020a059c095807f2c42062c04d8dad007e104ca70930107265fb40f688cf002d006e001800129c204142da802730da5fb42ee88cf251647441c9800f03da005e05c8a070065001e0078006802b02341b18139003d001e006801700020054a9281050046001c005986d2f06476401980b900820fcc66c401780020054082957907fa0054000802d13765494006810506fa0e140028017135e5954bc1818b05920204972802904ba1a641964017800202fc0b585ea802b000c3b98001000a005c0f580212b4e5f84720814b057e0e0c0069497003651e404980150f26008c9a486990226685413e4023aaf2000200dc00d009e00c42ad801a8043000c002801712ea000415f80010c2e5d54bf08075000200349cd811c802f0d8c046813924f1000e0c680018042000400198bd001e005c01d40038006000401098bd001e005c2ee8c8508061a0c78240218042000600080250046099c16180370046005c00185dd0251008e00b8e59001e5d54000808d04ce0c6c3b980250586005c001800b135e1004059804314fe512cad3933f25d20d3a000c0250002548c00b8023014630da011c025005e561434e979b01220b1c01194eb2eaa0034000952301460d940c98f9a805f005c73e4001804a005c000838d005e00d40cc80378ee603c44d780b2806b005c09c8c36805f005c09c8c37000200941c783232c36000c1c6879b07da01ac09c89af0ee60034baa958501665a7c03d40258d121a1c0128035005e00e433f8677006e03d40234037802e00dc046826706fe0a1402280390cfe19dc023d1cf0005011664b830c806f) (q (ReplayFast.packedGroup 2 0x1c0018773000200241be8385070e62d400784010016001400681eb12ea032c08281670256590406c8c230c5a47e450d4005800a000a006c00129c2002400198b506fa5f8c006400b80060004004800f08020df4053802b060604e2004c0030002006c00b8005002a25d41c18013063600741a7800b01ea) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39427 : (runProg 6 (evenMask 217) (s39427,get4 s39427 0) p39427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h78 h79 h91 h96 h104 h109 h112 h120 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39427 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,(R Z6842 u104 104),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4281 u109 109),(R Z7604 u64 64),(R u65 Z845 65)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5012 u79 79),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2577,(R Z5827 u109 109),Z2577,Z2577⟩⟩,⟨⟨(R u68 Z174 68),Z3689,(R (R Z6991 u28 28) u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R Z4626 u109 109),(R (R Z7807 u64 64) u104 104),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R Z5191 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z6190 u28 28),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3866,Z7173,(R u1 Z405 1)⟩,⟨Z1211,(R Z4775 u78 78),Z1211,Z1211⟩,⟨(R u121 Z2123 121),(R Z5444 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z6453,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z620,(R Z4056 u79 79),(R (R Z7352 u28 28) u64 64),Z620⟩,⟨Z1479,(R (R Z4873 u78 78) u124 124),Z1479,Z1479⟩,⟨(R Z2267 u48 48),Z5671,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3206,Z6716,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R Z6890 u28 28),(R u65 Z27 65)⟩,⟨Z899,(R Z4346 u91 91),(R Z7675 u104 104),Z899⟩,⟨(R u65 Z1698 65),(R Z5046 u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z5986 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z248,Z3729,Z7044,Z248⟩,⟨Z1105,Z4690,Z1105,Z1105⟩,⟨(R Z1919 u109 109),Z5258,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2784 117),Z6242,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z466,Z3950,Z7193,Z466⟩,⟨(R u121 Z1279 121),(R (R Z4796 u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2176,(R (R Z5478 u91 91) u124 124),Z2176,Z2176⟩,⟨(R u57 Z2949 57),(R (R Z6529 u28 28) u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4104 u79 79),Z7425,(R u46 Z659 46)⟩,⟨Z1507,(R Z4903 u78 78),Z1507,Z1507⟩,⟨(R u46 Z2356 46),Z5708,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3256,Z6741,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3568,Z6917,(R u68 (R u65 Z65 65) 68)⟩,⟨Z950,Z4474,(R Z7709 u28 28),Z950⟩,⟨Z1750,Z5087,Z1750,Z1750⟩,⟨Z2674,Z6050,Z2674,Z2674⟩⟩,⟨⟨Z303,Z3763,Z7073,Z303⟩,⟨Z1135,(R (R (R Z4736 u78 78) u79 79) u91 91),Z1135,Z1135⟩,⟨Z1977,Z5302,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6302,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z517,(R (R Z3991 u78 78) u91 91),(R Z7243 u28 28),Z517⟩,⟨Z1328,(R Z4817 u78 78),Z1328,Z1328⟩,⟨Z2210,Z5526,Z2210,Z2210⟩,⟨(R u57 Z3000 57),(R Z6565 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z707,(R Z4158 u109 109),Z7454,Z707⟩,⟨Z1535,(R (R Z4944 u79 79) u109 109),Z1535,Z1535⟩,⟨Z2417,(R Z5731 u109 109),Z2417,Z2417⟩,⟨Z3339,(R Z6763 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3616,Z6938,(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),Z4554,(R Z7756 u104 104),(R u68 Z1004 68)⟩,⟨Z1808,Z5146,Z1808,Z1808⟩,⟨(R u53 Z2726 53),Z6114,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3809,(R (R Z7127 u28 28) u64 64),(R u4 Z346 4)⟩,⟨Z1169,(R Z4756 u78 78),Z1169,Z1169⟩,⟨Z2031,(R Z5374 u109 109),Z2031,Z2031⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z6358 u28 28),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4016 u78 78),(R Z7296 u28 28),(R u68 Z577 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4849 u78 78),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2233,(R Z5565 u109 109),Z2233,Z2233⟩,⟨(R (R Z3075 u28 28) u64 64),Z6646,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z723,Z4220,(R Z7511 u64 64),Z723⟩,⟨(R u32 Z1562 32),(R (R Z4976 u79 79) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),Z5778,(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,⟨Z3385,Z6788,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3465,(R Z6855 u64 64),(R u1 Z13 1)⟩,⟨Z864,(R Z4302 u124 124),(R Z7631 u64 64),Z864⟩,⟨(R u32 Z1614 32),(R Z5019 u79 79),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2585,(R (R Z5836 u109 109) u124 124),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z186 1),Z3694,(R Z7003 u104 104),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),(R (R Z4637 u109 109) u124 124),(R Z7821 u104 104),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),Z5206,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z6200,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3875,Z7179,(R u65 Z422 65)⟩,⟨(R u120 Z1221 120),(R (R Z4781 u78 78) u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u46 Z2137 46),(R Z5452 u91 91),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2937 121),(R Z6489 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4064 u79 79) u91 91),Z7362,(R (R Z646 u78 78) u79 79)⟩,⟨Z1495,(R (R Z4878 u78 78) u109 109),Z1495,Z1495⟩,⟨(R u112 Z2275 112),(R Z5677 u124 124),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R Z6725 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,Z6901,(R u65 Z31 65)⟩,⟨Z908,(R Z4366 u91 91),(R Z7687 u64 64),Z908⟩,⟨Z1712,(R (R Z5054 u79 79) u124 124),Z1712,Z1712⟩,⟨Z2645,(R Z6006 u104 104),Z2645,Z2645⟩⟩,⟨⟨Z254,Z3735,Z7053,Z254⟩,⟨Z1116,Z4702,Z1116,Z1116⟩,⟨(R u46 Z1935 46),Z5268,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2788 117),Z6256,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z3975 u78 78) u79 79),Z7197,(R Z487 u78 78)⟩,⟨Z1305,(R (R Z4801 u78 78) u91 91),Z1305,Z1305⟩,⟨(R Z2183 u110 110),(R (R (R Z5485 u91 91) u109 109) u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2953 57),Z6534,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z663,(R Z4116 u79 79),(R Z7434 u28 28),Z663⟩,⟨(R u32 Z1511 32),(R Z4919 u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2366 46),Z5715,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3261,Z6746,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3575,Z6923,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z967 u91 91),(R Z4483 u109 109),(R Z7715 u28 28),(R Z967 u91 91)⟩,⟨Z1761,(R Z5100 u91 91),Z1761,Z1761⟩,⟨(R Z2689 u56 56),Z6068,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z317,Z3780,Z7079,Z317⟩,⟨Z1151,(R (R Z4741 u78 78) u79 79),Z1151,Z1151⟩,⟨Z1995,(R Z5313 u91 91),Z1995,Z1995⟩,⟨(R u117 Z2846 117),Z6314,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4001 u78 78),Z7254,(R Z541 u79 79)⟩,⟨Z1335,(R (R Z4823 u78 78) u124 124),Z1335,Z1335⟩,⟨Z2217,Z5541,Z2217,Z2217⟩,⟨(R u57 Z3010 57),(R Z6578 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z711,Z4181,Z7459,Z711⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z4955 u79 79) u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2421,(R Z5753 u109 109),Z2421,Z2421⟩,⟨Z3353,Z6769,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3632,Z6943,(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),Z4569,(R Z7768 u64 64),(R u68 Z1012 68)⟩,⟨Z1816,Z5156,Z1816,Z1816⟩,⟨(R u53 Z2732 53),Z6138,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3835,Z7142,(R u4 Z353 4)⟩,⟨Z1177,(R (R Z4760 u78 78) u109 109),Z1177,Z1177⟩,⟨(R (R Z2054 u48 48) u56 56),Z5381,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2914 57),Z6374,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4028 u78 78),Z7300,(R u68 Z586 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z4854 u78 78),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2237,Z5654,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6664 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z729,(R Z4242 u124 124),(R Z7538 u64 64),Z729⟩,⟨Z1566,(R Z4993 u79 79),Z1566,Z1566⟩,⟨(R u112 (R Z2505 u104 104) 112),(R Z5787 u124 124),(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨Z3413,Z6796,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R Z6871 u104 104),(R u1 Z18 1)⟩,⟨Z885,Z4310,(R (R Z7637 u28 28) u104 104),Z885⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5027 u79 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2601,Z5914,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z208 65),Z3718,(R Z7024 u104 104),(R u65 Z208 65)⟩,⟨Z1088,(R Z4642 u109 109),(R Z7834 u104 104),Z1088⟩,⟨(R u53 Z1874 53),(R Z5220 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z6214,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3880,Z7183,(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z4785 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,(R (R Z5456 u91 91) u109 109),Z2145,Z2145⟩,⟨(R u121 Z2941 121),(R Z6494 u28 28),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4080 u79 79),(R Z7382 u64 64),(R (R Z650 u78 78) u109 109)⟩,⟨Z1499,(R (R Z4891 u78 78) u124 124),Z1499,Z1499⟩,⟨(R u46 Z2296 46),(R Z5682 u109 109),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R Z3234 u64 64),Z6732,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R Z6906 u28 28),Z35⟩,⟨Z915,Z4386,(R Z7692 u28 28),Z915⟩,⟨Z1735,Z5064,Z1735,Z1735⟩,⟨Z2659,Z6030,Z2659,Z2659⟩⟩,⟨⟨(R Z276 u78 78),Z3743,Z7059,(R Z276 u78 78)⟩,⟨Z1123,(R Z4726 u124 124),Z1123,Z1123⟩,⟨Z1957,Z5276,Z1957,Z1957⟩,⟨(R u53 Z2818 53),(R Z6270 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z492 u78 78),(R Z3981 u78 78),Z7224,(R Z492 u78 78)⟩,⟨Z1315,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1315,Z1315⟩,⟨(R Z2187 u110 110),(R Z5498 u91 91),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2977 121),(R Z6545 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u46 Z667 46),Z4126,(R Z7441 u28 28),(R u46 Z667 46)⟩,⟨(R u32 Z1515 32),(R Z4926 u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R u46 Z2372 46) u48 48),Z5720,(R (R u46 Z2372 46) u48 48),(R (R u46 Z2372 46) u48 48)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z6753 u28 28),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3591,Z6929,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),Z4496,(R Z7724 u28 28),(R u4 Z973 4)⟩,⟨Z1765,Z5113,Z1765,Z1765⟩,⟨(R u120 Z2699 120),Z6082,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z332 u79 79),Z3789,(R Z7107 u28 28),(R Z332 u79 79)⟩,⟨Z1156,(R (R Z4746 u78 78) u79 79),Z1156,Z1156⟩,⟨Z2018,Z5353,Z2018,Z2018⟩,⟨(R u120 Z2892 120),Z6324,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z546,(R Z4008 u78 78),(R Z7264 u64 64),Z546⟩,⟨Z1339,(R Z4839 u78 78),Z1339,Z1339⟩,⟨Z2222,Z5549,Z2222,Z2222⟩,⟨(R u57 Z3014 57),(R Z6606 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z715,Z4187,(R Z7474 u104 104),Z715⟩,⟨(R u32 Z1554 32),(R (R Z4961 u79 79) u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2433 112),Z5759,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3372,(R Z6778 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3641,Z6973,(R u68 Z166 68)⟩,⟨Z1023,Z4586,(R Z7790 u64 64),Z1023⟩,⟨(R u4 Z1825 4),(R Z5166 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z6158,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3854,Z7147,(R u68 Z371 68)⟩,⟨Z1181,(R Z4766 u78 78),Z1181,Z1181⟩,⟨(R u57 Z2086 57),(R Z5396 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),(R Z6406 u28 28),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4040 u78 78) u124 124),(R Z7306 u64 64),(R u68 Z592 68)⟩,⟨Z1469,(R Z4859 u78 78),Z1469,Z1469⟩,⟨Z2241,(R Z5660 u124 124),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6682,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u32 Z764 32),Z4250,(R Z7578 u28 28),(R u32 Z764 32)⟩,⟨Z1571,(R Z5000 u79 79),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5795 u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3420,(R Z6828 u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z6882 u64 64),(R u65 Z23 65)⟩,⟨Z890,(R Z4330 u91 91),(R Z7651 u64 64),Z890⟩,⟨(R u1 Z1663 1),(R (R (R Z5033 u79 79) u109 109) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,Z5970,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z218 65),Z3724,Z7037,(R u65 Z218 65)⟩,⟨Z1100,Z4676,Z7846,Z1100⟩,⟨(R u117 Z1903 117),Z5248,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6230 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z459,Z3884,Z7189,Z459⟩,⟨(R u57 Z1251 57),(R Z4790 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u46 Z2154 46),(R Z5467 u91 91),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2945 121),(R Z6506 u28 28),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z655,(R (R Z4089 u79 79) u109 109),Z7402,Z655⟩,⟨(R u32 Z1503 32),(R Z4896 u78 78),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2321,Z5693,Z2321,Z2321⟩,⟨Z3246,(R Z6737 u28 28),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,Z6910,(R u4 (R u1 Z39 1) 4)⟩,⟨Z926,Z4414,(R Z7700 u28 28),Z926⟩,⟨Z1743,Z5077,Z1743,Z1743⟩,⟨Z2665,Z6040,Z2665,Z2665⟩⟩,⟨⟨Z281,Z3753,(R Z7067 u64 64),Z281⟩,⟨Z1127,Z4732,Z1127,Z1127⟩,⟨(R Z1973 u104 104),(R Z5287 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2822 53),Z6284,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z506,(R Z3986 u78 78),(R Z7237 u64 64),Z506⟩,⟨Z1322,(R (R Z4812 u78 78) u91 91),Z1322,Z1322⟩,⟨Z2194,(R Z5508 u91 91),Z2194,Z2194⟩,⟨(R u121 Z2981 121),Z6557,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u46 Z671 46),Z4149,Z7448,(R u46 Z671 46)⟩,⟨Z1519,(R (R Z4934 u79 79) u124 124),Z1519,Z1519⟩,⟨Z2413,(R Z5726 u109 109),Z2413,Z2413⟩,⟨Z3323,Z6757,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,Z6934,(R u4 Z154 4)⟩,⟨(R u4 Z986 4),Z4518,Z7738,(R u4 Z986 4)⟩,⟨Z1789,Z5136,Z1789,Z1789⟩,⟨(R u53 Z2722 53),Z6102,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3800,(R Z7120 u28 28),(R u4 Z339 4)⟩,⟨Z1161,(R Z4751 u78 78),Z1161,Z1161⟩,⟨(R Z2024 u104 104),(R Z5360 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u120 Z2900 120),Z6338,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4012 u78 78),(R Z7291 u64 64),(R u4 Z557 4)⟩,⟨(R Z1363 u28 28),(R Z4844 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2226,(R Z5560 u109 109),Z2226,Z2226⟩,⟨(R u121 Z3039 121),(R Z6626 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z719,Z4206,Z7492,Z719⟩,⟨(R u32 Z1558 32),(R Z4968 u79 79),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 Z2486 112),(R Z5766 u109 109),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3378,Z6783,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3647,(R Z6983 u28 28),(R u68 Z170 68)⟩,⟨(R u53 Z1043 53),Z4604,Z7801,(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),Z5181,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6172,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R (R Z7162 u64 64) u104 104),(R u1 Z389 1)⟩,⟨(R u32 Z1190 32),(R Z4770 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2105,Z5417,Z2105,Z2105⟩,⟨(R u57 Z2929 57),(R Z6426 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z605,(R Z4045 u78 78),(R Z7342 u64 64),Z605⟩,⟨Z1473,(R (R Z4865 u78 78) u124 124),Z1473,Z1473⟩,⟨Z2252,Z5666,Z2252,Z2252⟩,⟨(R Z3180 u64 64),(R Z6710 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4266,(R Z7586 u28 28),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5004 u79 79) u109 109),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5815 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,(R (R Z6833 u28 28) u104 104),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,Z6843,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4282 u109 109),Z7615,(R u65 Z849 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5013 u79 79) u109 109),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2581,(R Z5830 u109 109),Z2581,Z2581⟩⟩,⟨⟨Z175,Z3690,Z6992,Z175⟩,⟨(R u117 Z1062 117),(R Z4628 u109 109),Z7809,(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),Z5192,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z6193,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,Z7176,(R u65 Z415 65)⟩,⟨(R u120 Z1212 120),(R (R Z4776 u78 78) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2125 121),(R Z5445 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z6462,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,(R (R Z4061 u79 79) u91 91),Z7353,Z621⟩,⟨Z1481,(R Z4874 u78 78),Z1481,Z1481⟩,⟨(R Z2268 u48 48),(R Z5672 u109 109),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3207 u110 110),Z6718,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z6892,(R u65 Z28 65)⟩,⟨Z901,(R (R Z4358 u91 91) u124 124),(R (R Z7677 u64 64) u104 104),Z901⟩,⟨(R u65 Z1700 65),(R (R Z5048 u79 79) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z5989,Z2634,Z2634⟩⟩,⟨⟨Z249,Z3730,Z7048,Z249⟩,⟨Z1110,Z4692,Z1110,Z1110⟩,⟨Z1924,Z5259,Z1924,Z1924⟩,⟨(R u117 Z2785 117),(R Z6250 u28 28),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z470,Z3954,Z7194,Z470⟩,⟨(R u121 Z1280 121),(R Z4797 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,(R Z5479 u91 91),Z2177,Z2177⟩,⟨(R u57 Z2950 57),(R (R Z6530 u28 28) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z660,(R (R Z4110 u79 79) u124 124),(R Z7428 u104 104),Z660⟩,⟨Z1508,(R Z4911 u79 79),Z1508,Z1508⟩,⟨(R u46 Z2357 46),(R Z5709 u109 109),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3258,(R Z6742 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3570,Z6920,Z88⟩,⟨Z956,Z4478,(R (R Z7711 u28 28) u64 64),Z956⟩,⟨Z1752,(R Z5092 u91 91),Z1752,Z1752⟩,⟨Z2675,(R Z6058 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z304,Z3775,Z7075,Z304⟩,⟨Z1137,(R (R Z4737 u78 78) u79 79),Z1137,Z1137⟩,⟨Z1982,Z5305,Z1982,Z1982⟩,⟨(R u117 Z2843 117),(R Z6306 u28 28),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z518,(R (R Z3992 u78 78) u91 91),(R Z7245 u28 28),Z518⟩,⟨Z1329,(R (R Z4818 u78 78) u109 109),Z1329,Z1329⟩,⟨Z2212,Z5530,Z2212,Z2212⟩,⟨(R u57 Z3001 57),(R Z6567 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z708,Z4166,(R Z7455 u104 104),Z708⟩,⟨Z1544,(R Z4950 u79 79),Z1544,Z1544⟩,⟨Z2418,Z5745,Z2418,Z2418⟩,⟨Z3341,Z6764,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3618,Z6939,(R u68 Z159 68)⟩,⟨(R u68 Z1006 68),(R Z4558 u109 109),(R (R Z7758 u64 64) u104 104),(R u68 Z1006 68)⟩,⟨Z1813,(R Z5149 u109 109),Z1813,Z1813⟩,⟨(R u53 Z2728 53),(R Z6126 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3823,Z7128,(R u4 Z347 4)⟩,⟨Z1172,(R Z4757 u78 78),Z1172,Z1172⟩,⟨(R (R Z2051 u48 48) u56 56),Z5376,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z6361,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4018 u78 78) u109 109),Z7297,(R u68 Z580 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z4850 u78 78),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2234,Z5579,Z2234,Z2234⟩,⟨(R Z3076 u28 28),(R Z6650 u64 64),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z724,(R Z4222 u109 109),(R Z7514 u28 28),Z724⟩,⟨(R u32 Z1563 32),(R Z4977 u79 79),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z5781,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,⟨Z3386,Z6790,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3467,Z6860,(R u1 Z14 1)⟩,⟨Z877,Z4305,(R Z7633 u28 28),Z877⟩,⟨(R u32 Z1620 32),(R Z5020 u79 79),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2598,(R Z5837 u109 109),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z202 65),Z3696,Z7006,(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R (R Z4638 u109 109) u124 124),(R (R Z7822 u64 64) u104 104),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),(R Z5213 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z6202,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3876,Z7180,(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),(R Z4782 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2138,(R Z5453 u91 91),Z2138,Z2138⟩,⟨(R u121 Z2938 121),(R Z6491 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4066 u79 79),(R Z7364 u104 104),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1496,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1496,Z1496⟩,⟨(R u112 Z2279 112),Z5678,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3231,Z6728,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z6902,(R u65 Z32 65)⟩,⟨Z911,(R Z4368 u91 91),(R Z7688 u28 28),Z911⟩,⟨Z1724,(R (R Z5055 u79 79) u124 124),Z1724,Z1724⟩,⟨Z2647,Z6010,Z2647,Z2647⟩⟩,⟨⟨Z264,Z3737,Z7056,Z264⟩,⟨Z1117,Z4708,Z1117,Z1117⟩,⟨Z1937,(R Z5269 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2789 117),Z6260,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z3976 u78 78) u79 79),Z7199,(R Z488 u78 78)⟩,⟨(R Z1310 u28 28),(R (R Z4802 u78 78) u91 91),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R Z2184 u110 110),(R (R Z5486 u91 91) u109 109),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2954 57),Z6537,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z664,(R Z4118 u79 79),(R Z7435 u28 28),Z664⟩,⟨(R u32 Z1512 32),(R (R Z4922 u79 79) u91 91),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u46 Z2367 46),Z5716,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3263,(R Z6747 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3577,Z6924,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z968 u91 91),(R Z4484 u109 109),(R (R Z7717 u28 28) u64 64),(R Z968 u91 91)⟩,⟨Z1762,(R Z5101 u91 91),Z1762,Z1762⟩,⟨(R u120 Z2693 120),Z6070,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z328 u79 79),Z3784,(R Z7081 u64 64),(R Z328 u79 79)⟩,⟨Z1153,(R (R Z4742 u78 78) u79 79),Z1153,Z1153⟩,⟨Z2003,(R (R Z5319 u91 91) u109 109),Z2003,Z2003⟩,⟨(R u117 Z2847 117),Z6316,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4002 u78 78),(R Z7256 u64 64),(R Z543 u91 91)⟩,⟨Z1336,(R Z4824 u78 78),Z1336,Z1336⟩,⟨Z2219,Z5542,Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z6592,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z712,Z4182,(R Z7460 u64 64),Z712⟩,⟨(R Z1551 u78 78),(R (R Z4956 u79 79) u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2423 u48 48),Z5755,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3355,Z6770,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3633,(R Z6945 u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R Z4578 u124 124),(R Z7781 u64 64),(R u68 Z1013 68)⟩,⟨Z1817,(R Z5157 u109 109),Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z6142,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R Z7144 u64 64),(R u68 Z361 68)⟩,⟨Z1178,(R Z4762 u78 78),Z1178,Z1178⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5391 u109 109),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2917 57),(R Z6378 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4029 u78 78),(R Z7301 u104 104),(R u68 Z587 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z4856 u78 78) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2238,(R Z5655 u109 109),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6666 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z730,Z4245,(R Z7554 u104 104),Z730⟩,⟨Z1568,(R (R Z4994 u79 79) u109 109),Z1568,Z1568⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z5788,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,⟨Z3415,(R Z6805 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3472,(R (R Z6873 u64 64) u104 104),(R u65 Z20 65)⟩,⟨Z887,(R Z4314 u91 91),(R Z7640 u28 28),Z887⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5028 u79 79),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2602,Z5958,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z212 65),Z3719,(R (R Z7026 u64 64) u104 104),(R u65 Z212 65)⟩,⟨Z1090,(R Z4645 u109 109),(R Z7835 u104 104),Z1090⟩,⟨(R u53 Z1879 53),(R Z5221 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),Z6222,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3881,Z7185,(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z4787 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2147 46),(R (R Z5461 u91 91) u124 124),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2942 121),(R Z6497 u28 28),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4082 u79 79),(R Z7385 u104 104),(R (R Z651 u79 79) u109 109)⟩,⟨Z1500,(R Z4892 u78 78),Z1500,Z1500⟩,⟨(R u46 Z2299 46),(R (R Z5684 u109 109) u124 124),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3235 u64 64),Z6733,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3543,Z6907,(R u4 (R u1 Z36 1) 4)⟩,⟨Z916,(R Z4390 u109 109),(R Z7694 u28 28),Z916⟩,⟨Z1736,(R Z5065 u109 109),Z1736,Z1736⟩,⟨Z2660,Z6034,Z2660,Z2660⟩⟩,⟨⟨Z277,Z3745,Z7061,Z277⟩,⟨Z1124,Z4729,Z1124,Z1124⟩,⟨Z1969,(R Z5277 u109 109),Z1969,Z1969⟩,⟨(R u53 Z2819 53),(R Z6272 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,(R Z3982 u78 78),(R Z7226 u64 64),Z493⟩,⟨Z1316,(R (R Z4807 u78 78) u91 91),Z1316,Z1316⟩,⟨(R Z2188 u110 110),(R Z5501 u91 91),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2978 121),(R Z6546 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4130 u91 91),(R (R Z7443 u28 28) u64 64),(R u46 Z668 46)⟩,⟨(R u32 Z1516 32),(R Z4927 u79 79),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R u46 Z2374 46) u48 48),(R Z5722 u124 124),(R (R u46 Z2374 46) u48 48),(R (R u46 Z2374 46) u48 48)⟩,⟨(R u120 (R u112 Z3304 112) 120),Z6754,(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3593,(R Z6931 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),(R Z4502 u124 124),(R (R Z7726 u28 28) u64 64),(R u4 Z976 4)⟩,⟨Z1782,Z5128,Z1782,Z1782⟩,⟨(R u120 Z2704 120),Z6090,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R Z333 u79 79),Z3791,(R Z7117 u64 64),(R Z333 u79 79)⟩,⟨Z1157,(R (R (R Z4748 u78 78) u79 79) u124 124),Z1157,Z1157⟩,⟨Z2020,Z5354,Z2020,Z2020⟩,⟨(R u120 Z2894 120),(R Z6326 u104 104),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4009 u78 78),Z7275,(R u4 Z548 4)⟩,⟨Z1340,(R Z4840 u78 78),Z1340,Z1340⟩,⟨Z2223,Z5550,Z2223,Z2223⟩,⟨(R u57 Z3015 57),Z6610,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z716,Z4190,(R Z7476 u104 104),Z716⟩,⟨(R u32 Z1555 32),(R (R (R Z4963 u79 79) u91 91) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2435 112),(R Z5762 u109 109),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3373,Z6780,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3642,(R Z6976 u104 104),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),Z4587,(R Z7795 u64 64),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),(R Z5167 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z6162,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3858,Z7149,(R u68 Z372 68)⟩,⟨Z1182,(R Z4767 u78 78),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5405 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),Z6409,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z599,(R Z4041 u78 78),(R Z7331 u64 64),Z599⟩,⟨Z1470,(R (R Z4860 u78 78) u109 109),Z1470,Z1470⟩,⟨Z2242,Z5661,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6685 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u32 Z766 32),Z4252,(R Z7579 u28 28),(R u32 Z766 32)⟩,⟨Z1572,(R Z5001 u79 79),Z1572,Z1572⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5805,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3422,(R Z6829 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z6884,(R u65 Z24 65)⟩,⟨Z892,(R Z4334 u91 91),(R Z7659 u64 64),Z892⟩,⟨(R u65 Z1689 65),(R (R Z5034 u79 79) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z5972,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z219 65),Z3725,Z7038,(R u65 Z219 65)⟩,⟨Z1101,(R Z4682 u124 124),(R Z7852 u64 64),Z1101⟩,⟨(R u117 Z1907 117),Z5249,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6234,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z461,Z3885,Z7190,Z461⟩,⟨(R u121 Z1268 121),(R (R Z4791 u78 78) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,(R Z5471 u91 91),Z2164,Z2164⟩,⟨Z2946,(R (R Z6510 u28 28) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4090 u79 79) u109 109),Z7414,(R u46 Z656 46)⟩,⟨(R u32 Z1504 32),(R Z4897 u78 78),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2353 46),(R Z5695 u124 124),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3247,Z6738,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3563,(R Z6911 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z935,Z4416,(R Z7702 u28 28),Z935⟩,⟨Z1744,Z5078,Z1744,Z1744⟩,⟨Z2666,Z6042,Z2666,Z2666⟩⟩,⟨⟨Z290,Z3754,Z7070,Z290⟩,⟨Z1128,(R (R Z4733 u78 78) u79 79),Z1128,Z1128⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5290 u109 109),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6286,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z512,(R Z3988 u78 78),(R Z7238 u28 28),Z512⟩,⟨Z1325,(R Z4814 u78 78),Z1325,Z1325⟩,⟨Z2196,Z5522,Z2196,Z2196⟩,⟨(R u121 Z2982 121),Z6558,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u46 Z672 46),Z4150,Z7450,(R u46 Z672 46)⟩,⟨Z1520,(R Z4935 u79 79),Z1520,Z1520⟩,⟨Z2414,(R Z5727 u109 109),Z2414,Z2414⟩,⟨Z3327,(R Z6758 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,(R Z6935 u28 28),(R u4 Z155 4)⟩,⟨(R u4 Z989 4),Z4520,(R Z7740 u64 64),(R u4 Z989 4)⟩,⟨Z1790,Z5138,Z1790,Z1790⟩,⟨(R u53 Z2723 53),Z6106,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3801,(R (R Z7122 u28 28) u104 104),(R u4 Z340 4)⟩,⟨Z1163,(R Z4752 u78 78),Z1163,Z1163⟩,⟨(R Z2026 u104 104),Z5361,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u120 Z2903 120),Z6340,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4013 u78 78),Z7293,(R u4 Z561 4)⟩,⟨(R Z1364 u28 28),(R (R Z4846 u78 78) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2228,(R Z5561 u109 109),Z2228,Z2228⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6630 u104 104),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z720,Z4210,(R Z7501 u28 28),Z720⟩,⟨(R u32 Z1559 32),(R Z4969 u79 79),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u112 Z2487 112),(R Z5767 u109 109),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3380,Z6784,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3651,(R Z6985 u28 28),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),(R Z4610 u124 124),(R Z7803 u104 104),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),Z5182,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),Z6174,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3862,Z7164,(R u1 Z392 1)⟩,⟨(R u32 Z1193 32),(R Z4772 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2112 121),(R Z5421 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2930 121),Z6430,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z609,(R Z4046 u78 78),(R Z7343 u28 28),Z609⟩,⟨Z1475,(R Z4866 u78 78),Z1475,Z1475⟩,⟨Z2256,Z5667,Z2256,Z2256⟩,⟨Z3197,Z6713,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z814 1),Z4270,(R (R Z7587 u28 28) u64 64),(R u1 Z814 1)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5009 u79 79) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5816,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,(R Z6834 u28 28),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3451,(R Z6847 u64 64),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z4290,(R Z7617 u64 64),(R u65 Z851 65)⟩,⟨(R u32 Z1608 32),(R Z5016 u79 79),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2582,(R Z5831 u109 109),Z2582,Z2582⟩⟩,⟨⟨(R u1 Z176 1),Z3691,Z6998,(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),(R Z4629 u109 109),Z7810,(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),Z5198,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),Z6194,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3873,(R Z7177 u28 28),(R u65 Z418 65)⟩,⟨(R u120 Z1215 120),(R Z4778 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2131 u109 109),(R (R Z5446 u91 91) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2935 121),Z6466,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z622,(R (R Z4062 u79 79) u91 91),Z7359,Z622⟩,⟨Z1485,(R Z4875 u78 78),Z1485,Z1485⟩,⟨(R u112 Z2269 112),Z5674,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3208 u110 110),(R Z6720 u28 28),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z6898,(R u65 Z29 65)⟩,⟨Z903,(R Z4362 u91 91),(R Z7681 u64 64),Z903⟩,⟨(R u65 Z1703 65),(R Z5049 u79 79),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z5998,Z2635,Z2635⟩⟩,⟨⟨Z250,Z3732,Z7050,Z250⟩,⟨Z1113,(R Z4698 u124 124),Z1113,Z1113⟩,⟨Z1931,(R Z5260 u109 109),Z1931,Z1931⟩,⟨(R u117 Z2786 117),Z6253,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z476,(R (R Z3973 u78 78) u79 79),Z7195,Z476⟩,⟨Z1288,(R Z4798 u78 78),Z1288,Z1288⟩,⟨Z2178,(R (R Z5482 u91 91) u109 109),Z2178,Z2178⟩,⟨(R u57 Z2951 57),(R (R Z6531 u28 28) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4112 u79 79) u124 124),Z7431,(R u46 Z661 46)⟩,⟨Z1509,(R Z4912 u79 79),Z1509,Z1509⟩,⟨(R u46 Z2358 46),Z5711,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3259,Z6743,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3572,(R Z6921 u28 28),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z964 u91 91),(R Z4481 u109 109),(R (R Z7712 u28 28) u104 104),(R Z964 u91 91)⟩,⟨Z1755,(R Z5093 u91 91),Z1755,Z1755⟩,⟨Z2680,Z6061,Z2680,Z2680⟩⟩,⟨⟨Z306,Z3776,(R Z7076 u104 104),Z306⟩,⟨Z1146,(R (R Z4739 u78 78) u79 79),Z1146,Z1146⟩,⟨Z1984,(R Z5311 u124 124),Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6309,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z523,(R Z3994 u78 78),(R (R Z7247 u28 28) u64 64),Z523⟩,⟨Z1330,(R Z4820 u78 78),Z1330,Z1330⟩,⟨Z2215,Z5532,Z2215,Z2215⟩,⟨(R u57 Z3002 57),(R Z6568 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z709,Z4170,Z7456,Z709⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z4952 u79 79) u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2419,(R Z5751 u124 124),Z2419,Z2419⟩,⟨Z3351,Z6767,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3619,(R Z6940 u104 104),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R Z4560 u109 109),(R Z7762 u64 64),(R u68 Z1008 68)⟩,⟨Z1814,Z5151,Z1814,Z1814⟩,⟨(R u53 Z2729 53),Z6129,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3830,Z7134,(R u4 Z351 4)⟩,⟨Z1175,(R Z4758 u78 78),Z1175,Z1175⟩,⟨(R Z2052 u48 48),(R Z5379 u124 124),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z6362,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4020 u78 78) u109 109),Z7298,(R u68 Z581 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z4851 u78 78) u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2235,Z5586,Z2235,Z2235⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6654 u104 104),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z725,Z4230,(R (R Z7521 u28 28) u64 64),Z725⟩,⟨Z1564,(R Z4978 u79 79),Z1564,Z1564⟩,⟨(R u112 (R Z2503 u110 110) 112),Z5782,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3390,(R Z6792 u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R Z6862 u64 64),(R u1 Z15 1)⟩,⟨Z879,Z4306,(R Z7634 u28 28),Z879⟩,⟨(R u32 (R Z1627 u28 28) 32),(R (R Z5021 u79 79) u109 109),(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩,⟨Z2599,Z5862,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z206 65),Z3697,(R Z7008 u64 64),(R u65 Z206 65)⟩,⟨Z1076,(R (R Z4640 u109 109) u124 124),Z7824,Z1076⟩,⟨(R u68 Z1864 68),(R (R Z5214 u91 91) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),Z6206,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3877,Z7181,(R u65 Z427 65)⟩,⟨(R Z1229 u96 96),(R Z4783 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2140,(R Z5454 u91 91),Z2140,Z2140⟩,⟨(R u121 Z2939 121),(R Z6492 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4068 u79 79),Z7367,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1497,(R (R Z4881 u78 78) u109 109),Z1497,Z1497⟩,⟨(R u112 Z2281 112),Z5679,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3232 u64 64),(R Z6730 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3536,Z6904,(R u65 Z33 65)⟩,⟨Z913,Z4374,(R Z7689 u28 28),Z913⟩,⟨Z1729,(R Z5056 u79 79),Z1729,Z1729⟩,⟨Z2648,Z6022,Z2648,Z2648⟩⟩,⟨⟨Z270,Z3739,(R Z7057 u28 28),Z270⟩,⟨Z1118,(R Z4722 u124 124),Z1118,Z1118⟩,⟨(R u46 Z1939 46),Z5272,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2806,Z6262,Z2806,Z2806⟩⟩,⟨⟨Z490,(R Z3978 u78 78),(R Z7201 u64 64),Z490⟩,⟨(R Z1311 u28 28),(R (R Z4803 u78 78) u91 91),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R Z2185 u110 110),(R (R Z5487 u91 91) u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2955 57),Z6538,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4120 u79 79),(R (R Z7438 u28 28) u104 104),(R u46 Z665 46)⟩,⟨(R u32 Z1513 32),(R Z4923 u79 79),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2368 46),(R Z5717 u109 109),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u120 Z3292 120),Z6748,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3579,Z6925,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z969 u91 91),Z4490,(R (R Z7720 u28 28) u104 104),(R Z969 u91 91)⟩,⟨Z1763,Z5105,Z1763,Z1763⟩,⟨Z2696,Z6074,Z2696,Z2696⟩⟩,⟨⟨(R Z329 u79 79),Z3786,(R Z7084 u28 28),(R Z329 u79 79)⟩,⟨Z1154,(R (R (R Z4743 u78 78) u79 79) u109 109),Z1154,Z1154⟩,⟨Z2014,(R Z5326 u91 91),Z2014,Z2014⟩,⟨(R u117 Z2848 117),Z6318,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4003 u78 78),(R Z7259 u104 104),(R (R Z544 u79 79) u91 91)⟩,⟨Z1337,(R Z4825 u78 78),Z1337,Z1337⟩,⟨Z2220,(R Z5543 u109 109),Z2220,Z2220⟩,⟨(R u57 Z3012 57),Z6594,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z713,Z4184,(R Z7468 u104 104),Z713⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z4957 u79 79) u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2425 u48 48),Z5756,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3357,Z6774,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3635,Z6950,(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),Z4582,(R Z7784 u104 104),(R u68 Z1015 68)⟩,⟨Z1818,Z5160,Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z6146 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3840,Z7145,(R u68 Z365 68)⟩,⟨Z1179,(R Z4763 u78 78),Z1179,Z1179⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5394 u109 109) u124 124),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2918 57),Z6390,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4032 u78 78),Z7302,(R u68 Z589 68)⟩,⟨Z1447,(R Z4857 u78 78),Z1447,Z1447⟩,⟨Z2239,Z5657,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6670 u64 64) u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z758,Z4246,(R Z7567 u28 28),Z758⟩,⟨Z1569,(R Z4997 u79 79),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5793 u109 109) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,Z6809,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,Z6875,(R u65 Z21 65)⟩,⟨Z888,(R Z4322 u91 91),(R Z7641 u28 28),Z888⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z5030 u79 79) u109 109),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2607,Z5962,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z213 65),Z3721,Z7028,(R u65 Z213 65)⟩,⟨Z1093,(R Z4646 u109 109),(R Z7840 u104 104),Z1093⟩,⟨(R u53 Z1885 53),Z5225,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),Z6226,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z3882,(R Z7187 u64 64),Z436⟩,⟨(R u57 Z1248 57),(R Z4788 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2149 46),(R Z5462 u91 91),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2943 121),(R Z6498 u28 28),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z653,(R Z4086 u79 79),(R Z7391 u64 64),Z653⟩,⟨(R u32 Z1501 32),(R Z4893 u78 78),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2302 46),(R Z5685 u109 109),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3237,Z6734,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3547,Z6908,(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,Z4398,(R (R Z7696 u28 28) u64 64),Z917⟩,⟨Z1738,Z5072,Z1738,Z1738⟩,⟨Z2661,Z6036,Z2661,Z2661⟩⟩,⟨⟨(R Z279 u78 78),Z3749,(R Z7062 u104 104),(R Z279 u78 78)⟩,⟨Z1125,Z4730,Z1125,Z1125⟩,⟨(R (R Z1971 u104 104) u110 110),Z5283,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u53 Z2820 53),Z6274,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z499,(R Z3983 u78 78),Z7229,Z499⟩,⟨Z1317,(R (R (R Z4810 u78 78) u91 91) u124 124),Z1317,Z1317⟩,⟨Z2189,(R Z5502 u91 91),Z2189,Z2189⟩,⟨(R u121 Z2979 121),Z6549,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z669,Z4134,Z7444,Z669⟩,⟨Z1517,(R Z4928 u79 79),Z1517,Z1517⟩,⟨Z2401,Z5723,Z2401,Z2401⟩,⟨Z3317,Z6755,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3594,Z6932,(R u4 Z152 4)⟩,⟨(R u4 Z980 4),(R Z4504 u124 124),(R (R Z7731 u28 28) u64 64),(R u4 Z980 4)⟩,⟨Z1787,Z5129,Z1787,Z1787⟩,⟨(R Z2716 u124 124),Z6092,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z334,Z3792,(R Z7118 u28 28),Z334⟩,⟨Z1158,(R (R Z4749 u78 78) u79 79),Z1158,Z1158⟩,⟨Z2021,(R Z5355 u109 109),Z2021,Z2021⟩,⟨(R u120 Z2896 120),(R Z6328 u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4010 u78 78),(R Z7280 u104 104),(R u4 Z551 4)⟩,⟨Z1353,(R (R Z4841 u78 78) u109 109),Z1353,Z1353⟩,⟨Z2224,(R Z5551 u109 109),Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z6618,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z717,(R Z4194 u91 91),(R Z7487 u64 64),Z717⟩,⟨(R u32 Z1556 32),(R (R Z4964 u79 79) u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2444,(R Z5763 u109 109),Z2444,Z2444⟩,⟨Z3375,Z6781,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3644,(R Z6981 u64 64),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),(R Z4590 u109 109),(R Z7796 u64 64),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R Z5170 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R Z6166 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3859,(R Z7151 u64 64),(R u68 Z377 68)⟩,⟨(R u32 Z1184 32),(R Z4768 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2095 57),(R Z5415 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z6418,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z602,(R Z4042 u78 78),Z7334,Z602⟩,⟨Z1471,(R Z4862 u78 78),Z1471,Z1471⟩,⟨Z2245,Z5663,Z2245,Z2245⟩,⟨Z3158,(R Z6686 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u32 Z772 32),(R Z4254 u91 91),(R Z7580 u28 28),(R u32 Z772 32)⟩,⟨Z1573,(R Z5002 u79 79),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5809,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R Z6830 u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,Z6885,(R u65 Z25 65)⟩,⟨Z895,(R Z4336 u91 91),(R Z7666 u64 64),Z895⟩,⟨(R u65 Z1692 65),(R (R Z5035 u79 79) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z5974,Z2611,Z2611⟩⟩,⟨⟨Z225,Z3726,(R Z7042 u28 28),Z225⟩,⟨Z1103,Z4685,Z1103,Z1103⟩,⟨(R u117 Z1909 117),(R Z5250 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6236,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z462,Z3886,(R Z7191 u28 28),Z462⟩,⟨(R u121 Z1270 121),(R Z4793 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,(R Z5472 u91 91),Z2166,Z2166⟩,⟨(R u57 Z2947 57),(R Z6514 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,(R (R Z4092 u79 79) u109 109),(R Z7422 u64 64),Z657⟩,⟨Z1505,(R (R Z4901 u78 78) u124 124),Z1505,Z1505⟩,⟨(R u46 Z2354 46),(R Z5705 u124 124),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3254,Z6739,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3564,Z6914,(R u68 (R u65 Z63 65) 68)⟩,⟨Z938,Z4418,(R (R Z7704 u28 28) u64 64),Z938⟩,⟨Z1746,(R Z5080 u109 109),Z1746,Z1746⟩,⟨Z2668,Z6044,Z2668,Z2668⟩⟩,⟨⟨Z301,Z3756,(R Z7071 u28 28),Z301⟩,⟨Z1129,(R (R Z4734 u78 78) u79 79),Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R Z5291 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6294,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z514,(R (R Z3989 u78 78) u91 91),(R Z7239 u28 28),Z514⟩,⟨Z1326,(R Z4815 u78 78),Z1326,Z1326⟩,⟨Z2198,Z5523,Z2198,Z2198⟩,⟨(R Z2998 u124 124),Z6561,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z673,Z4151,(R Z7452 u64 64),Z673⟩,⟨Z1531,(R Z4936 u79 79),Z1531,Z1531⟩,⟨Z2415,(R (R Z5729 u109 109) u124 124),Z2415,Z2415⟩,⟨Z3331,Z6759,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3614,Z6936,(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R Z4524 u109 109),(R Z7747 u64 64),(R u68 Z999 68)⟩,⟨Z1791,Z5139,Z1791,Z1791⟩,⟨(R u53 Z2724 53),Z6108,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3803,(R Z7123 u28 28),(R u4 Z341 4)⟩,⟨Z1164,(R (R Z4753 u78 78) u91 91),Z1164,Z1164⟩,⟨(R Z2027 u104 104),Z5363,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z6342,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4014 u78 78),Z7294,(R u4 Z564 4)⟩,⟨(R Z1366 u28 28),(R Z4847 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2230,(R (R Z5563 u109 109) u124 124),Z2230,Z2230⟩,⟨(R Z3073 u64 64),Z6634,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z721,Z4214,Z7502,Z721⟩,⟨(R u32 Z1560 32),(R Z4970 u79 79),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2490 112),(R Z5776 u124 124),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3382,Z6786,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3684,(R (R Z6986 u28 28) u104 104),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),Z4613,(R Z7805 u104 104),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z5185,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z6176,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3863,(R Z7166 u64 64),(R u1 Z398 1)⟩,⟨(R u32 Z1196 32),(R Z4773 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2117 121),(R (R Z5428 u91 91) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2931 121),Z6442,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z614,(R Z4047 u78 78),(R Z7344 u28 28),Z614⟩,⟨Z1476,(R Z4867 u78 78),Z1476,Z1476⟩,⟨Z2258,(R Z5669 u124 124),Z2258,Z2258⟩,⟨Z3199,Z6714,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z840 65),Z4272,Z7590,(R u65 Z840 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5010 u79 79),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2560,(R (R Z5825 u109 109) u124 124),Z2560,Z2560⟩,⟨Z3430,(R Z6836 u28 28),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3462,Z6853,(R u1 Z12 1)⟩,⟨Z859,Z4294,(R Z7620 u104 104),Z859⟩,⟨(R u32 Z1609 32),(R (R Z5018 u79 79) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2584,(R (R Z5835 u109 109) u124 124),Z2584,Z2584⟩⟩,⟨⟨(R u1 Z180 1),Z3692,(R Z7000 u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),(R Z4632 u109 109),(R Z7820 u104 104),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R Z5200 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),Z6196,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3874,Z7178,(R u65 Z421 65)⟩,⟨(R u120 Z1218 120),(R Z4779 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2136,(R (R Z5451 u91 91) u124 124),Z2136,Z2136⟩,⟨(R u121 Z2936 121),(R Z6470 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z623,(R (R Z4063 u79 79) u91 91),(R Z7361 u64 64),Z623⟩,⟨Z1487,(R (R Z4877 u78 78) u109 109),Z1487,Z1487⟩,⟨(R u112 Z2273 112),Z5675,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3209 u110 110),Z6722,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,(R Z6900 u64 64),(R u65 Z30 65)⟩,⟨Z905,(R Z4364 u91 91),(R Z7686 u64 64),Z905⟩,⟨Z1706,(R Z5050 u79 79),Z1706,Z1706⟩,⟨Z2639,Z6002,Z2639,Z2639⟩⟩,⟨⟨Z251,Z3733,(R Z7052 u64 64),Z251⟩,⟨Z1114,Z4701,Z1114,Z1114⟩,⟨(R u46 Z1933 46),Z5266,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2787 117),Z6254,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z482,(R (R Z3974 u78 78) u79 79),(R Z7196 u104 104),Z482⟩,⟨Z1294,(R (R Z4799 u78 78) u91 91),Z1294,Z1294⟩,⟨Z2182,(R (R Z5483 u91 91) u109 109),Z2182,Z2182⟩,⟨(R u57 Z2952 57),Z6533,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 Z662 46),(R Z4114 u79 79),(R Z7433 u64 64),(R u46 Z662 46)⟩,⟨Z1510,(R (R Z4913 u79 79) u109 109),Z1510,Z1510⟩,⟨(R u46 Z2365 46),Z5712,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3260,Z6745,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3574,Z6922,(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,(R Z4482 u109 109),(R Z7713 u28 28),Z966⟩,⟨Z1760,(R (R Z5094 u91 91) u109 109),Z1760,Z1760⟩,⟨Z2681,Z6062,Z2681,Z2681⟩⟩,⟨⟨Z310,Z3778,Z7077,Z310⟩,⟨Z1150,(R (R Z4740 u78 78) u79 79),Z1150,Z1150⟩,⟨Z1986,Z5312,Z1986,Z1986⟩,⟨(R u117 Z2845 117),Z6310,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z3996 u78 78),Z7248,(R (R Z540 u79 79) u91 91)⟩,⟨Z1331,(R Z4821 u78 78),Z1331,Z1331⟩,⟨Z2216,(R Z5534 u109 109),Z2216,Z2216⟩,⟨(R u57 Z3003 57),Z6570,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z710,(R Z4178 u124 124),Z7458,Z710⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z4954 u79 79) u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2420,Z5752,Z2420,Z2420⟩,⟨Z3352,(R Z6768 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3620,Z6941,(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),Z4566,(R Z7767 u64 64),(R u68 Z1010 68)⟩,⟨Z1815,Z5155,Z1815,Z1815⟩,⟨(R u53 Z2731 53),Z6130,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3833,(R Z7136 u64 64),(R u4 Z352 4)⟩,⟨Z1176,(R Z4759 u78 78),Z1176,Z1176⟩,⟨(R Z2053 u56 56),Z5380,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R Z2911 u104 104) 120),Z6370,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4026 u78 78),Z7299,(R u68 Z583 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z4853 u78 78),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2236,Z5653,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6662 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z728,Z4236,(R Z7530 u64 64),Z728⟩,⟨Z1565,(R Z4992 u79 79),Z1565,Z1565⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),(R Z5786 u124 124),(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,⟨Z3412,(R Z6795 u28 28),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R Z6868 u64 64),(R u1 Z16 1)⟩,⟨Z882,Z4308,(R Z7635 u28 28),Z882⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z5026 u79 79) u124 124),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2600,Z5868,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z207 65),Z3716,(R Z7021 u64 64),(R u65 Z207 65)⟩,⟨Z1087,(R Z4641 u109 109),(R Z7831 u64 64),Z1087⟩,⟨Z1871,(R (R Z5219 u91 91) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R Z6210 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3879,(R Z7182 u104 104),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z4784 u78 78) u91 91),Z1235,Z1235⟩,⟨(R u46 Z2143 46),(R Z5455 u91 91),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2940 121),(R Z6493 u28 28),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4078 u79 79),(R Z7369 u64 64),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1498,(R (R Z4882 u78 78) u109 109),Z1498,Z1498⟩,⟨(R Z2292 u124 124),(R Z5681 u109 109),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3233 u64 64),Z6731,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z6905,(R u65 Z34 65)⟩,⟨Z914,Z4382,(R (R Z7691 u28 28) u104 104),Z914⟩,⟨Z1734,Z5063,Z1734,Z1734⟩,⟨Z2649,(R Z6026 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R Z275 u78 78),Z3741,Z7058,(R Z275 u78 78)⟩,⟨Z1119,(R Z4724 u124 124),Z1119,Z1119⟩,⟨(R u46 Z1942 46),Z5275,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2817 53),Z6266,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z491 u78 78),(R Z3980 u78 78),Z7220,(R Z491 u78 78)⟩,⟨(R Z1314 u28 28),(R (R Z4804 u78 78) u91 91),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2186,(R Z5497 u91 91),Z2186,Z2186⟩,⟨(R u57 Z2956 57),Z6541,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z666,Z4122,(R Z7439 u28 28),Z666⟩,⟨(R u32 Z1514 32),(R Z4925 u79 79),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R u46 Z2370 46) u48 48),Z5719,(R (R u46 Z2370 46) u48 48),(R (R u46 Z2370 46) u48 48)⟩,⟨(R u112 Z3293 112),Z6749,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3589,(R Z6926 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,Z4492,(R (R (R Z7722 u28 28) u64 64) u104 104),Z970⟩,⟨Z1764,(R Z5107 u109 109),Z1764,Z1764⟩,⟨(R u120 Z2698 120),(R Z6078 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z330,Z3787,(R Z7094 u64 64),Z330⟩,⟨Z1155,(R (R Z4745 u78 78) u79 79),Z1155,Z1155⟩,⟨Z2016,Z5338,Z2016,Z2016⟩,⟨(R u120 Z2890 120),Z6322,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4004 u78 78),Z7262,(R (R Z545 u79 79) u91 91)⟩,⟨Z1338,(R Z4838 u78 78),Z1338,Z1338⟩,⟨Z2221,Z5546,Z2221,Z2221⟩,⟨(R u57 Z3013 57),Z6602,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z714,Z4186,Z7469,Z714⟩,⟨Z1553,(R (R (R Z4958 u79 79) u91 91) u109 109),Z1553,Z1553⟩,⟨(R u112 Z2432 112),(R Z5758 u124 124),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3359,Z6776,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3637,(R Z6970 u64 64),(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),Z4585,(R (R Z7786 u64 64) u104 104),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z5163,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6150,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3841,(R Z7146 u104 104),(R u68 Z366 68)⟩,⟨Z1180,(R (R Z4765 u78 78) u124 124),Z1180,Z1180⟩,⟨Z2083,(R Z5395 u109 109),Z2083,Z2083⟩,⟨(R u57 Z2920 57),Z6394,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4038 u78 78) u124 124),Z7304,(R u68 Z590 68)⟩,⟨Z1455,(R Z4858 u78 78),Z1455,Z1455⟩,⟨Z2240,Z5658,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6678,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u32 Z761 32),Z4247,(R Z7577 u64 64),(R u32 Z761 32)⟩,⟨Z1570,(R (R Z4999 u79 79) u124 124),Z1570,Z1570⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5794 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,(R Z6818 u28 28),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z6877 u64 64),(R u65 Z22 65)⟩,⟨Z889,(R Z4328 u91 91),(R (R Z7642 u28 28) u64 64),Z889⟩,⟨Z1659,(R (R Z5031 u79 79) u109 109),Z1659,Z1659⟩,⟨Z2608,Z5968,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z214 65),Z3722,(R Z7035 u64 64),(R u65 Z214 65)⟩,⟨Z1098,(R Z4647 u109 109),(R (R Z7841 u64 64) u104 104),Z1098⟩,⟨(R u117 Z1900 117),Z5234,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2763 53),(R Z6229 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z3883,Z7188,Z440⟩,⟨(R u57 Z1250 57),(R Z4789 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,(R (R Z5465 u91 91) u109 109),Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R Z6502 u28 28),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z654,(R Z4088 u79 79),(R Z7396 u64 64),Z654⟩,⟨(R u32 Z1502 32),(R (R Z4895 u78 78) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2304 46),(R Z5686 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3244,Z6736,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3548,Z6909,(R u4 (R u1 Z38 1) 4)⟩,⟨Z922,(R Z4410 u124 124),(R (R Z7699 u28 28) u104 104),Z922⟩,⟨Z1739,Z5074,Z1739,Z1739⟩,⟨Z2662,Z6038,Z2662,Z2662⟩⟩,⟨⟨(R Z280 u78 78),Z3750,Z7065,(R Z280 u78 78)⟩,⟨Z1126,Z4731,Z1126,Z1126⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5286 u109 109),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u53 Z2821 53),Z6282,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z505,(R Z3984 u78 78),Z7235,Z505⟩,⟨Z1320,(R (R Z4811 u78 78) u91 91),Z1320,Z1320⟩,⟨Z2193,(R (R Z5507 u91 91) u124 124),Z2193,Z2193⟩,⟨(R u121 Z2980 121),Z6550,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u46 Z670 46),Z4142,(R Z7447 u104 104),(R u46 Z670 46)⟩,⟨Z1518,(R (R Z4929 u79 79) u109 109),Z1518,Z1518⟩,⟨Z2412,Z5724,Z2412,Z2412⟩,⟨Z3319,Z6756,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3595,Z6933,(R u4 Z153 4)⟩,⟨(R u4 Z982 4),Z4510,(R (R Z7732 u28 28) u64 64),(R u4 Z982 4)⟩,⟨Z1788,(R Z5130 u109 109),Z1788,Z1788⟩,⟨(R u53 Z2721 53),Z6094,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3797,(R Z7119 u28 28),(R u4 Z335 4)⟩,⟨Z1160,(R (R Z4750 u78 78) u79 79),Z1160,Z1160⟩,⟨Z2023,Z5357,Z2023,Z2023⟩,⟨(R u120 Z2898 120),Z6330,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4011 u78 78),Z7284,(R u4 Z555 4)⟩,⟨Z1358,(R Z4843 u78 78),Z1358,Z1358⟩,⟨Z2225,Z5557,Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z6622,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z718,Z4198,(R Z7490 u28 28),Z718⟩,⟨(R u32 Z1557 32),(R (R Z4965 u79 79) u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z5765 u109 109) u124 124),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3376,(R Z6782 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3645,(R Z6982 u28 28),(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),Z4598,(R Z7797 u104 104),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),(R Z5171 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z6170,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3860,(R Z7160 u104 104),Z387⟩,⟨(R u32 Z1187 32),(R (R Z4769 u78 78) u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2102 57),(R Z5416 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),Z6422,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z603,(R Z4044 u78 78),Z7340,Z603⟩,⟨Z1472,(R Z4863 u78 78),Z1472,Z1472⟩,⟨Z2250,(R Z5664 u109 109),Z2250,Z2250⟩,⟨(R u46 Z3177 46),(R Z6708 u64 64),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R Z780 u48 48),Z4258,(R (R Z7582 u28 28) u104 104),(R Z780 u48 48)⟩,⟨Z1594,(R Z5003 u79 79),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5814 u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R Z6831 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z6886,(R u65 Z26 65)⟩,⟨Z897,(R (R Z4338 u91 91) u109 109),(R Z7672 u64 64),Z897⟩,⟨(R u65 Z1694 65),(R Z5045 u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z5985 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z228,Z3727,Z7043,Z228⟩,⟨Z1104,Z4686,Z1104,Z1104⟩,⟨(R u117 Z1913 117),Z5256,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6238,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z464,Z3919,Z7192,Z464⟩,⟨(R u121 Z1271 121),(R Z4794 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,(R (R Z5473 u91 91) u109 109),Z2171,Z2171⟩,⟨(R u57 Z2948 57),(R Z6526 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z658,(R Z4098 u79 79),(R Z7423 u28 28),Z658⟩,⟨Z1506,(R (R Z4902 u78 78) u124 124),Z1506,Z1506⟩,⟨(R u46 Z2355 46),Z5707,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3255,Z6740,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3566,(R Z6916 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z940,Z4472,(R Z7707 u28 28),Z940⟩,⟨Z1749,Z5086,Z1749,Z1749⟩,⟨Z2670,Z6046,Z2670,Z2670⟩⟩,⟨⟨Z302,Z3757,Z7072,Z302⟩,⟨Z1134,(R (R Z4735 u78 78) u79 79),Z1134,Z1134⟩,⟨(R (R Z1976 u104 104) u110 110),Z5301,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6298,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z515,(R (R Z3990 u78 78) u91 91),(R Z7241 u28 28),Z515⟩,⟨Z1327,(R Z4816 u78 78),Z1327,Z1327⟩,⟨Z2207,(R Z5524 u109 109),Z2207,Z2207⟩,⟨Z2999,Z6562,Z2999,Z2999⟩⟩,⟨⟨Z706,Z4154,Z7453,Z706⟩,⟨Z1533,(R (R Z4937 u79 79) u91 91),Z1533,Z1533⟩,⟨Z2416,(R Z5730 u109 109),Z2416,Z2416⟩,⟨Z3337,Z6761,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3615,Z6937,(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),Z4530,(R Z7753 u64 64),(R u68 Z1002 68)⟩,⟨Z1805,(R Z5140 u109 109),Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z6110,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3806,(R Z7125 u28 28),(R u4 Z345 4)⟩,⟨Z1165,(R Z4754 u78 78),Z1165,Z1165⟩,⟨(R Z2028 u104 104),Z5371,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u120 Z2907 120),Z6350,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4015 u78 78),Z7295,(R u68 Z574 68)⟩,⟨Z1367,(R Z4848 u78 78),Z1367,Z1367⟩,⟨Z2232,(R Z5564 u109 109),Z2232,Z2232⟩,⟨(R (R Z3074 u28 28) u64 64),Z6642,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z722,Z4218,Z7503,Z722⟩,⟨(R u32 Z1561 32),(R (R Z4971 u79 79) u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 Z2499 112),Z5777,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3384,(R Z6787 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3686,(R Z6989 u28 28),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),Z4614,(R Z7806 u104 104),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),Z5186,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z6178,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3864,(R Z7171 u64 64),(R u1 Z402 1)⟩,⟨(R Z1205 u56 56),(R Z4774 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2119 121),(R Z5430 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2932 121),(R Z6450 u28 28),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z615,(R Z4048 u78 78),(R Z7350 u28 28),Z615⟩,⟨Z1478,(R (R Z4868 u78 78) u109 109),Z1478,Z1478⟩,⟨(R Z2264 u48 48),Z5670,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3205 u110 110),Z6715,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u65 Z843 65),Z4274,(R Z7596 u64 64),(R u65 Z843 65)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5011 u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2576,(R Z5826 u109 109),Z2576,Z2576⟩,⟨Z3441,(R (R Z6838 u28 28) u64 64),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39427 ok39427)
