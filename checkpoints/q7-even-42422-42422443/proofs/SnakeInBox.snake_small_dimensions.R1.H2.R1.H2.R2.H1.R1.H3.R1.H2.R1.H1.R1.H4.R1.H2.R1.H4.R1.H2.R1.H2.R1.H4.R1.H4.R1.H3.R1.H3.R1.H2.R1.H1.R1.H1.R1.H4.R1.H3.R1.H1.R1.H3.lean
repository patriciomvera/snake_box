import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s15439 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1044959918857977888) (lf 155655) (lf 155655)) (lf 1417261) (lf 52232909938767) (lf 3457325)) (node (node (lf 11745239183) (lf 7305658333195195957270) (lf 11745239183) (lf 11745239183)) (lf 12282388627) (lf 892971) (lf 1008901983103090734)) (node (node (lf 1269907) (lf 1153018272770555942) (lf 1269907) (lf 1269907)) (lf 68723570860085) (lf 974947) (lf 131952938975276)) (node (lf 10773132750418941878306) (lf 53331750412365) (lf 1153060609606975676) (lf 102259816497210))) (node (node (node (lf 1597587) (lf 124809469526110) (lf 1597587) (lf 1597587)) (lf 8707655931444491223180) (lf 6510338081) (lf 3260743)) (node (node (lf 11879456911) (lf 972891879056736282) (lf 11879456911) (lf 11879456911)) (lf 1499191) (lf 9224444023323630321834) (lf 14630838362)) (node (node (lf 12617777306) (lf 936856486444400688) (lf 12617777306) (lf 12617777306)) (lf 69823216705583) (lf 2007221) (lf 8264961095818015064110)) (node (lf 88859811120685952419553286) (lf 1540295950055694406) (lf 17249067249) (lf 15033172046))) (node (node (node (lf 9740205152083657228294) (lf 1153024868095590412) (lf 9740205152083657228294) (lf 9740205152083657228294)) (lf 131404458762415) (lf 1876195) (lf 3539307)) (node (node (lf 12013756563) (lf 1153018272367902752) (lf 12013756563) (lf 12013756563)) (lf 135801968320663) (lf 16980484269) (lf 126452897726540)) (node (node (lf 12819062927) (lf 8191291218610912624696) (lf 12819062927) (lf 12819062927)) (lf 13222035588) (lf 16577781975) (lf 1008901980485697582)) (node (lf 3825541159) (lf 15101272279) (lf 3195149) (lf 139652607492186))) (node (node (node (lf 11476770955) (lf 1153018271159943182) (lf 11476770955) (lf 11476770955)) (lf 797232803100295312) (lf 135805324288167) (lf 3473789)) (node (node (lf 2214797335) (lf 6789194542823244169252) (lf 2214797335) (lf 2214797335)) (lf 833265998702641304) (lf 1974385) (lf 1135033558995271782)) (node (node (lf 158336117121048) (lf 1153043563685855302) (lf 158336117121048) (lf 158336117121048)) (lf 7047094345) (lf 1153056760913395896) (lf 138550679928886)) (node (lf 15637815465) (lf 794715) (lf 3195163) (lf 1135033558256894028)))) (node (node (node (node (lf 286739) (lf 124807724449830) (lf 286739) (lf 286739)) (lf 33538124849165) (lf 12913288357932668993614) (lf 3375413)) (node (node (lf 1140973581) (lf 7674638250666331865110) (lf 1140973581) (lf 1140973581)) (lf 1482805) (lf 1958125) (lf 12080701492)) (node (node (lf 12550627475) (lf 7674701309857208188966) (lf 12550627475) (lf 12550627475)) (lf 139100906021045) (lf 2007267) (lf 981879282807177260)) (node (lf 125906229469349) (lf 16107962577) (lf 69826975227967) (lf 9372080998813587701818))) (node (node (node (lf 1351813) (lf 140752723771472) (lf 1351813) (lf 1351813)) (lf 1433647) (lf 123710025179345) (lf 3162463)) (node (node (lf 14026940557) (lf 6493992592248802672672) (lf 14026940557) (lf 14026940557)) (lf 30239992635415) (lf 7584194637) (lf 15301927012)) (node (node (lf 10805797007) (lf 8191246178216592326704) (lf 10805797007) (lf 10805797007)) (lf 140200551866543) (lf 8523800663) (lf 11677564974)) (node (lf 127005338443943) (lf 119311441748119) (lf 17248952545) (lf 17046683726))) (node (node (node (lf 1187973) (lf 8191291194421656813580) (lf 1187973) (lf 1187973)) (lf 131403384938639) (lf 1876069) (lf 3482023)) (node (node (lf 1237015) (lf 936856485370658848) (lf 1237015) (lf 1237015)) (lf 9076626847213796245654) (lf 8523735143) (lf 123154362794062)) (node (node (lf 14966513807) (lf 972891881338437692) (lf 14966513807) (lf 14966513807)) (lf 1630279) (lf 17249001657) (lf 9372080992216517935150)) (node (lf 7046766629) (lf 1794139) (lf 3244303) (lf 138553498501216))) (node (node (node (lf 7453250302387237781643) (lf 1153030365788028942) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1080961229026295952) (lf 9076843046387410583718) (lf 3441023)) (node (node (lf 3825475609) (lf 8560081973902582349860) (lf 3825475609) (lf 3825475609)) (lf 94905178124558541550665770) (lf 13577312605488510795824) (lf 8264925065921484406828)) (node (node (lf 1319065) (lf 8560289163674697580624) (lf 1319065) (lf 1319065)) (lf 5167996939) (lf 1007707) (lf 8855464076158700388406)) (node (lf 3959791659) (lf 1024091) (lf 3178785) (lf 1080987063388209230)))) (node (node (node (node (lf 1597573) (lf 140752723509296) (lf 1597573) (lf 1597573)) (lf 103915728511141) (lf 17114603743) (lf 3227961)) (node (node (lf 2214731789) (lf 8191291199919214952470) (lf 2214731789) (lf 2214731789)) (lf 11363464596172608782372) (lf 1941675) (lf 12483354682)) (node (node (lf 14698111115) (lf 1153035864956862502) (lf 14698111115) (lf 14698111115)) (lf 12685058221) (lf 2023635) (lf 1008900880974069804)) (node (lf 8412526040113556504708) (lf 131956429430928) (lf 14093884496544365527102) (lf 15033172044))) (node (node (node (lf 319495) (lf 6493974566855176880140) (lf 319495) (lf 319495)) (lf 34637770711055) (lf 123709622460577) (lf 3375461)) (node (node (lf 7674638256168252850316) (lf 972868789714862112) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105015777091763) (lf 7315693613) (lf 16107233392)) (node (node (lf 12819112087) (lf 8560226095687728234544) (lf 12819112087) (lf 12819112087)) (lf 17114325167) (lf 7986667575) (lf 123156980039726)) (node (lf 6715398561535624495238) (lf 119311441649815) (lf 3514795) (lf 131955757547606))) (node (node (node (lf 1384593) (lf 7305586271203111387150) (lf 1384593) (lf 1384593)) (lf 8781505959783715651726) (lf 9003074085041039229124) (lf 3424627)) (node (node (lf 10256777044238889312262) (lf 7674737335355692335136) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 11511025036863824265240) (lf 7449731119) (lf 139647037456462)) (node (node (lf 999887088542466190) (lf 1044943978355294278) (lf 999887088542466190) (lf 999887088542466190)) (lf 127008023044291) (lf 16443580633) (lf 138550545711156)) (node (lf 11342766245) (lf 122610245066907) (lf 3227925) (lf 131956831289446))) (node (node (node (lf 11610988683) (lf 1153035863346249742) (lf 11610988683) (lf 11610988683)) (lf 3959857203) (lf 57731273498697) (lf 810742499986800684)) (node (node (lf 12416458905) (lf 936856485639094308) (lf 12416458905) (lf 12416458905)) (lf 105016045559979) (lf 141303419363505) (lf 102266124582956)) (node (lf 87650737709102135901454371) (lf 119860392116362) (lf 2056411) (lf 117660227125306)) (node (lf 12550774955) (lf 8389402701) (lf 3359011) (lf 15235317883)))) (node (node (node (node (lf 1204363) (lf 124807724646462) (lf 1204363) (lf 1204363)) (lf 103915460010125) (lf 17114587351) (lf 3440955)) (node (node (lf 5436088337) (lf 8560009910810986151962) (lf 5436088337) (lf 5436088337)) (lf 9002857885867424759972) (lf 1958059) (lf 1105998)) (node (node (lf 12684845197) (lf 1153022671488221232) (lf 12684845197) (lf 12684845197)) (lf 1135011022429913260) (lf 1728691) (lf 8855446056262632734764)) (node (lf 30239724199971) (lf 14698569923) (lf 9445881521099733975230) (lf 16912449612))) (node (node (node (lf 1368199) (lf 7010555458514021908492) (lf 1368199) (lf 1368199)) (lf 97318524510351) (lf 1153045214162190496) (lf 3457383)) (node (node (lf 1812127763) (lf 7674638256163890004000) (lf 1812127763) (lf 1812127763)) (lf 105015642841255) (lf 16980517101) (lf 17046683655)) (node (node (lf 14966841505) (lf 1153043562209460272) (lf 14966841505) (lf 14966841505)) (lf 14161584323) (lf 2023607) (lf 139649654702126)) (node (lf 8486322024707295297670) (lf 8191327264458147414166) (lf 3227913) (lf 125358956118106))) (node (node (node (lf 1812045835) (lf 1153009475066789902) (lf 1812045835) (lf 1812045835)) (lf 62125695688749) (lf 57731273252903) (lf 3187075)) (node (node (lf 118209782145171) (lf 140751985180704) (lf 118209782145171) (lf 118209782145171)) (lf 12416639145) (lf 17114718439) (lf 1135026961791287386)) (node (node (lf 999903581216882830) (lf 140751448604752) (lf 999903581216882830) (lf 999903581216882830)) (lf 126458200121478) (lf 17248755897) (lf 119858981978166)) (node (lf 11879653541) (lf 1126021967331868826) (lf 3211543) (lf 125351037091916))) (node (node (node (lf 9961448974183116652550) (lf 6789122477532624715798) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12148170915) (lf 16175145189) (lf 11678031918)) (node (node (lf 1270046982567772170) (lf 1153035864822644772) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 9224218816401005428890) (lf 9445818464107210014928) (lf 119858310889516)) (node (lf 12013854883) (lf 44535523106831) (lf 141304224719037) (lf 126456320278586)) (node (lf 11745452171) (lf 69825498701915) (lf 3227943) (lf 124807724351514))))) (node (node (node (node (node (lf 155659) (lf 1022418281489170468) (lf 155659) (lf 155659)) (lf 33538393350181) (lf 69825364451415) (lf 3457327)) (node (node (lf 11745222795) (lf 7674593214670058078230) (lf 11745222795) (lf 11745222795)) (lf 12550824099) (lf 909355) (lf 1035923580867362862)) (node (node (lf 1269899) (lf 7674674288259443916838) (lf 1269899) (lf 1269899)) (lf 68723570860077) (lf 974899) (lf 138550008840236)) (node (lf 125905424130211) (lf 62127843434573) (lf 1153060609606910140) (lf 1008908577555447866))) (node (node (node (lf 1597603) (lf 127558584139880) (lf 1597603) (lf 1597603)) (lf 8707709976289488486540) (lf 53332689952801) (lf 3457359)) (node (node (lf 14026940559) (lf 8560226083593100328986) (lf 14026940559) (lf 14026940559)) (lf 34638441930791) (lf 1941613) (lf 15033475168)) (node (node (lf 103364831690892) (lf 1044942877501489200) (lf 103364831690892) (lf 103364831690892)) (lf 69823216672815) (lf 16980549861) (lf 9297978763947629002798)) (node (lf 96218610196643) (lf 1540295950055694358) (lf 17249067233) (lf 15301640270))) (node (node (node (lf 1187975) (lf 936856484028481548) (lf 1187975) (lf 1187975)) (lf 131403519221903) (lf 1892579) (lf 3285391)) (node (node (lf 14161240211) (lf 7674674284960909033504) (lf 14161240211) (lf 14161240211)) (lf 7010591510958326464662) (lf 7584211047) (lf 138547525812300)) (node (node (lf 14966546575) (lf 1153035866164822072) (lf 14966546575) (lf 14966546575)) (lf 125357547602052) (lf 16577781943) (lf 8855446057362144362542)) (node (lf 7046766631) (lf 14564384921) (lf 3244301) (lf 125359358771296))) (node (node (node (lf 13624254603) (lf 7674674275065304383502) (lf 13624254603) (lf 13624254603)) (lf 1080961229026328744) (lf 128108608413863) (lf 3359103)) (node (node (lf 3825410071) (lf 7010555471708161441828) (lf 3825410071) (lf 3825410071)) (lf 1531963) (lf 62129454063665) (lf 1135039056553410672)) (node (node (lf 158336117121040) (lf 999917878491463760) (lf 158336117121040) (lf 158336117121040)) (lf 5302231115) (lf 1108019664322756792) (lf 139650191573046)) (node (lf 15637881001) (lf 6510305357) (lf 3244315) (lf 1144052852273938508)))) (node (node (node (node (lf 9518817198302440800262) (lf 124807724531760) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90673421238059478307651620) (lf 123710025195735) (lf 3473717)) (node (node (lf 2214731791) (lf 1153018271696814102) (lf 2214731791) (lf 2214731791)) (lf 4094107701) (lf 1941731) (lf 12214902838)) (node (node (lf 14698111115) (lf 1153030367398641702) (lf 14698111115) (lf 14698111115)) (lf 12685107373) (lf 2007251) (lf 1008900880974053420)) (node (lf 6641602578041397330052) (lf 15034097808) (lf 14093884496544902529118) (lf 639052))) (node (node (node (lf 1613957) (lf 140753059471464) (lf 1613957) (lf 1613957)) (lf 26941189349415) (lf 141302345490649) (lf 3318163)) (node (node (lf 11879587985) (lf 6789140497428692369440) (lf 11879587985) (lf 11879587985)) (lf 34638307581975) (lf 7584194605) (lf 15436128358)) (node (node (lf 12819112091) (lf 1153030368069730352) (lf 12819112091) (lf 12819112091)) (lf 17114325179) (lf 8523800631) (lf 11677581358)) (node (lf 100617059360931) (lf 122610110881991) (lf 1157564759124345056) (lf 119861129461846))) (node (node (node (lf 1253509) (lf 1153035863212032012) (lf 1253509) (lf 1253509)) (lf 7010555477762724118670) (lf 1603340847951945826) (lf 3506545)) (node (node (lf 10256632912558071889926) (lf 118760410447904) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 9076653869361651826838) (lf 7449927759) (lf 125353386082382)) (node (node (lf 14966841495) (lf 1153030369009254462) (lf 14966841495) (lf 14966841495)) (lf 47834058006599) (lf 16577798361) (lf 12080218164)) (node (lf 3825606697) (lf 6376087579) (lf 3260687) (lf 139653010145376))) (node (node (node (lf 1206988890464952330) (lf 972891878251429902) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 1080961228892078224) (lf 9076870067985174806694) (lf 3473791)) (node (node (lf 10805780631) (lf 1153018272636338212) (lf 10805780631) (lf 10805780631)) (lf 94905178115550791936065562) (lf 13577312605488242360368) (lf 810742496027377708)) (node (node (lf 1319057) (lf 1153043564356943952) (lf 1319057) (lf 1319057)) (lf 6107553867) (lf 1007675) (lf 9298239977124063477814)) (node (lf 3959808043) (lf 8389353549) (lf 3211553) (lf 1135030259721961550)))) (node (node (node (node (lf 1138823) (lf 1022420481854636088) (lf 1138823) (lf 1138823)) (lf 97318390243469) (lf 140202699612375) (lf 3309881)) (node (node (lf 3288473613) (lf 1153035863883120662) (lf 3288473613) (lf 3288473613)) (lf 103916265447603) (lf 1958115) (lf 1089612)) (node (node (lf 14698373275) (lf 1153043561538371622) (lf 14698373275) (lf 14698373275)) (lf 139100905971885) (lf 2023603) (lf 1080958476085739564)) (node (lf 8412526040113757855876) (lf 14698602707) (lf 115457101795695841518534718) (lf 15301640268))) (node (node (node (lf 581639) (lf 882793497290342412) (lf 581639) (lf 581639)) (lf 91277957943850287122169894) (lf 1013431976446263456) (lf 3424613)) (node (node (lf 1204243) (lf 6789194540624220913696) (lf 1204243) (lf 1204243)) (lf 105015777091735) (lf 8389500973) (lf 16912523388)) (node (node (lf 14966595735) (lf 1153035865627951152) (lf 14966595735) (lf 14966595735)) (lf 1144019321196298414) (lf 2089207) (lf 125356003328046)) (node (lf 8486285992611741450374) (lf 135804250415255) (lf 3383707) (lf 138552827412566))) (node (node (node (lf 1384601) (lf 6493974567954688507918) (lf 1384601) (lf 1384601)) (lf 8781505959783715618958) (lf 9003074085041039229092) (lf 3473779)) (node (node (lf 10268893331) (lf 8191291205416773091360) (lf 10268893331) (lf 10268893331)) (lf 1405154423445192728) (lf 16175194343) (lf 1135024762902249558)) (node (node (lf 999903581619568790) (lf 118761216049232) (lf 999903581619568790) (lf 999903581619568790)) (lf 117661100425350) (lf 16443449529) (lf 102266795671606)) (node (lf 11879653543) (lf 122610245001371) (lf 3277077) (lf 138554572243056))) (node (node (node (lf 11611021453) (lf 999917874062278670) (lf 11611021453) (lf 11611021453)) (lf 3959873587) (lf 57731273498665) (lf 11543814188)) (node (node (lf 14563942553) (lf 140750643036196) (lf 14563942553) (lf 14563942553)) (lf 105016045559963) (lf 141303419347153) (lf 11543347244)) (node (lf 11208532131) (lf 44535388921869) (lf 2056379) (lf 119859250413626)) (node (lf 11611234443) (lf 1024077) (lf 3195173) (lf 124807724236812)))) (node (node (node (node (lf 1335435) (lf 124807858913350) (lf 1335435) (lf 1335435)) (lf 130304812884109) (lf 1144037465621479638) (lf 3473723)) (node (node (lf 5436219409) (lf 1153018271965249562) (lf 5436219409) (lf 5436219409)) (lf 1098981675520925874) (lf 1859787) (lf 14362001415)) (node (node (lf 12684894349) (lf 1153024870511509552) (lf 12684894349) (lf 12684894349)) (lf 1564735) (lf 9224480056518695862450) (lf 8264952088618760306734)) (node (lf 56628540203047) (lf 14698569875) (lf 9445881521099197104318) (lf 17046683724))) (node (node (node (lf 1630343) (lf 882802293383495692) (lf 1630343) (lf 1630343)) (lf 105015240155303) (lf 827491) (lf 3359083)) (node (node (lf 10403111059) (lf 972874287273082912) (lf 10403111059) (lf 10403111059)) (lf 105015642841239) (lf 16175177901) (lf 17046757502)) (node (node (lf 10403111055) (lf 1153049059767681072) (lf 10403111055) (lf 10403111055)) (lf 13624729795) (lf 17114783975) (lf 95662746730542)) (node (lf 1384489) (lf 9076798002144061571222) (lf 3260681) (lf 126458467762266))) (node (node (node (lf 1812062219) (lf 7305703364793423233038) (lf 1812062219) (lf 1812062219)) (lf 91882494582086001678942224) (lf 108203214782563847118798918) (lf 3219847)) (node (node (lf 14429905047) (lf 8560289137286418513952) (lf 14429905047) (lf 14429905047)) (lf 12416639129) (lf 16040911023) (lf 1135026961925505114)) (node (node (lf 1318945) (lf 127557845942376) (lf 1318945) (lf 1318945)) (lf 1035945575395639430) (lf 15638143161) (lf 123157516910646)) (node (lf 12416524453) (lf 1126021967331803290) (lf 3227927) (lf 138546787237964))) (node (node (node (lf 9961593089371192508422) (lf 7674566193072293806102) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12148170899) (lf 15638241449) (lf 11678048302)) (node (node (lf 1270064574753816586) (lf 6789194543922755797030) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 9224227823600260169882) (lf 9445818464107210014896) (lf 123156845821996)) (node (lf 12013887651) (lf 52232238784527) (lf 141304224653501) (lf 131953878499386)) (node (lf 12550758563) (lf 53332690001999) (lf 3260711) (lf 1022413883174158368))))) (node (node (node (node (node (lf 286731) (lf 1022420480512458788) (lf 286731) (lf 286731)) (lf 26941055082509) (lf 69825364451407) (lf 3244337)) (node (node (lf 783705509597364358) (lf 6789194535126662774806) (lf 783705509597364358) (lf 783705509597364358)) (lf 12550824083) (lf 811051) (lf 12080685108)) (node (node (lf 1532059) (lf 8560118003799113007142) (lf 1532059) (lf 1532059)) (lf 68723570810925) (lf 811059) (lf 139649520484396)) (node (lf 99517413499043) (lf 62128917192783) (lf 1139548161054703804) (lf 1008908577555464250))) (node (node (node (lf 7158066364012550996100) (lf 17181728964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8707709974640019669132) (lf 6510223393) (lf 3424599)) (node (node (lf 10805715085) (lf 1153035864151556122) (lf 10805715085) (lf 10805715085)) (lf 34638441930775) (lf 7584194661) (lf 15033491552)) (node (node (lf 12617777292) (lf 140750643134512) (lf 12617777292) (lf 12617777292)) (lf 12819325111) (lf 16980549813) (lf 102266258800686)) (node (lf 100616656707747) (lf 122610110882003) (lf 17249050865) (lf 16107044942))) (node (node (node (lf 1253511) (lf 999906878811783180) (lf 1253511) (lf 1253511)) (lf 96218744414351) (lf 1859779) (lf 3375473)) (node (node (lf 945853788618670227) (lf 972880884342947872) (lf 945853788618670227) (lf 945853788618670227)) (lf 9076653869361651925158) (lf 8523751535) (lf 117656804573262)) (node (node (lf 14966841499) (lf 972881985733640252) (lf 14966841499) (lf 14966841499)) (lf 125357547602052) (lf 16577650871) (lf 9371954891426951331886)) (node (lf 3288670245) (lf 15101272217) (lf 3162383) (lf 126458870415456))) (node (node (node (lf 10403045515) (lf 140750642855950) (lf 10403045515) (lf 10403045515)) (lf 8855234388183685070992) (lf 9076870068535266394310) (lf 3383707)) (node (node (lf 270361) (lf 7674638258362913259556) (lf 270361) (lf 270361)) (lf 34638710399003) (lf 13577312605488510992464) (lf 1144052852877934716)) (node (node (lf 1297089471455625232) (lf 1044953874765250640) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 5167996995) (lf 1024123) (lf 1135007169977614390)) (node (lf 8560118009301034123428) (lf 8389402715) (lf 3277083) (lf 1135024762163740750)))) (node (node (node (node (lf 1204357) (lf 936845486160740400) (lf 1204357) (lf 1204357)) (lf 90673421238057828838834188) (lf 15101321435) (lf 3408183)) (node (node (lf 3288473615) (lf 7674674279463350894614) (lf 3288473615) (lf 3288473615)) (lf 3825639461) (lf 2056429) (lf 12214919222)) (node (node (lf 14698373275) (lf 972891879862042662) (lf 14698373275) (lf 14698373275)) (lf 139100906021037) (lf 2007219) (lf 1080958476085723180)) (node (lf 8412490009117514285188) (lf 16107839632) (lf 14093884496544902529086) (lf 14362001484))) (node (node (node (lf 122887) (lf 5903597691702104670220) (lf 122887) (lf 122887)) (lf 26941189316623) (lf 141302345490593) (lf 3473761)) (node (node (lf 14027071633) (lf 7674584212968361459744) (lf 14027071633) (lf 14027071633)) (lf 93696104730989123407855654) (lf 8389501029) (lf 15436144742)) (node (node (lf 14966595739) (lf 972891880533131312) (lf 14966595739) (lf 14966595739)) (lf 12819292335) (lf 7986798679) (lf 117659421818926)) (node (lf 127005338427555) (lf 135804653084887) (lf 3260675) (lf 123159664394326))) (node (node (node (lf 1384581) (lf 1153043559793541132) (lf 1384581) (lf 1384581)) (lf 8781505959783715651750) (lf 13134568226422340206628) (lf 3359091)) (node (node (lf 10256777027746147745798) (lf 1044942876427747360) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 9076653868811560468630) (lf 8523735119) (lf 126452897726542)) (node (node (lf 14966841487) (lf 1153035866567475262) (lf 14966841487) (lf 14966841487)) (lf 56630687948871) (lf 17248985305) (lf 119858847760436)) (node (lf 7046832169) (lf 12765696389844702937114) (lf 3178773) (lf 126459138850916))) (node (node (node (lf 1207006482650996746) (lf 8191291195521168441358) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 1466419) (lf 1908841) (lf 3539327)) (node (node (lf 12416393367) (lf 8560118002699601379364) (lf 12416393367) (lf 12416393367)) (lf 94905178124557991190806554) (lf 13577312604388730732592) (lf 8043591158634331406380)) (node (node (lf 1843361) (lf 1153049062854688862) (lf 1843361) (lf 1843361)) (lf 14698504387) (lf 2072827) (lf 12482871354)) (node (lf 11745468587) (lf 794701) (lf 3244321) (lf 1144040757645852750)))) (node (node (node (node (lf 1335431) (lf 124807724597304) (lf 1335431) (lf 1335431)) (lf 103915728511117) (lf 14967070935) (lf 3359035)) (node (node (lf 5435957261) (lf 6493974574551758274586) (lf 5435957261) (lf 5435957261)) (lf 103915996995749) (lf 2056431) (lf 1105996)) (node (node (lf 10805797005) (lf 7674674293757002055728) (lf 10805797005) (lf 10805797005)) (lf 16980091061) (lf 1859795) (lf 8265105209906579554348)) (node (lf 1368103) (lf 14430134467) (lf 9445881521099734106334) (lf 15435874380))) (node (node (node (lf 1171591) (lf 7674566187574735667212) (lf 1171591) (lf 1171591)) (lf 97318524510375) (lf 1153045214564909216) (lf 3457381)) (node (node (lf 188435) (lf 882802294725672992) (lf 188435) (lf 188435)) (lf 135802505339063) (lf 7315497005) (lf 16912539772)) (node (node (lf 12819112079) (lf 999917876343980080) (lf 12819112079) (lf 12819112079)) (lf 1597507) (lf 2023655) (lf 131953073193006)) (node (lf 8486322021408760414342) (lf 122609976533143) (lf 3178761) (lf 139652339056726))) (node (node (node (lf 756688309946728580) (lf 7674566188674247294990) (lf 756688309946728580) (lf 756688309946728580)) (lf 8781505959233624260750) (lf 9003074083391570215076) (lf 3252619)) (node (node (lf 12282175639) (lf 1153035864554209312) (lf 12282175639) (lf 12282175639)) (lf 1405154423310975000) (lf 17114734831) (lf 1008926172224684122)) (node (node (lf 999903581619568782) (lf 999913479639646288) (lf 999903581619568782) (lf 999903581619568782)) (lf 126457193447558) (lf 17248887001) (lf 8264979114614571089974)) (node (lf 12416524455) (lf 120410684874907) (lf 3293461) (lf 139654083887216))) (node (node (node (lf 774698310208405636) (lf 1153043559927758862) (lf 774698310208405636) (lf 774698310208405636)) (lf 12282405043) (lf 15638257893) (lf 11543830572)) (node (node (lf 14564139161) (lf 1153030367264423972) (lf 14564139161) (lf 14564139161)) (lf 9224227824150620029082) (lf 141303419347121) (lf 11543363628)) (node (lf 12013838499) (lf 5436448781) (lf 2072701) (lf 123157785346106)) (node (lf 11745452195) (lf 1826911) (lf 3260709) (lf 124807724253198)))) (node (node (node (node (lf 1597579) (lf 124808530002000) (lf 1597579) (lf 1597579)) (lf 6936768500368374268044) (lf 1843297) (lf 3522875)) (node (node (lf 9731956877) (lf 7674674281662374150170) (lf 9731956877) (lf 9731956877)) (lf 1098979476296319140) (lf 1859755) (lf 14362402902)) (node (node (lf 103364831690892) (lf 7674701315354766327856) (lf 103364831690892) (lf 103364831690892)) (lf 34638576148527) (lf 2072821) (lf 9297969756748374245422)) (node (lf 88858040197222780681601030) (lf 1761367) (lf 9408965512754617893054) (lf 14362001486))) (node (node (node (lf 139271) (lf 7674638245168773726220) (lf 139271) (lf 139271)) (lf 97318524477583) (lf 843875) (lf 3391851)) (node (node (lf 12013723795) (lf 8191147090228696973344) (lf 12013723795) (lf 12013723795)) (lf 100617327796375) (lf 16980484325) (lf 9060335692)) (node (node (lf 12819062935) (lf 7674701319752812838968) (lf 12819062935) (lf 12819062935)) (lf 14161600707) (lf 17114783959) (lf 1008901980485681198)) (node (lf 2751782949) (lf 9076798002144061472918) (lf 3293449) (lf 131956025983066))) (node (node (node (lf 9597722763) (lf 7674638246268285353998) (lf 9597722763) (lf 9597722763)) (lf 11216124826914795094032) (lf 108203214782563847118798886) (lf 3375485)) (node (node (lf 7896026202252887867526) (lf 1153043561135718432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12416622761) (lf 17114718383) (lf 1135030260326170720)) (node (node (lf 158331889188880) (lf 1153035867104346182) (lf 158331889188880) (lf 158331889188880)) (lf 5436416071) (lf 1153056760913527000) (lf 125356540198966)) (node (lf 15637749925) (lf 1126020317460381850) (lf 3277079) (lf 1008926169741606988))) (node (node (node (lf 9961593105863934074886) (lf 972865490508840982) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550856883) (lf 1080992019110461608) (lf 963865986829303854)) (node (node (lf 1270064576834265106) (lf 7674638259462424887334) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1548349) (lf 8892402629997261095088) (lf 125355869110316)) (node (lf 8338730055520019054755) (lf 52232104501263) (lf 1153060609606975724) (lf 138550948364346)) (node (lf 12550758539) (lf 69825498701911) (lf 3375405) (lf 124807724400672))))) (node (node (node (node (node (lf 548875) (lf 124807724433444) (lf 548875) (lf 548875)) (lf 33538393350157) (lf 69825364418639) (lf 3309873)) (node (node (lf 1187857) (lf 7010555464011580047382) (lf 1187857) (lf 1187857)) (lf 6863008549520194945170) (lf 109412288176133264657432618) (lf 12080021511)) (node (node (lf 1794203) (lf 1153022670817132582) (lf 1794203) (lf 1794203)) (lf 12685107381) (lf 1666398940256026674) (lf 94563235102764)) (node (lf 125905692598437) (lf 62128917192781) (lf 2089087) (lf 9371954898024021098554))) (node (node (node (lf 1155205) (lf 999913473130086480) (lf 1155205) (lf 1155205)) (lf 8707709976289488437388) (lf 1585320401457250336) (lf 3391835)) (node (node (lf 11879456909) (lf 1153049058291286042) (lf 11879456909) (lf 11879456909)) (lf 31339772698647) (lf 8389533805) (lf 15301910628)) (node (node (lf 10805797015) (lf 7674737344151785357360) (lf 10805797015) (lf 10805797015)) (lf 12819325103) (lf 8523800679) (lf 8264979110216524578862)) (node (lf 100617059377319) (lf 119311441748167) (lf 17249050849) (lf 16912449614))) (node (node (node (lf 1384583) (lf 140750642839564) (lf 1384583) (lf 1384583)) (lf 105015105872015) (lf 1859747) (lf 3457393)) (node (node (lf 151736094490642) (lf 891820489096871968) (lf 151736094490642) (lf 151736094490642)) (lf 9076653869361651925142) (lf 7584211023) (lf 119855827861582)) (node (node (lf 12819030159) (lf 118760410677308) (lf 12819030159) (lf 12819030159)) (lf 15302434948) (lf 17249001689) (lf 9298194936729743179822)) (node (lf 3825541157) (lf 123159866687640) (lf 3211535) (lf 131956428636256))) (node (node (node (lf 13624270987) (lf 7674737325460087685134) (lf 13624270987) (lf 13624270987)) (lf 1080961229026328720) (lf 9076870068535266394278) (lf 3408255)) (node (node (lf 466969) (lf 972874287541518372) (lf 466969) (lf 466969)) (lf 33539064487963) (lf 13577312605488510992432) (lf 95669054717996)) (node (node (lf 1297089471455625232) (lf 140751985573968) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 6107537483) (lf 1040507) (lf 9371954895824997842998)) (node (lf 3154485291) (lf 745549) (lf 3293467) (lf 1135026961187029070)))) (node (node (node (node (lf 1335429) (lf 140749300326448) (lf 1335429) (lf 1335429)) (lf 103915728511147) (lf 15101321431) (lf 3473719)) (node (node (lf 5435957263) (lf 7674701301061115166742) (lf 5435957263) (lf 5435957263)) (lf 4094074917) (lf 1941707) (lf 12483338298)) (node (node (lf 14698111123) (lf 8191291208715307974694) (lf 14698111123) (lf 14698111123)) (lf 16980091067) (lf 2023651) (lf 1135001672419475500)) (node (lf 8412526037914533249156) (lf 131956429430928) (lf 14093884496544902398014) (lf 14630469708))) (node (node (node (lf 188423) (lf 7674485122781442850828) (lf 188423) (lf 188423)) (lf 61026184060967) (lf 141302345441489) (lf 3490145)) (node (node (lf 14027202705) (lf 7674593220167616217120) (lf 14027202705) (lf 14027202705)) (lf 93696104730988573316399126) (lf 7315693645) (lf 16107217008)) (node (node (lf 10805764239) (lf 8191291214212866113584) (lf 10805764239) (lf 10805764239)) (lf 17114325175) (lf 7986798647) (lf 119858445107246)) (node (lf 127005875364007) (lf 122610110881943) (lf 3416479) (lf 125358687682646))) (node (node (node (lf 1253521) (lf 1153049057351761932) (lf 1253521) (lf 1253521)) (lf 8781442908838841073806) (lf 1603340847750594596) (lf 3391859)) (node (node (lf 84023517546404981246148614) (lf 140750643003424) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1515577) (lf 8523735087) (lf 138547525812302)) (node (node (lf 855771900466610318) (lf 936857587298205766) (lf 855771900466610318) (lf 855771900466610318)) (lf 98530627489893313900199942) (lf 17248985273) (lf 123157382692916)) (node (lf 7046897705) (lf 122610245066955) (lf 3195157) (lf 131956697071716))) (node (node (node (lf 1207006484530069517) (lf 8560226076996030562318) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 3691421747) (lf 62129454243941) (lf 810742499852582956)) (node (node (lf 14563877015) (lf 1153024869706203172) (lf 14563877015) (lf 14563877015)) (lf 105016045559987) (lf 141303419363537) (lf 100067101294636)) (node (lf 2617548835) (lf 14698504331) (lf 2089211) (lf 12482887738)) (node (lf 11611234467) (lf 1024097) (lf 3277089) (lf 9298167937122211463254)))) (node (node (node (node (lf 1597575) (lf 124807724630076) (lf 1597575) (lf 1597575)) (lf 130304812916909) (lf 17114587355) (lf 3391803)) (node (node (lf 3288604689) (lf 7674566195271317061658) (lf 3288604689) (lf 3288604689)) (lf 103916265447589) (lf 1958091) (lf 1089614)) (node (node (lf 12684894363) (lf 8560118009296671146032) (lf 12684894363) (lf 12684894363)) (lf 16980091053) (lf 1859763) (lf 8486511174787770613804)) (node (lf 30239724216359) (lf 14430134419) (lf 9445881521099734106302) (lf 16107044940))) (node (node (node (lf 1237127) (lf 1153011673955860492) (lf 1237127) (lf 1237127)) (lf 105015240155307) (lf 1153045214564843680) (lf 3424615)) (node (node (lf 221203) (lf 7305703374689027883040) (lf 221203) (lf 221203)) (lf 101717107859607) (lf 16175177957) (lf 17046741118)) (node (node (lf 14966595727) (lf 140751985311792) (lf 14966595727) (lf 14966595727)) (lf 13356277955) (lf 2023639) (lf 138550143057966)) (node (lf 8486322024707362447494) (lf 9076798002144061571270) (lf 3211529) (lf 123159932829786))) (node (node (node (lf 1006739467) (lf 972865489971970062) (lf 1006739467) (lf 1006739467)) (lf 1450033) (lf 1892455) (lf 3449251)) (node (node (lf 14429642899) (lf 1044953871544025120) (lf 14429642899) (lf 14429642899)) (lf 12416639157) (lf 16175194287) (lf 1035947770123173978)) (node (node (lf 999903581619536014) (lf 1044949475913433168) (lf 999903581619536014) (lf 999903581619536014)) (lf 1035945575395639430) (lf 17248886969) (lf 12214435894)) (node (lf 15637749927) (lf 1126021967331868874) (lf 3162391) (lf 139654889193596))) (node (node (node (lf 1171471) (lf 882790199426498582) (lf 1171471) (lf 1171471)) (lf 12550840499) (lf 16175145191) (lf 819750798753185838)) (node (node (lf 1269787) (lf 8191291207615796346916) (lf 1269787) (lf 1269787)) (lf 9224227824150619963546) (lf 132506789224625) (lf 117659287601196)) (node (lf 11476983971) (lf 52232238784583) (lf 1711436586065690684) (lf 125356808634426)) (node (lf 12550791339) (lf 53332690034767) (lf 3162407) (lf 124807724318742)))) (node (node (node (node (lf 1335443) (lf 15235481796) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 6510338129) (lf 3547567)) (node (node (lf 10805715087) (lf 7674737332057157451802) (lf 10805715087) (lf 10805715087)) (lf 1098981675319574692) (lf 1663147) (lf 14630469639)) (node (node (lf 10738679948) (lf 1153025970023153712) (lf 10738679948) (lf 10738679948)) (lf 69823216705591) (lf 2007269) (lf 100067235512366)) (node (lf 88859811120682653817520134) (lf 52232641372183) (lf 17249067261) (lf 14630469710))) (node (node (node (lf 204817) (lf 1153018271025725452) (lf 204817) (lf 204817)) (lf 105015240155279) (lf 811043) (lf 3457387)) (node (node (lf 14161207443) (lf 8560081971703559094304) (lf 14161207443) (lf 14161207443)) (lf 105015642742935) (lf 15906676909) (lf 123154362794060)) (node (node (lf 14966546583) (lf 936856486981271608) (lf 14966546583) (lf 14966546583)) (lf 14161633475) (lf 17114783927) (lf 1135002771931103278)) (node (lf 3288670247) (lf 9076798001593970114710) (lf 3178765) (lf 138553095848026))) (node (node (node (lf 10403029131) (lf 8191147080333092323342) (lf 10403029131) (lf 10403029131)) (lf 132503030849709) (lf 108203214782563297027211302) (lf 3416479)) (node (node (lf 204823) (lf 1153049058693939232) (lf 204823) (lf 204823)) (lf 12416622745) (lf 1144046262788341934) (lf 1135030260460388448)) (node (node (lf 1297089471455625232) (lf 999917877820375110) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 7047028807) (lf 1153056760913526968) (lf 131953610063926)) (node (lf 12416589993) (lf 9224371956382669815962) (lf 3162395) (lf 1144037459110920268))) (node (node (node (lf 9961593105863866925062) (lf 1153009475603660822) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 12282388643) (lf 909421) (lf 981880385338818606)) (node (node (lf 1270064576834265098) (lf 8560081975002093977638) (lf 1270064576834265098) (lf 1270064576834265098)) (lf 33539064504365) (lf 1007735) (lf 126455380754476)) (node (lf 55528894341157) (lf 100949364644900102929465414) (lf 9445872513900345131196) (lf 139650460008506)) (node (lf 6862972516324592599178) (lf 69825498701903) (lf 3440941) (lf 1022431475360464928))))))
set_option maxRecDepth 524288 in
private def p15439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33601780cc81a300bc06840cb805e032a03cc02d00f101ee016807a80ff00b403f407d805a01f20cfc031033d0676018819c834300c40d0434f80660d3a2dbc6650b6d05c633281708017190c00545fb8c8617ea2fac6430be9172e32185ca8c43190c31045f98caa17e22edc6550bb5174632a85d08c53192431f46078c92191a2fbc62b0c0d178632d85e08be3196431445bd8cb217da283c6530a0d16de3268506890f190424341718be205c2020c5bd008116d62db80408b5b16d4020400b8b5a002a22ec4c3087a11722cdc5670b350ba62b582e885d715ac17545938ace164a1e6c5690799113621d844c867700ec19d460b8ade182a26ac56f09a90cf601d833c8b1f15bc2c749c18ade270a4dec56f1381267601c899c936b11044de421f83e2087a4d9c4cd1365264e2b889b481ff15c407f498383a2264a1abc1d706ad06c601c81b0836700e40d941b5807206d20dcc03903710d6e01d835a86ab00ec1aa435380760d4a1acc03b06b116662b785988b2f15bc2cb45958ade16522cec56f0b3906de01c81b6831b00a40c643db8ae20f6a1ecc57107b10bee2b982fa87bf15c41ef43d78ae20f5a1eec57107b916062b6858082fb111c0be4085806a0212235c44308d5037601b80dc80eb009c03a44538882114a234c44308d1119e221846688cb110c232418b8052062a0c9c0290325063e014818e832300a40c8434180560d021a2c02b06890d1e015834685ef15cc17b42f98ae60be22b2c5651305115622084548b0b15b42c245838ada160a2bfc56d0afd15f62b6857c906f00a44fd463b807218ea1a1c02b0685081e1038203106d281602080c70b9e16da39bc7d30e6e096438140c58a36031403449fd893a07f40fd851b072f0e541cb802480d3127424d8069136d1fbe162814b05910cee19d83548fd712c40bf820a85b70b6c4fe47e58fd60ffc1fe87e48fd71fac20387ee878b0f1421c4a0381de03b42b04a018aba157c4ffc0f505c127f616c805493f7011c00a818e93f325ec318458d8aca16324fbc43b0c621824226829108da0b3c2af49f5895a15de2b2857693db110c4f6460b8a661352194c5330651180630586490c0127ce35989f187e61a4a4f7c307053f00a4290829e92ff07ac4bf49ed88ee14d44f6420f841e12820cac99f032a095c119499f88ee134c27d458d8aee267c2c646238c92188a4f2c4030b15195e143851a8c6b14844f24633852218d4324860a8bff18cc32b85fe93cb00a413a82d7053901be02089e500dd135626a859693db134c23349eb8c9218d22dcc6550b7201024f4c23b0365275e1d583b102ad175e32c85d6878b0f1402a465f81e2275a327c65f0c9e141a4f3c15f13bb27742ed45cf8cb6173a4f2c9db0b6d059e2f681668fbb0fcc3ee49e3816a03324f0c3e90f6d265e12e82d30c2218122e0c9970b8127664ec87be93bf17a42e2c6590b89277632a85ec93b7196c2e049d987c21f224ebc0ab00a9275613986150c331864328c6570ca2141a306c6170c19274e051805493a303d402a433d87260cf41a943298ade137419449a18ade14ec26c859685eb15ac18f82f48c4b195c312461f815e015230ec61f0c3918e632486388cc7041c0a946158ad60c7c4d0458d8cc61854281c5670b1a140c17449cf89ce095c126445f887a117a41cc2091071273629384c90b15116e1a6845a939715cc4bb82f912f20a0c14289b88bbf19642ef49c98bde16ee2dd804092ef15cc24f81fb03fa25da4e3c5ed0c23195430846138c56184a06ac0d500a92716262858a8c7f18fc24349c389aa16524e0c53d0b2916be2b9851905060a142d783de8c5f15cc1ec851905f516c61c184e884cf041413345918ace16422cdc4cd0b21163e26a859a85eb14ac2c7427d8b6218ba133c57304fa0c9417a426384ce014413143bd8a8a036c16643b9877a14441dc49bf8ace149c264858c86530ca42cb49bd83ae0744229463b8886111c0d945b38b6618ec24349bb890e1974332863a935f15cc4d746278cbe189a4dcc36f0b5f0db4012430d8b5e189a10fc30d0982087a22ec46f08b918de31b8668936f11142238024936b0e4c20a83de936714a4203858a936325ec32249af861e16124d6c4c51357159c2c649a98882148c25e8452934f151406d82c6934b267c33149a38a320efa31bc6570c6d18f631e848688bf0d3422f49a184e60ba22c5c5670b15267e332865c8c071924301499d8362136c0da45bb8c8616ea4cdc02903a205cc0c7499985660b824cbc65b0bd503fe1c983d881fb03fc00180fc932b02440ae49738a8625ca231c3a5075a146a1abc46306ad264e0b9818c868711042228342918f231c1ae88c883ff05dc0ff435780720d5a4c8c03903aa01521abc1b500460d5a4c7c03b00a9237e46f84e311a917ce32d85f2931b074401c81730369262e0b684110869044602783c6821f043c08880249313199430a42ed8ace09cc29582ed130216322d7c5af0ccd261e06d815892eb25d41ef444f887612c4227429f84ee0a7a228c44108a126162ed86550b91260e25983050aed260633386178cbe185a4bfc27105d1113e0bf844e92fb121c333863d8cbe18f24bdc6650cc525e61ee851905f125de1ee897587320e6c01249738886136c0d7846a92e30fec1b1834d06fd25be027805304d5) (ReplayFast.packedGroup 6 0x18bc24f83da8b5f044c20685ae855b07dc19382fa84670ab411986030c1d26e626d824d14d2119a13dc51904f626e41ef4abf881a293e527810f07b20f6c1cd836f0049293e1cc836d07ad06160c2817c938709dc4e149cf89b6293c0d7846d139d06560ca89ec956b07b425d84a0934b26944d54a6b84e20bfc535497d8ace25f252ec0e714b927f62b989fc94e714ac53949e78172279a558c0e102bd29be2668a6e937f13644df4a7f898a29fa556c0e7155929160478ab0837b023c55a416f837a05ba21fc089148905c621f81708427029c10942cb862a0b2a55bc09d157d10c62148ab680c710c40314aa389162a8a4d1c2d71345116e265845a945f07645174a35811e28d2518c09b1461190e06f86428c83074c3204a6783a2299a54bc09d152d096e29d825a930700a44c14a73863e29cc30a49bf8a7627a24bec43d12fa26fa306c27b0c19288612f8a208b070c5c2c144ff8a6613fa0b4c16b02d20152570c47f0902290256fc54308d527460ef89d084270764109826a95bb14d423243b987820ee256dc4bb09f92b661168aa8802f005c1a04ad78a6e0efa56ac0a301092a2e05480748c3f078430f49c1815a0e42306c27900491406051838a855f09cc157860d05d113fe2d089c084a7137419885968497094c24c824a890f140427f848692c711d4527495f897a2a2a439c66d0b2107f628c83d103f9030e439896306f2257a060c0c301812b4e1ba806d80ae022403645c18b8201b2558c05b15612b462708388959b00845664acf884a057a113c28d05a9087610e8491044d2b361d88352814b03cc052446188c206d252dca5b02b9182e30580c69597016403649e781c2279c0664ac983c60152563c2b7158b07541704ac380ae022403d4ac182ba271e4e382d28c17173c2f5815c856b168430542b1856a0ac428d4abf864e2a5a55ec53f0b31294e0198a52957705d41434ab9809e0144158829305c1018e056838a80c3018403184a0956f03bc1d783c6956b0dec03d4ab3846201e20c5c1d103152ac61bc807a93b3014403a801d0681029601380a500a91f7655889d907de1f72558c3e913b1090e11c824309412abe054806300e92ab605b828d018d0b460e082d09557038405c89e701952aa602d8078954f1f0c23787c4936f01944db4aa3893a2a8a552c77510270c7c3ad4805820626da401c80510060a3c4094aa3844a28fc11147ff89c61ffa509c4c10a12284a550c28b01ce031a54fc0df016a032a168c2a305a12a6654c882282df0a3c0b74a9d8052009c1124a9b80b201aa51fc441088e28fa402c28b051a201254cc36110392a5e02e80849523138c5484a958bba03322e0c5c102bd296e52d85e895270384066418f8882111c0ee818e952308b40204a8f81520e2a546c05308f92a2e29185849513266c0c584bf08a12a1e07783b101b92a160ea81b4831705cc0c549e988d627a4232473b870e0e1439d4a838a92153c28d4a81806e00d40ac45af8b5e07f608981fd05f516be28c85ae83fb127c0fd81fd0ca529fe29589aa8327076c0c94a7d89a611dc27c4a7b8b96179222dc43d08b50f4628c83d112ee0bea53cc4130b3929de30384e48b5f0f7c1b785ae876f0e4c1db49e58a5227920b3c5b902cd29d64bd89cc94e7187433689aa94e3150423245078c52141a537c34d1366101c335862306fd29b626284a9070e1392535c1e905d129a6236825709cd299e0b981b08a9726c42c540bf8aa2152c28d40bd81ba02fc05e851a94cb07d40d68a6389b60932530c27904fe0b8252fc28303f60be252ec0c705a2184c2ea4a5b8bae032a12dc4d90b39010602085f704b52966054838e94af032c004819c94ab138c4b64a5386be16e2528c0af071d268e13a8a3c877b151406d89a30779293e2a184db035e119a165c5250b090b0e1658513058528ee04e8a3a8183030428d4a4d8a3e114a525c3b113f5291602b8a448b8f276c2e34a2b818e28ac0664a49866e0d02522c07b148a171a523c0b901f603342ed85e2948b276c0364a438a2e143c16445038ad6290c314861b0cd6140a521c5010a0a29064d5898105d128fe0ec818e947b14e41624a3b80ba01d251cc3930775186630c8646946f02e40654a35811a022c45c4a3380b601ea518c099011e214a0d0c1bf034105be0b78180945f084c0c64a2d818e28ae2e785d89453133c2c9452f84de14ba513c1c90b7528960d782cc889b05fc2264a2384ea0b5c14c4a2183da088a50fc17f0521281e28f8a06943b14cc2cc452f887a14bc32849c99392057250dc1d5036d286613b829a93870c2c4e14a17821a272a50ac4c114270c5c2c24a078a6a281a508c0a307210ce619c8340941f14ec26c8594941b11b41a48464940f11d44dac46508d2122426d89b5140e06c24d2c9a50aed282e26d8464941305d40c54a0782e6114a4fdc33706a527a60eb81b093c712f4291857c8c9f193c3334665897a19924e1c1f105f1266618382f892ff077c1704979838616e24bac17f13ed112e257844a92e3033c2eb85ac8ccb148c228465f891e15f232dc4dd0cb314cc2ca46498702192232ac51d0abd194e2b8897488b714b422d464d8ae625e2176c31f05d9192626589708c8f15ac4bf4643805e278a320c03913d118fe0ef865e8c5703b44cc444b8876112a067c02f019d)) (q (ReplayFast.packedGroup 6 0x209428b8447088a142441087f30446201c14e8a2f102e2a8c10486710cde043c37683e70dd5088e40187fd1042209424e84410916111c3fd829b0322045c111429b904a145c284829b145f200c5174821900604543fe4803904a20540738b7f012e0244045880b0fe61fd43fd8027023200d40a189b7100620843fb8b7914552dfe412881501ce2dfc0ae44f78882110c0dd81cf0396208c40584f708f92dfe41288150bda089c4038b8105122dfa5c0c825102a1fec40581cb01ce110c222818f10462dae5298b6a96ff209440a8227100e1fec40581cb0bda184416ac0e705a9089e2f6861101ce071c1134a2f822e1ff20b7c81d0882111c04d808f012a026440587f50fe61ff408d8a2f1476205c403820102dd2df60448b5096f71ff409787f4904b20942ac881e96f30e742218445073e0d6c40d4b778062070c2da450f8a1e206a3fdc5170a121fec14d8a3e940b02d45024b7584aa2dc41284b73806a00e412a4b718886111c0e981b496df110c22381d703692db62e285e902b91c1638287d496d70d5440d47638efe0c743b147ed8fe60dd440e4641834e0792287c443088a0ec41ad42c78a1e145c2218447058e190452144c38986131c3f64811891614242be47058e720964382480189c620423ffc3f30f35158e2af8563078216aa3fdc441088e08440ec818c8c0320043ff87fa852309c40f4817f0fd6180414849b7817626da27dc491093213ea5b4c09116cf03940ae4b6586ce0dac3c54ae98e5e096437c4967884a259a4aec87106fa2572566c96b12c20de443a453d8a7a0e4c2894a6f86c629ba543c47715b916765668a868a2700dc01d83be8227044c57485130a32167257fc05715fd2d8e1ba837b087d2c562608584932f072c4cb4a798cd614164f5844e88bf14b422f449b8a4215c424d836f0a0916be2b885af07bd183629085710726104c29e860d14f126ee33589b28b2729ac4c0853e8aef10ec58a44ad887612b44dd89f4890f121c2c944cb863e29fa14cc4a70aed06c62908a670362075414c4283850607ec17d445f8996117a57ac05f004928962b88af4933304144cc459d944a1672510c4bb14412c6e2b58b1a8b33028411e85988ea70c84191875284170834049820a89070c0c2414b61864216425afc41709b92d76202859a93ab159c4ea4b5b898a164259ec46f1679182e072860a96b302ac1354b57897216945a74b5587fa2d4e29489c4846b0cbc55e417783a605dc11a81b094af176c2fc8a5696a3015c03c4b4f8a3a15f25a6c5530752146a583c1f7020a2c1a5a0c105024128e64d4818b08cd185618a895e8a7f14a430a450d8a7a14fa205c40b14711136258844c85f30c3c08682f90a1a2d043264633896211340bf86328cbf104432d4583820e103432f453b8982160a232c53b08c92d2e247810707b52d261f3879a968f08ec2cc4b45862a14925a1c3ef0f312bee25e8afa9683123c2c24b3f809e0e32272c4c7070a139259ec4c309c92cee39482590de52ce60838150945702d451542e983d60ba22d8c4a90b612cde12f8ada966b041c1ee4b33870e12a4274470f89521c3a598c3e507e21c22292c5250b011f661c283870fb12cbe07b8150965b1e841fc879e9657278c2be84b90f9d2ca620387aa94e707a45394593899a10142c9465f87b20f6c285865e8c2b13342038592890709cc18f8ae10aee120c30a4a73898a29ca4d2c54109b6119a0f8c1f104c1185657089a48907197424189890c2929c626d8a70964f17a40b04b25892e093a591ca6908d51fa626284cd0fd1283601b8035029d0dfe0f48a7282c70d8c2728a0d06fd05860b0803f02c526e60fa89b8964303b406e4b1b83d62c6a576c36315d92c7e20387a093cb10543db430d861a279258ec983059117fe2ff87ea94830c8426781eb14812c6e26883630b652c161b58b0496332774068422189760882085c10b06de0f7a58ac4a50c510eee2a2839301b610541dd4ad9811a2b62579c27f15e525f658a897c962f041c07f4b15820e125c53c4b138a7a146a07fc41501fd18f614a851a890b185c242863c96230cec1df4a798726104c1ef497d8a7a29e2264c4c912f9261e196898684cf0c3c1334b0f898a129c4d24ab589ae2ad22ccc1d304c114fe20c859889ab14fc19784d495d3105c195811315d12c2e212892c945b02d406f8a2c88cb13642324afb805600a422a44dd89ba0cc42ce42c5881a0f64288851902da2c2c1968a8115f60b12306c2790b5f126c28d427b864a16ba13cc27904f51416306851a890b121428282e894730f0429b8a38937306b44dc4b0d8a72148416b85629617009c08f499984ee2662584c3610b712c1e19382f6960b134431445fb807200ec235419d833a17ec2ee49c3821a270a581c30b142d06ce0b981b296030c1c50b4aff80f6277c0af45c180b202442e04a2d945a032a57ec0b7018d195e01080230cad288e2908a2295f706ac55f4af9865a18ba040c081016103560aa81530102035257bc107081a0f6257ac3930a352bce140802488d3150c2344af19476047a0c2c27903de061210ec029004e0872577c0a700e92bb625a862895d7077c13045b1898e16c2574c2fb0932127c2ce851107bd2b9e29b83ba95cb16dc3184ae38a6a119a534c03b06a20092512c49707bd18be2a18a248c1f) (ReplayFast.packedGroup 6 0x88e0198222851707a4145429185fe0a42241c0df0905143e05b8aa08413075c104432b81162aa2089c32b022513de2908a188827104c29e44d98ad22c12162c1070589120e05a80c684470264111447d81be02d41cf8007152907f600681fc88c314744d74391861e257a1a7c3e107de1b6a189c04300260c5c03a430593c6155433242c7807600dc1c98ad6853b148414e42c1801a2b2214fc39f13cd099607382271329001e2e5862100f6001c1a7422f85b228f210fc36112a108764b18a0682c7131c30386230706058a104c2c108c107b61c383830f0902be006805513a207842af404d801a02bc30f89d10abd012625b8479149900ae1528a9e80530df4493400d801a27ca013ca6b02fe26244fb400d805600340f68049009a1474256857f0982099433c86730d5e0964015800d004e00a4025c91b107e0824475402b8b3e00aa006c315061e00ac299859f0a3a003419780118b2e003e244857c801b00ac2cf85330a3a013402582e10ac22804007800d050e08bc0088b5708f9004601585330b3e14742b681ed001e004422184d9141e27a42318352805700ac35b419589620b1a015c1ed009200a40268305032a27cc13486af0056087419183210d161a3c31a821f0ce60964189421d860a06544f9802b0d5e07b4024804d04d2133c2c3802700520874339825906260a7c31a868f0d160ccc1bf883911c50c4e351822f0d4e1abc0f68049009a09a4014868502fe1a4c1c8838711c90876182819513e600ac35186af03da0124026826900520c4c10e821f0d0a0bf434786470c3a19b45ad83ff0d2d00ae35781ed00920134134802b0b4e249412c84830ce50c2628e85a70b01079e1ba8920832b27c4359819505fa12b20cac5a50a1e0c1426781950d0a13dc184868f06fe18d43454195845e1a9c287802902fe23bc0ca830f0d1d065625c83050a1e079c267832114d6163430d85270c060654355458d84e22902291c30f0959143e28789f10d6612b625c851d0959143e4f886b3062e19ca27bc4b90a4212b62d2857e862707b4024804d062609a410e4483862e08721b9c4d3150d0d6e181858c860b07b433c42d584de0d6a168c52b09ed080e53c89cc83db27cc0f683050c6a0b54339868b04061acc256852b0905080e3398049004e00ac026837305a208241018847107616941354373860a18d4345829f0d1e0b54339837306fd139e26284e6860b1a1428783050d4e08bc4f943058ce605fc18286b305a30124014802b0d2623cc2d385a50d460e4416886ae860b19cc18289f50a0a1982287c69307e607b435944f783d22752256c9ef0d1d0dce266869686b710ec32842d58d6e14cc12984dd08222d7c2cf82d50daa0fa436e42d587de0f8436c42d1870e23c214fc309053d01ae1a683a080af015c044806b16a10b1e21d85b30bfa1faa14dc355077d0a2e22682ff0bfd08f6083811e845f148c57d41ed862e07b42608a9c8457047c090821b00e906760ce80ca84470d742dd4201930a2a7a0c7c0df14550606080880482df0f2c1cf8a4680030d0c000410f9056200441440cf930a190a035c5c700d501be2eb8b268083038405c8a5a8003000441288150396071c40587fb100d0006087881d104a205407380010fee02d402087f300de031c2e980cf0bea026c0b7880b10120b1c5b8406f904a2054220844705120a341458807102e08640c8404180021fdc05a802f021e2074412881501ce1fc424984410916111c04a80cf018e0a24146828b100e1fec4cd818f0322202c4048a4310462a6427e820114260a9c271806f0ed201043b58373045e08ac25640cf816a00bc40e8825102a039c22184450b9a174c2eb85bb15320d7440d835b073a033c15082a716de2022000c10f103a209440a80e7006e088c11e85d305a200043fa802d0b6a276c0c08807051a2ab406387f901660a6c2238445004e2bd20c0c10f103a0b441118825102a039c00087f5005a16d44ed823d0ba600dc22384450052060414480c7016602dc01287f900be0a6e3f987ed00d9060641287fb101600b440a80e70882111c4cd818f03222024411820115210006087881d05a208f42e98223006e209440a80e70882111c16a880b0002201c01489b70ff202dc06382890516266c0c78191102e2024411820104322ddc3f989db0535000611e85d305aa202c087881d05a2088c01b8825102a039c1468aad018e1fe40008009136e16d401385f30fe608140c042d5904a20543fd8807155a04ec3fc42d1811e02645bd423d821e20742fa82d10136023c0b7880b0fea20240e9823d0c750b46087881d0446209440a80e70b7600c44048001104a205422082d11336201c146868685a3145c221850905120a7452e82a11319088e1ae850f103d043e412881501ce145c221850909ee043c3fc80b704460a2414e80c70ff6173440585c505a21fd452e82a1131a2b6440442d1821e1fe405b8825102a039c1118289018e175430985170a120a7427b844314ba0a844c6880905a20a9c40c81470fed088e08787f9016e209440a80e70446031c2ea861309ee209416a881485370164049806a8447043c3fc8825102a13dc07384410886111c222828d0516201c40b87fb031e064410c880b104608043f9809315362dac2e1410f904a205440187fd021e0a2c08b8816821f))) (q (q (ReplayFast.packedGroup 6 0x9c0f586470e12136438340a78a3a029c18980ae8aa307b442387d90d0a0a443aa4253915e104443484170a66094c461832f022221a4270811f0d2615441e387dd142a278c03a8a8d003a006c1a989be8d271a4c29988690fba0c5428e8a00918721a42998597091222d65a787dc915f104420b88ad840a1f723f9c4e10fe5028605080ae903b029c030428d851a20723f9c7830fe62ba2455ca97023d229e39d878b070a1e42451c8df1181017e02f8074911f167c3ee429d931a06d414e40298052217224ec49d16e921a62d1859f10b321645a1879090b30fb41f987c8808b01141e34269847609a23fac02f0fe91d0610f82bd02cd085e46688b509c62322107c217041d072642c886911c2072448b431d863a223a375c83b0c8324bc42e883d124e1d0444444658586062c23244c3898a130a232c6eb0c82015212dc25b08c9223e3ab83870eb5096e1d5825a902f205c444419d83222aec0ce48838d320e1435247778ef211bc3bb42bd86be253a0dcc2bd02f206e210ac11f042a0482440c0db088921e6469885506fa2342146c915051a2392387c4a709561c3a3ecc7d90f8508463cc83870f91076651f81d90422282428d48498842212240dc81b10f121f646181c7115920660a188188feb00cc3fa41b7837606dc0df485990d2216240dc097103521e640d809b012620d2436c42110d9200e212842112d11fce1f188028fdb05e415c828685470a8c49e888f054e2422151c7ed111a0a8c44147ed854a0aac4814041854a010232bc05b0fd9111622286568447027402e87f2843f02640af85ed0bde16e4111821e905f00bc4174809812e20223fec7fd101121be0708b1902b907160e281cb11551ff604d87fc90d307340e281cb108223b241dc83b12412166420883890a303a45604447806227220c8c6b70322111c28d48478e9e0e1c3a5484183762a240df483b86c2248a41cc1c7039e23a2418c35f0929194e1468652905f00cc0188880905b0264567482b8072074c02a48298b7217b45674825884624d2411c8a3065621ba02bc23100ad208607380e501be21e240fc03900a9207648a88890ca623f204ac089012a217240dc81b0122026441e481b9062025445c48199032206c04a808f1059206e41a808910a920660488099011620ba40bc915054a247240ac7670b91202e2128421125d202651a8a3110b913b601a809d00a913ae4fd892a88ff13b423f84ea900f109449948058e6e1e0c1f88804869f0d3c352480588ee2cc2401c4770de5200651d814e8fe319ec12c86748bf7136c2fd473d81ca1fc239dc38707061e82359c4e10e761acc39e47fd811a2152342c6850de60e0c37a468589c2096434284768eab1d5437d47fb816201523fcc42512c91fde16e80548feb00b442847f389ba02123c3c0970f0d1fc606f887c8fdb2db403d4787811a21623c2c01500a91e0e37d82590e6102ee05d80dc8f0313844e0451f8aba1ce2228c51f08a1125601785ad091b175c1e3839d0c850fde2b78495091a15b42d5855509f9070e1fb83ff0f8106fe3c081c3039a06fc48241c38f0223ec0e189168f0307040e781cb11fd1dae48381bf12311da61598b208ecf073c5844005845a001223ec35d06ee11f23aac3870de51d061be87408e8b25641ba88468e8721841bc892a840f2b341bd837710d108162cf851d0a6600442cf851d0a6615f424481390b29012e02582070409013629a804c858303c405682c086b707a41ad463d8a4218f231fc0350c7d1d06044847c8e4f0764108826a8e4302d4549461b81e60f1a26cc4d90c3516de13885b712e91b5600d86d4836b05e40da471390aa22bc11688b88ddb0e0438946af870e1aba375c03700720b0a36eca8102b2054c36cc09f00a91b5600c828683af00e40eb80548d6f05d40c8402784e20bfc01346b38e860e0c3a046af87061c420f6c1ed0f060e143c046ab9136229427188a68d4f21c45be884a8d4712442448b7286470c8c3c38767063a1d12191c6a30e4e0c8c3aa46a386420c7c39046978a6a11d451c450594d6141430d40218042008c143469380a60f1a173c2e70ca1126e207843485c30db424d404f809e0b82347c46f08991a2e1f483f30f1d1a1e05a8aa082cb0a940b289dd0abd1a161c1872a8abb1d4c38f831f0e4912fe05c80fa88ef1e5c12c87288883169c4f1419d8882147c28d4079897e2932002c1bf14ae172403c8003000a0672068c2a501a107461908a28809b147423b899f14fa17ec32a855d01ea01320d9c1d1036519e606889851585018603080748ce70a9c02046718b46262a337c0a9071918de0ed82e088b7116c31b89b288bf0c8c22f466d817203e2329c2a7145906060dc802306a9003600681808c7f00344e9460d801a183224dc00d093505a600681688c7700345914635801a2bca310c00d1605187e0068b0084f7003413d4613801a29a206ac00d01a9180e0068a4e84f3003413c45ff801a2afa2fac00d142d0f4600683d0872f00341cb45f3801a27f2062c00d018901a60068068878b00341e242db801a0b6a2eac00d0c7d174e00689768b6b00344e5458d801a194a2bfc00d13211586006898e804b00340124055801a01520f3c1e71075117e0cd845e840b210410288ee8a7f15bc589445f88be18dc29f455f81c6032a29ec5371699) (ReplayFast.packedGroup 6 0x20841d5841900421fd43848217043e10940c183e10f09063e1f08758830722244938831126105ee2708a5900d10566177868b0575031620c89bc80d305e4062806913c6056400280ff05fa0f0c29b8b4f0a3a195425184c1023e04d41028137025e027c36e81d703ba0c5418786b3058607b414688090ca505660ac8179800a03fc3ee4159800a03fc034811f0a6e2d3c32a84c10922122407981c702d6075c1278174818b001427089c1023d01a600280ff111e05ec034809f025e04d409b84e1138203cc2aa854d000a0bf42d587d90ff615ec2308547114e060c490818301fe1fcc2328833048901a60bd84e113820fdc2aa854d000a03fc062803701b60ecc1d480d700d2146c44785ab0fb215ec2308abb050e05a40bc81e4818b05ec0b580c509c2270407985550a9a056c00280ff05fa056420c85ab0fb21fec2bd846107560eb41fa839d114e1fd40c7893110ba20f44448817122a249c3fe8089016a039c1af8970831f1fcc12584651416145c0c584c3084e114c3168253030e29da062c00501fe1f740bd82050af600140bd80f30aaa13844e0813902620fdc2a680ff0a8e11843ec87fb02d6060c182818f00760e9c2b080c50a3606440f282b903460cca0c7c5550a9a229c0c741a3874e1584222819106aa06a40f2418f8c3620e44aa4183867229241df417b800a047a03cc665002e01e2010c14f075e0552002c119020e0012006c319051214240104005800a04a4006814109c228443ee81c70a760f0c29b8b4f0caa122424881750102075c12641758fe62492002c107001a2b44002813f024e0ec408c87dd038e233c3a2809b0eaa040621087a0800b045c08c8ad1016214dc1e1800d0fba19540eb88a7000902fe2b68655169e122c05f4065923e222c15289188043063c445400d80420504006897d111d00362708021027604a40328141028600d40808119020e04140068a1109c215343fd87d90b5615ec2b685470786155401a82fd02ea14641ca83a7072e269c0bd88330cdd05ee40d882102f602040fa80550376068c0be882f03060d1410f88031016138c15e89c882f713843fd82fd0a2e2014405417589c20efc28d81750c260a1c58882c303fe128412484de82eb206c410802304fe05ec0bc817506aa0d045318217037e1384453851708de194c0e18b2c8043045c01041a58fe61baa010c1070a6e15340104181906a215443c843e80430464568855501620f0c0d383f7027a208417981450e12138408180210a320e9c19c821703020b2401c8055034a0e5a0c0c88f09c20ccc3ec8229030206de42081c883031fd410f88031016138c43688491072165a010c13d05e6051428983bf036e003402a851b108e0d44010832f057209d42d587fb03ca199435b402180421f6431e8331030207920dbc513077e015419b8846834f069c1d683b302ad069e2a683c30aaa2b440808119020a02c40d38037027e0ea40068055040e15bc26e825b0a7e06dc0dc829503c9081e27087d9036e15b43ee41b7820a220442341a7878615544eb870909c20e7441081570fea10643ec87fb07ee16ac0d38463134e110c24983431532180424e81b71391069e058820702f200e40c5828700aa26a415081a703760d1c3f987091076085a423c0470202040c00680250a3605e40ba81e4908b1a2c199483b90de2144442483989c20bf43fd8809065a20ce28b8823902a0ffc596481587c21f02404c4e10f061c141fc8ae8900b13843fd87f28f0b05742f485df114e1e144468863113a12fe02d84be8f0b05742f485c50bda072c42882a1066608a44118a5310ce0cac44f46418c82214c45988b9116e00b407383790f091ff60df818b10711fee50a85aa8fdb14ec3ee47d9862a16aa3c2c70910a622e445f881514650c4e4b58a55127107b60f683128eab21d421f884c848b229c4aa41c793c60d1a0e2c1c51152071c45941ff848a07fa329c941121e23dc32988908e8326b44d884e68e7728ec09146b9908a0dd44aa46b389121244126466f91b622f427188d2863b0c744644641912a22642718896857705540a882bb0665165e5be85c715a625522a5c3cb083e1eda237c7050d7220ec4e44187830e2a9c1f187b908de1eea0c3c79308de1e5203cc079030e08643fd45178f961bec3ba8a730eb50a9e2a584e884a7129425586fc840f0b0c55d828703ca1e1202fc05f0a2e21a412984e1143a196409e8489092e2d3c1ed87dd0cde287409884368137081c4ae8acc811f023c04d8860800b0a9c002405f90d2094c32d8517152e21a412985170b2e1acc0a8805f020e14ec129886909c219043ee46b38d6604422cbc25310d2287432c812b092e165a359c0a9086d19061c684368c3724c4320835f124d025604980948b2f0f6c2cb451784a621a432c8489169e145c08384d88b2f05b44564517823e05b430d431d86ea20ca153c89312220a9c4a142538822094a0f6c1ed063a1aca129c53310d2094c0a285970912105c45a421f843e1d044ab451581ea0f1a284c4e11009031628485170a2a0312384c8090ff9001649989111286224c438808d01c60012129c25310d2105c20885810fb91a4e36183e30db51a2e3f6828702f6093a057c047015d160628e85808d0b20fc42784e310951366345879907ce1efa189c6b3108e1f640f6873b0876)) (q (ReplayFast.packedGroup 6 0x1c620d6c1c3035a109442b822d1161070e58588ba835b1c4c585890d045a21aa0d3c7f911ad061e0d6824e8043061c01080a682f7131418683cc804317d40c3817b12be069c2568020837f0b5c51189830fdd00863d687750f961f1c3e187910df614a426281bf0e9e070c4d6858b0636008419083f513461cc40d58602838710ec2b5866b0cd227ac328844b04e611b4586875a837f10ec2b58271036f2b942274187968205ec0c383ed07c21e3a0c3c18703470fb43cd41878346061c1f6878c830f14942d285210b0a128c244895f07fa061c3b6877b16aa19ac3038a6d0eee14d40b1876e830f14942d2818712be041c1f683890a52159c3cb879316aa229c21d866905ce22820d1c1a3034e12b40c381b703730fb43a541b785fe06a20c3c389030d06a61f686f2834f147458a41a584ea0b5c51185391639068e1f6876c833b0b7c3fb41919552063e53d84be80c313bc0304187918a10944a4418387fe0ff43ce418183de00920bdc7dd02f3041c090417592ce23620adc08b0cad018627980a900c1048e082812282b31f243ba83010e9d055e27784f30941044e4b0896d08b2244a087c3f30f21040e30e887281ab167c19440cf863e1d7a04ac107012902be0ab82f302a102ae2b385270c9e2732036c06d16ae0562053c7b701430f9c3c8406d962e00143e3800507c21ef2033c98103a1009e2588026800b00040024021954a1f2a002c159000a008405084e1062e098c58b859f0b3208fc2ac830f021e0bf403383af058601b428b8385102a063c3b78a730de901b616182a3031e145a033c159000a0084050857b0ada138418b826304862c5c2aa8599134a0cec033823f0a6e147418a830f077a0dc41ca8444804313840028159062e02842cf855912de1554131830f04ae0bf4010815b0156045c393882b162e26a44d280a7075e04e4161806c814f138413189a502b6095c4c3806d914e130c12984e90c9609f428b8833084d0086270800502b20c5c050855912de15542bd856d0a6e14741318315021e01b41d283af075607644d483470042046440c88a71042035443d88c710fa1252010c0a7004101b6002815909c20c5c05085550a3a14dc1318315061e15b403683b1074e275c11d8241065a11140ba406d800a056418b84e10ada14dc050857b015e040c58b826300da055c1df80ff072a0dc2036c4e1000a056418b80a10b3e098c087830f062a15b429b857b015e046428e82290752036c0bd88a705fa01b435c831d0842145a036c1810a2e2124436806d0b8e2df2057c4e104c615b40aa80a7823e090440e40a189c200140ac83170a6e14744b780a7006a0282053c4e1000a056418b853712de029c1318229021e0e7405783af019d02be270800502b20c5c29b851d015e25bc05382630452043c1ce811f0226033e45380ce815f25bc05580af16b1044e08b83b1022505d6233829a82b32c5c3ee41138226026c3d0411382262354210896a8227107c21288dc821f1384528800481ff08dc12084a0819f1a9c067889281af15743b1851e81ab210c49f826511e103464ee8720800f190c00385dc818b02e454940bf8116057a02ec0e500b902c60e98268809b12e4026409f81c2034204ac4130c19020620b811280f30cb406a405d81222bfa02bc5410c75003602b891e800b00340028079013e04a407f8137025e04d408d80f509c20e742ac855b0afe28443558685062602dc02c83cb01f6178c2ed86430fba2d3c29d854b0d6602fa006c09500f2001407a855b162e02c4006805d013a1fb403a400d9146039458b8035073a206c08f81050286050409d83130a1a10840af85e90bae190c06282dd062a0c4402a8081001903163ee82cf13c62d3c29d8489092203142bf82db049a0c8c3f98886818b02042a880bf8fe62222058c07909c2284204ac559000901e60028079023603d42ac855b0f02045c58b816b0d5615fc3ee80050ab2156c3428059016e2c5c04a82cf073a278c0e38b4f062a14ec18784890922093c3f981e71596170c2df85db0bbe190c07d83cb06260ebc2a8888880f301e456880050ab2156c0878119162e1f7401085530ab215b45a78315061e122406280b102a2036c06b81590a7902c61d2846305622ae436a822a80f3047c56880b1000a03d42bf8107020a01e412587dd0ab20b3c4f181c7062a14ec2a887f3124101e60828107028a04f43ee800501ea15fc2a9855b0ab20b3c4f181c70afa0c5429d84890922031412783330aa20b6c01d81a480d31f2c3d084050f6d00160bc8079000a03142448b4e800b01a408d8079169e122403481830a6e0014010817502a2036c1d480d7017e0c540ac4175800a01e4270806914b2060c0108537169e086c24489e3068e1474408856d01fe0e741d283ab075e118c1778315032205d43fa88210e120cb434580b3030e231c0e285ad0bae033443f41878e12229c4a188f9044e2d9a03cc1790b3e01a40c1807882f711141a0407982f601a408d80050aaa14dc03c85790af615b407f802102a2036c1d483b101ae0c5418b830f066611140ce8a710682115417e81870cde20e432041878a2e061c401407980d201e40c1c317147501e60bd8069023615542bc857b062a00141e183ad074a01a403c81b7061e060a03cc56d06860d1c28d845300f227645044183875e) (ReplayFast.packedGroup 6 0x1f6430805b001a222c07180a280a324ac3a18377026e24e2006c919001a230405f89330132078c03e808900a2014c2bf8901006206ec0728828817f01f405dc009151d022649d800906c22a3c499407d92320034460883f00a2014c2bf81e3127606ec03e888b126e02ec072808881770d7c492809d949624aa044c091088e240203ec00d118224dc070883f0122014c00482d502b9003602880530afe24040ed807d02520454095811710c220fc025800c80fb01f401f888b00a2014c2bf8901113602ec08d883f01be01640448939013a0f2c43080fb026a178c48f85db0195022601f888b026e04e4430891f01120a5205dc89b007e222c0ed88eb00a2014c2bf890112360a3c51684830556173448f85df027204d449c8861079612fa051c16f127101f601f80b5111500fe0988009025e21840758037123e01f40938133113624e405b805b02d6027448d82e501f2178c2f285d10b96143c48c803f06f624cc160838f0afe163c27d824b05ee035a01fc05b146601fc01f823115fa24041448ac4813b00240b5811b107e2d8c1c5893280fb002409980db12722af40c187ad163e1f2a004c00902da006607288c080130274445841d126e03bc0b688c10012226c09f89390276218404580bf0bd217ac2e285cf027a041c48f8019017608d403e82170f8210043da407d80fa2b0c03d8231107e000c4808119056e246c5508918803302744458009113604f448f816d1182041449b813f1272107409d8861017e17a42f885c501160e744eb80db12560df403e87530811002620e816d118224dc00480a300322182051c08b038e02fa004c937001200661e0809d111624dc068842912720f2c07780370146037400f80190c062b5432f814881470274445893701a203bc31f81bb014600dc15082db02da230420e8919138e05820a4c2170f81002649b80d1085224e41e580f702da230404e888b083a21840aa805b017e0df42f4892b0bbe16f41d883590b3a03ec22b82a1057e0acc00489010382067a068c16d126e02744458933086e0ebc068814905ce1d0a068c16d118224cc41685e90b8a026421b809d111628cc164409d82da034404e8429126d027604e843881a3230449c892505c21074068816083c3078449d409d918203844998437105a17a42f585d713b6173c04e889b02862184569883f0232246c05a8483153e2a84144828f0542246447580f50c6d027646080e11266026420e82a5155620fc04e809913ce0e74070882d0bd21714522892b05cf27ec492409d90c210dc0648035013a053448f8065055624040ea83c485c30e741cf84ea85ab12342f4417382e623aa168c35d126e24ac49283ab13f50b260a488608587108449c42bd884202fa0f0c1e1124a11ec1a342b985720af43a8426d84da19c215ec3f30e950ae615c82bb8b4e160a15cc74d07ce1d2a0c5c18b08d10ac61e085a9055305b424d42a586ea1702151c33d07b107fe02d80b50bd217ac2e285d70bbe173c554864301f2120c29881fe82e726340b9899d15b90a6e172866c819702e415580ca852b0aac1008ab284db0f0402f400f801e105c053400f8b3e147400786588143103c050840f13c907961c982e1132506963c681a503c9099e146878e83cb1d5c28e82670f220c242208a1505fa0c3c3c986f303ca1db2133c75716ae1e5c294856707fa271433586690c7218941d183a10692099c3a58315052a1e4c21d865104da09cc154876d08ba041458389990f2a297c24c8535036211aa14ac5670a520ff45ab8797138a19a431283a10692099c30a874a84cf1d5c16a852f0f26281c3ca41a58f1a099c0d28b570f2d06963b685390a52159c0d283210e520a543c883fd138a19a431283a1069225cc3c582270f290a5628e83090b4e110450a82fd062a1e4c12986f30e9610ec2db41a58a7214740d287910612169c2208a15062a1e4c37980270e95069628e852907fa2d6c33486670c4a185c1d180c9142a069437983150529069628e8a1512be1bcc0d2829594d61d2a146c2f90922118213ec9a10296283a0f9c4c70b6505ee07b817a830307cc0c042698ee60c0c37c41f18a8607c2057c75709961db2000c001015d07b600081ec840f000410341578002055a132c00115050186000806081ff000407f40bd800202f212dc001144909460008ab481830004060424980021282011c0010a35007600e802306da1632122c4b709f9090e3e8873512c61f3a120c251065a21120bdc40302f5040e267810283b30764307416581c205920c3c4db030d08fe259835a80db0f04036420f83ea09820e0c1c10ed507b62b981ed09ea1282057c4f1041d0016002805e810b0214057422d845a254a11bc37b06ee216a116c36112b508ae23a845080d3208c03441dd83ba229c3e3404f80a2013a106c17f09620832113c52d00d501362d284d30099040e190810305d1086e57487bc842f085c20284030f39085e594879e815710f4055418783ea061a103c0ed017907fe2b582710c3107de58d864483e3136c0b1c4a902c507b60fb81f080cf0c84033864683cf0554315815083cb10ec16841c18382072c48041dd914e1e941c0879683b30f441ee41d7891e125c27e41d387de0fb436141d18922126427e418383061ed41fd87a883930a942af41c793be28ca0e2c70b0d5e)))) (q (q (q (ReplayFast.packedGroup 6 0x1de11383f30f19017636b83eb0d8101164e6859b0d9900de022803700ba01dc01d85750b560dcc1fa86a50d5a1aec4e6866b0c4601ec20a86990d3a192434a407d87de1a9203dc3e90d4101de01b841700ba0114037c575069d017603780770d620114352859f00f61a640218047098e1aec03e807f04d61a5425483630cea07a402e87f10cf62ccc40681f680bb00e401a805d04961ab418d84c880ff147450a407d8d2a1a4414683e30d4101ee022888280ef01bc02280370dbe01dc20b869280ef01142d5406f808a00dc2d285a100db1b9401d83730dc21b7c1fa806d0da60f8420a86da80db27343348625044e1b3a022c0370b4e1ad4022840d0d4101161f58694806f00dc2d1804503a601bc36f4037808a01b403d803707ca1a9201bc03b006e01dc1dc869c80ef01b434c86bb08020dac01a803700ed01ee34c836b006a00dc372807b00fa1b4c2d486e302da05ec0a8407d807600dc1dc407b87c21b7a03bc9b30cce189c0b68b2f079901b6022806d0db601940e986de80db0fbc036806f87e61afa036c6a100cb00d401b816d1671018e1f586bc80b71b1416386c6808b011402d405d8a6a17ea02dc59f0d7501162d38699006a00ec35283ff07c2030c35082c70089015602a892880af00ec01c84d315bd015642f8379125d01061318705000500fe21188ba8067098c00140318062107442c403182b20bf40b68178805715144e781af12e6136c4dc81f906a2015c31a80d90c5d00661f98694802f1cdc001400d89c22d62004c01710c9001e0188978800724dc00480071182201c004800711820064445800310c2003431f80f5123200cc48f802b0bae17a45b4803e8067000c43080071182053416140098006218400480330a0224ca01fc0bb107d00ce00c888b016a001c4608099000621840198141123e059448c80f501c2002416a815e806700cc49c80191116001c460809901c200bc004889b15622aac14f89e70bda0a84495839d0a2a24643b3867312760d5c48040338032222c00388c101320384017800310c200340048143029a0b4444d891f1562010455589e70bde246415082ab073a156c08880f5120224ec2b08a2702e5006649b800901de00cc003800310c204ec00680ef09da0472001c9370032226c00388c10006051449c803f023220fc210805d124a0df403684ea807f246c00388c10032226c001813d111603840a28939126e002415e85e90bd6175c2e786870e4224641ce85148007001c4608019113624dc01f888b027e24e403185eb00aa246c2e785e90b8a0394077891f020a0024092842100b6000c06382890b02056202dc0071182022c00681bd156624cc48080a9103d015608c883f08420174492837d013900fe00388c101c2022c0ae85e90bae032449b800d016a182c54f8289054227fc0324019800e2304072801902b500ce03683c68033001c460808b16ce001c07b8019111602dc02d80770bd2177c07d83c900660c6c0aa803f0e8624cc2188936807f00241da841b04fa0d62019c05b016e17a42ef80fb0032222c48f814b0065006605b80071182039407b801900b6022c0168077101e03240a7831b00c617a42f585ef0b8a175c2ef85cf00f6031401f80f909a214c40ff827300aa07ac287823280c7001c460808b16cd01561ce8197033216ec005834b066a0d4c495405181da2b1a00cc00711820cac2e285e9011605740038018807f038451b4007807e222c03189390272247c0288901055608040318939026e04b444d8139123e001c0288901126e03cc43082310496016c006800915522df403f8087011e20fc2b0893312560e3c1a680a513da1a0a028c039001a05a2003c93700c624e409c891f026e2184006800901e6001c0568055103e240412582310d0219f420a83e10cfd001e006806f00c624e409b8933011e00fc4458861125601441ae800680c7003449b80f300c6218401a86d880c700fc445800d00c60e7c495806f807605a2031c00d02d2018c01f888b113600ec495837d00de1774321406f8b962b0c522809f107d018e094886100c624cc1bd808f126e03cc01f888b001a002406f80b508fa24ac01d8561014a20fc56185c90bb603341ce811080c704ac48f812910c224dc07983f5007e222c00680ad0ac2207c02a892b1202092c1cf8231055619f41de867680670f2c49c400d801a2924492400d801a24ac037889b0066230401f888b017202242ec85e100c620fc03e81370272218448f805b02360a6c48d407d925601bc44d80331182003401f888b01720224031883f0bb2178449c83cb00fa04d448f811b01fa0b9448d4063801a24ac01988c100de226c01f888b01c6018c49c805902dd018e006892b00662304037889b007e222c05c80890bba172c09b8861148a24cc0318936811300fc44580e30392033448f839f027224e2019c089107e024400680e9125600cc0dd89c906be078204fc0bb1265022600680e9125600cc0dd8009151e24cc403835d0132059a037c00d059e24ac044888b01c601bc4458115025204ac096883f10c2019449c837d073e19e2044c13f127224ac09d886106fa00fc4608009020101be460888b001a0b3c0dd806f1272050c0a2886100ca022c428406f918224dc00680e308420e7c04488610282247c037809e8113014c00482d50579) (ReplayFast.packedGroup 6 0x1bec3db81e9162e2d5c0ee83890f221eb43d087e9096a14a42038363104e141a005c3e701b60f843c840098012002c06d80cb0ee9002606d83e1014e1dd2003c0fd00d6001c050800900170fb4133876c80130f84050400781fa01ac05083f500fe001c37e86f300122d5c3804009895e10ec03f838700121bfc4e689b100290026262856700fe14d4004866b001607ac37384db02c61bd2005c07f0c520d8c37a400996aa0bd403386f70dde0244373400784e203f403583f503d20bfc003879316ae1f3c2628a7302061d7439980090f9a02443d180f313761eba004c567087a27343358aed0f45001e17f81e904e203f41fa84b102fe0024293802b001629d431885fd0c12113410687eb0416287c23884730126039c302803d0b72001c18f802f055d002e293868f13f22712004c4b108760bfc0f482e301fa01ac0508567001602643ca8b17009a29e43c7878b0f2e2d9407280a9099a065418d8645015e002423b400b887609c42b3800b0a0a16240db403d82fe12c43f5820b132d002e28284b108760bfc0f482710ace0c7c19080c7131216cc175836906ce0d9405b80fb0bc61844005828b0c66072c01e400b84e20bfc0f4898905d602dc07d85e30c2205fc0058291039e00f607382d2801702dc07d85e30bf217940e681a1020205c401e800a820325ec05b80fb0bc6179c2f285f90bee068412e817116aa002c34d8b170d3d031e318844e81430fd403f80db0df61f0c53c80c70f8a013405087c716a61eb2063c0db00fe080c37d40a781b60a34053406b80d62c5c06383910ee604043b6406b818e12f407e83f500fe036c20d828d16ae1dd43bd86f10ee21dbc2558b55070a14a433586690032181c312825909ca1c94236845113f6087403587788203036c1c883e30ee9031e06d80c70792106c06383e10141031e0638101162e1e3a080c099018f09c407e83f500fe0a2406d8b57018e1bec37c8701070e2c5c4af86f70dea0bf453781030dfe1b9c26d8696818f0a2407e827105fe0404171844907ea036c3de8b170f621e940ee859314de040c12180c6820312f428e807f01b6044458b88a70226040406d83ed0f5a29bc3e2411381b60fb43d0411181b60fb43db41018a6a11d411589fb1352062c4da40fd81b603e60d187ca81eb1bc412c872481b7169c06d8533169e1224208859481cb133407240db81ea03e45a485a701b6069207cc3e701eb169c2c187c10b4e2d1415c82bb0f3e0aec03f84410b4e1ee437c80db14f226cc3d540198a52101c00c40f38f9a07c43d140eb91560552074cb4b0595015658b87708053015411b802881cb07a41b5856714d6121430e8667090d022629b808880471484149802281c70e1c37640df86de009206dc3c10551036639c80d90e3e14ac4d584cd0e55036606c80db07fe1caa06dc73101b2036c39684070e55036e06c80db0e561014205872e81b3166c395409381260972068c2df09ed033e3ad87cb0e621f143d0845f0f5902e60178a04812302e4048897303ea07e4140861281970a343db40b1816208ec5a3817714ce032a066c0f10c6d032e25d822481931e343ed87e30eca1cfc22f87e0802f098c00b40c78ef6033c3ea40c589ea03fa05cc32d0171030e01d864c817f14e40df40bb882a0eda002c59f040a022c00281748173136c0d78973012209541a8808300ed02d629b8562815315a41b581f2814b21ac2128856814711e4122409f8146167c04f40a38efa028c1f887748147168c04fc65f0cb6105c3ba83e30ee502760d287de813700fc08e4099834a1e6a022c52104ee01144cc409181b62be2047c47b03122932045c59f0b01019e2678b6080570bfc0334009801200aa044c00903c9021e0048180803b002400e407d8012076203dc00903390086004802080f300240b44077801218d2037c0090c4101b6004861e80cb002413d4063801201e202ec0090c05016e004827880af00242ff404b801207f2023c0090be9011600485f28087002416d403f8012175201dc0090ba500e600485b4804b00240124037904a24b201ac8bd007e22e200cc4c5054d00562528b3c80272a2c08f40098012006435a40098012010c5ab838c801300dc00980090d6a1a5401d803507d61a8434c840d0135002601a800900762d1429d89e30d1220dc33a86a902fe23d447c83790d31004e01b80390d62004c03e89e30d69004e35281d30d52010c0098015008e14ec1358675031a0114344831500ea012a022c67502fe220c47c40398d32015c022803700721a8c5a786b4807300ec01b8045006a002402d8039046219ea02bc045006e017415a8039006a002401d805b046201f40b68a0d020a19ec26b86a309f211b434886bb063e1a74346845b00ae1ab202ec0350076026c20780350076026c20a806e80b725341bc894a808b00dc01d8035008a0fd404d84ff0da2017436483f907fa016a02ec3f509fe1b4415886c508060194363404580760dcc01b804509aa0cc434c80390d5a1a340cd867a808b011435d4039806a002401d803912160de44884045863600dc01d8039006a0dcc02e809b12c2244c02286cd08b219ac08989eb08f21b2c22586bc80bb161c02e806316ae01b2031c05d16ae1b0c20683e70db5017601d837306360114334862500fa1034158803b06e6017403b80630d8d)) (q (ReplayFast.packedGroup 6 0xe402f805b070a019a02fc09500bd016e198804315a224b201cc0210b4600e2004c00904da0fbc4f04009882e14cc19880430a4209b4083809500b6017c2d7833d00d600241f9878a80132b4401481350012043a035c3f31675002e270800a80431384010406189c2025a020c4e1008101462708b3e809f1384109404b89c2021a024c4e100fd00ce2d48032808713841314039802e00541f18078806305b40184023860e008a01bc5a3008d00d618380d08067010c1f98796806310340838154805f127c592402d89c201fc4b5402782da04141838120804704240904021810e00ca000c001004200e4188812500e601ea010c0390aae00bc010810700ba006c1ed811f155e2bbc0eb4021800201b42ac8549000200e4013802f0b420b5c14485710aae00c40a5814d06661cf420a8107047a08a4010806100460a5c1cc83cf009203141a28709005a232c19e815f0bde256c11687f5006a289c473402d845a1c2439e81c3034e02940e6802d0b72172455480b910ed00c62a78549000200e416b8571082a041c11e8207100100be013800100fe153c2a4803905ba0b7c16b8571082e0174530825b040e041c017823c804f00e42ac840d00ae10cc00d8027151608f2013c00100720b5c206854f0a9215c402b8b17040e168c4e181850cc60ccc1238b388003009c00080310a32012c1788325009e03c409c803700b9013e01380010062012c192804f020e1464156830b15d60e4c1cd87690ae21564178831b0102047c19e8085156e0f6c1fa840d00fe0dcc0ab8a1b01320144035865d12f60362035c06b0aca0fbc374406b87de1c6a028c07500d601c4028826f015502660d680ce810b0dbc1e78084806300042b8802704ca0bbc0838030800b00140644097800a02d2049c00509b10246002870e811700141084087800a1cda041c0050fc901fe00285aa80fb00143814079800a1e6203bc0050ec101d6002874680e3001438e406b800a1c8a034c0050ef9019e00287a680a300143a4404d800a1e22023c0050fad010e00287d2807f00143f3403d800a0c62000c005004e041c2b88557063200041328af7007a0f741b6836f00ee013c1c581d7007e085201ec00515ee041c2d5841707b1000600280010732009c18c839b010e1464083805d0072047c10c817d03aa01440f38153048e2a5a01cc16d001d00060028399004e0c641cd80870a3215242b881070aae105c20683cf0b56055c128800115b6134c01e811f007204cc09c80cd03660b3201ec087043201cc038802502fa010c50d403b84fe017201cc001044100de31b8ac502f900d604b895b039a087a018c03b050601f417d836d06de0a14012402f84460542015c16d0241009e08380270056105c00285ab085a0482015c55707b20f6c247802b06721142015c005008e00c42ac8347128d009e013802b05b201e2015c0270ab20eec2d085a90041009e01585a90b4215642ab8027005e04340eb80c2805f013c4bf84f103be07b401f80ed009a00e2013c02b0ae215242a78557004e0304017803f024100be1cd81d707b9009e027802b0aae00d426b8027003600bc59b8074805f00f4013803509ae00bc2d485a10ae2156401b897f09ea00fc04d80ed049201361e983d515ce008201bca2109ae00ac0518a65049a064c0ea81b5006d00f6013801b006a013c2d485a10ae215242ac803d09ea00fc07f825f15de02c44f6833b0176008201ec5a1004e00bc01a84d70056155c0eb8adb0146064c01b8519048205040a683de806f16a42d085490a9e156412d817d158a03c40104027805e00d426b8571050e09941cc8027004a092427a8083067a093c1b98a84806b001401885a10ab200da017c04f0056155c0e881df006a00bc0f7820e806b0014015855703a225fc076803f006216842b885490a9e15640608035006f0ccc06b8944806b127c24880ff0472053a017c1df009e15c414382650732021c01281f904c100ae2d4802b009e0e2a015c5590776010c05685a90b4215640104027867e0e6c06f4017800a1f2200ac0050f7d004600287b2801f001442c400b800a16ac00b40058016003c00283ed0f1d003e00280db0f6d002601b8034800b2c5c00781a507da2c5c03f800f0b0e036c5ab87e90022001407482cb002a02741fa8489091e204c59a85910a2219ac01387190e2a1c440048a6f02c61c5a013c00501d20fd406d8b1716ae00440078587002a204c3f485910cd6027430a856703d21e843e387c306c615da002c0db000a1d3a008c0db051a1dd2007c0db0022003c06d80110f95005603f831501d2185413a80be8023004458b802a8023001420b80e9037100260e280e30e0e0e14386400781de02f2002c007001200bc00a851d0b3e14cc03f80db16ae00441c4831b000a009c380402f8a3a167c06d8b57009a2caa00ac015000e0024033859f005e00f4001406781b60a345ab877b009b0e24002403d80fe1dcc06a8523043500be03f802f0ee603542918262805f01fc1468b570eda027c131401587c2002606d807f0df6001c2cf85330a3a022c4f18011061e1f0c18d85050ee9001e06d80f900160024003807f002a06a4005802f162e002406d8069162e0bfc5ab87bd14e61d6413881030e5e024405587ba805f001c004800b002a00ae1f68098802b09c42b5807f01b6) (ReplayFast.packedGroup 4 0x11b457180050b620f9c01f4019820a05b455b8150802f003403440158a6e01140344011809a0c9c00c800a801b002418d80170022002c1968015011601240018521008e131400e86ef0a5629fc139866b0c0e13a423f84810946094c570846d05da114c04782fd01ee013c006811c803b131425584e90c8a25ec53f8076802b00240088049002e00541e4810715a2022c452801d1476051c09a814d1096224c46a802d00b20384523839d0106011a00ec0090022012400b800b002a041c568808b114a0f24114801d026221c4449808d032100760088009002e002c0248015020e2b441e48229003a052c04588d510e2224c452818f0655007600b8015020e022400480110092005c00a810702a200743c3800b065a2b442b882570a420a24015851107ae042c017802501ba007c05982090c16228a012c05301a603b414e8187004900ae50180bc802b00541f380788023005c004803903d20044025832d008e01dc262837f05da0bf407b802a8023005c0048011008d006601b8040802300e40f484ab002e0c6c2628011002a019c1b5840516ba140c33382fd0c4e05b41e680f7024100462558b1700f200440338383003100e600b807c804305b4083840d0e76054200bc0090ffe0c6c262823f07e61bca004c3310012008402585a3002e))) (q (q (ReplayFast.packedGroup 3 0xf6428c80570b46006c00282bf001305f408f812104322a2a002c33300ba006c037810d0025000e004800d000a0044021800300320ccc3928017002a1dfc16b84a70636148400e802108da1d0429480550015008617e8b0d085610bc1f48269020e0084151876f028e00a200ec4a706362c3c14c85290cc2181c273846d00c21dc200cc0270007010c024800307de1e0a00bc04301ea000a00ac2590de100461938005001a0fcc3b6400b87d21dca002c00d000a0c9c03440058012003400884c50636002c025801502da005c13b832513320c1c01a806d004612640fd812301ba06c400c83f50b2219ac303809109ce) (ReplayFast.packedGroup 2 0x144019400180020b12002c435000e0cb403181ab045d000e08380eb15ee14442b880050866142c003806500ae041c1ed849f0a3210dc15f817d0012048401e8003006500260908219023d001602b80050036007c0778ad501ba00ec083803107b60afc24f8008800b015c21a801b15aa00c409e83db093e)) (q (ReplayFast.packedGroup 1 0x40838af702a6054428c824702fa041c08f812104322bc2000c5710006015c0838af70a1614642888005001210cc00080068013015c00f800101ba) (ReplayFast.packedGroup 0 0x1e024c206816d162e000c000810711560542001c05d03ea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15439 : (runProg 6 (evenMask 217) (s15439,get4 s15439 0) p15439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h42 h46 h64 h74 h78 h79 h96 h100 h102 h103 h110 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u106 := (R u42 Z2136 42)
  have u41 := (R u46 (R u42 (R u10 Z2143 10) 42) 46)
  have u44 := (R u46 (R u42 (R u10 Z2149 10) 42) 46)
  have u34 := (R u46 (R u42 (R u10 Z2154 10) 42) 46)
  have u58 := (R u46 (R u42 (R u10 Z2155 10) 42) 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s15439 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z6342,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,Z2412,Z3531⟩,⟨⟨(R u79 Z315 79),Z7220,(R u79 Z315 79),(R u79 Z315 79)⟩,(R u121 Z1277 121),(R u53 Z2725 53),Z4228⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z7577 u64 64),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,Z1507,(R u57 Z2920 57),(R (R Z5123 u32 32) u96 96)⟩,⟨(R Z885 u2 2),Z2032,(R Z3207 u110 110),(R (R Z5521 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6618 u34 34),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1125,(R u46 Z2458 46),Z3647⟩,⟨⟨(R u68 Z366 68),(R Z7383 u44 44),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1341,(R u117 Z2752 117),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z7661 u34 34),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,Z1568,(R u124 (R u121 Z2976 121) 124),Z5215⟩,⟨Z942,(R (R Z2210 u41 41) u44 44),(R u124 Z3295 124),(R (R (R Z5601 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),(R Z6847 u64 64),(R u4 (R Z158 u2 2) 4),(R u4 (R Z158 u2 2) 4)⟩,Z1164,(R u121 (R u117 Z2538 117) 121),Z3809⟩,⟨⟨(R u65 Z430 65),(R Z7433 u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1387,(R u117 Z2788 117),(R Z4496 u102 102)⟩,⟨⟨(R u79 Z745 79),Z7720,(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),(R u121 Z3039 121),(R Z5261 u103 103)⟩,⟨(R u4 Z978 4),(R u124 Z2274 124),Z3373,(R (R Z5631 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6981 u64 64),(R u65 Z207 65),(R u65 Z207 65)⟩,(R Z1229 u96 96),Z2648,Z3877⟩,⟨⟨(R u4 Z551 4),Z7501,(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z1441 u96 96),Z2859,Z4704⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z7831 u64 64),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,(R u4 Z1837 4),(R u124 Z3101 124),(R (R Z5441 u32 32) u96 96)⟩,⟨(R u68 Z1015 68),(R u46 (R u42 Z2349 42) 46),Z3443,(R Z5700 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6418 u34 34),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1093,(R Z2426 u15 15),Z3563⟩,⟨⟨(R u4 Z335 4),Z7232,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1288,(R u117 Z2737 117),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u78 Z631 78),Z7599,(R u78 Z631 78),(R u78 Z631 78)⟩,Z1533,(R u121 Z2932 121),(R Z5130 u102 102)⟩,⟨Z905,(R (R (R Z2077 u100 100) u102 102) u103 103),Z3229,Z5586⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z6670 u64 64),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1129,Z2485,Z3750⟩,⟨⟨(R u68 Z373 68),Z7399,(R u68 Z373 68),(R u68 Z373 68)⟩,Z1355,(R u53 Z2756 53),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨(R u79 Z733 79),Z7670,(R u79 Z733 79),(R u79 Z733 79)⟩,Z1594,(R u57 Z3011 57),(R (R (R Z5235 u32 32) u96 96) u102 102)⟩,⟨Z950,Z2219,(R u124 Z3307 124),(R (R (R Z5607 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6871,(R u68 Z164 68),(R u68 Z164 68)⟩,Z1174,Z2560,Z3830⟩,⟨⟨Z493,(R Z7462 u34 34),Z493,Z493⟩,Z1391,(R u53 Z2817 53),(R Z4528 u103 103)⟩,⟨⟨(R u79 Z749 79),(R Z7754 u44 44),(R u79 Z749 79),(R u79 Z749 79)⟩,Z1765,(R u124 Z3085 124),Z5312⟩,⟨(R u4 Z986 4),Z2295,Z3385,(R (R Z5636 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,(R Z7021 u64 64),Z225,Z225⟩,(R Z1233 u96 96),Z2663,Z3883⟩,⟨⟨(R u4 Z563 4),Z7510,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1469,(R Z2883 u64 64),Z5066⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z7840,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,(R u53 Z1881 53),(R u57 (R u53 Z3122 53) 57),Z5495⟩,⟨(R u53 Z1032 53),(R u46 (R u42 Z2354 42) 46),Z3469,(R Z5734 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6490 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1113,(R u79 Z2437 79),Z3583⟩,⟨⟨(R u4 Z345 4),Z7280,(R u4 Z345 4),(R u4 Z345 4)⟩,(R Z1310 u58 58),(R u117 Z2741 117),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u79 Z640 79),(R Z7622 u64 64),(R u79 Z640 79),(R u79 Z640 79)⟩,(R u78 Z1543 78),(R u121 Z2937 121),(R Z5141 u103 103)⟩,⟨Z915,(R (R Z2082 u100 100) u102 102),(R Z3235 u64 64),(R (R (R Z5591 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6781,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1146,Z2498,Z3775⟩,⟨⟨Z384,(R Z7418 u44 44),Z384,Z384⟩,Z1368,(R u53 Z2760 53),(R (R Z4456 u32 32) u96 96)⟩,⟨⟨(R u79 Z737 79),Z7676,(R u79 Z737 79),(R u79 Z737 79)⟩,(R u79 Z1599 79),(R u57 Z3015 57),(R (R Z5240 u32 32) u96 96)⟩,⟨Z964,Z2224,Z3337,(R (R Z5621 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6910,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1179,Z2607,Z3837⟩,⟨⟨(R Z518 u15 15),Z7468,(R Z518 u15 15),(R Z518 u15 15)⟩,(R Z1415 u32 32),(R u53 Z2822 53),(R Z4552 u103 103)⟩,⟨⟨(R u79 Z753 79),(R Z7801 u34 34),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1805,(R u124 Z3092 124),(R (R Z5350 u32 32) u96 96)⟩,⟨(R u68 Z999 68),Z2334,Z3415,(R (R Z5643 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z262 78),(R Z7026 u64 64),(R u78 Z262 78),(R u78 Z262 78)⟩,(R u57 Z1242 57),Z2669,Z4128⟩,⟨⟨(R u68 Z589 68),(R Z7540 u34 34),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1475,Z2894,(R (R Z5102 u32 32) u96 96)⟩,⟨Z833,(R (R Z1919 u102 102) u103 103),(R u121 (R u117 Z3148 117) 121),(R (R Z5512 u32 32) u96 96)⟩,⟨(R u117 Z1058 117),(R u46 Z2362 46),Z3477,(R Z5923 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6570 u34 34),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1119,(R u79 Z2446 79),Z3593⟩,⟨⟨(R u4 Z352 4),Z7305,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1336,(R u117 Z2745 117),(R (R (R Z4428 u32 32) u96 96) u103 103)⟩,⟨⟨(R u78 Z686 78),(R Z7642 u64 64),(R u78 Z686 78),(R u78 Z686 78)⟩,(R Z1548 u96 96),(R u121 Z2944 121),Z5174⟩,⟨Z928,(R u121 Z2126 121),Z3260,(R (R (R Z5596 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6820,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1158,(R Z2506 u110 110),Z3789⟩,⟨⟨(R u1 Z398 1),Z7428,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1378,(R u117 Z2781 117),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R u79 Z741 79),(R Z7686 u64 64),(R u79 Z741 79),(R u79 Z741 79)⟩,(R u65 Z1694 65),(R u124 (R u121 Z3029 121) 124),(R (R Z5246 u32 32) u96 96)⟩,⟨Z969,Z2237,Z3353,(R (R Z5626 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6945 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1186,Z2623,Z3866⟩,⟨⟨Z535,(R (R Z7482 u44 44) u64 64),Z535,Z535⟩,(R u124 Z1429 124),(R u117 Z2843 117),Z4642⟩,⟨⟨(R u79 Z757 79),(R (R Z7807 u34 34) u64 64),(R u79 Z757 79),(R u79 Z757 79)⟩,(R (R Z1816 u100 100) u103 103),(R u124 Z3097 124),(R (R Z5435 u32 32) u96 96)⟩,⟨(R u68 Z1008 68),(R Z2344 u110 110),Z3424,(R (R Z5657 u102 102) u103 103)⟩⟩,⟨⟨⟨(R Z302 u15 15),Z7191,(R Z302 u15 15),(R Z302 u15 15)⟩,(R u121 Z1270 121),(R u124 Z2703 124),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z7556 u64 64),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,Z1498,Z2906,(R (R Z5119 u32 32) u96 96)⟩,⟨(R u65 Z851 65),Z1984,Z3197,(R (R Z5516 u32 32) u96 96)⟩,⟨(R u117 Z1065 117),Z2404,Z3501,(R Z6262 u34 34)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6358,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1087,Z2413,Z3540⟩,⟨⟨(R u79 Z321 79),Z7221,(R u79 Z321 79),(R u79 Z321 79)⟩,(R u121 Z1279 121),(R u53 Z2729 53),Z4236⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z7582,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,Z1509,(R u57 Z2922 57),(R (R Z5125 u32 32) u96 96)⟩,⟨Z894,Z2033,(R Z3208 u110 110),(R Z5525 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6622 u34 34),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1126,Z2463,Z3684⟩,⟨⟨(R u68 Z367 68),Z7386,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1346,Z2753,(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z7665 u34 34),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,Z1571,(R u121 Z2977 121),Z5220⟩,⟨Z944,(R (R Z2212 u41 41) u44 44),(R u124 Z3296 124),(R (R (R Z5602 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6857 u34 34),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1165,(R u121 (R u117 Z2544 117) 121),Z3823⟩,⟨⟨(R u65 Z431 65),Z7438,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1388,(R u53 Z2807 53),(R Z4508 u102 102)⟩,⟨⟨(R u79 Z746 79),(R Z7722 u64 64),(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R Z1761 u100 100) u102 102),(R u121 Z3040 121),Z5294⟩,⟨(R u4 Z980 4),(R u124 Z2278 124),Z3375,(R (R Z5632 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6986,(R u65 Z208 65),(R u65 Z208 65)⟩,(R Z1230 u96 96),Z2649,Z3880⟩,⟨⟨(R u4 Z554 4),Z7503,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1447,Z2878,Z4716⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z7834 u44 44),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,(R u53 Z1874 53),(R u124 Z3102 124),(R (R Z5442 u32 32) u96 96)⟩,⟨(R u68 Z1016 68),(R u46 Z2350 46),Z3445,(R Z5707 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z6462 u34 34),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1098,Z2428,Z3568⟩,⟨⟨(R u4 Z339 4),(R Z7237 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u10 Z1300 10),(R u117 Z2738 117),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u78 Z634 78),(R Z7617 u64 64),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u78 Z1534 78),(R u121 Z2933 121),(R Z5131 u102 102)⟩,⟨Z911,(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z3232 u64 64),(R (R (R (R Z5587 u32 32) u96 96) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z6710 u64 64),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1130,Z2486,Z3756⟩,⟨⟨(R u68 Z377 68),Z7400,(R u68 Z377 68),(R u68 Z377 68)⟩,Z1358,(R u53 Z2757 53),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u79 Z734 79),(R Z7672 u64 64),(R u79 Z734 79),(R u79 Z734 79)⟩,(R u79 Z1595 79),(R u57 Z3012 57),(R (R (R Z5236 u32 32) u96 96) u103 103)⟩,⟨Z954,Z2220,(R Z3314 u96 96),(R (R Z5617 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z6873 u64 64),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1176,(R (R Z2581 u34 34) u58 58),Z3831⟩,⟨⟨(R Z514 u15 15),(R (R Z7463 u34 34) u44 44),(R Z514 u15 15),(R Z514 u15 15)⟩,Z1392,(R u53 Z2818 53),(R Z4532 u103 103)⟩,⟨⟨(R u79 Z750 79),(R Z7781 u64 64),(R u79 Z750 79),(R u79 Z750 79)⟩,Z1770,(R u124 Z3086 124),(R (R (R Z5340 u32 32) u96 96) u102 102)⟩,⟨(R u4 Z987 4),(R u46 Z2299 46),Z3386,(R (R Z5637 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R Z7022 u44 44),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,(R Z1234 u96 96),Z2665,Z3884⟩,⟨⟨(R u68 Z577 68),(R Z7511 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1472,(R Z2884 u64 64),(R Z5076 u102 102)⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z7841 u64 64),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,(R u53 Z1885 53),(R u57 (R u53 Z3123 53) 57),Z5504⟩,⟨(R u53 Z1038 53),(R u46 Z2356 46),Z3470,(R Z5736 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6494,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1114,Z2439,Z3586⟩,⟨⟨(R u4 Z346 4),(R Z7282 u64 64),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1315,(R u117 Z2742 117),(R (R (R Z4422 u32 32) u96 96) u102 102)⟩,⟨⟨(R u79 Z641 79),(R Z7631 u64 64),(R u79 Z641 79),(R u79 Z641 79)⟩,Z1544,(R u121 Z2938 121),(R Z5144 u103 103)⟩,⟨Z916,(R u121 Z2121 121),Z3237,(R (R (R Z5592 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6785 u34 34),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1151,(R Z2502 u110 110),Z3778⟩,⟨⟨Z387,Z7423,Z387,Z387⟩,Z1373,(R u53 Z2762 53),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R u79 Z738 79),(R Z7677 u64 64),(R u79 Z738 79),(R u79 Z738 79)⟩,(R Z1601 u96 96),(R u124 (R u121 Z3026 121) 124),(R (R Z5241 u32 32) u96 96)⟩,⟨Z966,Z2225,Z3341,(R (R Z5623 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6934,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1180,Z2608,Z3839⟩,⟨⟨(R u79 Z520 79),Z7476,(R u79 Z520 79),(R u79 Z520 79)⟩,(R (R Z1419 u32 32) u60 60),(R u117 Z2833 117),Z4616⟩,⟨⟨(R u79 Z754 79),(R (R Z7803 u34 34) u44 44),(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R Z1813 u100 100) u103 103),(R u124 Z3094 124),(R (R Z5418 u32 32) u96 96)⟩,⟨(R u68 Z1002 68),Z2336,Z3417,(R (R Z5648 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R Z7028 u44 44),(R u78 Z268 78),(R u78 Z268 78)⟩,(R u57 Z1248 57),Z2670,(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u68 Z590 68),(R (R Z7545 u34 34) u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1476,Z2899,(R (R (R Z5115 u32 32) u96 96) u102 102)⟩,⟨(R u65 Z840 65),Z1928,(R u121 (R u117 Z3149 117) 121),(R (R Z5513 u32 32) u96 96)⟩,⟨(R u117 Z1059 117),(R u46 (R u42 Z2365 42) 46),Z3489,(R Z5998 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6602 u34 34),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1122,(R Z2448 u103 103),Z3594⟩,⟨⟨(R u4 Z353 4),(R Z7342 u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,(R Z1337 u74 74),(R u117 Z2747 117),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R u78 Z692 78),(R Z7651 u64 64),(R u78 Z692 78),(R u78 Z692 78)⟩,Z1553,(R u121 Z2945 121),Z5201⟩,⟨Z935,(R u121 Z2128 121),Z3261,(R (R (R Z5597 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6821 u34 34),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1160,(R u57 (R u53 Z2512 53) 57),Z3801⟩,⟨⟨(R u65 Z424 65),(R Z7429 u44 44),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1379,(R u117 Z2783 117),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨(R u79 Z742 79),(R Z7687 u64 64),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u65 Z1698 65),(R u121 Z3036 121),(R (R Z5247 u102 102) u103 103)⟩,⟨Z970,Z2238,Z3355,(R (R Z5627 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6975,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1205,Z2634,Z3868⟩,⟨⟨(R u79 Z538 79),Z7486,(R u79 Z538 79),(R u79 Z538 79)⟩,(R u124 Z1430 124),(R u117 Z2845 117),Z4644⟩,⟨⟨Z758,(R (R Z7810 u34 34) u44 44),Z758,Z758⟩,(R Z1817 u103 103),(R u124 Z3098 124),(R (R Z5436 u32 32) u96 96)⟩,⟨(R u68 Z1010 68),(R Z2345 u110 110),Z3425,(R (R Z5661 u102 102) u103 103)⟩⟩,⟨⟨⟨(R Z303 u15 15),Z7196,(R Z303 u15 15),(R Z303 u15 15)⟩,(R u121 Z1271 121),(R u124 Z2707 124),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z7567,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,Z1499,Z2907,(R (R Z5120 u32 32) u96 96)⟩,⟨(R u65 Z854 65),Z1986,Z3199,(R (R Z5517 u32 32) u96 96)⟩,⟨(R u117 Z1067 117),Z2406,Z3503,Z6302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6362,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1088,Z2415,Z3547⟩,⟨⟨(R Z330 u103 103),Z7227,(R Z330 u103 103),(R Z330 u103 103)⟩,(R u121 Z1280 121),(R u53 Z2732 53),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z7586,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,Z1518,(R u57 Z2927 57),(R (R Z5126 u32 32) u96 96)⟩,⟨Z895,Z2038,(R Z3209 u110 110),(R Z5535 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6626 u34 34) u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1127,(R u46 Z2469 46),Z3719⟩,⟨⟨(R u68 Z371 68),(R Z7387 u64 64),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1347,(R u53 Z2754 53),(R (R Z4444 u32 32) u96 96)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z7666 u34 34) u64 64),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,(R u79 Z1591 79),(R u121 Z2979 121),(R (R Z5222 u32 32) u96 96)⟩,⟨Z945,Z2216,(R u124 Z3301 124),(R (R (R Z5604 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z6860 u34 34),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1167,(R u121 (R u117 Z2550 117) 121),Z3826⟩,⟨⟨(R Z436 u74 74),(R Z7448 u44 44),(R Z436 u74 74),(R Z436 u74 74)⟩,Z1389,(R u53 Z2808 53),(R Z4520 u103 103)⟩,⟨⟨(R u79 Z747 79),(R Z7736 u44 44),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z1762 u100 100) u106 106),(R u121 Z3041 121),Z5297⟩,⟨(R u4 Z982 4),(R u124 Z2287 124),Z3382,(R (R Z5633 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7015 u34 34) u64 64),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1231,Z2660,Z3881⟩,⟨⟨(R u10 (R u4 Z557 4) 10),Z7506,(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,Z1450,(R Z2880 u64 64),Z4732⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z7835 u44 44),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u53 Z1877 53),(R u57 (R u53 Z3110 53) 57),(R Z5452 u102 102)⟩,⟨Z1018,(R u46 Z2351 46),Z3446,(R Z5723 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6469,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1101,(R u79 Z2431 79),Z3574⟩,⟨⟨(R u4 Z340 4),Z7242,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u10 Z1302 10),(R u117 Z2739 117),(R (R Z4320 u32 32) u96 96)⟩,⟨⟨(R u78 Z635 78),(R Z7618 u44 44),(R u78 Z635 78),(R u78 Z635 78)⟩,Z1535,(R u121 Z2934 121),(R Z5134 u102 102)⟩,⟨Z913,(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z3233 u64 64),(R (R (R Z5589 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6716,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1135,Z2490,Z3761⟩,⟨⟨(R u68 Z378 68),Z7405,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1363,(R u53 Z2758 53),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R u79 Z735 79),(R Z7673 u44 44),(R u79 Z735 79),(R u79 Z735 79)⟩,(R u79 Z1596 79),(R u57 Z3013 57),(R (R Z5238 u32 32) u96 96)⟩,⟨Z956,Z2221,Z3323,(R (R Z5618 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z6882 u64 64),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1177,(R Z2582 u58 58),Z3833⟩,⟨⟨(R Z515 u15 15),(R Z7466 u34 34),(R Z515 u15 15),(R Z515 u15 15)⟩,Z1393,(R u53 Z2820 53),(R Z4536 u103 103)⟩,⟨⟨(R u79 Z751 79),(R Z7786 u64 64),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1782,(R u124 Z3090 124),(R (R Z5344 u32 32) u96 96)⟩,⟨(R u4 Z989 4),(R Z2321 u41 41),Z3412,(R (R Z5638 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z7024,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,Z1235,Z2666,Z3886⟩,⟨⟨(R u68 Z580 68),Z7520,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1473,(R Z2885 u64 64),Z5080⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z7852 u64 64),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,(R u117 Z1914 117),(R u121 (R u117 Z3136 117) 121),(R (R (R Z5509 u32 32) u96 96) u102 102)⟩,⟨(R u117 Z1053 117),(R u46 (R u42 Z2359 42) 46),Z3471,(R Z5746 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6502 u34 34),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1116,(R u79 Z2440 79),Z3589⟩,⟨⟨(R u4 Z347 4),Z7295,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1319,(R u117 Z2743 117),(R (R (R Z4424 u32 32) u96 96) u102 102)⟩,⟨⟨(R u78 Z680 78),Z7637,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u78 Z1545 78),(R u121 Z2942 121),Z5158⟩,⟨Z917,(R u121 Z2123 121),Z3258,(R (R (R Z5593 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6787,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1156,(R Z2503 u110 110),Z3780⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z7426 u34 34),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,Z1374,(R u53 Z2763 53),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨(R u79 Z739 79),(R Z7679 u44 44),(R u79 Z739 79),(R u79 Z739 79)⟩,Z1659,(R u124 (R u121 Z3027 121) 124),(R (R Z5243 u32 32) u96 96)⟩,⟨Z967,Z2233,Z3351,(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z6940,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,Z1181,Z2611,Z3854⟩,⟨⟨(R u79 Z525 79),(R Z7478 u64 64),(R u79 Z525 79),(R u79 Z525 79)⟩,(R (R Z1420 u32 32) u60 60),(R u117 Z2834 117),Z4622⟩,⟨⟨(R u79 Z755 79),(R Z7805 u34 34),(R u79 Z755 79),(R u79 Z755 79)⟩,(R (R Z1814 u100 100) u103 103),(R u124 Z3095 124),Z5424⟩,⟨(R u68 Z1004 68),Z2339,Z3418,(R (R Z5649 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z277 u102 102),(R Z7035 u64 64),(R Z277 u102 102),(R Z277 u102 102)⟩,(R u121 Z1265 121),(R u124 Z2694 124),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R u68 Z592 68),(R Z7551 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1496,Z2900,(R (R (R Z5116 u32 32) u96 96) u103 103)⟩,⟨(R u65 Z845 65),(R u46 Z1939 46),Z3158,(R (R Z5514 u32 32) u96 96)⟩,⟨(R u117 Z1062 117),Z2401,Z3493,(R Z6070 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6606 u34 34),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1123,Z2454,Z3596⟩,⟨⟨(R u68 Z361 68),Z7347,(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1338 u74 74),(R u117 Z2748 117),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z7654,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,Z1564,(R u124 (R u121 Z2973 121) 124),Z5206⟩,⟨Z938,Z2189,Z3263,(R (R (R Z5599 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z6823,(R u4 Z144 4),(R u4 Z144 4)⟩,Z1161,(R u57 (R u53 Z2518 53) 57),Z3803⟩,⟨⟨(R u65 Z427 65),Z7431,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1381,(R u117 Z2784 117),(R (R Z4472 u102 102) u103 103)⟩,⟨⟨(R u79 Z743 79),Z7699,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u65 Z1700 65),(R u121 Z3037 121),(R Z5251 u102 102)⟩,⟨(R u4 Z973 4),Z2240,Z3357,(R (R Z5628 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6976,(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1207 u32 32),Z2635,Z3873⟩,⟨⟨Z543,(R Z7487 u64 64),Z543,Z543⟩,(R u124 Z1435 124),(R u117 Z2847 117),Z4666⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z7822 u64 64),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,(R u4 Z1825 4),(R u124 Z3099 124),(R (R Z5437 u32 32) u96 96)⟩,⟨(R u68 Z1012 68),(R Z2346 u110 110),Z3427,(R Z5680 u102 102)⟩⟩,⟨⟨⟨(R Z306 u15 15),(R Z7197 u44 44),(R Z306 u15 15),(R Z306 u15 15)⟩,(R u121 Z1274 121),(R Z2715 u100 100),Z4220⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z7572,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,Z1500,Z2908,(R (R Z5121 u32 32) u96 96)⟩,⟨Z859,Z1995,(R Z3205 u110 110),(R (R Z5519 u32 32) u96 96)⟩,⟨(R u117 Z1069 117),Z2407,Z3527,(R Z6318 u34 34)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6370 u34 34),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1090,Z2418,Z3550⟩,⟨⟨Z334,Z7229,Z334,Z334⟩,Z1282,(R u53 Z2736 53),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z7587 u64 64),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,(R u78 Z1532 78),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R (R Z5127 u102 102) u103 103)⟩,⟨Z903,Z2044,Z3211,Z5571⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6661,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1128,(R (R Z2479 u44 44) u64 64),Z3735⟩,⟨⟨(R u68 Z372 68),(R Z7397 u64 64),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1349,(R u53 Z2755 53),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u79 Z732 79),Z7667,(R u79 Z732 79),(R u79 Z732 79)⟩,(R u79 Z1593 79),(R u57 Z3010 57),Z5228⟩,⟨Z948,Z2217,(R u124 Z3302 124),(R (R (R Z5606 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z6862 u34 34) u64 64),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1172,(R u121 (R u117 Z2551 117) 121),Z3829⟩,⟨⟨(R (R u10 (R Z461 u2 2) 10) u14 14),(R Z7461 u34 34),(R (R u10 (R Z461 u2 2) 10) u14 14),(R (R u10 (R Z461 u2 2) 10) u14 14)⟩,Z1390,(R u53 Z2809 53),(R Z4524 u103 103)⟩,⟨⟨(R u79 Z748 79),(R (R Z7743 u34 34) u44 44),(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R (R Z1764 u100 100) u102 102) u106 106),(R u124 Z3084 124),Z5305⟩,⟨(R u4 Z984 4),(R (R Z2290 u100 100) u106 106),Z3384,(R (R Z5634 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z7016,(R u65 Z214 65),(R u65 Z214 65)⟩,(R Z1232 u96 96),Z2661,Z3882⟩,⟨⟨(R u10 (R u4 Z560 4) 10),(R Z7507 u44 44),(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,Z1453,(R Z2881 u64 64),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z7836 u44 44) u64 64),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R u53 Z1879 53),(R u57 (R u53 Z3116 53) 57),Z5493⟩,⟨(R u53 Z1027 53),(R u46 (R u42 Z2353 42) 46),Z3447,(R Z5730 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6489 u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1104,(R u79 Z2434 79),Z3577⟩,⟨⟨(R u4 Z341 4),Z7259,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u10 Z1305 10),(R u117 Z2740 117),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u79 Z638 79),Z7620,(R u79 Z638 79),(R u79 Z638 79)⟩,(R u78 Z1536 78),(R u121 Z2936 121),(R Z5136 u102 102)⟩,⟨Z914,(R (R Z2081 u100 100) u103 103),(R Z3234 u64 64),(R (R (R Z5590 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6725,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1136,Z2497,Z3762⟩,⟨⟨(R u68 Z379 68),Z7417,(R u68 Z379 68),(R u68 Z379 68)⟩,Z1367,(R u53 Z2759 53),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R u79 Z736 79),Z7675,(R u79 Z736 79),(R u79 Z736 79)⟩,(R u79 Z1598 79),(R u57 Z3014 57),(R (R Z5239 u32 32) u96 96)⟩,⟨Z961,Z2222,Z3331,(R (R Z5619 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6883 u64 64),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1178,(R (R Z2585 u34 34) u58 58),Z3835⟩,⟨⟨Z517,(R (R Z7467 u34 34) u64 64),Z517,Z517⟩,Z1394,(R u53 Z2821 53),(R Z4548 u103 103)⟩,⟨⟨(R u79 Z752 79),(R Z7797 u34 34),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1787,(R u124 Z3091 124),(R (R Z5345 u32 32) u96 96)⟩,⟨(R u4 Z990 4),Z2332,Z3413,(R (R Z5639 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z7025,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,(R u57 Z1239 57),Z2667,Z4126⟩,⟨⟨(R u68 Z581 68),(R Z7530 u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1474,Z2893,(R (R Z5089 u32 32) u96 96)⟩,⟨(R u1 Z814 1),(R u117 Z1917 117),(R u121 (R u117 Z3142 117) 121),(R (R (R Z5510 u32 32) u96 96) u103 103)⟩,⟨(R u117 Z1056 117),(R u46 (R u42 Z2360 42) 46),Z3472,Z5800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6538 u34 34),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1117,(R u79 Z2443 79),Z3591⟩,⟨⟨(R u4 Z351 4),Z7301,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1325,(R u117 Z2744 117),(R (R (R Z4426 u32 32) u96 96) u103 103)⟩,⟨⟨(R u78 Z681 78),Z7641,(R u78 Z681 78),(R u78 Z681 78)⟩,(R u78 Z1546 78),(R u121 Z2943 121),Z5173⟩,⟨Z922,(R u121 Z2125 121),Z3259,(R (R (R Z5594 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6805 u64 64),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1157,(R Z2504 u110 110),Z3787⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z7427,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,Z1375,(R u117 Z2780 117),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u79 Z740 79),(R (R Z7681 u44 44) u64 64),(R u79 Z740 79),(R u79 Z740 79)⟩,(R u65 Z1689 65),(R u124 (R u121 Z3028 121) 124),(R (R Z5245 u32 32) u96 96)⟩,⟨Z968,Z2236,Z3352,(R (R Z5625 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6941 u44 44),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1182,Z2613,Z3861⟩,⟨⟨(R u79 Z532 79),(R Z7481 u44 44),(R u79 Z532 79),(R u79 Z532 79)⟩,(R u124 Z1424 124),(R u117 Z2836 117),Z4632⟩,⟨⟨(R u79 Z756 79),(R Z7806 u34 34),(R u79 Z756 79),(R u79 Z756 79)⟩,(R Z1815 u100 100),(R u124 Z3096 124),(R (R (R Z5431 u32 32) u96 96) u102 102)⟩,⟨(R u68 Z1006 68),(R Z2342 u110 110),Z3422,(R (R Z5652 u32 32) u96 96)⟩⟩,⟨⟨⟨Z281,(R Z7180 u34 34),Z281,Z281⟩,(R u121 Z1268 121),(R u124 Z2697 124),Z4196⟩,⟨⟨Z599,Z7554,Z599,Z599⟩,Z1497,Z2904,(R (R Z5118 u32 32) u96 96)⟩,⟨(R u65 Z849 65),Z1982,(R (R Z3180 u58 58) u64 64),(R (R Z5515 u32 32) u96 96)⟩,⟨(R u117 Z1064 117),Z2403,Z3498,(R Z6202 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6610 u34 34) u44 44),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1124,(R u46 Z2456 46),Z3620⟩,⟨⟨(R u68 Z365 68),Z7377,(R u68 Z365 68),(R u68 Z365 68)⟩,(R Z1339 u74 74),(R u117 Z2751 117),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z7659 u64 64),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,Z1566,(R u124 (R u121 Z2974 121) 124),(R (R Z5209 u32 32) u96 96)⟩,⟨Z941,Z2207,(R u124 Z3291 124),(R (R (R Z5600 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z6828 u64 64),(R u4 Z152 4),(R u4 Z152 4)⟩,Z1163,(R u57 (R u53 Z2525 53) 57),Z3806⟩,⟨⟨(R u65 Z428 65),Z7432,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1384,(R u117 Z2786 117),(R Z4488 u102 102)⟩,⟨⟨(R u79 Z744 79),(R Z7706 u34 34),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u65 Z1703 65),(R u121 Z3038 121),(R Z5256 u102 102)⟩,⟨(R u4 Z976 4),Z2241,Z3372,(R (R Z5630 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6979,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1212,Z2639,Z3875⟩,⟨⟨(R u10 (R u4 Z548 4) 10),(R Z7488 u64 64),(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,(R u124 Z1436 124),(R Z2857 u103 103),Z4668⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z7824 u44 44),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,(R u4 Z1828 4),(R u124 Z3100 124),(R (R Z5439 u32 32) u96 96)⟩,⟨(R u68 Z1013 68),Z2347,Z3441,(R Z5692 u102 102)⟩⟩,⟨⟨⟨(R Z307 u15 15),(R Z7201 u64 64),(R Z307 u15 15),(R Z307 u15 15)⟩,(R u121 Z1276 121),(R u53 Z2721 53),Z4224⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z7576,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,Z1505,(R u57 Z2919 57),(R (R Z5122 u32 32) u96 96)⟩,⟨Z882,Z1998,Z3206,(R (R Z5520 u32 32) u96 96)⟩,⟨Z1070,Z2409,Z3530,Z6326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15439 ok15439)
