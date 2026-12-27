import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s11354 : Store4 := (node (node (node (node (node (lf 155659) (lf 11953832472922519257092) (lf 3408241) (lf 140749837697080)) (node (lf 9731956877) (lf 1080978823225868432) (lf 113258623778868) (lf 9731956877)) (node (lf 12550791339) (lf 1958059) (lf 117654187327518) (lf 12550791339)) (node (lf 105016045559979) (lf 1711436586065690716) (lf 1144046255204073568) (lf 105016045559979))) (node (node (lf 1220741) (lf 5302231115) (lf 3506557) (lf 6789194542823244169252)) (node (lf 5972893717) (lf 1663131) (lf 131950321729590) (lf 5972893717)) (node (lf 8707709976289488486540) (lf 7584211023) (lf 6442893364) (lf 8707709976289488486540)) (node (lf 68723570860077) (lf 17249059056) (lf 6936714439023520940044) (lf 68723570860077))) (node (node (lf 1646725) (lf 114912724033677) (lf 8926298142) (lf 7674728341350577111096)) (node (lf 6241624091) (lf 193520556802128) (lf 113258623926350) (lf 6241624091)) (node (lf 7583703085) (lf 1974385) (lf 1080977167783411766) (lf 7583703085)) (node (lf 4228341807) (lf 3440941) (lf 828750302298963988) (lf 4228341807))) (node (node (lf 13624369291) (lf 13893198023) (lf 1144008872278605868) (lf 13624369291)) (node (lf 55528894308389) (lf 66528037642341) (lf 126452763689062) (lf 55528894308389)) (node (lf 31339772698647) (lf 8121147495) (lf 8855401037858544992332) (lf 31339772698647)) (node (lf 139650796044462) (lf 3457357) (lf 846764701211131930) (lf 139650796044462)))) (node (node (node (lf 1204357) (lf 56630687948871) (lf 3252619) (lf 990895282852692028)) (node (lf 10134659219) (lf 1810581) (lf 126452763508788) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 8389533805) (lf 139646433230878) (lf 90673421238059478307651620)) (node (lf 104466222637226) (lf 2089087) (lf 1144046255204139120) (lf 104466222637226))) (node (node (lf 188423) (lf 13758980235) (lf 3408255) (lf 1153024869706203172)) (node (lf 14563877013) (lf 6510321741) (lf 918836587491065914) (lf 14563877013)) (node (lf 26941189349415) (lf 7449927727) (lf 927853678659469364) (lf 26941189349415)) (node (lf 8389107765) (lf 3547567) (lf 1153035863212032012) (lf 8389107765))) (node (node (lf 1384601) (lf 130306960629901) (lf 783720902088310828) (lf 1153049060572987452)) (node (lf 6241624077) (lf 13134568226422340206660) (lf 113258624155726) (lf 6241624077)) (node (lf 1080961229026295952) (lf 132507192074417) (lf 8322285622) (lf 1080961229026295952)) (node (lf 4228309023) (lf 3424565) (lf 6789140490831622602772) (lf 4228309023))) (node (node (lf 918813498284261508) (lf 53331750412365) (lf 918829990421299246) (lf 918813498284261508)) (node (lf 88858040197222780681601030) (lf 131957033582760) (lf 139646903238776) (lf 88858040197222780681601030)) (node (lf 66524279136309) (lf 8523800663) (lf 9372026965513663807564) (lf 66524279136309)) (node (lf 4228325425) (lf 3408225) (lf 990883188224786470) (lf 4228325425)))) (node (node (node (lf 1597579) (lf 8486466157489772093574) (lf 3449251) (lf 140750643003460)) (node (lf 47832447049751) (lf 14564384967) (lf 139646903238708) (lf 47832447049751)) (node (lf 103915460059277) (lf 7315693613) (lf 837764095133827116) (lf 103915460059277)) (node (lf 104466155389082) (lf 1720444884832075838) (lf 140751447810128) (lf 104466155389082))) (node (node (lf 1237127) (lf 1679437) (lf 3539327) (lf 6936804525309719674918)) (node (lf 12550627475) (lf 1761487) (lf 1144016568860000314) (lf 12550627475)) (node (lf 34637904994319) (lf 16175194343) (lf 1080977167783411764) (lf 34637904994319)) (node (lf 4094074925) (lf 3244303) (lf 846764700405825550) (lf 4094074925))) (node (node (lf 9597722763) (lf 8707854107422429315212) (lf 927836090164428844) (lf 1153040265150922822)) (node (lf 34636696838159) (lf 108203214782563847118798918) (lf 131950321729632) (lf 34636696838159)) (node (lf 3959873587) (lf 141303419347121) (lf 131949717749814) (lf 3959873587)) (node (lf 8523341855) (lf 3391803) (lf 1153049057888632852) (lf 8523341855))) (node (node (lf 81604190059559036492267526) (lf 132505178595533) (lf 1035923580733145134) (lf 81604190059559036492267526)) (node (lf 3288670247) (lf 909421) (lf 95665833492510) (lf 3288670247)) (node (lf 1515688) (lf 66527500640313) (lf 9372026966613175435342) (lf 1515688)) (node (lf 175926021685304) (lf 3424613) (lf 990888685782925360) (lf 175926021685304)))) (node (node (node (lf 7158066364012550996100) (lf 14027399367) (lf 3391869) (lf 140752253616220)) (node (lf 963853893275631750) (lf 66526963769431) (lf 117656670355510) (lf 963853893275631750)) (node (lf 130304812884109) (lf 16175177933) (lf 9371783754641110941742) (lf 130304812884109)) (node (lf 8389107771) (lf 140754603065534) (lf 846764700271607820) (lf 8389107771))) (node (node (lf 1253511) (lf 100344827939109294114947084) (lf 112159112134686) (lf 7674674293757002055728)) (node (lf 4093861909) (lf 17047404750) (lf 1080976069681348684) (lf 4093861909)) (node (lf 1450033) (lf 17114718439) (lf 131949449314356) (lf 1450033)) (node (lf 12685099180) (lf 3408159) (lf 7674593210272011567118) (lf 12685099180))) (node (node (lf 10403045515) (lf 100949364581849158054887438) (lf 1035922481221517356) (lf 1153042465382170712)) (node (lf 10805772432) (lf 130857387475110) (lf 8926494820) (lf 10805772432)) (node (lf 11363464596172608782372) (lf 8892402629997261095088) (lf 102262903668794) (lf 11363464596172608782372)) (node (lf 69823216672815) (lf 3522881) (lf 6936723451720333836310) (lf 69823216672815))) (node (node (lf 927837190414786694) (lf 941365585509941392) (lf 1144009971790233646) (lf 927837190414786694)) (node (lf 3959791659) (lf 1958125) (lf 102261024309278) (lf 3959791659)) (node (lf 12416516248) (lf 1693419987324829752) (lf 1080981566635507798) (lf 12416516248)) (node (lf 13356277955) (lf 3539303) (lf 882806692772347960) (lf 13356277955))))) (node (node (node (node (lf 286731) (lf 13758931139) (lf 3441009) (lf 855787294031331388)) (node (lf 11879456911) (lf 1810649) (lf 117656670355508) (lf 11879456911)) (node (lf 12550758563) (lf 1663147) (lf 131948912312350) (lf 12550758563)) (node (lf 105016045559963) (lf 1711436586065690684) (lf 8322482272) (lf 105016045559963))) (node (node (lf 1351813) (lf 13893214411) (lf 3539325) (lf 6936768495413189017636)) (node (lf 10268893333) (lf 14765605018) (lf 8926462006) (lf 10268893333)) (node (lf 8707709974640019669132) (lf 7584210991) (lf 131948911968308) (lf 8707709974640019669132)) (node (lf 8389107771) (lf 2105584) (lf 7674584201973245181964) (lf 8389107771))) (node (node (lf 1253521) (lf 121510062301325) (lf 131950321729566) (lf 1153040264211398712)) (node (lf 4093812749) (lf 827491) (lf 113258623959118) (lf 4093812749)) (node (lf 91882494582086001678942224) (lf 13577312605488510992464) (lf 1080981565829988406) (lf 91882494582086001678942224)) (node (lf 4228341791) (lf 3457325) (lf 846764700808478740) (lf 4228341791))) (node (node (lf 42334217707533) (lf 13893197967) (lf 95666437521454) (lf 42334217707533)) (node (lf 55528894341157) (lf 66527500738633) (lf 131950321827952) (lf 55528894341157)) (node (lf 34638307581975) (lf 8121147479) (lf 963882478765523020) (lf 34638307581975)) (node (lf 17047216302) (lf 3457359) (lf 990879889287249946) (lf 17047216302)))) (node (node (node (lf 1335429) (lf 98530627489893313900199942) (lf 3375481) (lf 140750106132540)) (node (lf 10403094675) (lf 120960776175764) (lf 131950321729588) (lf 10403094675)) (node (lf 90673421238057828838834188) (lf 7584194637) (lf 131949449314334) (lf 90673421238057828838834188)) (node (lf 104466222637210) (lf 1720444884832141422) (lf 1144046255204171888) (lf 104466222637210))) (node (node (lf 319495) (lf 1695947) (lf 3441023) (lf 7674728330355460833316)) (node (lf 14564139161) (lf 8389402717) (lf 1080966174076698682) (lf 14564139161)) (node (lf 34637904994347) (lf 8523735119) (lf 112156629106740) (lf 34637904994347)) (node (lf 499757) (lf 3383707) (lf 1153049057351761932) (lf 499757))) (node (node (lf 1646745) (lf 8117504253868195217548) (lf 94566925893676) (lf 1153035866970128452)) (node (lf 17044242358287) (lf 13134568226422340206628) (lf 117656670470230) (lf 17044242358287)) (node (lf 3691421747) (lf 141303419363505) (lf 131948912345142) (lf 3691421747)) (node (lf 8523341879) (lf 3473717) (lf 7674638249566820237332) (lf 8523341879))) (node (node (lf 918828891447050372) (lf 62127843434573) (lf 927837189676056622) (lf 918828891447050372)) (node (lf 783718705347707014) (lf 128108541313192) (lf 139646903238780) (lf 783718705347707014)) (node (lf 8120639543) (lf 8523800631) (lf 8855401038958056620110) (lf 8120639543)) (node (lf 4094107697) (lf 3490145) (lf 828759099197292592) (lf 4094107697)))) (node (node (node (lf 1335443) (lf 4899528773) (lf 3187075) (lf 140750777221190)) (node (lf 84022336846697872777953286) (lf 14430036119) (lf 102263507337270) (lf 84022336846697872777953286)) (node (lf 103915728511117) (lf 8389501005) (lf 837764097012875308) (lf 103915728511117)) (node (lf 1548349) (lf 17249067247) (lf 720657313635139596) (lf 1548349))) (node (node (lf 1368199) (lf 42336231399437) (lf 94566925828126) (lf 7231952430489609371686)) (node (lf 12550627467) (lf 2089175) (lf 927853682350473292) (lf 12550627467)) (node (lf 8781505959783715651750) (lf 17114734831) (lf 131948912312372) (lf 8781505959783715651750)) (node (lf 68723570810925) (lf 3162391) (lf 990879888481943566) (lf 68723570810925))) (node (node (lf 10403029131) (lf 8707854109071898083468) (lf 963864887183458348) (lf 1153049061244076102)) (node (lf 1288063580369010710) (lf 108203214782563847118798886) (lf 8926494816) (lf 1288063580369010710)) (node (lf 33538930286613) (lf 132507057660081) (lf 1144046255204073526) (lf 33538930286613)) (node (lf 34638576148511) (lf 3440955) (lf 990879889018814486) (lf 34638576148511))) (node (node (lf 783705509597364358) (lf 114912858316945) (lf 1080959577006932014) (lf 783705509597364358)) (node (lf 15637749927) (lf 892971) (lf 3624304670) (lf 15637749927)) (node (lf 1515672) (lf 1693419988264484952) (lf 1080981565830070358) (lf 1515672)) (node (lf 175926021685296) (lf 3457381) (lf 140749300826160) (lf 175926021685296)))) (node (node (node (lf 1089541) (lf 14564270279) (lf 3416479) (lf 140753058922600)) (node (lf 117657945956486) (lf 119311374549144) (lf 8926265398) (lf 117657945956486)) (node (lf 6936768500368374268044) (lf 16175177901) (lf 918829987938271278) (lf 6936768500368374268044)) (node (lf 33539064504365) (lf 17249059056) (lf 990879888347725836) (lf 33539064504365))) (node (node (lf 1187973) (lf 114912724082829) (lf 113258623778846) (lf 1153029268558086192)) (node (lf 6241345557) (lf 53332555800657) (lf 112159112495180) (lf 6241345557)) (node (lf 3288719405) (lf 16040911055) (lf 1144046255204073524) (lf 3288719405)) (node (lf 1548474) (lf 3490079) (lf 7674674275065304383502) (lf 1548474))) (node (node (lf 11476787339) (lf 14027448519) (lf 1080958477495304236) (lf 1153049062452035672)) (node (lf 1319064) (lf 1908841) (lf 139646903238756) (lf 1319064)) (node (lf 11363464596172608782356) (lf 9445818464107209818288) (lf 1144016568389992506) (lf 11363464596172608782356)) (node (lf 69823216672799) (lf 3547567) (lf 6936804516513626652694) (lf 69823216672799))) (node (node (lf 927837190347636870) (lf 8855378520966094717072) (lf 8925921332) (lf 927837190347636870)) (node (lf 3959808043) (lf 1941707) (lf 102262903357470) (lf 3959808043)) (node (lf 94905178124558541550665770) (lf 1024123) (lf 9372026971011221946454) (lf 94905178124558541550665770)) (node (lf 13624729795) (lf 3359083) (lf 936849888300892216) (lf 13624729795))))) (node (node (node (node (lf 286739) (lf 918844288368394372) (lf 3457393) (lf 936852087324147772)) (node (lf 11879456909) (lf 1777861) (lf 8926265396) (lf 11879456909)) (node (lf 12550758539) (lf 130857723052202) (lf 8053850142) (lf 12550758539)) (node (lf 103916399583387) (lf 1711436586065559612) (lf 139646433460320) (lf 103916399583387))) (node (node (lf 1613957) (lf 13758980291) (lf 3359103) (lf 1153018272636338212)) (node (lf 12416393367) (lf 1810525) (lf 8926494774) (lf 12416393367)) (node (lf 8707709976289488437388) (lf 8523735143) (lf 102261024309300) (lf 8707709976289488437388)) (node (lf 4094074925) (lf 3416479) (lf 7969732107153134878732) (lf 4094074925))) (node (node (lf 1384593) (lf 130306155323533) (lf 8926461982) (lf 1153042463234687032)) (node (lf 6241296397) (lf 843875) (lf 1080977169192976462) (lf 6241296397)) (node (lf 132503030849709) (lf 13577312605488510992432) (lf 131948912312374) (lf 132503030849709)) (node (lf 8523341883) (lf 3522861) (lf 990879888884596756) (lf 8523341883))) (node (node (lf 5167751181) (lf 16040714383) (lf 95666437537838) (lf 5167751181)) (node (lf 92370051022980) (lf 66527500738601) (lf 1144046255673950320) (lf 92370051022980)) (node (lf 93696104730989123407855654) (lf 8121147447) (lf 1080976068271931468) (lf 93696104730989123407855654)) (node (lf 4228358201) (lf 3318163) (lf 140748227035162) (lf 4228358201)))) (node (node (node (lf 1204363) (lf 127008023109831) (lf 3408249) (lf 990896382364319806)) (node (lf 10403111059) (lf 1761367) (lf 8926462004) (lf 10403111059)) (node (lf 103915728511147) (lf 7584194605) (lf 94564442865708) (lf 103915728511147)) (node (lf 855787295844155546) (lf 14093884496544902529086) (lf 936826794463068174) (lf 855787295844155546))) (node (node (lf 581639) (lf 1663171) (lf 3473791) (lf 1153035864822644772)) (node (lf 1269787) (lf 8389369933) (lf 102263507845178) (lf 1269787)) (node (lf 26941189349391) (lf 8523735087) (lf 1080976068271767604) (lf 26941189349391)) (node (lf 8389107757) (lf 3178761) (lf 7674512145478718750734) (lf 8389107757))) (node (node (lf 1646761) (lf 8707800064226900869260) (lf 94566925910060) (lf 1153042464039993412)) (node (lf 34636696870935) (lf 13134568224772871192612) (lf 8926298208) (lf 34636696870935)) (node (lf 3959857203) (lf 132507191877809) (lf 1080990361923141686) (lf 3959857203)) (node (lf 4228243487) (lf 3522871) (lf 7674728321559367811092) (lf 4228243487))) (node (node (lf 918828891648401540) (lf 62128917192783) (lf 95666437881902) (lf 918828891648401540)) (node (lf 8486285992611741450374) (lf 1080992019110232232) (lf 94564442800158) (lf 8486285992611741450374)) (node (lf 8120639541) (lf 7986798679) (lf 1080977167783559246) (lf 8120639541)) (node (lf 1441185969646010416) (lf 3514795) (lf 846773497706807344) (lf 1441185969646010416)))) (node (node (node (lf 1597587) (lf 5973286981) (lf 3219847) (lf 140751448309840)) (node (lf 84023517546404981246148614) (lf 118761685827734) (lf 112159112134710) (lf 84023517546404981246148614)) (node (lf 130304812916909) (lf 8389500973) (lf 94566322274348) (lf 130304812916909)) (node (lf 4094124085) (lf 17249067199) (lf 7674512144379207122956) (lf 4094124085))) (node (node (lf 1630343) (lf 44535388872717) (lf 8925904926) (lf 8560118003799113007142)) (node (lf 102264984453258) (lf 2089167) (lf 112159112298572) (lf 102264984453258)) (node (lf 8781505959783715651726) (lf 16175194319) (lf 8053850164) (lf 8781505959783715651726)) (node (lf 8389107765) (lf 3227927) (lf 140748226936846) (lf 8389107765))) (node (node (lf 11476770955) (lf 44535523106831) (lf 94566926254124) (lf 1153042464845299792)) (node (lf 1288063580368977934) (lf 130857454854342) (lf 131950321729636) (lf 1288063580368977934)) (node (lf 31339638464533) (lf 141303419314385) (lf 963872581281824826) (lf 31339638464533)) (node (lf 69823216705583) (lf 3375425) (lf 140748227002390) (lf 69823216705583))) (node (node (lf 927820697673220230) (lf 132505178595529) (lf 95666438078510) (lf 927820697673220230)) (node (lf 1400875) (lf 909355) (lf 8053489694) (lf 1400875)) (node (lf 12416516248) (lf 1693419988264484920) (lf 117656066457686) (lf 12416516248)) (node (lf 175925887434800) (lf 3359079) (lf 846777895753318456) (lf 175925887434800)))) (node (node (node (lf 565253) (lf 14027399365) (lf 3441021) (lf 6789149506826970382372)) (node (lf 1677910037) (lf 1810635) (lf 8926298166) (lf 1677910037)) (node (lf 8707709976289488486564) (lf 15906480301) (lf 1080959575597514798) (lf 8707709976289488486564)) (node (lf 68723570860085) (lf 2105598) (lf 140748226920460) (lf 68723570860085))) (node (node (lf 1253509) (lf 121509793849485) (lf 117656670355486) (lf 7010609525898806263864)) (node (lf 4093861901) (lf 1585320401323098192) (lf 112159112527948) (lf 4093861901)) (node (lf 62125695688749) (lf 17114718383) (lf 112156629106742) (lf 62125695688749)) (node (lf 1548460) (lf 3227943) (lf 1153022669206519822) (lf 1548460))) (node (node (lf 13624270987) (lf 16040730831) (lf 94566926450732) (lf 1153049062720471132)) (node (lf 1319056) (lf 62129454243941) (lf 139647037456484) (lf 1319056)) (node (lf 34638441930791) (lf 974899) (lf 1080966173204283450) (lf 34638441930791)) (node (lf 140200551866543) (lf 3195205) (lf 7010609507207108591638) (lf 140200551866543))) (node (node (lf 3288473615) (lf 1080978823360118928) (lf 102263507337268) (lf 3288473615)) (node (lf 11745468587) (lf 1941675) (lf 112156629106718) (lf 11745468587)) (node (lf 94905178124558541550665754) (lf 1040507) (lf 8053882976) (lf 94905178124558541550665754)) (node (lf 111063963566275) (lf 3457387) (lf 990893083829436472) (lf 111063963566275))))) (node (node (node (node (lf 1138821) (lf 1630279) (lf 3482023) (lf 972880884343177276)) (node (lf 14026940557) (lf 1777813) (lf 8926298164) (lf 14026940557)) (node (lf 1417261) (lf 7584194661) (lf 8322285598) (lf 1417261)) (node (lf 105015911211163) (lf 14020088513050138345532) (lf 131949717815408) (lf 105015911211163))) (node (node (lf 122887) (lf 1679563) (lf 3383707) (lf 7674674287159932289060)) (node (lf 12416393365) (lf 68725987057741) (lf 139646903238710) (lf 12416393365)) (node (lf 1433647) (lf 7449927759) (lf 102262903357492) (lf 1433647)) (node (lf 499765) (lf 3514795) (lf 7969876222341210996748) (lf 499765))) (node (node (lf 1646737) (lf 121509793800333) (lf 8926494750) (lf 1153040264479834172)) (node (lf 6241624085) (lf 57731139018789) (lf 113258624122958) (lf 6241624085)) (node (lf 797232803100295312) (lf 13577312605488510795824) (lf 8053850166) (lf 797232803100295312)) (node (lf 4228309039) (lf 3309873) (lf 140748226986004) (lf 4228309039))) (node (node (lf 774698310208405636) (lf 1712209) (lf 837765197128482862) (lf 774698310208405636)) (node (lf 56628540203047) (lf 131957033582792) (lf 8926494840) (lf 56628540203047)) (node (lf 3825655861) (lf 8523800679) (lf 1080976069077368908) (lf 3825655861)) (node (lf 4228358193) (lf 3375457) (lf 828752502127525924) (lf 4228358193)))) (node (node (node (lf 1335435) (lf 7896134315035445444742) (lf 3424633) (lf 140750240350270)) (node (lf 83572884127876) (lf 48934106488855) (lf 8926494772) (lf 83572884127876)) (node (lf 97318390292621) (lf 8389501029) (lf 94566321913900) (lf 97318390292621)) (node (lf 103366643761306) (lf 1720444884832141374) (lf 936839988602601510) (lf 103366643761306))) (node (node (lf 1171591) (lf 1663115) (lf 3506559) (lf 1153049058962374692)) (node (lf 3959676955) (lf 1810637) (lf 102263507877946) (lf 3959676955)) (node (lf 26941189316623) (lf 7449731119) (lf 113256140750900) (lf 26941189316623)) (node (lf 1024061) (lf 3293449) (lf 828750301896310798) (lf 1024061))) (node (node (lf 7379454317793767374980) (lf 8707854109071898132620) (lf 918828890909671468) (lf 1153049061109858372)) (node (lf 34636696870927) (lf 57731273252903) (lf 9060515936) (lf 34636696870927)) (node (lf 3557187603) (lf 132507057856689) (lf 131949449314358) (lf 3557187603)) (node (lf 8523341871) (lf 3359035) (lf 1153042460818767892) (lf 8523341871))) (node (node (lf 43433863667727) (lf 62128917192781) (lf 95666437914670) (lf 43433863667727)) (node (lf 1035920284480454790) (lf 131957033337000) (lf 95663954444318) (lf 1035920284480454790)) (node (lf 12416516248) (lf 7986798647) (lf 1080977168588996686) (lf 12416516248)) (node (lf 1441185969646010416) (lf 3391845) (lf 855780696961564720) (lf 1441185969646010416)))) (node (node (node (lf 1597603) (lf 13490512069) (lf 3375485) (lf 140751985180760)) (node (lf 83573018345606) (lf 1777753) (lf 113258623778870) (lf 83573018345606)) (node (lf 130304007577741) (lf 7315497005) (lf 837765196524503086) (lf 130304007577741)) (node (lf 499771) (lf 17114718399) (lf 720660612170072076) (lf 499771))) (node (node (lf 79791760605869320014184452) (lf 51132458639373) (lf 8925921310) (lf 7010609516003201613862)) (node (lf 1812111373) (lf 17114521807) (lf 112159112331340) (lf 1812111373)) (node (lf 8781505959233624260750) (lf 16175194287) (lf 8322285620) (lf 8781505959233624260750)) (node (lf 8389107757) (lf 3277079) (lf 7674584203072756809742) (lf 8389107757))) (node (node (lf 13624254603) (lf 12322920481182758551622) (lf 94566926286892) (lf 1153049061915164752)) (node (lf 10805772432) (lf 130857454854310) (lf 8926462052) (lf 10805772432)) (node (lf 33538661720085) (lf 141303419314353) (lf 102261293056058) (lf 33538661720085)) (node (lf 69823216705567) (lf 3408193) (lf 6789140491931134230550) (lf 69823216705567))) (node (node (lf 7600842263877932630150) (lf 1080978823360118984) (lf 95666438111278) (lf 7600842263877932630150)) (node (lf 3154485291) (lf 109412288176133264657432618) (lf 8053506078) (lf 3154485291)) (node (lf 12416516248) (lf 1693419988264353848) (lf 1080981566367072342) (lf 12416516248)) (node (lf 4765294659) (lf 3457383) (lf 855785095008075832) (lf 4765294659)))) (node (node (node (lf 1155205) (lf 15638143177) (lf 3473789) (lf 7674593222366639472676)) (node (lf 3825410071) (lf 1810587) (lf 126452763508790) (lf 3825410071)) (node (lf 8707655931444491223180) (lf 8523751535) (lf 95665833902126) (lf 8707655931444491223180)) (node (lf 4094124077) (lf 17249059056) (lf 6789140486433576091660) (lf 4094124077))) (node (node (lf 1384581) (lf 130306155323589) (lf 8926265374) (lf 1153024871048380472)) (node (lf 6241345549) (lf 193520556802136) (lf 1144026464464650316) (lf 6241345549)) (node (lf 7583703087) (lf 16040714415) (lf 1080976068271767606) (lf 7583703087)) (node (lf 1564735) (lf 3260711) (lf 720660612706942996) (lf 1564735))) (node (node (lf 11476885643) (lf 14027448463) (lf 94566926483500) (lf 11476885643)) (node (lf 10805772432) (lf 66527500755045) (lf 126452763656294) (lf 10805772432)) (node (lf 34638441930775) (lf 8523817079) (lf 927853681478058060) (lf 34638441930775)) (node (lf 17047216314) (lf 3211591) (lf 828750302701617178) (lf 17047216314))) (node (node (lf 5436219409) (lf 1080978823360086160) (lf 112159112134708) (lf 5436219409)) (node (lf 12550774955) (lf 1958091) (lf 112158508154910) (lf 12550774955)) (node (lf 94905178124558541550600218) (lf 1007675) (lf 131949717749856) (lf 94905178124558541550600218)) (node (lf 1613893) (lf 3285391) (lf 1044936279357980728) (lf 1613893))))))
set_option maxRecDepth 524288 in
private def p11354 : Prog := (q (q (ReplayFast.packedGroup 6 0xe1a082c10503190b160da8384857b03e40d083ce82fb05440be4187830e0c1214ac20505150a1e0218280802f0e8c00b4285867e0c120d1c1d70345086e07f818884330c3c1c040178aa2151400b854e81330c540d68382802f005c158854305320aac04c420b8cd20e3a04cc017056a154c158854306d2026415f415385320afa04cc3e907ce0e9406e838105e20e2a00bc541002e154c2a880990a8903ce0da838281330cac2a7854b06be0c3c1c58429074a0fe201ac67b0705005e2a882b30a86151404c854f05320d8c2a082950a7e089c15786910a96148c155830f084a19641c0828504360a1c20e864d053603cc2e783cd0092010c01a821906e60ddc00a801704960b1c0a980e5041618a20fcc1f900690a5615383f504d20af421042558d3205f210fc06f0b79086e19c821b043e0b52079c33905b20b5407982ee812f025c14a42098c2a184c12a85b481d303cc01940998aa215342a2854f06c202642a1829904120ad42a785450132150c14c854d06c20b142a0832707e60dfc1b983db0815026615880990a9e15341b085450096150419382b30aa61a5c216842b08520fdc1e683a501d10a3e30b8613051e175202cc05900e50eb616f837486db029c04742e78c36185c1b88600813315341ff854306da151417380490a9e0bb414c8099056a08262a9869708560f341f983728133150c2a7854d0a82026410483f30ca5025604a83b307590ffe2a682e70092153c17682b3056215142a9869708520e9421583cd008609fc2a8836107ea14fc15783f30cba0dcc15d865687df016403a42e78a8a0fbc2a1854f05360a642a7854d0a960b9c16f865a87f30aac1c043ef856215342a0832707de154c15c85510a9e151434b8429074a10ac1e6842d07ee0d9c074c3f501d214fa1fac2a707db0c4c1c040e98d220fcc0748373040e0a5c1f6829487e70b7c2a543ef8a8215142a682b30a860264104854f05360a6432842bd874e0af21f6c08d012d0fae14c837281ab020c03c405b83920352017c02f00b50dfe1b6869285a70aac34d41a3834619aa168c2c505a50b261bf83f285870df41f5420b80a610c20bfc37f02fd080616182c881d30b14168401d803a080204ac0290129024e014809280e3009c038402b805603a2016c02d04150e3e1be838e87cb106c1f743db884e0fd21dfc3ff077d0ef620483bc876b10241da43c587b60f121ddc3ed07750bde20382f687bb101c20243cd8822103a1e4c41107910f1e1f283c6875f10541ee4037875e00da1d6c3ad006d05ee1bf817a82fb0dfc0be438186f60e021c3c37b070d0b2e16182ca864b00bc34a421181fa1a72107c0210ce103ae0108674806700cc07540ed806603b201ac035041d026601a821080d7007c0354069803e01a2047c021011d01de017807680f700bc03d40318062026204dc031013501e6017807880e700bc0394075805e01d2036c01f00d9025e018809681cb008c0724205804a08120a2c37b0cc101fe18d814480bb01fc2fd405b80e6016c02e830485a70c9416941098622038c084438d86f60e321e1c30f07070dec1c1436f81fe047a194c1cb03a210da0b2c4070785039e0e3814b02ce0b0c194836f01ce17fc0b282db079a0b4c1ed83f8870b0dec1c243f381f6198a086c10d060902de2e3859d016e17921c6c3830cf20e321f1c40707c50fc62cc80b70bc107be21183a903dd0f0607183c0879705641f9840707950f561ea81ec828b007c011814501fa047a1e0c2c3062204ec07b81a5059604241f8841107811876180835a8bff008c012861d0c6a0b1c319433186620b5a2fcc023004a179c2ff82c70bf10f5613e83d48a1f101c1f9441387e2104420e43b388260eca267c1a70356143a027c4cd099e013a26ec4db09ba013a174c2e903dd1a760a2833702691a6e0d7860887570cf41d5442586720e621fbc40707ed0f3e1bf815103a605ea1c6c425079e0df41c6835d02f51a6613e84168d2f0d9c192838a8d2b020c03a469384120b4218bc0db0c1508e6154831700ca08e2348c227055e0a8a1fec18f06060a8a17bc3fd05ed0356048806f01a910661bd8369071d0e961d284188d1f0404182439186fa0e42346c41908360f5a345c3350ced0fae1b5838e874f0e9c1f54689863606f2343c32d06fa0dac0ec838c8d0b0cd418243fb86fa0d9c192838c875707741cc422987560fec17b42258452089400c468382820d121f0c40707c1100620c841b08011a0618e86768cff0df41c6467d820204d233dc67908490e2e1be838a8cf3109c20b41fb806a07ec111820e8cef03fc18246758116023a339c0b5030e0a8418246718116029c047466f844e0c1210cc21904b609fa336c3950be510c60c180b480cf007c03340ef806603bc005804e84fb109c1e7427784ee011c13e423984d2088411c42cd85860c4416643d982ce07c20cfc37d03ae02bc0cf80f902fd07ce21881f307530ea41ec46658122034a330c31503660e0a1e8c37d0cca0eac20b866107a20e94214839105e20e0a335c37d015e0aac33283ab082e0e12334c4290ccf106c1e8466586fa0f3c212817d06ba0e3a331c14d02f50b3607182cc8cc305fc179838282e705a41bb417182e601240b8465f85320d8c0b6837685d30f5406ec4270849036e06d804301b90b9e173804d05d1) (q (ReplayFast.packedGroup 6 0x123c0b484e68773038c032859e812707440e18518805700ac04942bf85620a6a0cac16d0329082e03f8460828f00fc01d814683df07bc1e141d38bca02fc2ce40c5818a171a0c8c2bf08390316062859c831706440c541b18362123a0a0c13b028211ca0d1c2b3053505f619583c6805b01a4036831b0059034e18182fd0415005e069801701b60e8c30c40d386fe0aac2c340178122005c2ae40918b0e02442c4837f0346142a048c50b015e142c15985770a9e02440e980d30772199c0cb817c802f005c28542f5829a0bd2122c1c904890dfe1bf857c824f049c037807b0b5d0dfe20985050b06064c29a85110786108c1d4837f0a8d14460e485468827151c29a817102ce069c06d85f487d7070c288436386c60faa1fbc63b058e189210bc41f083a0fdc1e6821702ba0b421ffc2ad04310e460e78390879719ec1c843bd84da10521dac41f07ba07da17fc25d06090b160a583ca800b0ed41de8004844f044c17f405b844e016a006c00d011f010c047418d831a06cc07182c508390a16080828487d30b2c209821884a7073c129431186220fa21e5c31107d2038c1e543a786220b7c1f483a705a10af618a82bc870b0b841c243d9808609e2183c30705c20ffc1ec8385864209b41a14255833209541c24173853205ca28bc26f0a5114460b581f087b702f42ce438781fe051a15ec1a1057a1a641c342c58792056202dc31900b5088e28881450a49016e012801f0446016a105c025003e09420ebc667074a0f6c0bd41d5845603f207dc1d5065a03ec162419f83ae082c0cf44fb80c202d2114c32f044208a210bc2df042d048618d81208137075404d4437886e14aa1e8c1c507a113c6323864906e218fa21bc53304d614ba218c1cf013510be0d581af0a29109e0d781970ab110861db81e288370c7c11643b7866e1a3a07ec33701f906461db81908813061418241c18382070c277417f838605fa02dc041004a007c01d840900b5093e18c8271049d088e13882230499030e061859686730ce416a4415827e0c8c1a3440382da100a208c3950bed0efe19b81e2876f03fc0de41c7838e129a015c02b077e0eda207c33f04560c1216bc33905ad048e17d830302451006011801f00a9093e111824e87f30fe427d81c109e10fe60e181cd0a2d0f9e18c866e87bf0124021814687ab030c0628608878b02e42ef432583ba0fe20d2c02d00d10216042806c824b06940924137810e019a099c133064a04da1ddc05300d50d6e18d835a84a704fc12942cb861e0b2a0fbc32303ed0ebe18e8250875b0d941d7438b844e1a02129c31f060e0414170825281fb03f418d830486cf0b841a24361863608ac345413d80ca06c42d04109836603dc09e814502120f142114035806a19fa0cdc0810d320f9a07cc14d033603e21a2c16906ca0dd20cac19506890906184824083ef0c240fb422d86be0e2a008c22d00210b461b083ac842f0d9c16841f9842e07e21d7c16b06e90d160e083d505910bfe042806680c3018402f83048237021c08d4083866a088c18c8304805f020c017424182820264109c401068d07de09f834483b703ac1454047808e0bfa00ac2c303b60eec21740118022005405a82a280cf014c033412581c6188a08dc24100d1028e06d85ec80af021c051405582360bf4092402d80aa015c182401d842607dc016801d075e0f7a164c19503820b220e5c36b0396059c174867e88170ae411582a2881309fc13c84078632094208ec11d0246021403444058046007c09140a3848601a2026c04b009a05e2044c0a30111100e0b5852085b301a4006808e843b0e541d04205843a08120c4c2c702b1041618f835f0cfd0226044808e8207040c0c440e985b203a416a40b381660412054c0a901d50d361a9834d06090e2e01a838a861b0264200830c87ff0b841b943e5839619fa17ac67f05ea05ea1ecc3cd08050c36186868281f303e40bd43c786be0e2a0edc1db0cc9094e129842c87670c241c043a787ca1032129c3dd068902060ce838280a30144040806700d20bc4039824b84460cfc1d3414384a60bec1254037806e0f1c0a142ff80860a6a002c093000a00aa17cc2f905fe093a1d3c31d07b109161bf868d01e70c24079423b84760914182438d80a601a2178c051010201d2162c67f0cd205ea160c14b02ce056215fc3cd06e905de2098200814f029c0bc4153865a03ec1c640a5808a010c0bb405b804a007c1264017802e016c1cf401780b60a9405280170afe0bc41d382bf02a615e414c858682a70a9416082b10ade09a41578566802f0a940a98193002e0b0c21483a50709054e06d8326814b016c152858b0b020b141d382c102a602942bd4153856215c413482af0ad102962c081530b11026e196867e80b70e8c06d82b3056a0a9400b81c9013615fc2b982af0aca0c4c30781af03ba016c1d983b88137005c06d82b3056a0abc13b861507fe02442ea809b014a18040b3816b0a710ffe2b582690ac10bc621782c507e6162a162c421054a0bc4162853a80b715b402d851c87f304040c842f183a20bc2046c08d00610bc6217842107220bc41c043f38586005a19dc33b041a0b521f4c0e305950b0e0ed82c287cf067416443db85e60e1a1ecc0fd06090f3e29682690a610ece1d2838686ff06a41ec4327835e182a0c6c3150366) (ReplayFast.packedGroup 6 0x13c0e7805500b60d7c218813b03e5016e01484e680ab013c014805508be139c200831b0272101407f848f032a12ba02ac02908be139c18d8193009e00a400f802306be015425780ff023e123c0e78431027205b4174405586be064c027802901f60534247404f801200a423b4035863a0c2400f8023004a0154091813904a20934152826704260eca018c0090076007c011803f063a03fc0a4811e8053002401a8029082e037401884690d0e1252018c2af006100a601882a5076600a201ac035009e107c1fa404f80760104014834104620a0400f803504de0e241cd85a9004a192c11980230c5a164418f819106120df400483dd05ee0d0c1a382c709ae11bc0958104806b00242368031054a00a41d9841701ba1a1c24d403180520d041c4803d007600fc020803104620a041cd82ef0346013c01a837e809f0a9c1378654806300c425a8021004a0a2c14b802909760d7c25b8307015e12ca01ac2e1009d00c601d804100520d04012801f0286035c13f4029806a00c426883f5082e03740144035806a00c4004805b08c6112423780e300121124231801f004606f409e405b806a016c22b844b036a0f0c20b80dd0d0e113202dc05b090e051420b80dd0d0e127202dc1b7006201941e1841701ba1a1c20f8165006203dc189810b01c611ea01ac03106260ca402d80350332054a01ac31b006a064c20280ff035211f201ac05b065a0ca40188313006a0d7c1b584a280b70ca4004846308de06a41e1841701ba09f402d867f065611ac17a836108cd016e004835f08e900c6004806300ea00c402d846908fe113c0e784b7061e0024234832d003e008c0cd84a901fe047c0d481390396125202dc2af00b501d603184b90916116c18e84d5061e01fc03a835f002d01fe004847303b2128203ac00908e60cb40cd80350956064c07f840480c700240318463090e0cb40d681cf07960f0a031c0090366018c237809901c610741e482c108c9018e1968145082e03741c8403186320c6c227400981a6002425a813301de125423f84bd05560c3c0a58169031a0e04227841d00fe0f341b384b88013025c16d80ef02660b7c0a881c3007a007c0118025008205f41fa841701ba00c403f80090896122419d829b0906019414c85a7058e1692018c2e100ea00a61f98442801304cc0e180ef012e01d41af83f5083a0f2416f82db00120cec22c849f01c606cc0b4814b02b1002601f803d02ea0fd420e83cd0012010414d8031005211340b9845280530b94171801f0046038c014837100ca1692014c0e307ea10741e682a70042007c00d8023031a167c2e483770bae052c0a78063013a0a64014809482fb03bc099809705c200f400f8023007e138c247807f08be05d41e383b882a303bc099809705c2070c06980750076010413c81b102fa054403f84e282fb01d401e8023007e06c40a8845f0992038c1348175078e189a0a8c2e100ea0fd420f841d082e143c1e480dd02fa05440d982cd092e104c0a5818883631204247817d032319ec1fa4097838601d4099835f01de034c0d88191012e05f422884c9054e0fa40718480836301d41c4803b007e010403f82ef05020e840d1c01f004a16ac32782350cad025e05782a50346070c0778133012e117c24781b1094a0f1c162409780ea0d7c1fa841d05060f3404b836306ea12640b48482834703bc099807506be070c0c881a307f6068c0e483f508be0f1c1d3848e8393107c10b850f089a0c4423d41a389c2116424480e307d106460d1819108bd070e077813309a6070c05782a507da10741e681c9090a0d1424d41c981de04cc01e801f004600fc17084d100fe126c22a8065090a05d407181690b3d070e26984c10936070c21483a507fd070e03a832b06be0f920d1c021004a10ac21483cd074a0dcc10c8297054a0a2a04bc03d0012083404b4191885a143c188848e82a3131403f84508267034c25d807506fe03bc27382a70432105c06e84450586128a077c4cd01a612dc26c83f5082e037403a849d0586110206bc2af015d034e06b833701a5035e020803d0076008400f8025055e0a2c0a1829b056209fa03ac021004600fc020807509d2035c27280ef09b60bbc09984eb09220e6c2e8862f02ae05540c883c2826701d42748365094d03be01e803b007e010417084dc81af01d419b80d7097e034e15780d307cd035e03a820b007a00ec00f80d900ca0e742ce40af807a00840128041057e0a2a03ac075088a008401280d705160a9403a80af087e10d42208447061e0e0420e83cd056e197c21e40d7815e00f402082b7053502be057807500420094077828b054a0abc222843b087e10e41f684410626107c1f083dd04720e14219807f088502be2238075807a00ec06b80748123070c0cb860280eb04cc15280750122124c23d81c3029a12940578254812301d40998091054a068c23e848f02a207240cc81d707ae0faa0d1c075026a00f401f81790376008401185c10bce055c2fa4091895a123425182a509ce0af422e807f048a024209ac135091a059c251413582d605b423d41338042009414580ef807a01040d14075867a00f401d8021000e009401f804102020774192828b07560a6c15b829100ea04cc09a83a306ae0b540774325853e0c92263c30f062a115a209c497098e05a424043c7894a))) (q (ReplayFast.packedGroup 6 0x2ec0f381e50bd502ee2fb81eb0bdd020e1ce82b904e2020c1278301021e0d6a057c61705761852055c60705761812050c39d0c15027e18d868480070e3c2148667074a027c050800300421432050c53701f2145204fc2230ab101062ac80410aad026e334809a8127022403a4041861e0102040c1cd01250076309801d0c21002600485f280df027c03785c5018216fa037c09f010201ba04fc5c30102182204ec309083502660e98618812f171c063860a812b0a7c02e4081818e02ec2f0402b8056179201fc03f0be500c6018860a80cb0194304407f8bca1754066860e80ef044c0424075818a1862039c5d301a216ca000c09f000101c606080c90b2d00d60cb81af0356144a00cc1e90bd9001e0038035003101be05c85e280030584000403b822a043201bc0370076030c2df40658b3602f42f1404d8156013414d4063821e045c182405d80ba018c2c980c90b89018e06383d50b3501762cc83d50b85016e2ed863d02c618c200bc01706fd00660fe801880af0d0421b826d0a2d0156201837e804f009c307404f8bca16d406585d4808305dc1e1403f8c1607ac300403d872a0e7200bc01704de09b42af403b817202f42c9403787e2170a000c12f000100d6101801880631864064859c8057186405d85c68043068418a8382800b012c1434003833a0082000c0f1000a0ec40388001000600aa017c0530169001e00382248033001c00c402986660efa013c5b501a21752012c0610ce5008e1b4819e80430e94333814d01020bcc0bd401f84ca098c182401b81aa0994017400b8236015c14540098c1e07a430040078012002c01f801b0052007c16d800709c6136416e804f09c1001e003802100aa12cc00d84b9001211a4184803701e6107c1ee841504da12d2010c0090036015401b8025098e008422d844908a203cc20f83dd077a1152010c00900360154010847308d60c84120826d08d9008601b8021064601541208109098609b42664021804a002401d803f0036052401b802309aa05040de8124803f006c0038037003e008425c802508b60f0426a4021803e001c01b8021097a009422f83c109b10096004803b007e006c0a48031004d00861da80f2803f002400d800700aa11dc239846b08d20c841868449006206ec01a400780aa0024003846b0036131419184c9062600dc079813f083e0f741a3826f0981001e004801b000e11cc135832108ee0c4c110803b00820154118827b005200dc0058023007e008400f841f07c60f7412b8343040e0b6c01e833901da11c4167861e804300dc0108023004a18ac2e6815500ba190200fc31307060e0411b801e807b0024163846e800f006c02d800704d21342003c01b00b600dc01d804100aa08c413d8007001201dc01e8021007e019403185ad02aa05bc2dd406380b6006c0314065803600ec0208055046209ec003800900ee008c2db806380de110a02dc03b0082006c02a823104f6001c0048077004609ac02d80630b6e01bc22340638036018c004803b004200fc0a4813f0b95018e01b801b001200ec01f815500ba052409f863880bb00f401f817880b709ac185803b0082006c02a823104f600dc0108023004a0dec02d83830702007c11b862b02ae173200fc021003e008c2ca81570b45016e135830b065e088401d804100360154118827b0052001c0048077001600fc20f841707c60f741a3834305b6016c12c858d040e08a419c812901da16e202dc26b06160024005803f025a04bc11480330b1d015615a80298052006c27284eb001211e401b80f3083e0f740fb802909ca002423c813f007600fc0a48023004a0e7c1fb84da806f00a42488037001200ec00d848b08c604fc01f8149007a037c33640378012118c21a81cd0076006c245813f007e052401e80df0bdd009e0dd8400803700a400d84910666123c00f8023090e009c20683a5078602640c981990896048c23e831b0ced009e00d848d004e0eb423d40278036123400d82db090e00a42488009001600fc16f804f0911006e0148009007a00ec01f804102f2006c23c84eb09d205b40d484dd00b60f0c2308417063609f416484b1004e04e40e381ee804f007c011836e803700fc01e817900c6006c013806509be002c00480ed08ea135c07384a2804f00fc01e817900c6006c26b81350012006c23a81a9007e010402d82eb08ba0f0c18d800908ea007c0118417084609f41d482c9095a03fc08f813906ae07b40df8424803706a41a0803f008205b402a830f0786107c20e84230a1e0f241e683a900ea0b6c175837506220b2c100837906ba038410a815b014201fc1aa81f103ea002401e803b0036001c03980df0b5e01740138131006d01fe1e18423075210940df81f080eb05b402a803d0076037c2fc405582da0154004846f007a00ec06f8441039a104202ac00908de00ec0038055056e01d202ac4cd007a010414d8055099501d603b84c3043e1102031c4d909ce05b401f803d02f2002423b8063095e0b241e983cd05a2138403282db075a1292032c009001600fc019833080c7002423b805b08be0c6c199803d0076001c005803f0066129407384e101d219dc13084c901b2049c223405b8012008c083813b01c6051c31040558532190a027c03305ad00a601484e700520154271804f04a6136202ac0550356) (q (ReplayFast.packedGroup 6 0x6f407f8005000e0e8c1ce839307cd001e00080db000601440b8802b0112013c00c40058002002c0018005007a062a002c05101b600ac0448045009e029c01a800d0c89000e14f80db0002002c00280070746005407582a100860e34033831d0cee086c1cb8002800f001406d8001001600241ce8333000e003c033809f0022029402040118566011a007c31b054219da004c00501b60004005801501d6010c1c68067071600a410d4007826e004407f823a800b00141d18001044e002c0c1800e800b002c0028001044e060c0de80db012e0e74199838a800b0004113800b0306036c1c680a5000a0e8c004400580020e3405281bd0232089c0058183006e009c1ce40038016060c04380eb041e02a414f804b0092010c00182b104fe0bbc01082e706fd0006002800102e200341d180db0c01000600283a30002001c04480db00fe001410e80db000e00041448098800f001400080db074602da002c0010016001c00283950315001606d8171000a0066300800d811a13cc0b584f4800b036c0008005063606f40564005800a002c00383ab0032003400d825f015e007a00cc0050112000406d804e800b036c00240078002001c06d839d0159001e1ce80010016001c0c5400f81b6025a003c0db00020264344800b03020a740148304800b02dc000c29f01b6003c00083a30061000606d800f00ba03ac02180490542002c00c833300460094002810301b60174107833301d6010c01c80490096022c05480b3056a0acc1f78007018e0002002c07d06a20c12000c10301b6017404480ab0cfa00cc02d8005005a0002003c083000d009619983988047036c007801906660174075820f0116002c0ee803d004a0c6c1ef803e80330e74018400f801e002c0c1818501b606f41d1809300ea0244075820f0096012402182a100460064010842506fe0bb417340198086012c1d181bd0326036c0118021003201641f7833f00760022000c0730001003e00581bd0636003c013c33305421022007c0db073a01d40758043041e024c04881bd0636002c0c1818503260d8415083ef076e10240138037069a008417c800e806f036c0044035806a0aa415584fe80330dfc01385030a0e0274284400f86fe003c27e85070032142201ac4fd055a141a016c53d055a152200cc32d0161003e28d851f09de0ab4039400b805a003c0dc800b01b601ac348806d010a029403c803d003100b600781b901b6002c01b828900c9003e00586910376036c01682890546019417d8303045e011400780e5023900b60dd800b0d22036c034806f053a00bc03c83a3007a0e4c0168063014a0062017c39d00f1005e02b8016801700bc1d1800b037200d418b402f805e002c0dc80db007a0e74159804d0116083c03d8018809b002c0dc8035053e036c0348067026e02940238041800a01542fa402f801606e4150829f01b60054045820f015202d4030803e80170a8414f80db0016022c10780a9005e06ec04d80410746182a020c0b500be048403d806080170a7c06d81bb00160e8c00a400b811e036c0dd806905420a7c01e839d05660ad41c982f10422036c04d86030636014c03180a3009a0a2c00581ff06b2001416d81c10081013606d8603009a07a42fa408f81b606ec043c29f002901ee1a5835109f5018602f834d004202ec1a4834f00c1008e13f828100460eba03cc60b0172171a034c095006d0076043801d04ba069200ec24304ed003603d800d00f1004e104801c801f003c009808f00d10116022804905b101ae348806a805f022c01740ad815a182a050c0a10be9015e0b68056815b0f6c2f2405b815a016c2ee81610c6d02e605c85e481770dfc21384f0815f0bf430e40ad80b6057c0ae85d88157026c04f80ff024102861e285c080e3044408c830480cb019403880be800316cc2f485d30bfa00042f8409f835e133a04dc1a70135015e21b8057079d026e0cb81af0a4d01ae035800d00d9025e0b88008812301d4054809880fb04041c3400180fa0002046c16d02ce13da041c1f903f6101a040c5e50b6a033c30740198176180c00c85f480e701cc3064023847e0bfa00ac0970c310046043838c800b02ac304400380060e7c002801107fa02b419385750b0a141c00a854880230014001839f064e15640cb860a800b000c1cf802100220ff415c825b04ba00141c5827300ce00c2002c021000a023430c82d3051e0aa42b1401180060e7c305803500060b4c1cf82b9004600440108005081608140ed4023849607841fc860e804302bc30c40038106000c21780a08007030c0408083004215542ad84f906d2074400140218102020c011809109da142428081c5083210a41d280208123077c04840238aea161428a80230a0d020605e808305720304115809f01fa0a8c07a80ad013602042ad84f903a2180a040c22b054602b41e885090102180a04dc5750ab21614283851f06d2026c0bf40bd8106109a058c3130459020e05e80a101060e740574083810603141fe82b9066a0a84058827107760e74064836d00b9032601f860106a607940c3860e818b020c1ce80c50c1502fe2f080bf0b31031e02583d8818b065c0d582ab0a25020e04180c386c20ae2060c2b903aa0782041c083017b0e7430c408381060c6c1ce80af05720044205833504ea13ec04582948177) (ReplayFast.packedGroup 3 0x30002002403580010012027c0028003000e05c406d8051014216c400685e1019e182c1ca860280130014001800b01fe063a003c0db000a000c0008051073a00bc044804f02e20062002c001037a044c06d8007000a0a740388393072e025a003c00101b606f41ce8113012e0e7406d80050002001c1248243047a091c1188003001601440b881e30c020a1400682b9051a013c1498012800f0e74001800100a2036c00381710c02036c040800c800f05c406d800b000a00040de8119000e007430a80ff0c02005c20781e2800f000406d8077012e002c0de80010232001414e8420800b002c00183fd0016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11354 : (runProg 5 (evenMask 217) (s11354,get4 s11354 0) p11354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h79 h91 h96 h106 h109 h111 h112 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have good : Claims4 f s11354 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z1734 u42 42),Z3827,(R (R Z7443 u16 16) u64 64)⟩,⟨(R u68 Z361 68),(R Z2082 u112 112),(R Z4270 u90 90),(R u68 Z361 68)⟩,⟨(R u117 Z1064 117),(R u117 Z2745 117),(R (R Z5022 u79 79) u112 112),(R u117 Z1064 117)⟩,⟨Z1475,(R (R Z3179 u58 58) u64 64),(R Z5849 u112 112),Z1475⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u53 Z1874 53),Z3878,Z7501⟩,⟨(R u4 Z561 4),(R u111 (R u109 Z2336 109) 111),(R Z4354 u91 91),(R u4 Z561 4)⟩,⟨Z1126,(R u53 Z2809 53),(R (R (R Z5320 u90 90) u91 91) u112 112),Z1126⟩,⟨Z1509,(R (R (R Z3315 u96 96) u112 112) u124 124),Z6796,Z1509⟩⟩,⟨⟨(R u68 Z167 68),Z1963,(R (R Z4098 u79 79) u114 114),Z7706⟩,⟨(R u14 Z662 14),(R (R (R Z2478 u16 16) u47 47) u64 64),(R Z4526 u112 112),(R u14 Z662 14)⟩,⟨(R u32 Z1197 32),Z2859,(R Z5460 u91 91),(R u32 Z1197 32)⟩,⟨(R u32 Z1555 32),Z3530,(R Z7071 u16 16),(R u32 Z1555 32)⟩⟩,⟨⟨(R u65 Z219 65),(R u111 Z2014 111),Z4186,(R u65 Z219 65)⟩,⟨Z879,Z2677,(R Z4702 u126 126),Z879⟩,⟨Z1349,(R u57 Z3001 57),Z5676,Z1349⟩,⟨(R (R Z1603 u79 79) u96 96),Z3675,(R Z7297 u16 16),(R (R Z1603 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1782,Z3854,(R Z7449 u16 16)⟩,⟨(R u65 Z415 65),(R u122 (R u106 Z2181 106) 122),(R Z4294 u90 90),(R u65 Z415 65)⟩,⟨Z1098,(R u53 Z2755 53),(R (R Z5041 u79 79) u112 112),Z1098⟩,⟨(R (R Z1495 u89 89) u125 125),Z3211,(R Z5870 u124 124),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u117 Z1907 117),Z3882,(R Z7530 u64 64)⟩,⟨(R u68 Z587 68),(R u14 Z2363 14),Z4374,(R u68 Z587 68)⟩,⟨Z1130,(R u53 Z2819 53),(R Z5352 u90 90),Z1130⟩,⟨(R u32 Z1513 32),Z3339,(R Z6873 u64 64),(R u32 Z1513 32)⟩⟩,⟨⟨(R u68 Z171 68),Z1970,Z4122,(R Z7768 u64 64)⟩,⟨(R u14 Z672 14),(R Z2581 u58 58),(R Z4546 u126 126),(R u14 Z672 14)⟩,⟨(R Z1233 u96 96),Z2892,(R (R (R Z5492 u91 91) u112 112) u126 126),(R Z1233 u96 96)⟩,⟨(R u32 Z1559 32),Z3566,Z7084,(R u32 Z1559 32)⟩⟩,⟨⟨(R Z276 u78 78),Z2032,Z4206,(R Z276 u78 78)⟩,⟨Z938,(R (R Z2714 u114 114) u124 124),(R Z4726 u124 124),Z938⟩,⟨Z1398,(R u57 Z3011 57),Z5704,Z1398⟩,⟨(R u32 Z1611 32),Z3759,(R Z7419 u16 16),(R u32 Z1611 32)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1816,Z3861,(R (R Z7467 u16 16) u64 64)⟩,⟨Z512,(R u111 Z2220 111),(R Z4310 u90 90),Z512⟩,⟨Z1110,(R u53 Z2760 53),(R Z5108 u112 112),Z1110⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z3235 u47 47) u64 64),(R Z6669 u64 64),(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1924,Z3886,Z7578⟩,⟨(R u109 Z644 109),(R u111 (R u109 Z2438 109) 111),Z4418,(R u109 Z644 109)⟩,⟨Z1137,(R u117 Z2833 117),(R Z5369 u90 90),Z1137⟩,⟨(R u14 Z1517 14),Z3385,(R Z6936 u16 16),(R u14 Z1517 14)⟩⟩,⟨⟨(R u65 Z202 65),Z1975,Z4146,(R Z7826 u64 64)⟩,⟨Z722,Z2634,(R Z4658 u112 112),Z722⟩,⟨(R u57 Z1248 57),Z2900,(R (R Z5504 u91 91) u126 126),(R u57 Z1248 57)⟩,⟨(R u32 Z1563 32),Z3591,(R Z7172 u64 64),(R u32 Z1563 32)⟩⟩,⟨⟨Z302,Z2059,Z4234,Z302⟩,⟨(R u4 Z976 4),(R u53 Z2721 53),(R (R Z4935 u79 79) u126 126),(R u4 Z976 4)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),Z3072,Z5749,(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z3778,(R Z7430 u16 16),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u68 Z1851 68),Z3874,(R (R Z7485 u16 16) u64 64)⟩,⟨(R Z543 u91 91),Z2248,(R Z4334 u91 91),(R Z543 u91 91)⟩,⟨Z1122,(R u117 Z2782 117),Z5234,Z1122⟩,⟨(R u32 Z1504 32),(R (R Z3259 u123 123) u125 125),(R Z6783 u16 16),(R u32 Z1504 32)⟩⟩,⟨⟨(R u68 Z161 68),Z1948,(R Z4074 u79 79),Z7637⟩,⟨(R u14 Z658 14),(R (R u111 (R Z2452 u79 79) 111) u112 112),Z4498,(R u14 Z658 14)⟩,⟨Z1182,(R u117 Z2843 117),(R (R Z5412 u90 90) u124 124),Z1182⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z3462,Z6965,(R (R (R Z1547 u78 78) u90 90) u96 96)⟩⟩,⟨⟨(R u65 Z212 65),Z2000,Z4170,(R Z7845 u64 64)⟩,⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z2665 u113 113) u123 123),(R (R Z4686 u114 114) u126 126),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R Z1310 u58 58),Z2908,(R (R Z5570 u112 112) u126 126),(R Z1310 u58 58)⟩,⟨Z1571,Z3619,Z7217,Z1571⟩⟩,⟨⟨(R Z332 u79 79),(R Z2078 u112 112),Z4250,(R Z332 u79 79)⟩,⟨(R u53 Z1032 53),(R u117 Z2737 117),(R (R Z4972 u79 79) u112 112),(R u53 Z1032 53)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R Z3078 u58 58) u64 64),(R Z5812 u126 126),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R u65 Z1689 65),Z3792,(R Z7436 u16 16),(R u65 Z1689 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u106 Z1743 106),Z3828,(R Z7444 u16 16)⟩,⟨(R u68 Z366 68),(R u122 (R u106 Z2174 106) 122),(R Z4278 u90 90),(R u68 Z366 68)⟩,⟨(R u117 Z1067 117),(R u117 Z2751 117),(R (R Z5038 u79 79) u112 112),(R u117 Z1067 117)⟩,⟨Z1476,(R (R Z3180 u58 58) u64 64),(R (R (R Z5850 u112 112) u124 124) u126 126),Z1476⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u117 Z1900 117),Z3879,Z7502⟩,⟨(R u68 Z574 68),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R Z4358 u91 91) u124 124),(R u68 Z574 68)⟩,⟨Z1127,(R u53 Z2810 53),(R (R Z5323 u90 90) u91 91),Z1127⟩,⟨(R u14 Z1510 14),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),Z6800,(R u14 Z1510 14)⟩⟩,⟨⟨(R u68 Z168 68),Z1965,(R Z4106 u79 79),(R Z7726 u64 64)⟩,⟨(R u14 Z669 14),(R u57 (R u53 Z2512 53) 57),(R Z4530 u114 114),(R u14 Z669 14)⟩,⟨Z1205,(R Z2880 u64 64),(R Z5477 u91 91),Z1205⟩,⟨(R u32 Z1556 32),Z3531,(R Z7072 u16 16),(R u32 Z1556 32)⟩⟩,⟨⟨Z244,(R u111 Z2018 111),(R Z4190 u90 90),Z244⟩,⟨Z882,Z2680,(R Z4714 u126 126),Z882⟩,⟨Z1358,(R u57 Z3002 57),(R Z5678 u126 126),Z1358⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z3684,(R Z7303 u16 16),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1787,Z3858,(R (R Z7452 u16 16) u64 64)⟩,⟨(R u65 Z418 65),(R u106 (R Z2184 u105 105) 106),(R Z4298 u90 90),(R u65 Z418 65)⟩,⟨Z1101,(R u53 Z2756 53),(R (R Z5051 u79 79) u124 124),Z1101⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z3232 u47 47) u64 64),(R Z5871 u126 126),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u117 (R u109 Z1911 109) 117),Z3883,Z7540⟩,⟨(R u68 Z592 68),(R u14 Z2364 14),Z4406,(R u68 Z592 68)⟩,⟨Z1131,(R u53 Z2820 53),(R (R Z5356 u90 90) u112 112),Z1131⟩,⟨(R u32 (R u14 Z1514 14) 32),Z3341,(R Z6883 u64 64),(R u32 (R u14 Z1514 14) 32)⟩⟩,⟨⟨(R u68 Z172 68),Z1972,(R Z4126 u90 90),(R Z7807 u64 64)⟩,⟨Z716,(R Z2582 u58 58),(R Z4598 u114 114),Z716⟩,⟨(R u57 Z1239 57),Z2894,(R (R Z5495 u91 91) u114 114),(R u57 Z1239 57)⟩,⟨(R u32 Z1560 32),Z3568,Z7112,(R u32 Z1560 32)⟩⟩,⟨⟨(R Z279 u78 78),Z2033,Z4210,(R Z279 u78 78)⟩,⟨(R Z964 u91 91),(R (R Z2716 u114 114) u124 124),(R Z4730 u126 126),(R Z964 u91 91)⟩,⟨(R u32 Z1401 32),(R u57 Z3012 57),Z5721,(R u32 Z1401 32)⟩,⟨(R u32 Z1617 32),Z3762,(R Z7423 u16 16),(R u32 Z1617 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u4 Z1822 4),Z3866,(R (R Z7473 u16 16) u64 64)⟩,⟨Z514,(R u111 Z2233 111),(R Z4314 u91 91),Z514⟩,⟨Z1116,(R u53 Z2761 53),(R Z5113 u126 126),Z1116⟩,⟨Z1500,(R u111 Z3245 111),(R Z6733 u16 16),Z1500⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1931,(R Z4050 u79 79),Z7580⟩,⟨(R u109 Z645 109),(R u111 (R u109 Z2439 109) 111),Z4470,(R u109 Z645 109)⟩,⟨Z1177,(R u117 Z2834 117),(R (R Z5399 u90 90) u112 112),Z1177⟩,⟨Z1518,Z3422,(R Z6942 u16 16),Z1518⟩⟩,⟨⟨(R u65 Z206 65),Z1976,Z4154,(R Z7832 u64 64)⟩,⟨(R (R Z728 u16 16) u47 47),Z2635,(R (R Z4666 u112 112) u126 126),(R (R Z728 u16 16) u47 47)⟩,⟨Z1300,Z2901,(R Z5505 u91 91),Z1300⟩,⟨Z1565,Z3593,(R Z7198 u16 16),Z1565⟩⟩,⟨⟨(R Z328 u79 79),Z2060,Z4238,(R Z328 u79 79)⟩,⟨(R u68 Z1006 68),(R u53 Z2725 53),(R (R (R Z4937 u79 79) u90 90) u91 91),(R u68 Z1006 68)⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R Z3073 u58 58) u64 64),(R Z5798 u112 112),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z3780,(R (R Z7433 u16 16) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩⟩⟩,⟨⟨⟨Z35,(R u68 Z1853 68),Z3875,(R (R Z7488 u16 16) u64 64)⟩,⟨(R (R Z544 u79 79) u91 91),(R (R Z2293 u112 112) u124 124),(R (R Z4342 u91 91) u112 112),(R (R Z544 u79 79) u91 91)⟩,⟨Z1123,(R u117 Z2783 117),(R Z5251 u112 112),Z1123⟩,⟨Z1505,(R (R (R Z3311 u112 112) u124 124) u126 126),(R Z6789 u16 16),Z1505⟩⟩,⟨⟨(R u68 Z164 68),Z1954,(R Z4078 u79 79),(R Z7666 u64 64)⟩,⟨(R u14 Z659 14),Z2465,(R Z4502 u124 124),(R u14 Z659 14)⟩,⟨(R u32 Z1184 32),(R u117 Z2844 117),(R Z5414 u90 90),(R u32 Z1184 32)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z3465,Z6986,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩⟩,⟨⟨(R u65 Z213 65),(R u111 Z2008 111),Z4174,(R Z7848 u64 64)⟩,⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z2666,(R Z4690 u114 114),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R Z1311 u58 58),Z2909,(R Z5571 u112 112),(R Z1311 u58 58)⟩,⟨Z1572,Z3620,Z7238,Z1572⟩⟩,⟨⟨(R Z333 u79 79),Z2079,(R (R Z4254 u90 90) u91 91),(R Z333 u79 79)⟩,⟨(R u53 Z1038 53),(R u117 Z2740 117),(R (R Z4977 u79 79) u126 126),(R u53 Z1038 53)⟩,⟨Z1469,(R u57 (R u53 Z3110 53) 57),Z5813,Z1469⟩,⟨(R u65 Z1698 65),Z3801,(R Z7438 u16 16),(R u65 Z1698 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1761 u114 114),Z3829,(R Z7447 u16 16)⟩,⟨(R u68 Z372 68),(R u122 (R u106 Z2176 106) 122),(R (R Z4286 u90 90) u112 112),(R u68 Z372 68)⟩,⟨(R u117 Z1069 117),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R (R Z5039 u79 79) u112 112) u124 124),(R u117 Z1069 117)⟩,⟨Z1481,(R (R Z3181 u58 58) u64 64),(R (R Z5852 u112 112) u126 126),Z1481⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u117 Z1903 117),Z3880,(R Z7511 u64 64)⟩,⟨(R u68 Z580 68),Z2348,(R (R Z4362 u91 91) u126 126),(R u68 Z580 68)⟩,⟨Z1128,(R u53 Z2817 53),(R (R Z5333 u90 90) u112 112),Z1128⟩,⟨(R u32 Z1511 32),Z3331,Z6801,(R u32 Z1511 32)⟩⟩,⟨⟨(R u68 Z169 68),Z1966,(R (R Z4110 u79 79) u124 124),(R Z7729 u64 64)⟩,⟨(R u14 Z670 14),(R u57 (R u53 Z2518 53) 57),Z4538,(R u14 Z670 14)⟩,⟨Z1212,(R Z2881 u64 64),(R (R Z5490 u91 91) u112 112),Z1212⟩,⟨(R u32 Z1557 32),Z3534,(R Z7078 u16 16),(R u32 Z1557 32)⟩⟩,⟨⟨(R u14 Z248 14),(R u111 Z2023 111),(R Z4194 u91 91),(R u14 Z248 14)⟩,⟨(R (R Z914 u90 90) u114 114),Z2681,Z4718,(R (R Z914 u90 90) u114 114)⟩,⟨Z1363,(R u57 Z3003 57),(R Z5689 u112 112),Z1363⟩,⟨(R u32 Z1607 32),Z3756,(R (R Z7306 u16 16) u64 64),(R u32 Z1607 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1808,Z3859,(R Z7457 u16 16)⟩,⟨(R u65 Z424 65),Z2189,(R (R Z4302 u90 90) u124 124),(R u65 Z424 65)⟩,⟨Z1104,(R u53 Z2757 53),(R (R Z5081 u90 90) u112 112),Z1104⟩,⟨(R Z1497 u125 125),(R Z3233 u64 64),Z6077,(R Z1497 u125 125)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u117 (R u109 Z1914 109) 117),Z3884,(R Z7556 u64 64)⟩,⟨Z599,(R u14 Z2368 14),(R Z4410 u124 124),Z599⟩,⟨Z1132,(R u53 Z2821 53),(R Z5359 u90 90),Z1132⟩,⟨(R u32 Z1515 32),Z3351,Z6895,(R u32 Z1515 32)⟩⟩,⟨⟨(R u68 Z173 68),Z1973,(R Z4130 u91 91),(R Z7814 u64 64)⟩,⟨Z717,(R Z2585 u58 58),(R (R Z4650 u112 112) u114 114),Z717⟩,⟨(R u57 Z1242 57),Z2895,(R Z5499 u91 91),(R u57 Z1242 57)⟩,⟨(R u32 Z1561 32),Z3579,Z7146,(R u32 Z1561 32)⟩⟩,⟨⟨(R Z280 u78 78),Z2038,(R Z4226 u112 112),(R Z280 u78 78)⟩,⟨Z966,(R Z2717 u124 124),(R (R Z4914 u79 79) u112 112),Z966⟩,⟨(R u32 Z1407 32),(R u57 Z3013 57),(R Z5734 u112 112),(R u32 Z1407 32)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z3763,(R Z7424 u16 16),(R u32 (R Z1627 u16 16) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u4 Z1833 4),Z3868,(R (R Z7478 u16 16) u64 64)⟩,⟨Z517,(R (R Z2239 u105 105) u123 123),(R Z4322 u91 91),Z517⟩,⟨Z1117,(R u53 Z2762 53),(R (R Z5176 u112 112) u126 126),Z1117⟩,⟨(R u32 Z1501 32),(R u111 Z3247 111),Z6742,(R u32 Z1501 32)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z1937,(R (R Z4058 u79 79) u90 90),Z7586⟩,⟨(R (R Z646 u78 78) u79 79),(R u111 (R u109 Z2441 109) 111),(R Z4486 u112 112),(R (R Z646 u78 78) u79 79)⟩,⟨Z1179,(R u117 Z2835 117),(R (R (R Z5400 u90 90) u112 112) u124 124),Z1179⟩,⟨(R u14 Z1519 14),Z3425,(R (R Z6945 u16 16) u64 64),(R u14 Z1519 14)⟩⟩,⟨⟨(R u65 Z207 65),Z1984,(R Z4162 u112 112),(R Z7839 u64 64)⟩,⟨(R (R Z730 u16 16) u47 47),(R (R Z2660 u113 113) u123 123),(R Z4678 u114 114),(R (R Z730 u16 16) u47 47)⟩,⟨Z1302,Z2902,(R Z5552 u112 112),Z1302⟩,⟨Z1568,Z3614,(R (R Z7201 u16 16) u64 64),Z1568⟩⟩,⟨⟨(R Z329 u79 79),Z2062,(R Z4242 u124 124),(R Z329 u79 79)⟩,⟨Z1023,(R u53 Z2729 53),(R (R (R Z4949 u79 79) u90 90) u124 124),Z1023⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R Z3074 u58 58) u64 64),(R (R Z5800 u112 112) u126 126),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3784,(R Z7434 u16 16),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u68 Z1857 68),Z3876,Z7490⟩,⟨(R u4 Z548 4),(R u111 (R u109 Z2323 109) 111),(R (R Z4346 u91 91) u114 114),(R u4 Z548 4)⟩,⟨Z1124,(R u117 Z2789 117),(R Z5294 u112 112),Z1124⟩,⟨Z1507,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R (R Z6792 u16 16) u64 64),Z1507⟩⟩,⟨⟨(R u68 Z165 68),Z1959,(R Z4086 u79 79),Z7688⟩,⟨(R u14 Z660 14),(R (R Z2475 u47 47) u64 64),(R Z4506 u126 126),(R u14 Z660 14)⟩,⟨Z1186,(R u117 Z2847 117),(R (R Z5447 u91 91) u112 112),Z1186⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z3501,(R Z6991 u64 64),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩⟩,⟨⟨(R u65 Z214 65),(R u111 Z2011 111),(R Z4178 u124 124),(R Z7851 u64 64)⟩,⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z2667,(R Z4692 u114 114),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1346,(R u57 Z2922 57),(R Z5581 u124 124),Z1346⟩,⟨Z1594,Z3633,Z7248,Z1594⟩⟩,⟨⟨(R u4 Z340 4),(R Z2080 u112 112),(R Z4258 u90 90),(R u4 Z340 4)⟩,⟨(R u117 Z1053 117),(R u117 Z2741 117),(R (R Z4995 u79 79) u112 112),(R u117 Z1053 117)⟩,⟨Z1470,(R u57 (R u53 Z3116 53) 57),(R (R (R Z5840 u112 112) u114 114) u124 124),Z1470⟩,⟨(R (R Z1706 u105 105) u113 113),Z3806,(R Z7440 u16 16),(R (R Z1706 u105 105) u113 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1765,Z3830,(R Z7448 u16 16)⟩,⟨(R u68 Z373 68),(R u122 (R u106 Z2178 106) 122),(R (R Z4290 u90 90) u114 114),(R u68 Z373 68)⟩,⟨Z1076,(R u53 Z2754 53),(R (R (R Z5040 u79 79) u112 112) u126 126),Z1076⟩,⟨Z1487,(R Z3182 u64 64),(R (R Z5869 u124 124) u126 126),Z1487⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u117 (R u109 Z1905 109) 117),Z3881,Z7516⟩,⟨(R u68 Z586 68),Z2362,(R Z4366 u91 91),(R u68 Z586 68)⟩,⟨Z1129,(R u53 Z2818 53),(R (R Z5338 u90 90) u126 126),Z1129⟩,⟨(R u32 (R u14 Z1512 14) 32),Z3337,Z6858,(R u32 (R u14 Z1512 14) 32)⟩⟩,⟨⟨(R u68 Z170 68),Z1968,(R (R Z4114 u79 79) u126 126),(R Z7762 u64 64)⟩,⟨(R u14 Z671 14),Z2576,(R Z4542 u124 124),(R u14 Z671 14)⟩,⟨(R Z1229 u96 96),(R Z2883 u64 64),(R (R (R Z5491 u91 91) u112 112) u124 124),(R Z1229 u96 96)⟩,⟨(R u32 Z1558 32),Z3550,(R (R Z7081 u16 16) u64 64),(R u32 Z1558 32)⟩⟩,⟨⟨(R Z275 u78 78),Z2030,Z4198,(R Z275 u78 78)⟩,⟨Z935,(R (R Z2713 u114 114) u124 124),(R (R Z4722 u124 124) u126 126),Z935⟩,⟨(R u32 Z1395 32),(R u57 Z3010 57),(R Z5703 u126 126),(R u32 Z1395 32)⟩,⟨(R u32 Z1608 32),Z3758,(R Z7400 u16 16),(R u32 Z1608 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1813,Z3860,(R (R Z7460 u16 16) u64 64)⟩,⟨(R (R Z487 u78 78) u90 90),Z2198,(R (R Z4306 u90 90) u126 126),(R (R Z487 u78 78) u90 90)⟩,⟨Z1105,(R u53 Z2758 53),(R (R Z5086 u90 90) u126 126),Z1105⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z3234 u47 47) u64 64),Z6425,(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u117 (R u109 Z1917 109) 117),Z3885,(R Z7566 u64 64)⟩,⟨(R u14 Z602 14),(R u109 (R u106 Z2379 106) 109),(R Z4414 u126 126),(R u14 Z602 14)⟩,⟨Z1135,(R u53 Z2822 53),(R (R Z5366 u90 90) u112 112),Z1135⟩,⟨(R u32 (R u14 Z1516 14) 32),Z3357,(R Z6935 u16 16),(R u32 (R u14 Z1516 14) 32)⟩⟩,⟨⟨(R u68 Z174 68),Z1974,Z4142,(R Z7817 u64 64)⟩,⟨Z719,Z2623,(R (R Z4652 u112 112) u114 114),Z719⟩,⟨(R u57 Z1245 57),Z2898,(R (R Z5503 u91 91) u124 124),(R u57 Z1245 57)⟩,⟨(R u32 Z1562 32),Z3589,(R Z7169 u64 64),(R u32 Z1562 32)⟩⟩,⟨⟨Z301,Z2044,(R Z4230 u114 114),Z301⟩,⟨(R Z967 u91 91),(R (R Z2718 u114 114) u124 124),(R (R Z4930 u79 79) u112 112),(R Z967 u91 91)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R u57 Z3014 57),(R Z5748 u126 126),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R (R u32 Z1628 32) u64 64),Z3776,(R Z7425 u16 16),(R (R u32 Z1628 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u68 Z1848 68),Z3873,(R (R Z7482 u16 16) u64 64)⟩,⟨(R (R Z540 u79 79) u91 91),Z2242,(R Z4326 u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1118,(R u53 Z2763 53),(R Z5233 u126 126),Z1118⟩,⟨(R u32 (R u14 Z1503 14) 32),(R u111 Z3257 111),(R Z6764 u16 16),(R u32 (R u14 Z1503 14) 32)⟩⟩,⟨⟨(R u4 Z158 4),Z1942,(R (R Z4062 u79 79) u91 91),Z7588⟩,⟨(R u14 Z657 14),(R u111 Z2444 111),(R Z4490 u114 114),(R u14 Z657 14)⟩,⟨Z1181,(R u117 Z2836 117),(R (R (R Z5401 u90 90) u112 112) u126 126),Z1181⟩,⟨(R u14 Z1520 14),Z3427,Z6953,(R u14 Z1520 14)⟩⟩,⟨⟨(R u65 Z208 65),(R Z1998 u47 47),(R Z4166 u114 114),(R Z7842 u64 64)⟩,⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z2661 u113 113) u123 123),(R (R Z4682 u114 114) u124 124),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1305,Z2903,(R (R Z5566 u112 112) u114 114),Z1305⟩,⟨Z1569,Z3615,Z7204,Z1569⟩⟩,⟨⟨Z330,(R Z2077 u112 112),(R Z4246 u126 126),Z330⟩,⟨(R u53 Z1027 53),(R u53 Z2736 53),(R (R (R Z4963 u79 79) u91 91) u124 124),(R u53 Z1027 53)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z3075 u58 58) u64 64),(R Z5811 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u1 Z1663 1),Z3789,(R Z7435 u16 16),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u68 Z1864 68),Z3877,Z7495⟩,⟨(R u4 Z554 4),(R u111 (R u109 Z2325 109) 111),(R Z4350 u91 91),(R u4 Z554 4)⟩,⟨Z1125,(R u53 Z2808 53),(R (R Z5296 u112 112) u126 126),Z1125⟩,⟨(R u14 Z1508 14),(R (R (R Z3314 u96 96) u112 112) u126 126),Z6795,(R u14 Z1508 14)⟩⟩,⟨⟨(R u68 Z166 68),Z1962,(R (R Z4094 u79 79) u112 112),(R Z7696 u64 64)⟩,⟨(R u14 Z661 14),(R (R (R Z2477 u16 16) u47 47) u64 64),Z4510,(R u14 Z661 14)⟩,⟨(R u32 Z1191 32),(R u117 Z2848 117),(R Z5450 u91 91),(R u32 Z1191 32)⟩,⟨Z1553,Z3503,(R Z7053 u16 16),Z1553⟩⟩,⟨⟨(R u65 Z218 65),(R u111 Z2012 111),(R Z4182 u126 126),(R u65 Z218 65)⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z2668,(R Z4698 u124 124),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1347,(R u57 Z3000 57),(R Z5660 u124 124),Z1347⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z3644,(R Z7296 u16 16),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩⟩,⟨⟨(R u4 Z353 4),(R Z2081 u112 112),(R Z4266 u90 90),(R u4 Z353 4)⟩,⟨(R u117 Z1058 117),(R u117 Z2744 117),(R (R Z5000 u79 79) u126 126),(R u117 Z1058 117)⟩,⟨Z1471,(R u57 (R u53 Z3123 53) 57),(R (R Z5848 u112 112) u126 126),Z1471⟩,⟨Z1712,Z3823,(R Z7442 u16 16),Z1712⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11354 ok11354)
