import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s16970 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1022421579755667488) (lf 90117) (lf 90117)) (lf 91277957943850287122169870) (lf 12765696388194831515674) (lf 3342663)) (node (node (lf 11476885643) (lf 7010429357724455305228) (lf 11476885643) (lf 11476885643)) (lf 105015911276699) (lf 15101304993) (lf 15033860192)) (node (node (lf 1237015) (lf 8191291199919214952470) (lf 1237015) (lf 1237015)) (lf 5973352521) (lf 16980484301) (lf 138553498894432)) (node (node (lf 1315106069458231300) (lf 990910679236673616) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 8781587041621250719886) (lf 2072827) (lf 1022418279878557708))) (node (node (node (lf 1597587) (lf 1022413883576811558) (lf 1597587) (lf 1597587)) (lf 8781505959233624260750) (lf 138553499295962) (lf 3457383)) (node (node (lf 9961593105863934074886) (lf 990896381021896716) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228325425) (lf 9003074083391570215076) (lf 16913104972)) (node (node (lf 5972959257) (lf 7674638256163890004000) (lf 5972959257) (lf 5972959257)) (lf 13758980291) (lf 17114718415) (lf 1080977172749746254)) (node (lf 15503581351) (lf 123709085573321) (lf 1148555359906676926) (lf 1022425976594284558))) (node (node (node (lf 1237127) (lf 1022439173552586808) (lf 1237127) (lf 1237127)) (lf 1466531) (lf 123710025162959) (lf 1474695)) (node (node (lf 5436088337) (lf 7969669061156398088212) (lf 5436088337) (lf 5436088337)) (lf 55531042086981) (lf 15638257893) (lf 16913186902)) (node (node (lf 102264984453258) (lf 8191291205416773091360) (lf 102264984453258) (lf 102264984453258)) (lf 130306155323589) (lf 16175145169) (lf 8486466157483194499150)) (node (lf 11879653541) (lf 14698569875) (lf 3293449) (lf 124809334915092))) (node (node (node (lf 1646737) (lf 138003474939984) (lf 1646737) (lf 1646737)) (lf 12819308711) (lf 1585320401457250336) (lf 1523884)) (node (node (lf 10134659219) (lf 8191327227616722354196) (lf 10134659219) (lf 10134659219)) (lf 98531217821735768226848774) (lf 1958091) (lf 16913399920)) (node (node (lf 270353) (lf 990910677089189936) (lf 270353) (lf 270353)) (lf 52232238784527) (lf 2007221) (lf 8412724221582542372950)) (node (lf 97318390292621) (lf 972895731106496662) (lf 3211559) (lf 1022405086678351898)))) (node (node (node (node (lf 286739) (lf 1022435873407041568) (lf 286739) (lf 286739)) (lf 97318524477583) (lf 121510733439131) (lf 3178841)) (node (node (lf 9887797105876965343236) (lf 5903633720499123699724) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1126004372998013082) (lf 15101206689) (lf 17047126142)) (node (node (lf 118207768879251) (lf 7674566195271317061658) (lf 118207768879251) (lf 118207768879251)) (lf 14027399367) (lf 8523751535) (lf 125356809289828)) (node (node (lf 99517413531813) (lf 999920078051590232) (lf 99517413531813) (lf 99517413531813)) (lf 1712209) (lf 16980549853) (lf 1022435872064864268))) (node (node (node (lf 172037) (lf 1022439172344627238) (lf 172037) (lf 172037)) (lf 97318524526761) (lf 1826911) (lf 3457393)) (node (node (lf 7600842263877932630150) (lf 7674566188674247294990) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 466977) (lf 131407277777063) (lf 131955220676686)) (node (node (lf 12416393367) (lf 7674674284960909033504) (lf 12416393367) (lf 12416393367)) (lf 14698537163) (lf 62129454063665) (lf 1080987068354396256)) (node (lf 3288670247) (lf 8265082710607389065360) (lf 17114734817) (lf 1022439170734014478))) (node (node (node (lf 335889) (lf 1022431477776384068) (lf 335889) (lf 335889)) (lf 101716973740197) (lf 9371954918371161194702) (lf 131952938975239)) (node (node (lf 11879456911) (lf 990876590349172756) (lf 11879456911) (lf 11879456911)) (lf 125907840311491) (lf 16175145129) (lf 131956025983066)) (node (node (lf 981886983751221386) (lf 1044956070567280672) (lf 981886983751221386) (lf 981886983751221386)) (lf 130306155323533) (lf 8892402629997261095088) (lf 8855446074954330406990)) (node (lf 15637815465) (lf 52232775721031) (lf 3244303) (lf 1022408384944848918))) (node (node (node (lf 7379454317793767374980) (lf 138003475005528) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 104465954128038) (lf 123710025212065) (lf 16107536496)) (node (node (lf 10403111059) (lf 6789122477532624715798) (lf 10403111059) (lf 10403111059)) (lf 8486430125394151096454) (lf 2056395) (lf 963865989312331822)) (node (node (lf 123156108083344) (lf 990906279579484216) (lf 123156108083344) (lf 123156108083344)) (lf 131405666967751) (lf 8523800679) (lf 1144052858179534934)) (node (lf 130304007577741) (lf 53332287348821) (lf 3457327) (lf 1022424877887946778)))) (node (node (node (node (lf 1204357) (lf 1022408385884373028) (lf 1204357) (lf 1204357)) (lf 105015105904807) (lf 9224371956933029675210) (lf 3359067)) (node (node (lf 774698310208405636) (lf 7969687071156861091852) (lf 774698310208405636) (lf 774698310208405636)) (lf 8523341871) (lf 1892579) (lf 15436562534)) (node (node (lf 1677910037) (lf 990888685379911706) (lf 1677910037) (lf 1677910037)) (lf 14564270277) (lf 8523735119) (lf 138553498959968)) (node (lf 8412526037914533249156) (lf 62128917192781) (lf 14093884496544902529118) (lf 1022398488803180558))) (node (node (node (lf 1220741) (lf 1022425978875985968) (lf 1220741) (lf 1220741)) (lf 1080961229026328720) (lf 53332690001999) (lf 3219847)) (node (node (lf 1140973581) (lf 7674674275065304383502) (lf 1140973581) (lf 1140973581)) (lf 4765294659) (lf 1071984270166999206) (lf 14630469716)) (node (node (lf 14563877013) (lf 7674701306558673305632) (lf 14563877013) (lf 14563877013)) (lf 8043708269824413548682) (lf 13577312604388730732592) (lf 8412679180088710447180)) (node (lf 7046766629) (lf 8855446076609772716176) (lf 139654890127584) (lf 1022405086275698708))) (node (node (node (lf 1187975) (lf 1044959921273897028) (lf 1187975) (lf 1187975)) (lf 134702591025301) (lf 1144037465621446862) (lf 1008923973335646294)) (node (node (lf 14026940557) (lf 7674566191972782178324) (lf 14026940557) (lf 14026940557)) (lf 1026930679425286276) (lf 909387) (lf 126458870415456)) (node (node (lf 270363) (lf 990896382766727206) (lf 270363) (lf 270363)) (lf 8117504253868195217548) (lf 2056419) (lf 1008923970718318676)) (node (lf 12550774955) (lf 122610110881991) (lf 3227927) (lf 1022425977131155478))) (node (node (node (lf 1812062219) (lf 127558584336488) (lf 1812062219) (lf 1812062219)) (lf 104465551376534) (lf 15101321425) (lf 123156980039726)) (node (node (lf 14161240211) (lf 8191093041535610290198) (lf 14161240211) (lf 14161240211)) (lf 1646665) (lf 7584194661) (lf 123156845822036)) (node (node (lf 123156108083344) (lf 8191291221909447508030) (lf 123156108083344) (lf 123156108083344)) (lf 122609439695047) (lf 2007225) (lf 1022395190134030348)) (node (lf 1062946280693907596) (lf 15101272279) (lf 3375425) (lf 124809334964250)))) (node (node (node (node (lf 1204363) (lf 124809335046180) (lf 1204363) (lf 1204363)) (lf 131403384938639) (lf 123709890977997) (lf 3277151)) (node (node (lf 1171471) (lf 7674566187574735667212) (lf 1171471) (lf 1171471)) (lf 139650796044462) (lf 130307766132933) (lf 113263388508236)) (node (node (lf 2214797333) (lf 7674584212968361459744) (lf 2214797333) (lf 2214797333)) (lf 15638143177) (lf 16175194287) (lf 927853685907243084)) (node (lf 10847144904496058220550) (lf 101553901350691461298454544) (lf 115457101795695841518534718) (lf 1022407284896333838))) (node (node (node (lf 188423) (lf 138003474677808) (lf 188423) (lf 188423)) (lf 12550840499) (lf 69825364451415) (lf 3408255)) (node (node (lf 2214731789) (lf 990906276760911886) (lf 2214731789) (lf 2214731789)) (lf 14161600707) (lf 57731273498665) (lf 119861129461846)) (node (node (lf 7969822190145161576596) (lf 7674728328156437577760) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 114912724082829) (lf 16175194289) (lf 963883575726997582)) (node (lf 11342766245) (lf 14698602707) (lf 3178761) (lf 1022424877485293588))) (node (node (node (lf 1187973) (lf 138003474858054) (lf 1187973) (lf 1187973)) (lf 9002839869819446395028) (lf 53332690018337) (lf 1035953267681312868)) (node (node (lf 7674638256168252850316) (lf 990888684977258516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 56630687948871) (lf 1941707) (lf 126459138850916)) (node (node (lf 2214764557) (lf 8560118009296671146032) (lf 2214764557) (lf 2214764557)) (lf 8707854109071898083468) (lf 1728691) (lf 1026943867054456916)) (node (lf 11745452171) (lf 122609976631447) (lf 3195173) (lf 138003474464790))) (node (node (node (lf 13624254603) (lf 990869992742436876) (lf 13624254603) (lf 13624254603)) (lf 1515689) (lf 15101305049) (lf 13691682892)) (node (node (lf 83572884127876) (lf 8191183113528157863958) (lf 83572884127876) (lf 83572884127876)) (lf 7047028807) (lf 16175177901) (lf 1144031964640034902)) (node (node (lf 8338730055520019054755) (lf 8560226106682844512324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 131405532684431) (lf 15638143161) (lf 1022405085738827788)) (node (lf 34637904994343) (lf 1008925627905540248) (lf 3211591) (lf 1022407286104293408))))) (node (node (node (node (node (lf 155653) (lf 1022424878290599968) (lf 155653) (lf 155653)) (lf 105015240155307) (lf 122610379350227) (lf 3178833)) (node (node (lf 13624369291) (lf 7674512144379207122956) (lf 13624369291) (lf 13624369291)) (lf 105015911211163) (lf 15101272273) (lf 15436513382)) (node (node (lf 1252013892092182534) (lf 8560289131788860375062) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 7047094345) (lf 16980484269) (lf 1144037462198173792)) (node (node (lf 99517413499043) (lf 8191327260602071187536) (lf 99517413499043) (lf 99517413499043)) (lf 8781650092566125297806) (lf 2089211) (lf 1022424876948422668))) (node (node (node (lf 1597603) (lf 1022424878693253158) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 1135030266232520908) (lf 3211625)) (node (node (lf 113811198697611) (lf 5903624714399380570126) (lf 113811198697611) (lf 113811198697611)) (lf 4228325409) (lf 57731273252903) (lf 117661569302606)) (node (node (lf 5973155865) (lf 990888685782564896) (lf 5973155865) (lf 5973155865)) (lf 14698520779) (lf 17114718383) (lf 16912957524)) (node (lf 8486285992611741450374) (lf 123709085556937) (lf 2089213) (lf 1022431474152505358))) (node (node (node (lf 1368199) (lf 1022424880303865918) (lf 1368199) (lf 1368199)) (lf 1466515) (lf 140202833862863) (lf 15033491552)) (node (node (lf 5436219409) (lf 5903651739295679725588) (lf 5436219409) (lf 5436219409)) (lf 97926090784102505085681668) (lf 16175145191) (lf 139652339056726)) (node (node (lf 119857170497674) (lf 8560226086891635212320) (lf 119857170497674) (lf 119857170497674)) (lf 114912724033677) (lf 16175145137) (lf 9371909873022863589454)) (node (lf 12416524453) (lf 981902380672499858) (lf 3326217) (lf 1022439171136667668))) (node (node (node (lf 1384601) (lf 1022439175163199568) (lf 1384601) (lf 1384601)) (lf 12819308695) (lf 1585320401054597152) (lf 1409108)) (node (node (lf 10403094675) (lf 999920073488187412) (lf 10403094675) (lf 10403094675)) (lf 127007486173379) (lf 1958059) (lf 139654083887216)) (node (node (lf 6509830161) (lf 999920075367235632) (lf 6509830161) (lf 6509830161)) (lf 52232104501263) (lf 16980549861) (lf 9371954913417183887446)) (node (lf 95119232770189) (lf 999917878962077846) (lf 3260711) (lf 1022407285701640218)))) (node (node (node (node (lf 548883) (lf 124809335013408) (lf 548883) (lf 548883)) (lf 105015240155279) (lf 121510733373595) (lf 3227993)) (node (node (lf 112709673787531) (lf 8191029985643268849676) (lf 112709673787531) (lf 112709673787531)) (lf 1126002723126591642) (lf 8302034753247350751392) (lf 13691732044)) (node (node (lf 14429659287) (lf 7969714100451206758426) (lf 14429659287) (lf 14429659287)) (lf 14564270279) (lf 7584211023) (lf 16912957620)) (node (lf 125906229502117) (lf 53331750412365) (lf 16980484317) (lf 124809334849548))) (node (node (node (lf 303109) (lf 1044959919260631078) (lf 303109) (lf 303109)) (lf 132503030849709) (lf 53332690034775) (lf 3482023)) (node (node (lf 927837190414786694) (lf 990879888481452046) (lf 927837190414786694) (lf 927837190414786694)) (lf 401441) (lf 128108608413863) (lf 16913121358)) (node (node (lf 14563877015) (lf 990893083829141536) (lf 14563877015) (lf 14563877015)) (lf 13893197963) (lf 13577312605488510992432) (lf 138553499009120)) (node (lf 7046766631) (lf 8855378520966094717072) (lf 2072817) (lf 1044959917650018318))) (node (node (node (lf 598033) (lf 1022435875822960708) (lf 598033) (lf 598033)) (lf 99517816152213) (lf 1008928926708973774) (lf 125356405981191)) (node (node (lf 14026940559) (lf 6493974571253223391252) (lf 14026940559) (lf 14026940559)) (lf 125907840344261) (lf 8855486620552901755048) (lf 16913219674)) (node (node (lf 981886983751221386) (lf 990893084097576996) (lf 981886983751221386) (lf 981886983751221386)) (lf 121509793800333) (lf 2007267) (lf 9371954909019137376334)) (node (lf 15637881001) (lf 52232775720983) (lf 3260687) (lf 1022413882503069718))) (node (node (node (lf 1138699) (lf 1022439175700070488) (lf 1138699) (lf 1138699)) (lf 104465954128022) (lf 123710025179345) (lf 2064556)) (node (node (lf 12013723795) (lf 7674566193072293806102) (lf 12013723795) (lf 12013723795)) (lf 8486466154191170060422) (lf 2056363) (lf 12483723436)) (node (node (lf 15033704600) (lf 999920075904106552) (lf 15033704600) (lf 15033704600)) (lf 114912858267791) (lf 8523800663) (lf 9371954915616207143002)) (node (lf 130303739076749) (lf 103971162662587912732344344) (lf 3309873) (lf 1022425977399590938)))) (node (node (node (node (lf 1138823) (lf 1022413883442593828) (lf 1138823) (lf 1138823)) (lf 96218744414351) (lf 9224371956933029609626) (lf 3391835)) (node (node (lf 918813498284261508) (lf 990876589812301836) (lf 918813498284261508) (lf 918813498284261508)) (lf 12819325103) (lf 1859779) (lf 16107651184)) (node (node (lf 2214797335) (lf 990896381961420826) (lf 2214797335) (lf 2214797335)) (lf 15638012101) (lf 8523735087) (lf 1035953270701211748)) (node (lf 1368103) (lf 62128917192721) (lf 14093884496544902529086) (lf 1022399588314824718))) (node (node (node (lf 1351813) (lf 1022431476434206768) (lf 1351813) (lf 1351813)) (lf 1080961229026295952) (lf 69825498701911) (lf 3416479)) (node (node (lf 2214731791) (lf 990896381156114446) (lf 2214731791) (lf 2214731791)) (lf 13356277955) (lf 1071983720075411622) (lf 15033172052)) (node (node (lf 12416458905) (lf 7969849211738563002400) (lf 12416458905) (lf 12416458905)) (lf 1679437) (lf 16175194345) (lf 8486466156383682871372)) (node (lf 3825606697) (lf 1728595) (lf 3293443) (lf 1022407285298987028))) (node (node (node (lf 1253511) (lf 1022431477910601798) (lf 1253511) (lf 1253511)) (lf 828761849185206420) (lf 1144036915530088654) (lf 1026938371845161046)) (node (node (lf 11879587985) (lf 7969714097152671875092) (lf 11879587985) (lf 11879587985)) (lf 1026932878448541828) (lf 614443) (lf 131956428636256)) (node (node (lf 1812111373) (lf 990906278371524646) (lf 1812111373) (lf 1812111373)) (lf 8707800064226900869260) (lf 2056403) (lf 1026938369496236116)) (node (lf 11611234443) (lf 122610110881943) (lf 3277079) (lf 1022431474689376278))) (node (node (node (lf 9597722763) (lf 1044959923018727518) (lf 9597722763) (lf 9597722763)) (lf 1515577) (lf 123710025113761) (lf 131953073193006)) (node (node (lf 7748434236364146507923) (lf 8191102048734865047574) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4899528773) (lf 7584194637) (lf 981902378054402134)) (node (node (lf 2617548835) (lf 990910678028714046) (lf 2617548835) (lf 2617548835)) (lf 113813078204559) (lf 1908953) (lf 1022398488668962828)) (node (lf 1062944631225090188) (lf 14564384969) (lf 3195205) (lf 138003474497562)))) (node (node (node (node (lf 1335435) (lf 138003474579492) (lf 1335435) (lf 1335435)) (lf 8781505959783715651750) (lf 139103053766861) (lf 3318163)) (node (node (lf 9961448974183116652550) (lf 7969714092754625363980) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 516153) (lf 128108474179749) (lf 117661435084876)) (node (node (lf 3825410069) (lf 7674593220167616217120) (lf 3825410069) (lf 3825410069)) (lf 6107537483) (lf 17114718439) (lf 1008918479200059468)) (node (lf 10847144907794660253702) (lf 101553901350691461164236816) (lf 17114718431) (lf 1022408384407977998))) (node (node (node (lf 319495) (lf 1044959919931719728) (lf 319495) (lf 319495)) (lf 12148170915) (lf 69825364451407) (lf 3473791)) (node (node (lf 3288473613) (lf 8191327224318187470862) (lf 3288473613) (lf 3288473613)) (lf 14161633475) (lf 62129454243913) (lf 123159664394326)) (node (node (lf 1269787) (lf 990899680899006496) (lf 1269787) (lf 1269787)) (lf 112713566560397) (lf 132507057856721) (lf 8043744299713359953998)) (node (lf 11879653543) (lf 14430134467) (lf 3211529) (lf 1022425976996937748))) (node (node (node (lf 1253509) (lf 1022439174492110918) (lf 1253509) (lf 1253509)) (lf 1098977826827436180) (lf 53332689952801) (lf 1080989262411497479)) (node (node (lf 1204243) (lf 990896381558767636) (lf 1204243) (lf 1204243)) (lf 98530627489893313900199942) (lf 1941675) (lf 16913301604)) (node (node (lf 270357) (lf 990896383437815856) (lf 270357) (lf 270357)) (lf 1695823) (lf 1126034062429536434) (lf 8265123247394833252438)) (node (lf 12550758563) (lf 122609976533143) (lf 3227941) (lf 1022439171270885398))) (node (node (node (lf 10403045515) (lf 5682263784414951669772) (lf 10403045515) (lf 10403045515)) (lf 1515673) (lf 123709890961569) (lf 13825900622)) (node (node (lf 810731505810817156) (lf 8191210135125922136086) (lf 810731505810817156) (lf 810731505810817156)) (lf 5436416069) (lf 16980484325) (lf 1008926174841929818)) (node (node (lf 1315073083908046852) (lf 8560262135479863541828) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 131406606491791) (lf 134155989614776) (lf 1022407284762116108)) (node (lf 26941189316623) (lf 1794139) (lf 3227975) (lf 1022408385615937568))))) (node (node (node (node (node (lf 548869) (lf 1022425977802244128) (lf 548869) (lf 548869)) (lf 97318524510351) (lf 122610379350171) (lf 3244369)) (node (node (lf 7453250302387237781643) (lf 990873291277369356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1126004372998078634) (lf 123709622460577) (lf 16107602032)) (node (node (lf 10256777027746147745798) (lf 6493974574551758274586) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 7047159881) (lf 15906480301) (lf 1135020367472607278)) (node (node (lf 125905692565667) (lf 999920077514719312) (lf 125905692565667) (lf 125905692565667)) (lf 8781650092566125265038) (lf 2056411) (lf 1022425976460066828))) (node (node (node (lf 7158066364012550996100) (lf 1022425978204897318) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7583703087) (lf 138553297944780) (lf 3285391)) (node (node (lf 783705509597364358) (lf 8191029986742780477454) (lf 783705509597364358) (lf 783705509597364358)) (lf 4228259873) (lf 108203214782563847118798918) (lf 119860592590926)) (node (node (lf 10268893333) (lf 8191147090228696973344) (lf 10268893333) (lf 10268893333)) (lf 13758980235) (lf 16040714415) (lf 138552827920470)) (node (lf 1384489) (lf 123709085556881) (lf 2089201) (lf 1022435872199081998))) (node (node (node (lf 1630343) (lf 1022431477373730878) (lf 1630343) (lf 1630343)) (lf 12550824099) (lf 122610245099727) (lf 112161729380359)) (node (node (lf 9731956877) (lf 7010456383720266088468) (lf 9731956877) (lf 9731956877)) (lf 97926681079912863791333380) (lf 15638241481) (lf 123159932829786)) (node (node (lf 119859250946194) (lf 990910676015448096) (lf 119859250946194) (lf 119859250946194)) (lf 130306960662733) (lf 132506789224625) (lf 8265123242996786741326)) (node (lf 15637749925) (lf 48933972254741) (lf 3244301) (lf 1044959918052671508))) (node (node (node (lf 1646745) (lf 1044959922079203408) (lf 1646745) (lf 1646745)) (lf 12416508055) (lf 123710025212113) (lf 15033794656)) (node (node (lf 12013707411) (lf 1044956069761974292) (lf 12013707411) (lf 12013707411)) (lf 127008023109831) (lf 1859787) (lf 17047715966)) (node (node (lf 794657) (lf 7674701319752812838968) (lf 794657) (lf 794657)) (lf 122609573945547) (lf 16980549813) (lf 8486529212276024311894)) (node (lf 97318390243469) (lf 999917328870719638) (lf 3309863) (lf 1022408385213284378)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1022439171941974048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 131404458762415) (lf 122610245066907) (lf 3277145)) (node (node (lf 112711552835723) (lf 5903651734897633214476) (lf 112711552835723) (lf 112711552835723)) (lf 9224227823600260169882) (lf 843875) (lf 13825949774)) (node (node (lf 14429642899) (lf 990879889286758426) (lf 14429642899) (lf 14429642899)) (lf 15638012103) (lf 7584210991) (lf 1080977172347093070)) (node (lf 6641602578041397330052) (lf 62127843434573) (lf 1139548161054703836) (lf 1022439170599796748))) (node (node (node (lf 565253) (lf 1022418282294476848) (lf 565253) (lf 565253)) (lf 132503030833297) (lf 53332690034767) (lf 3252619)) (node (node (lf 927837190347636870) (lf 990883187016384526) (lf 927837190347636870) (lf 927837190347636870)) (lf 3825606689) (lf 131407143297191) (lf 139651802185806)) (node (node (lf 10805780629) (lf 8191183119025716002848) (lf 10805780629) (lf 10805780629)) (lf 14698504387) (lf 13577312605488510795824) (lf 139654889685118)) (node (lf 3288670245) (lf 8855446076609906966672) (lf 2072801) (lf 1022399588717477908))) (node (node (node (lf 335897) (lf 124809335308356) (lf 335897) (lf 335897)) (lf 101716973625493) (lf 1144037465621479638) (lf 1080976068271767559)) (node (node (lf 10805715085) (lf 6789122476433113088020) (lf 10805715085) (lf 10805715085)) (lf 918844288368394372) (lf 909421) (lf 139652607492186)) (node (node (lf 2214813717) (lf 990906278237306916) (lf 2214813717) (lf 2214813717)) (lf 130306960629901) (lf 2007251) (lf 8486529207877977800782)) (node (lf 11745468587) (lf 48934106488855) (lf 3162391) (lf 1022418280549646358))) (node (node (node (lf 1006739467) (lf 1044959922616074328) (lf 1006739467) (lf 1006739467)) (lf 101167016493206) (lf 15101321433) (lf 17047060606)) (node (node (lf 14161207443) (lf 7969714098252183502870) (lf 14161207443) (lf 14161207443)) (lf 8486466157489772093574) (lf 1663147) (lf 131953476337776)) (node (node (lf 15033704592) (lf 7969930293024530235454) (lf 15033704592) (lf 15033704592)) (lf 131406606508239) (lf 2007273) (lf 1144052858447970394)) (node (lf 1062946280693907620) (lf 12691792317210438467608) (lf 3277113) (lf 1022431474957811738)))) (node (node (node (node (lf 1204359) (lf 1022424878559035428) (lf 1204359) (lf 1204359)) (lf 105015105872015) (lf 9224362949183415074970) (lf 3473755)) (node (node (lf 918828891447050372) (lf 6493974566855176880140) (lf 918828891447050372) (lf 918828891447050372)) (lf 17114325179) (lf 1859747) (lf 2064570)) (node (node (lf 3825410071) (lf 990906277566218266) (lf 3825410071) (lf 3825410071)) (lf 14564335817) (lf 16175194343) (lf 1080989266974998628)) (node (lf 10846892702916925472774) (lf 101553310987325458780586000) (lf 14093884496544902398014) (lf 1022401787338113038))) (node (node (node (lf 1613957) (lf 1022435874480783408) (lf 1613957) (lf 1613957)) (lf 1080961228892078224) (lf 69825498701903) (lf 3359103)) (node (node (lf 3288473615) (lf 7969885230639977381902) (lf 3288473615) (lf 3288473615)) (lf 14161584323) (lf 1908841) (lf 16107044948)) (node (node (lf 14563942553) (lf 990896382364074016) (lf 14563942553) (lf 14563942553)) (lf 44535388872717) (lf 132507192074449) (lf 8855401037858544992332)) (node (lf 7046832169) (lf 6107603027) (lf 3416479) (lf 1022413882368851988))) (node (node (node (lf 1384583) (lf 1022435875957178438) (lf 1384583) (lf 1384583)) (lf 1098979476296319140) (lf 1843297) (lf 1035945570965700694)) (node (node (lf 14027071633) (lf 990879888884105236) (lf 14027071633) (lf 14027071633)) (lf 1026932878649892996) (lf 1958125) (lf 16913268832)) (node (node (lf 221205) (lf 7674674293757002055728) (lf 221205) (lf 221205)) (lf 8707854109071898132620) (lf 1859795) (lf 1035945568885194836)) (node (lf 11745452195) (lf 119311441649815) (lf 3326231) (lf 1022435872735952918))) (node (node (node (lf 10403029131) (lf 5903597691702104670220) (lf 10403029131) (lf 10403029131)) (lf 171527639466008) (lf 15101321377) (lf 16912859182)) (node (node (lf 1220629) (lf 8191147084731138834454) (lf 1220629) (lf 1220629)) (lf 5436416071) (lf 16175177957) (lf 1008923975818674262)) (node (node (lf 11208532131) (lf 8191327250706466537534) (lf 11208532131) (lf 11208532131)) (lf 122609439694991) (lf 1908921) (lf 1022399588180606988)) (node (lf 1062946280693858444) (lf 14564384921) (lf 3293509) (lf 1022439171539320858)))) (node (node (node (node (lf 1597579) (lf 1022439172210409508) (lf 1597579) (lf 1597579)) (lf 8781442908838841073806) (lf 1135030266232520908) (lf 3375457)) (node (node (lf 9961593089371192508422) (lf 990879888347234316) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 516145) (lf 9003074085041039229124) (lf 123158993305676)) (node (node (lf 5972893717) (lf 6789194540624220913696) (lf 5972893717) (lf 5972893717)) (lf 6107553867) (lf 16040911055) (lf 1080976073238118476)) (node (lf 11745419427) (lf 123709085573325) (lf 17114718399) (lf 1022413881966198798))) (node (node (node (lf 581639) (lf 1022421581366280248) (lf 581639) (lf 581639)) (lf 12148170899) (lf 69825364418639) (lf 3506559)) (node (node (lf 5435957261) (lf 5903633724897170210836) (lf 5435957261) (lf 5435957261)) (lf 1613893) (lf 62129454227529) (lf 125358687682646)) (node (node (lf 120409073868947) (lf 7674737335355692335136) (lf 120409073868947) (lf 120409073868947)) (lf 121509793849485) (lf 16175177937) (lf 8265105228598277226574)) (node (lf 12416524455) (lf 14430134419) (lf 3227913) (lf 1022431474555158548))) (node (node (node (lf 1253521) (lf 1022435876628267088) (lf 1253521) (lf 1253521)) (lf 1098979476296204436) (lf 53332287299617) (lf 11678351406)) (node (node (lf 1543675923) (lf 990906277163565076) (lf 1543675923) (lf 1543675923)) (lf 98531217785703672605851654) (lf 1958115) (lf 131956831289446)) (node (node (lf 270349) (lf 8560145030894435418160) (lf 270349) (lf 270349)) (lf 52232238784583) (lf 2072821) (lf 1135026967226826838)) (node (lf 12550758539) (lf 999917878962176198) (lf 3309861) (lf 1130525562327777302))) (node (node (node (lf 11476787339) (lf 5903624713299868942348) (lf 11476787339) (lf 11476787339)) (lf 12416622761) (lf 15101305041) (lf 14362771542)) (node (node (lf 98966046916740) (lf 8191237156723686408214) (lf 98966046916740) (lf 98966046916740)) (lf 5973286981) (lf 15906676941) (lf 1144034163663290458)) (node (node (lf 10773348921001831055364) (lf 990906280519008326) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8781650092566125297862) (lf 1040507) (lf 1022408384273760268)) (node (lf 34637904994319) (lf 12765696389844703002698) (lf 3260743) (lf 1022413883174158368))))) (node (node (node (node (node (lf 155659) (lf 1022431475360464928) (lf 155659) (lf 155659)) (lf 105015240155303) (lf 121510733439179) (lf 3342673)) (node (node (lf 5167521805) (lf 8191020978444014092300) (lf 5167521805) (lf 5167521805)) (lf 1126004372998078618) (lf 15101272225) (lf 2064564)) (node (node (lf 1252047977019793414) (lf 7010483408616565243930) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 13490512069) (lf 7584211047) (lf 1135024765519183918)) (node (node (lf 125906229436579) (lf 1044956073788506192) (lf 125906229436579) (lf 125906229436579)) (lf 8781650092016033906830) (lf 2056379) (lf 1022431474018287628))) (node (node (node (lf 106501) (lf 124809335062566) (lf 106501) (lf 106501)) (lf 11216124826914795094032) (lf 138553499295948) (lf 3375473)) (node (node (lf 927820697673220230) (lf 5903651735997144842254) (lf 927820697673220230) (lf 927820697673220230)) (lf 466993) (lf 131407277777095) (lf 123159127523406)) (node (node (lf 10805780631) (lf 8560081971703559094304) (lf 10805780631) (lf 10805780631)) (lf 13893198019) (lf 1974385) (lf 138553096355930)) (node (lf 2751782949) (lf 8855446076609906966728) (lf 2089185) (lf 124809334865934))) (node (node (node (lf 204817) (lf 1022425980218163268) (lf 204817) (lf 204817)) (lf 12550824083) (lf 140202699612367) (lf 125355869110279)) (node (node (lf 10805715087) (lf 7674539170375017906196) (lf 10805715087) (lf 10805715087)) (lf 97926681115941660810297348) (lf 16175145161) (lf 125358956118106)) (node (node (lf 119859250946186) (lf 999920074293493792) (lf 119859250946186) (lf 119859250946186)) (lf 121510062301325) (lf 16174948529) (lf 9371927887421373104206)) (node (lf 12416589993) (lf 1761367) (lf 3162383) (lf 1022405086409916438))) (node (node (node (lf 1646761) (lf 124809335472216) (lf 1646761) (lf 1646761)) (lf 12819259559) (lf 15101321437) (lf 15436447846)) (node (node (lf 14161191059) (lf 5903651740395191353366) (lf 14161191059) (lf 14161191059)) (lf 7896134315035445444742) (lf 1859755) (lf 98967724851246)) (node (node (lf 10805772432) (lf 8560145035292481929272) (lf 10805772432) (lf 10805772432)) (lf 122609573945543) (lf 16443547829) (lf 1135033564296691798)) (node (lf 130304007577765) (lf 1777753) (lf 3326247) (lf 1022413882771505178)))) (node (node (node (node (lf 1138821) (lf 1044959918857977888) (lf 1138821) (lf 1138821)) (lf 131403519221903) (lf 122610245001371) (lf 3342681)) (node (node (lf 112711552868493) (lf 6493947545257412608012) (lf 112711552868493) (lf 112711552868493)) (lf 1564735) (lf 1876195) (lf 15033909344)) (node (node (lf 963853893275631750) (lf 8191075029336124031002) (lf 963853893275631750) (lf 963853893275631750)) (lf 14027399365) (lf 8523735143) (lf 1026943872423198816)) (node (lf 8412490009117514285188) (lf 62128917192783) (lf 2089087) (lf 1044959917515800588))) (node (node (node (lf 1155205) (lf 1022424879364341808) (lf 1155205) (lf 1155205)) (lf 1080961229026328744) (lf 69825498701915) (lf 3187075)) (node (node (lf 1187857) (lf 990888684574605326) (lf 1187857) (lf 1187857)) (lf 1441185969377509408) (lf 1071984270166999238) (lf 14362001492)) (node (node (lf 12416393365) (lf 8560118000500578123808) (lf 12416393365) (lf 12416393365)) (lf 14698504331) (lf 13577312605488242360368) (lf 981896874993287244)) (node (lf 3825541157) (lf 8855446076609906933904) (lf 1974497) (lf 1022401787740766228))) (node (node (node (lf 79791760605869320014184452) (lf 1022439174357893188) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 134702591025317) (lf 1144037465621479630) (lf 963883579015348302)) (node (node (lf 11879456909) (lf 7010483405318030360596) (lf 11879456909) (lf 11879456909)) (lf 8412634141899923931268) (lf 893003) (lf 125359358771296)) (node (node (lf 2214813709) (lf 990888686185218086) (lf 2214813709) (lf 2214813709)) (lf 8707854109071898132676) (lf 2007219) (lf 1135033563759820878)) (node (lf 11611234467) (lf 52232641372183) (lf 3211543) (lf 1022424877619511318))) (node (node (node (lf 1812045835) (lf 124809469722718) (lf 1812045835) (lf 1812045835)) (lf 104465954029718) (lf 123710025179297) (lf 12483674158)) (node (node (lf 12013756563) (lf 8191075027137100775446) (lf 12013756563) (lf 12013756563)) (lf 8486466157489704943750) (lf 9224444023323630321834) (lf 1008918478260535372)) (node (node (lf 123156108083344) (lf 990906279982137406) (lf 123156108083344) (lf 123156108083344)) (lf 122609573945487) (lf 2007257) (lf 1135033564967780448)) (node (lf 8707655931444491223180) (lf 12691792317210304249880) (lf 3350935) (lf 1022435873004388378)))) (node (node (node (node (lf 1335431) (lf 1022425978070679588) (lf 1335431) (lf 1335431)) (lf 131404458746023) (lf 9224371956382669815962) (lf 3490139)) (node (node (lf 918828891648401540) (lf 7010483400919983849484) (lf 918828891648401540) (lf 918828891648401540)) (lf 17114325167) (lf 57731139018789) (lf 17047175294)) (node (node (lf 5972893719) (lf 1044956070164627482) (lf 5972893719) (lf 5972893719)) (lf 15638077641) (lf 16175194319) (lf 1144039661758300260)) (node (lf 88859811084653856798556166) (lf 101553901283135817486237712) (lf 14093884496544365527102) (lf 1022405085873045518))) (node (node (node (lf 122887) (lf 124809335144496) (lf 122887) (lf 122887)) (lf 1482931) (lf 52232909938767) (lf 3383707)) (node (node (lf 5435957263) (lf 990900779202691086) (lf 5435957263) (lf 5435957263)) (lf 13624729795) (lf 62129454243941) (lf 2064468)) (node (node (lf 14564139161) (lf 8191210140623480274976) (lf 14564139161) (lf 14564139161)) (lf 121510062301387) (lf 16175194321) (lf 9371909871923351961676)) (node (lf 7046897705) (lf 6107619411) (lf 3514795) (lf 1022418280415428628))) (node (node (node (lf 1646727) (lf 124809335324742) (lf 1646727) (lf 1646727)) (lf 1098979476296319124) (lf 53332690018385) (lf 1035953267547095140)) (node (node (lf 14027202705) (lf 8191075026037589147668) (lf 14027202705) (lf 14027202705)) (lf 1630279) (lf 1941731) (lf 139653010145376)) (node (node (lf 221197) (lf 990893084902883376) (lf 221197) (lf 221197)) (lf 8707854107422429315212) (lf 1859763) (lf 1080981565829988436)) (node (lf 12550791339) (lf 122609976631495) (lf 3178789) (lf 124809334931478))) (node (node (node (lf 11476770955) (lf 7674485122781442850828) (lf 11476770955) (lf 11476770955)) (lf 1515701) (lf 123709890961617) (lf 1523892)) (node (node (lf 810731505810817156) (lf 7674674279463350894614) (lf 810731505810817156) (lf 810731505810817156)) (lf 5973286983) (lf 16175177933) (lf 1080981569856733270)) (node (node (lf 12013838499) (lf 999920076306759742) (lf 12013838499) (lf 12013838499)) (lf 122609439662223) (lf 1777849) (lf 1022401787203895308)) (node (lf 1433647) (lf 15101272217) (lf 3162439) (lf 1044959918455324698)))) (node (node (node (node (lf 1335443) (lf 1044959919126413348) (lf 1335443) (lf 1335443)) (lf 8781505959783715651726) (lf 123160135155916) (lf 3473761)) (node (node (lf 81605370723237347941498886) (lf 8191075021639542636556) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 516129) (lf 9003074085041039229092) (lf 131955086458956)) (node (node (lf 3825475609) (lf 7010555469509138186272) (lf 3825475609) (lf 3825475609)) (lf 13893214411) (lf 16040911023) (lf 1008919578711687246)) (node (lf 15503515811) (lf 132505178595533) (lf 17114587327) (lf 1022424877082640398))) (node (node (node (lf 1171591) (lf 1022424879901212728) (lf 1171591) (lf 1171591)) (lf 1532083) (lf 12913153249393756520526) (lf 1474693)) (node (node (lf 3288604689) (lf 6789077440436839301140) (lf 3288604689) (lf 3288604689)) (lf 55531042021443) (lf 13282128667113555558440) (lf 131955757547606)) (node (node (lf 120409073868939) (lf 990906277968871456) (lf 120409073868939) (lf 120409073868939)) (lf 121510062301381) (lf 16175177905) (lf 8412679181188222074958)) (node (lf 15637749927) (lf 14698569923) (lf 3260681) (lf 1022435872601735188))) (node (node (node (lf 1384593) (lf 124809335406672) (lf 1384593) (lf 1384593)) (lf 12416606359) (lf 1585320401457315872) (lf 1474732)) (node (node (lf 1812127763) (lf 8191291198819703324692) (lf 1812127763) (lf 1812127763)) (lf 98531217821732469624815622) (lf 2056431) (lf 16913317990)) (node (node (lf 172045) (lf 990906279042613296) (lf 172045) (lf 172045)) (lf 44535523106831) (lf 2007269) (lf 9371927891819419615318)) (node (lf 97318390292645) (lf 999917878962176150) (lf 3162407) (lf 1044959918186889238))) (node (node (node (lf 13624270987) (lf 6493920523659648335884) (lf 13624270987) (lf 13624270987)) (lf 12416622745) (lf 123709890896033) (lf 14631207002)) (node (node (lf 98966248267908) (lf 8191246163922941165590) (lf 98966248267908) (lf 98966248267908)) (lf 7047028805) (lf 15906676909) (lf 1080987067414872160)) (node (node (lf 10773348921001831055364) (lf 8191327255104513048646) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8191291231262545068174) (lf 1007707) (lf 1022413881831981068)) (node (lf 34637770711055) (lf 12765696389844703002650) (lf 3293511) (lf 1022418281220735008))))))
set_option maxRecDepth 524288 in
private def p16970 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd962c38992866f0cdc1b244a580721d0a246c48d0949081e02182068afb15f4518457f8afe286a0bfc02b02fd05ee015817a858b00b416242c3805a0b0a163c02d058d02260138088820b00e408241078072041a081c0390205026e01b809a813f00dc04f409d806e0272050c0370141065e01d8196833300ec0cc4195807606520c0c02b0301066e01d819a85bb00f416e42df807a0b7a16dc03d05b50b8601e82e08b2b15f42ca45e38c4a178a2e5c6250b9517f631285fc8ba318b42e845fb8c5a17ea300c62b0c5117be2f7860e8be717bc30345eb8bde18022f2c61b0bd5177e30d85e48bbb186c2ee45c38c6217ca2e0c62f0bbd013e2e1804e8b77170402745b98b76013a2d9c5b9009d00362d9800c93ff15f44ff45998afa16621fec57f07f90ffe2bf83fe880315fc2004a13807e284a4eec39f1471275e02289dc939f161c4eb41b98372273a4e2c031138903de01880f68347010c0d142eb808a0baa177c04505dd0ba602282e885cf011417342ed808a0bb22d0c5830b41063e019818e88271614209428d8b0e0a3220bc585082d10462c28410882b161420a49a38836268a04ac02f0129024e017809282f312540bc40fd806203f207cc03101f102a601f80a8815b00fc05644b3892212ca087c041021d02ae01f80aa814b00fc05240a7807e029a04bc02f012d03ee01880fa81ff00c407f449f891e127a258c491096112be24884ae831b00cc0c6419180660642167c035059d0b3601a82cc85a700d416942d1806a0b4216ac03505a90a162c38284850f161c14342898b0e0a22145c5870515128624784a08b1b16042c640178066005a508c5851421185e0218616948b029403e8a4380fe13ba473c40502890ae617584930572156a444c889117a054c4734a4189ce07740ed855b147f0eec1de802486cb0d9423283a8943b075c149821e8eb712440d0875a914f145c24884c314391d9e24a84e7032207ba13dc5690ad61d9a13cc27b04f1042e08588a6945f00741958a2e9143228446d8159126928f609a8170947705340ac88929473145c51bc31f0705229e1fa83e284f309e4034401780aa005c0c848a3914e21d40a988a2946b004c00a81429467059436a4763863a265231fc7630c7d1d6e261875a94630edc21c83fe944f10e42c847638ac200c4019823704ee09623afc1a710551d6e28a84b08b8f00dc31785c70139129628784a48b7b18b42de804e87330e64513804e84bb09741364207840e068a3a5c6090b9b18bc2e6464f86be0f34327474381ba041221bc437085610b42178742886f1d6c3a584370ec51d6e21c843b0e791d163a2843d0eb51d1e3af84310e8d1cee21984350e7528be17583868c170104021827087df0fbc2e4862d0c1528b631785c682fb013c0be85d90b7528ae23f81708b7f0fbc02785bf0c19289e51385bc9453182c513c62d0c09289611680688bb718b42ed4a23819601a209bc13700d1051e2c28587028b051c00c8144944309c413480e90252043a308c585082613842d045b588c216d43084a1f81ae01a2310c62b0c41287617284ae94370edc21583fc9433035c1d880670469285e4f484ee942b15a42878590843b068410e4a138192029a508c4e50aaa1052507c4b70a5528362c389910516264c122824713e9282e2df804e9323161c27681db03ba26424f8c5870ab2091412389f1082d28261df8024940f0e342964a05864213ba31bc6370c2126a62c3813f065e26a450145978afa165a501c58703ba04fc1454a0180c201940b4416d85ca05b24ffc5110b2d265e28b89c88463161c4cb422f8462017c11749fd8b0e0a542d049fb8a2e13ba4fcc32b064e00922c9c57d0ad2143c2c949f78922147417284b28c670c7c4f24617892212540d145b78b6e185a309c6330c2527d619789f093e7020c09e89f1865a0092190c325064200924f7c591075b0eb430949ed81060aec078802493d7081c11949e98926125401249e78c6a189a4f2c5051391278e2be859293c3033c11945918afa16422f4c62b0bd116fe31285be93bf090c2ad80ed04d5277615982e884bb00cc0dc81750321094e129854f04b9276e069817093b3039c072855a93af08e414249d5846e09aa4e9c0310ac203fa4e8c031025e01a2256c491095a13ba4e7c175031d27362b082569397010c0e681cf034526360dd81b903d90dc61b8898d05da0bac1b382b3069d26361838309069d0dc61b8898c9393161c0e884ee938f147418f84ee81ef038c07b49c581c604bc07b49c3839a141419184ee938304cc0b349bf86120d9c1d749bd8a820ec24ddc045061a01a24dcc4910b06156a4dbc091012614140f64091805e02422ecc6310bb126d6099816e8bef18bc2fb49b3874601a24d8c1d103e607b41458075019e024a4d7c31700d126b602e83f8935714941c345b58c6e18721d6c5b50c710e9e1d38061075926a62ac8416931f263c20b49a78472096a24ec48f093926962c283230829268e2c08501064616342a68414934308fc2ad499f8c6a18724cec585077211141948410933716141dc84450652105a4ccc587047e0a124cbc23f03ae0a124cac57f076a0ff22f8c5f10c6b18dc31a4993882a15641454991882a263e1df83c1004905b6248851f034212ca0b5c16b00ba05b24c6c2b705dd262e02e80630469) (ReplayFast.packedGroup 6 0x2d9e5b3885105f621923afcb6b0ebe207a5bfc12102321efa54bc0c5152d2df6019802f03e52dde2738557091e12542a581f103da2c3c5bb482d85520aac4164aa9891e12545544b7b81f2095a5a5c0f901c62d2a5bcc0c3016a1e8a5b9cb7304ad2dde12b819096e709ac566c1251599276e5b9812d13b607c25bac12d02e117b60938aac84eb282c2f6827496e7120409680cd02e12dc63ff82a70ff92dbe1a3809296db123c2498b5c96d706c40d5881096d300b4015881496cf0c0c17f884896a3056c5a84b65825e2aea5b1c0b901821e1a5b0c133090205c406980cd03e12d7e00c80f896bb0d2c1694b5b90562d5a5acc20b046520ae0ad882a96af1ec45aac15f0ef12ca6009805101251ce62aa83dd09ba13941be87b1100e20144048b290e7220325a9c24d16712d460a887ae969f01cc0544b4d8ef22d2e0ab87e0905705743b94821904220ec0d4882a904306d40d58820964b0c2c592486b90d620244068457100d21ae435885d08b2218a435c45d08b621aa5a4c7bf08ba1ef25a3c5d302092d160a687f49687200c0a687e89683217c29488368e730d741e48738967f04143a583ea8bf70f242fd4b3d81c603f2573c4f115cd2cee1878b269673123c24a8b14966f00640494b35892e200a599c11302092cc601e80390fa12cbe2aa849109260f841ef836705d12cb62ab8491092a068c14b826a9657217c22e88669653200c1e28808964f123c24982d0964b124424983d105d52c8e19f830f059d2c3e0188b0e963704bc07f4b11861e03441a183b08c4b2c442a58625163605c4590cb0b0af52c7e2478493163b0c441684b1b8c4a28f2588cb11026601640b84ad581a22b521d4c0d107512c660d1826c962f1aec21e86a6962b070c0c847458b1e10dc3a24b1390b621ac1e687da962318944da4b0f81c62c3603a89e89617123c2488b0980ca018c265462580be034c0668624960f158c2c64a5f8ace297a2fdc30108ae0d7416d85fb07292c1627f849c96070acc1684b0186520e0a57fc0cf01212bf612281db05092bee28281f295f3033c06b835294b715c42ad40d581aa296a504c4ed03b6282420849f18ab227c257bc4ed03b607743074af581a628f20bec1b102f92bce4908931054224a2578c5210b4127c620b832f13e12bbe0c18ae8944f15ac5134aed881a28324e3c491138d2bae1478998898313042bd4ae795ce18ea574c239134e095409780f883eb07d40f8818303a60092573c6010a552b9613b89d495c704c41fc4a5f89fe297a535c58714d52a6600f801902122a62076c1ff032903ae07680eb0ab52b8603980c50122024c55780a515bf0c7c2928ad086b3031c0b3435186b213641a84add869a0cf427745e7848a076c14542e1825a03e20cbc4a3032e0b842f585e68b8317040ca8adb83ee029256cc4db09da0d5229ac53b0a6a13ba47fc56709410e162f585d486ff0dfc1c245e5807a00e447f44bd8a361682113c5bb0bca089a0bec03b005605cc0be81970b82175c2d984bd02fd2b5e06b83b095ab0d1c1d84ad380ce018c1fc4a8580c62a1251bc521146d2b462828a6c82fb00ac25d84b702f92b3e03885c6959b038407c44b18a3e06842584acb89b213b40f64ac98a062b1e2b2858c86730ce41a484ee958b120c1d84ac381de156a560c51d09612afe11b855a82ef05dc0c84abd8abe127a55dc0e301f1097e12f855a8937126c16846198b96186255cc07501252ade0408142956b13fc27781e3093d090e1218024813f01b404f4ab38ba21722558c5df03352abe03980c5014d2ab62ab826c955701dc0688092955307040c84aa78386063a005ca0b009e174c2f5810500160b6a1ccc30108ba03041cc4aa587720f7a551c071013917462e8810295430c044324a9f82e6066254ec0b70bba16ea54dc7d30796218a4b0c20b0149257e4b0845d12bd2a6651f83de952f01cc052462f860e18ba0bdc17302f52a560f2818e933f165c4cf84609527161c11c85610516139c2ad49a18b0e2682548c13101fd0a260e8828894af04d452b83f8950708fc5414a8f848e0a2a546c51d033e12ca545c51d09dd2a260628096950f08fc1354a8580ba08ca541c29303ae0a32540c0f1078600740a14a7f94820a1253ec56b0b2929ee074810e8e4309dc539471d8e420e2c38e4a7980ba03e253bc51d05ca12ba53ac5130b2d29ce11b89cc94e309040d14a6f846e09dc12a4a6d839a13ba1ffc3b507fd062e0c5825a94d708e452089ce94d327e427749b78ace26da533ca41051529961ce831f148b14745224a638ace1272530c0730049297e0c5849e94bb13b40f84a5b819a0d4a50bc13f027a0a0c50b4a5980c20b3a52bc06102dd295602e83b094a708e412b4a51831613fc2504a4f8a4a13ba526c1d10509292e0e889ce949301dc0484a47830607b2522c2e506f917ee2fd86048c6b18d41fe84d10b2128e62db83fe94630acc1734a2f8c260ff2165c4fd059612724c9c4fb1325288603d80a49437072c26540ad80f602b24dbc18b04a926c608289958b9a16ca4c9c5630939263e03d8a128ecf01ec053457f863615fa3a1c0d502d118c60e484ca86ff13841bf462f85660baa316c31b132918ae2c389b08c5300fc5224625891e1d9a30dc013145d182e3058a208c1f16144c74607805e26da1b8c04506e1)) (q (ReplayFast.packedGroup 6 0x37c57c471389ae1c4a02dc05b15312bb62018aec9773045c5dc400b85ee002a044c0bb011121ee05b887a85bb0bfc16e4b9388ea05aa54ec32d1725141e017850692ff033c5de4369861a0da2192c32512fd04960928a9c931b11ac4c6417b834e05ea0c0c4d70301027e058809e952b070454a44a582221292246c5690919081e0dd8206900301cc4004bc5825a2aea581c30716052d3e0628b4e94a3159c5284a31860e28c24ebc30713ad06e601981b897872b0c041814a97830a544cc4ba9847a2ea25dfcacd04d904de0e38136977b07040f2823484a304bc1284bbb81a2025a176c30906ce0bb2128c251049d2ee61e680df02092d1e2928a2080170f241ae82da800b002c0028003168d2ede03380610465298e01c81170b7906360c68a63031d05fe0d5849702fd290e28b82328433076410c8a42976b032c1b78766976714941c04bb189f21522008c0f901fe0064008818901212e1e1e48b86975f033c4c14bad81a20d1c55c4bab89aa138c0f645638392158a253c083010213ba1b4c4a706d20ba21a1c0d106852ea611d8024974f145c18f84f709dd2e963078ba3827a00925d0c23b047a27e25cfc205173b03243144b9b892612442aa83dd17330c241744b97825a059a559caa301be2aca003ca2d0b9a02740038102960f143410044fb89f62c1a5cac4db0b192b06560834e9727007401083bf028210524c1c075012125fe04681d3010922ee45d898306be25fa560c50501220d42306ca0b0c1a0fb2558cab10bfd065e05380a506b607dc0cb42e785ce2b041754ac381e22b0a5c2c1ff1709078e0f184ee972305cc0ca4b8f8672024a5c6c30b00d12be601380c102262be21a1c34301252e2e22a8168971311a40b54b8788ae0fb257cc03915f12dbe0688b6e970b128c0cd43d1861604d41e8846f07f12be657c85b297070e1416f45eb85be17ac2ea810496fb00640484b61880a10825a5c31305a12c7618682ea960b06345828190961b0d2c0494af98b9a040a573c31107f1043e058809c81d703ac0874ac580e603140494a9d81c2043a50ac0750c0d1cc607187308023004400a80688027003c0098068937b26f407c424f93b203e2124c24f0492156a17ac2f506ba0e524edc0eb0f65274e07d89bd93a627624ddc31708fa26f24d7c98b039a2a1203bc07700f213ba4d6c3d31079263618a812b07a60fe243dc3610139126e189849a85bb0ac425182dc907b04ac53d4801818a02421b9c02f019a01a2179c31515890b0e17982b105b60b0c2e185f8841f0dcc1bc84ee840b081410784ee8f6f11a40b447b382560f4c08747378bbe0662398c13101f11c3e03089ac8c97069c0bfc17302fd00162fe8a0b000a0b6a2b1c0d7135d09461288b1a849b056c0a8887a824715942b18190802f140c24a84910aae139c00b80190c961c4c38780e10e2e093409181f10e1209b22f8c15d02a21dda091c70f0a06005c00c864b0e26139c38b824d0be2048a38bc1ed03e6033c049470f8a06005c00c864b0e26152c2ab870f0aee095a389c4e7091e12540c0809300be033c0c881ec8e1f140c38780170c960064281854b0b56139c24784910126018402f80cf099618ae31581ec8e1f1c840c0464b8246140c2a585ad0b1a192c38985750aee17ec27381f306960d1c2a5855704b6123c0ad87c516921ecc3dc84970e1d1c4e0ad82a90f6d1c264c6820704d5192e281854b0b1a005c00a81230b56139c5be84e50aae123c24987090e2615dc58e8a91026209540c4864b068e0c540f88af900d1192e2ab854b15220954272864a8e2b0aa414f883c8e27152c2bd827716351c262728557091e12442a58575161603fc12a818909960c5c189864b86a617c60f2882c802f048c281854b0b5616342f8841b0e12005c07c8b0b0c95005e281854b0b1a048c2f8841b0e121c842738b7d091e060400b808d13d11c262738b7d03e602344f4805301f2050c5a8462b8bf615ea2f8c1230a0616ac2a585f109ce2df42ab854b0aea2c2c07c82570302141c5a845f18be218ac325c0fd01f20934098857a8c572d442738b7d0a0e20aa312c07b13d117c627381ed03e6033c55c85f104ee2c6c5a845f18aae152c12a80fd16a1141e5948b0c8303139c0c04393807e01441108232855f02cc3d141238a06152c2d585ad0b1a139c2ab8123055e2d844ed8256855f139c5be8624830307cc55481f08247140c2a584e70b1a123c249850703e6048c5ae88028247141c3fc85030a96139c5be85ad0b5607b40f980cf0246203c11185a30b1a125c0c0827704e6139c2ab848f09221c4c38b8709050a0a3c15785f10b25060640782ff0ff2125c0d8802b09ce07cc5be8557091e152c3ff82550af62a4438a864b0e1e06043d885d902361c242dc862b07261cc2091c7f90056123c24884950aea18c42b98b0b039226ec3ff82f1062e20241198805035e201c091803d05362004103820b0ff61e5c54e817a8a0f141c0f287fd0bf60a9c3ff47358a52201a398c347100d17ee13b8b388a0f140c27381f1155209dc28184e703e2088c3bc854b0b4616ac27285550aae123c2488257169620242bd84b50c620c341898317100a200c403835305620cd405e85fb170204041e683e10e661cdc39887350a0e2b9c50a4b4b82622d2a5c0cacd0f8d2dae08880dd0205) (ReplayFast.packedGroup 6 0x20544178851144a286a631c0af04c6210c01d85e10b720be442885fb0af220544258173060203b442480cb0f3d31762e78c5c98c30f1c248849307960f3c4258c1d108d317e1328c5d96d61f3a2f6c03b035616e20c9c03b0072208c13287ce81a7064c06982730bd9158e05e80b110921e7c01f85629553123c24882f105f2072442842f985e20bfc17c83d5108d095e2ab854b04ae2aa20e4c1c90a86132a087c06d0922124c43d810f10920d6c1b18b99108d316e156880298b302cc05f879c9543150c5504bcb80621254249807b01c60092550cc45179521b662c8804860b21b4182830310b921b6550886c9647123c2498b2298b31fec251880e85ff0bfc182884a98af0ba44234817908e125c40b4c558f061e241e2877298972cd44074c49989220d25a0cc4b0dc9016624784951681014624a849300b20142629c13301a531460df81a2989f152c2a0c5410af52896247849500660704512818e87ab124424983d505d520464088497104531362ab8491092a09ac1038aac966b2cd43fc4c4b802e19b2624c7b5078a20ba623c1bf0c2d311624784911887018402f84ca972f123c2498b4a8d63124424986b096e303345cb482d905a2dc25a0c1c1031d1cd65a0887086ab203c39a87fc861f139424784d709260c3c1aa82d29883200c3c1814f0fd118960748624987f0c541d74a23862a288a61ec4c7099201a261dc521063e0e1a02bc05700a60fe261cc30b062a0df2257c4c3095d30de2ae89a095df27a42c285610ab60efc5778024986b115c4984b8d808a2e32619c5030b192fde18482ea882f16145fb84168b3315a42cc4c31824a304a166c3bf078213641664c2f819208ca4ddc0d1137530b60e2818e951f03f459e8a8e8317281c11c818b16ca26da615c075004917762c285dc8e8f10dc3a34bff8ac22ffa166c32f06460b324b6c45b12d930a619183c28d630c3417446378d6210e435746358c6e18d2383c3ad0b2112c62588706951b0b943868a45151a04344fc4c27887627fa612c5090b2d308e194841698370c8c20b45918a2210ec2c8431d863a306a610c52106f9307e1be8c1d86160baa285c2250a15306e2888bc6973b14245e3445f82ca117a04dc06d0135290e0648b9d148602aa07dc01900ba03ea527c1d7149d30362c08c0c858b0bfc162405b80a6016a536c58114d92bd62438af4832f06ac0cb450b89e6142a167c2b3059d30661158548967f0e44279852c94d3145c534464b822e2cfa006c02b001a192a574c58115d1299619583828e1b0b941f247058a221c320f3c5130e09077e0ef81e709dd1c1628887048acf110453242cd8ace0b32274c40f09d12ba62928a6c84b708e412d80e315d1305e191841b17f615342084a6b803e05022bec57d075a289a2b2c56514d530562848a26982706e41364bfb8a022fea608c4a70281303e27181f083df13e40f74bc393662f0c20844a1833a086a121c4390d7509061208242859b12841664c0d8aca2afa605c44715e1302614889e293df27bc3164c0788761d8a602c1d1174d2fee20d858c873f145c1cf854893c7144c4f149c3873e2fec5f145198b0a14644e145538dae1b1421d86a683ab0f7c1f185530aaa0ef41dd804503a9300e09f813d13d130062538be493bb0e7c4ee41d583aa13ba5f1c4f7073e2f8a5ffc25504a2096a5f0c4a717c122360af888c96f713ec56485650472163426d8b7a97fb146c2574a6d8a06005c536452b844a14aa5ebc2250a1a14b2250c03500661282166cbd705990146028802497f720041c04bf980ee02525fbc4e50ab508f6182860c847708ec11e4bf58ac209dc2bd495791fe255a162c49705892fce2a6857a97e315844d04bef8a4a0e0a5f6c2fd0c192b3e05b8395159e180a2a7c54f0af512ce021804509652fae0ca85e38bc6174a5f4c067034523fe47f895a85430a841568934978307445e0449b8b4e16b437242b5856a126a5f3c9d901f905e6120817883ab07640ea802497cb2b0c0a04a6f8ac229ba47fc2a3124517761dc855a893f0684136400d8bba003214bc523052e1682166c8ff059a127a189c01d00420502166c31305992f8e18f8354829700840a54be19586052a0c5c56703152f7e155829d12692f760c181f297b71b84112867495ef2cf44504a0783a208e4145450b8a16281a4f8caf713e20a2a4fec52113f910061da831b08012f6603b80928e2f1c5c03a81f296f72dec1454b95972a0a2a295c50d0a552f5e0c3802484630a4c1184bd5920a055c44a4bd3809e17cc1ca491180ca059a46cc92311b205344884bd1826203ea5e7c1bd03452f36068898281a7034c0b34bcb839208d25e4c2bb0785086e10d8a130441277618f84f713ba20041aa4bc7944e0edc21c8a2f0c712dee53f89a6954f01d404a49a784722dec07189a7154e095a5bdc23915d2063c03181c316f5291e0e78a4682f307540ce817893eb0c8c209423d8ab208f44fa841697870cbc01249b3877e0cb420843a5874a26ca5deca7f0bcd26660e88998941f0894507499789f20ca44cb4b87847e0a2a53fc01b003e050a002c0390009299e2c38a66942f161c53f44e98b0e285a1c9c4e91785015602a8392941307745044b7789ae2dda55ac48f15690e6609083989483161c52042b9808a0ae25c2c2f7170d2be60d58b849533))) (q (q (ReplayFast.packedGroup 6 0x66409381a709ca2c8c26e838103362e240078b23163e06a40a987890f0e064c3c641a9801e2c8c58f87bd0f861efc0c9c35f0325069e0cc8b1f0aaa2e241ee419b8f0a054c3dd4199891e2c0a093c00f01da2c8c3f680990fd60d7c0938b2683270f2422b80d6824f1fac272800f164613741c08b1f0fde1554030806517161edc1ee87f50792035a04fc09f001d02b60328b26813f03344888b26800b026400784dd09ca1244002809f015a01d41a1838313ae00c405680450aaa124400784dd09ca026403a83430706275c1f281270922003c4eb8b1f01a505864378857079e1f5a093c4dd09ca02641c186a2815b003c05680ed861e2c9a074c73b0e8902b604c800f09ba13942488b230706275c05680318062218c1af885a815b003c58f849113ae15541ee80ad01a6035c22a848f001e124c50082d081af120439e40d39626034c1e483cb0fa1034e42a83cf0fa902b60938a7a813f027c00787b110162d54247849300ea0d2c52c8b0c808b010407480aa800b003c59d8b93001e2c7c04c800f09ba1394247800516060e02002c80710120c0404f87b1023a011405b800f0aaa123c24889d7100a0d7c05680ab01d20f843e383cd0e7e1d045cb880f09720012056cb57013f02840074045900e202404c84dd09ca0104022809f0f8e0e0432788048143038c593809b80ca03e2018c36106c6214a007c84d00620284018800f08fa2122007c00f0f7202b43f487310062119c069800f0f7206543cf884f06c213741c484e50706026c2aa810107be1a8a056c03108ce003c3dc8acd109e035c42580ad006211543e78c6101da17542f7847d1092043e18083ec81af11e401840ad801e035c3dc409f8aaa010402283e080b300fc5304031813e21340188059080a02b2083c347084d016602c85a308422132035c0e113d1016642680590b56108202cc5b1002e041c428806b00b2027e0b5880280b31f3c00b8161055620bc6268059102a06c45b4822f03ee15dc0e3884b05fe08d453185c9013d041e6228b0b154215d40b8882f18b620fa07ac347177503565af809080632134427800f0f7200c407a80d50e62041a06ac5570a96155420b87e90062003c3dc810f03260354401419382621d0a087c0f50062213c00787b9020f212c22c8803025a1d0a07ac84f006203d44258193001e1ee42aa85570a96041c1fd8417175a1e0c0ca810f0f3d065601f8bca83270f1c1e48129108d043e42784910926043c5cd873d05de0d8c423410f909e0d6c0878619087d04a6248849317ed041e07a884f001e1ee42aa8acd08421f3c1ef801718c21bd207ac031001e1ee42aa85570a9604c4398841701ea1d0c40140f5801e1ee439887e901ab053c20f83470f0500c60b58803006202b60a887e880d7003c56687b8806305ac40180d51092213c00787b90062038c398884b0242026c0568609145a173407a80410c4a27a43cf806b10f503d64258121020e1f3a06ac849109e003c3dc85550aae152c22d84571006212c398841701a903b606f8c610209035627284d705c2108420f8019002e0d4c06a809081af044c069cacd0f9d02b6424830107da026e427800f0f720f1c63081250f9d003e007883f013620bc0768c5a81431204401409b81361e0c0ac80ed1005026e007883f005e033c06b80d31046010c0dd809b189a0284093884900d21224500409b8136003c41f80ad023600a46268aa904e9026e01d8037013502b6007883f01ea06cc0d7882f04ae2052055c495092600bc61540a1801e20fc05780c3016e02f4060882f0f3e1e0c40180d300e6208c10480a481371e7c41180138376082430b400f81da200c009800f02b21e0c5d6884c809b082c51040138fd2004c0a9878280272d0c00780d1136a11fc426400f801e1764014809b104600ec05080ab105e06a40768803023201340fb81fb0f3e2a5c00980ed1881004e055882f0136208c014803b001e176405081a901da200c08c8849009a07ec3cf81f7002602b41ad83990aee212a026c8490026013411340ed82d6120442640ab8156314c40140ab815612542478a95102a026c411800f0bb205ea06bc15b100502ae0ac8782814321242478495018602f44178783152a05ec40a409b809a21240de86170136030c05b882f04121e7a04dc09b04ca1f3c08881930052282c2e98b6a813706f430b81f7091e125462f85d30b9602ac41782090f3e026c050878306b60d7c54a8847102a1ac40d888508157098414e8842801f173c62f800e809b0134424409f8922124c03080c901ae033c3cf88490f06027c1ad835f18ad01361808b670af2212a009c5291435003e41185e118ba098c007857510a206ac009819502e617ec40a4013908613742d082911681003e13188430bc2003c0268119023a200c42583d10f66211c00c80130af22142009caf909461e7c0cd80c715b5003e13188430bc200a42478495034e2894007885105f217b40098173102a2ce40e1818f149602ac3cf80b50162318a055c49109261a44251884706ee0f6c177401381da06640ca879f094607dc0558377108d003e0d38263108604a401d85e1039617ec40a817301da06543cf81f703f20294417800f00e6004c3c182f10ac616e2631c783152a20ba512c1ab143715d442841a782520104247849100c2318c0d381a90356) (ReplayFast.packedGroup 6 0x1a42044c4970ef5019e00780c1015e019c044807312c20a7c42240ed8b82175a033c495001e123c54a80b3000a152c05680670f561e6424b80ed021204bc0b182650af5058e3d287a10aaa123c3c983e1079a1af2097c0b300ce03b43d08005001e02b43d58495091e2a543cc8497009601243cd84a3097e188c2ec817e821302cc03380ed0f42001400780ad0f5612542478a950f32125c01780af09220c5409781090f36128c32c80be825f0c5409780050166019c07687a10562003c05687ab092a123c54a8799092e00bc02580af09220104095806903761e6c251874d02c617d4162833307520eac4c685a90bfe1ea45a0843d05bd058e0b980490e6d04be059806701da003c24a848f152a1e6401784dd09ca0e1c097898d005e019c24a800f091e2a54059879901da04bc02287a1015a1eac27385570922058c132879b0516128c3484163801e02b401a412f86b602cc3d08005001e02b43d584970aaa123c3c9812f062a0e843d283e1079a058c3b0412f81661e4c00282b1001e02b43d58497009602bc247849103261e9459783cd05b61d9432985f90946170c3cd82c703760f146268069025e1e420c9c0b3000a003c02480af02121e6c16e84a30bfe177c54f4109808602fa080c047009600a2076c00f0166019c2aa8129061202841b387a701da0f7c23b854715a903b6059800f00ce001405687ab092a123c54a8799092e0c2405083670f4e1ea41ea87a508b21e9400280ed078a2b343c840ed891e11f43ac40bf826e3132035c36b0141019e0358bad007e0114017807313d2036c05f80670fad02fe0078073142501ae039800f00d6284a050c49109262e62035c0a1005e01cc00780ad017e1f7c3fb806b029a1f1205fc495001e123c54a80ad00e602841ad836f06d602fc2ab854b0aaa105c0098049015e001415e84dd01da25842d08b41014a07dc0808811102e0b742518ab082030dac1b7803f005e01cc4f48555091e1b1c21c842f0d7a1b3c1ee8109073a288c1148a8881db2dbc3eb40bf801e004c002848f092220a440e885b10e6125c25186d8815b0c5c07640a1801e01cc01f802f13d212542478a9501b62dbc050402980520412050c00f0026011c02480af1032209c0b98067015207dc5f5810280cf0404023804b000a0d6c1b7836b02c2215c08282b10053174c2fe82da801f02fc0608c59032620cc0398b6f106d00160078b1f001e123c2498b4b001e02b4247849316ba0012013c48f092a208454a875e800b00144158027006a003c0568005091e124c5ae812f157602845a981b10ef6053c3f14027806a003c0568b23060a00142478493004e21740148b5d025e1e2455d87ef15322b343ea4029804e003c056848f09261efc169834b03961e22013c027001e123c249802905a6003c0568b23000a11741a581590f0d00a6002802708ba00d400780ad1646123c2498b4916ba04bc105814f0f0d009e007848f092606bc00780ad1646001413880ad001e2c8c182803504c606640de80e1000a0484139802904ea009c0e3804f0be6053c03387bb16ca1faa033cb23055e2d4c0978b2704162aec030806707360d7c3f187950a4e14a43f3801304661f940fb817c855f0d6c3de87af07360d7c2948791131e1ed20e3c0e1000a04841398027009e17cc2f781c684eb2db40074029815a003c5918305006a098c0cc81bd01c20014090848f092600a402785f30bde072c5ae81c7800a04840078b2309221e1c3c2839b05ea0d7c29385290f1a1dc43bf84670192071c11a83ed002e0b643b741bd81c200140908273001e2c8c2478493164e0b4c032834b16c6009c02785f3072a1e1c0a781590415009e014802b004e06f43b940e181c209945984271815e02245b180731619098e13180a181421e3a131c00f16da02b2050c005001e05640a787c501421fda105c7bd15761fb20e5c159000906660cc800e8393123c2488c4f099506f63bd8b530f0102b605681a7000906a63f8814d0f81069e0ad87c08337123c24887550ea61d4425b85af0ead02b60568abb000a065e0a887f080d7010403540ad815a003a0c9c0bf01721dfa070c03d0076209206bc1a50c2e1d7a044c0c1055d00d62a5857a800b003c01a8193001e001401a87a70902035a01ac005001e123c2498797169600d2037c48f0922072201acb3b101e069c3fc81b10056201c181819b163e202401a87fd0352030c03785db14c61f1c132817b0ff501be0ca87e10b8a202c247849316ba0b4c3bc833300de022201ac19b100e00fc01a8495092606f405e877900e600940708c4d033600fc2498495006a201c0de80bd0ef201cc01280e10f8e2c7c40481a70ff2004c3fd81730192203c18181c713a20c1c40283cd032d06f60d3801303361fec01d880f100e0c0c3fc81b1005606f42dd85df0ff6203c0d8848f160621b454f41bd963e202408b8b80835f0ccc16941ab8026155c13841a98a960f9c2bd41a7834e152c58f857a834f2d4c0cdc7b110162d541a58ac4832702b41ac412786b610d42a940ed891e12442a2863081af2804593409f8aaa167c227845308da0f8204cc59f089d0016007800501322d345b6880a8133001404c800f09ba139404f80ed163e2c8c0cc8381034e049c5938acd0326115423480d30062035a0c9c06116e9049e007809901da)) (q (ReplayFast.packedGroup 6 0x222c025849911fa01f619a864480e700cc324406b80660164445803b11e617940dc807f11e2240c024865b0c9a125c03982cf11f900ce02c888b009600ec47985e50a0a13e427f807f120600cc1848073120201243264033809613fc27c8505006e22942f282cf11fa01ac48080cb006501ae2f2803b11e6012c27c84ff00fe240c28280591116012419a864c80b301ac0258037114a00ec47985e5169e0dac480807d0a0a07ac27c84ff11e201fc481804900b2196a03fc1bf061a12ac265407d806e2004452407386120c1c480833511f901ae01d88f3006e229410a88fb04120a7447a4059892e013647e8307059d012e01b88a50096031c47780c911ea00ec479804d04c20ab447c404d806e229402580c711de032447a82a511f5012e01b88a5007623cc2f287dd0fb6012c02683790c510126024852911e90136054801d003601f403f84ad17d20ba2025c037114a00ec47985e50fba1f6c1098219041e029a024c527007623cc01b88a5041206ec6174047861200ce1b583aa805f2a442b0824e8053109c60d8420801300a4004800f02d61f1a004c00f00521f1c0048005057a139426b84890fa602dc3c98ac509020d3a014c033005212240b58032805300cc004802f005202bc4e0402f800a0af427284d7069e2b1442f80b70f4d00a662680470066002401780af09ba13942aa85570aa212442a5804900e600a440080f3002e2abc052804b084205a45008405026a016c15c837c8097137427284d70922124c23d846903aa0df448882ea80932de43ce80b71065011e0198b71001100ce00780af0066011c40380b701861e5c3fe804d0355011e0048033001e2eb440540338012003c0238049015e001415e848f092a1f8406f8033009600a43cb80b50ffa2a5405687f91896016400b8547045e08d40fb81bb0ff6040c2f18b9080b3123c36d404b8066003c004801916de202a019c00f0012123c24a8807016e030c3cb87fd00e62a5400787f900261fec0b98049015e03b40bd4029805e12542498058801300a405d803300d602240338129001220c43e580bb106a0f3400787fd015e2dd405d80b10f3a02bc00282bd0f6a31240a980870fce0b0c1ad87668013313401980290162003c0578009002626d43cb4009989a0224056806b00ce04a4019800f008e012c02480af000a02844da88090ff621b440282b1079a0b7c2f585ff00121cda050cc4d0066003c05789b50f8d019e2aa806707c102260198029017602f400780af100e20cc4da8c4c80d700a403580bd001e201c05d8af5106501ae01980af147a0c540198029017602c400780af0f2e1ff4035836f0a8e0eba035c06b001e02b4009886d101e201401f87c7062a02bc00282bd0aaa123c248880d07ca0f3c3b28655166a04dc0e082570262288a019c029001e00cc044848508ee202a044c0bd001e121c4034033805202f4007855500660f841ef8441014211d440340338052003c019808901ba040405f87c708fe1f5a080c80908fe219a06ec005057a139426b847d06ad02fe22a80bb0162003c023804b000a123c24884890f2e1ff440280ad00260ac41e6886d05be1ccc3b285f7058218241f540898066115401480b1017a003c00282bd09ba139426b8353100e1f4c3d1885d10be11a4431837d009602bc06e87670fd900ce22a8029016202f40258005057a139426b8491092604a458e82ef06a61f4c3d1885d10ca0ddc43183cb01ba1fb40ca87bd078a066a014c00f0ef200a43c2803301121e1c05b80bf0ee102262428088817f00a43c28033017e115400787790096121c00282bd09ca135c03583530f1a1dd42aa849109261e241ef83cb163a1e3c06e8777032a31540cd40dd8796001424780df0c961af4160869a817f003c0978778811304a4033c309165d00ce01487850922124c019878d011204a403382ee811300a43c280330f1a2c9400787790922124c50082e9165e019e1bb8787016e1dc2019c0290f0a003c3bc80af0aaa10a40198a3d07bd00ce2ab85510922152c50082b880531dd4002855505ae0ac4019877301ba019c21483cf07ca022405f80290ee20d8c0804029879e00141588047009602bc3b3835b005102fe1e78429000a0ac42aa85570a96105c08086bb085a1ae2044c00f0ef2121c1e78005057a31543574067801e1de43c680890f0e030c3bf80bf00ce04be234878a817f04cc6264067801e019c3bc40898f1a003c3bc847302d500ce3ba800f0ef200cc1e783cd0f1a1e24237800f0ef204b4033c0af02dd00ce00282b10eea00cc3c380b70ee206543bb80df00ce1e341ae810080cf003c3bc80af0f1604b43db4033801e1de409680af14561e2a007c04b000a02e4059800f00ce2d8c3b880ad00261e3c3be806b0f0a0ac425180890eea04bc3bb80df006602fc16f8109870a2cca05fc06b0f0a0f1c1e783cd0f1a1e24235831515c500ce03380b901121dd40258b6301661dc400780130efa02b43c7806b0f0a128c0198005056200fc057877302120f343c48315017d04be002806b0f0a0ac40ca8bb50ee61e341e7810997061292044c0b900ce003c5b180ad0f1e02cc3b880130efa01ac3c284a3006600fc31281088067001424784910066022432b410980ce02e400780b30ee2004c3be8b63015a1e3c03587850946139c2ab84910516) (ReplayFast.packedGroup 6 0x71a158c1cb084105ee1cd817b056225a21cdc39b127d10de51d88c9029e2212219c583158503ae07580c8861b23440af8898849b0934186888d118510be0ad815d1105102e5328092874305744494157913a055c48640ad815a02a2084cb2502110e664e78190870b0e641c2429b874224a414d893087f72ff4064416980ea05a21f6c08d011e2b021e8c3a907a10fae1ed802e87cf1c840bb825c87c30e8449f43db89ae139c0f843d59582024a1e8c94902b623921e7c4d914b90f2626a8c0e87570f241d588d4879305740ad88848757057c44e43799292245c0a688e481830de406042a38b063002075c12b01d5037e06f82a2875314a446c4295852a2a1a0f5c2250dcd078e0f581e2874b2bcc1d0c2a9053e2592158c9570a52037a08dcb0502ee046a060c0c1117a045446642a586f61a7206fc2a5055a259a038c2810ab5003649c88a911d624244a18919127a246c03880df092e0ac4006439d8d020e4434541d58226047c47b40f381e607521cdc9230a522522088c2a702210e6615482ab12a90e4e112865c870b24841538928816702cc15488b086f304641bc42e7960a008c0ba82e6823712542ad4111923a14a449740c18236046408888e88173232c0aa8904816302e406080b086f70e441c78698818302f405b88748163226405888a8817302e406080b310ed0a8e4ac82a312b90de608f8113117d00fe01f80c500950dde29884cd0a5d0dd608c837481d7160c0754375823a0444476436b82260484460436789fe157c24e43598fc205543d843458b061614226434389ae13941a943419136055c4854331835a252a190c465068a09ea187c0c51002073c303424d82ba0932186c15502ae21f2183c1650d010c160ec89e48213139426e8380813b01ec040821e800300e4003809d000216ca005c3cd0212002a09ac13507f10bfe49a88db029a244a172c58f05f20b9437d42f985f210bc21986f285f31bf421586f88487042c12186d685ef1424382412788aa049a178c15f02ba235a172c4390de9090e12186c48437086c44b815f119d086e0ad821a85bf021c38e8728810f021c38d838f0e31042e16f810b0d990b7e219842f0d7106ee58b843508661a8a074c43701d1049e093842f0d4903a607481bb0ed50b762b0823917290b6e2058142858b08dc13b8a6f18621c82150cbff0ac2018c0e1824f13990a764c183528437233c0ae888080b3147c0eb829303422a0c02c821b00f6088213dc06514a9091e219842f0eb907ee03b8b8e83cf00e45dc82f71329028608b83ed0e9602820d1c28b0bce155c123829c821b04342178a38833f15a411f82310d06199c13b819f0336060c0c481a3177d06fe27f8abc833f08dc052416d82622b9a086c42f0c7a1654217863d0b2e10bc31e810d184a067c36e851102d9067e217863d13fe06fc2d5842f0c7a04343a7875b033d06fe0df81e70b5618f421781fb098629f425841fb83ce16ac217863d04f616520f3c5ab085e18f408688a70dbd06fe217863d14e905b62b585130ce61afc0b686a8833f079c2cb410d8a1e1662085c42b0d85032e28e84b313ee0b9453b819f037e0434107832b148a0e1c18b80cb0216012a086ca7713ee06fc0cf82e50a3a12cc15083dd0e1a043409581fb058a0e1a16cc095012e006453c42d386362f1a167c07502810b1e4ec8bd0858b18fc51142c38c7e30f2160c63f15dd0abe31f8b8c854318fc546429d8c7e29a213cc63f13e109d631f84e8848318fc12042738c7e2f0a138c63f0ac909be31f83a4847718fc11d42658c7e2e82131c63f1751096e31f8ba484b318fc50441f58c7e07d212ac63f15d9086631f8a66842718fc50b420f8c7e28fa105c63f1481082631f89ec840f18fc13c42058c7e26420fec63f141907ee31f89f883f318fc4f941d98c7e0c820eac63f13d1072e31f860e804b18fc01241c983e2074c0e881408107020c19841c78a46146c0d141bd8c7e0c5450f41998ac206620ddc4550e8d003601d800c8327145c0c9412f810204ba0dcc587149d06be18b81c8824f163c09341ab84720292044c32b011101661498058833715845294033807200ca0ccc23716e505ce2b089a6801b05cc0064193863e270a0bfc56104b505ee15088fe82df13941c94055808601520b4c9a117c9058e28089c682a718fc6018a10829715742c64137866a24ea099cae1070104be31f81db174504161028a4282070dec1ba84ee8203158412c40ed8c7e277c50240dd86b6049c2a9842d0d9903261378a7104d502fe21e86b8817715c4561402f826200ba05ac07b0c3502b60fe81fb12a102a645788ad03f222ca053c01d029502962b08254814702d405d88788143045c082408983b2028c042408787220e3438f407f84d6081c136407d89e20a442898a0f13ce164a039c515095d01ae46b88df08ba2382034c03913610166541823f02da0684305404d8b6a15fa025c63f00d101262b082370bb9011e021803f09da1384110403380761794479804b0066011c27b84fd037201fc47889030c92191c024849712020d0447e40478096179402384f5009a01ac480803300b201f4445406b807623cc019804b008e13d40dc88f10bca0c2429d82cf120623f424b8646808f00dc45285e500d62404065804680d701ac481804900e501ae035803300b2)))) (q (q (q (ReplayFast.packedGroup 6 0x10845698577046a03241b7898d062a0ec446c80a3069203b404840a3818210dc051888911462acc48640c98052110c00680b90a4e2b4c11a85a30aee15cc223842102d6167c0bd40b98b4e1c3a059c0b302b6057443f40b3912a057c4654057862a120c1fc40298b4e015c0988abb0e1e015c098800d01aa2b4c3878057026205b42bb85730a4e30fc00682350166168c2c18171137a15541aa8343037a00a4079883280af1c3c00680eb13061c3c0758057147a15bc2d185730a4e30fc0068ad3046a160c1d58421081228cc1aa855b05021a5202bc0b901d6149c3878c3f15a6015c059800d0b42135427080c90256012c188829c819302cc2d085770a462b4c25e80c881d7040c00680b30b4602e4075859d0e1e160c08d834d012200a42aa80768237295c1264111963e021a081c00d0ae6295c387852715a608d461f81c681e70ab44b440eb95a615bc2bb80b30b4212f426e852301d502e6006870f0b4628f404b843e8167094c059846d0b4615dc2b9859b0b3e00345b0870f13061d9c4d6852715a608d461f835115b228c410f83fa816711b42b785770a4e1c3c61f859b0b3e00342c180b3017204c40b6802f01f22df41a140b98e1e28f42c180b9049a02441a680ed81be01da05cc58308962694508855913b609aa059c46d0e1e00342d1852715a608d42b9859f0879029e0ab81510741021e26b84e5069d01e60ff894e80ab1014211400d80aa003404785830b4e15dc51e8079152200bc2ab80a503ca20b203cc055001a023c2d38a3d00ae2b4c2d1856f0aee15cc2c1852700f2148418f80870b3e30e41fc812b014e02cc05c8b7702522d6461d40b98c662b0c16740b38a42160c18f8ab515a6023c51b8b590165029e2908583063e04d4282808d01da13bc0f080b9014d03b62ab855501e502e61a38a3302f9029e2908583063e2ad40468a3718422c0c17383ed061e0ac2043c5210ade15cc2c1831f156a023c2d385a30aee141429385a118161084043898d06de029c2c181e113c20ce45968220814f15cc29385a10b4e26fc5fe898d0ade160c55a857702060322043c31f07da2c7c581813280f3015400685a715a615bc2bb8527010e02e403c859d014e0a24059c05715a614142c18b77158602cc56589c9059d02ce28281e30166291c0ec40a780aa02e429385a715a60a2403c859d00aa02e4293800d011e169c61f8a3d00ae168c2bb8573011a160c1c2882d07a20cf42108add039e072a03cc0550172021c293800d011e169c61f8ad30b4615bc2bb8573011a160c2d084e309c2137429189e1175605d403c8433014e0d2c21084090282273c08d40a787da0c44168802313660e64053407995a6149c4f0808f187e28f403c8385075200a42ac82688173015400685a70b4615bc2bb85730b3e166c0478a3d0a4e2b4c02b811102ee30fc2828583017225fc0f080ed13c105f646a817982aa2432076c17901d905de38a8358817301e41c28529146602e2088c08f135a1d9c08884e7165a2ddc11089e0822314142c182a315862bf41824103839a0f9c0f640df96a20d62059c19102ee078c011801f1852156a043c055001a169c02b856f0aee15cc0468583091e0d9c0df82c90676061455a80250b3a277a03cc3a501be0444493400d80aa160c29385730b4e15dc2d1870f15a60bcc02b8087026205b455d82af147a109c08181e90b3a01e45578257024a25fc4f089eb03ee06f400681d50166261c4a9817d129901e609882af0ade0df41bf84d909ca01e41938b59058e2764523802483d3169c2d184271576149c2d086110a462784119410380aa169c2d18087084e1c3c51e8ad302620abc02b852705e615dc2b985830b3e166c1298447046625fc0f081e904ca114c08142658ade15dc0848381058e099405242538b3e169c2d184270e1e28f429382f30aee06f41f0408780aa169c2bb85270e1e0bcc04382530b3a295c569829708162d642d3870f0b3a102c2c18577105a2b8214bc0550b4e15dc293870f05e6021c52b8ad304ae0a2614b89e084af06f41c2425395a61c3c29385a115e2148c4f08a57074a2ae4293828905bd021e29385a70e1e0bcc2d185770ae601542cf859b010d08ce20e817a810f1c3c55c870f0b06021c223841d147a05ec0f48ac50126042403b40878512160c3878a57010e0a242138093142201e403b813503d20e741d24087883a021c1f04135939a094c2ab81e280ab169c38780550a4e2b4c09a8297046504d609a858307d506f61bd82a5071a1a9a09ac57715a61c3c2c1852708d20c541798c3f07f204d411989af15be095c57d41358e1e149c23482f30a0a07c40e98ad3037a30fc18f83db13ca160c18a81350ade2f94126446b92460a9c495446980aa149c3878ad3037a15bc2c184690a0a11ac1918353163e0c4456884ef07f208cc0e981cf00a6072c56181c888d71c3c51e85a308420eaa234c5a30e1e28f421fc427075506f6291823307910156293846d0b3e166c56985770b4610fc26b855709ce139458f83db030201544e68131037a0d4c3878a3d084e114e38a880a887f160c017846d0b461c3c51e843f08421014126443f88da1c3c51e83aa82b31f043c58159101510f63878a3d0aee149c179842702f50e6e14b8b1886f315dc06441c791b20de41cd852911ba053448a417582ea) (ReplayFast.packedGroup 6 0x3043b38145155a13746238c4d143902de01b8455000a0af407084810912021c05c8ac50f4e217c43387f10f8221bc1b080b715460bec1e2811d07dd0386070803501be16b401b85550922124c56683df163a034c36040e181be16bc2a5855104ee07aa01ec009000a0af45b3802d17a6217454d81fc807700ec01c87c8801f001415e84dd09ca1ce4070837d001e2dfc557803c824306d40d685fb103d00f6002802d024200f442e4121800a00b402785ef0b7e0f143e187bd170a1eea01bc23308ea11542d7846708da11c401b81590266045201bc005057a021c2a8854b1652217c4338301006e2c3c0f58a0705b100de56287a7006e202c090800f000a00b40c887c115720f140678c450b7e20dc0da88708467119c1198475032f065c40542338466001415e84e509ce135c2a5807511ce088c2d7846d08e20f540678c450c5508ce23a823308ce045211ac5f11699045608a880a846711d447381590b5e11b4099cabb16ca2c2c01a4053841a163200ac01500a603e208fc145156e273a08ac1330fe1044e08987ff022a1f1a089c113023e1f32115c3930cd10126024841e837b0f645f84149829206f2111c005057a2a9c5e6808684432cf40ac41e18836078210fc24d080a0eaa0fdc4910b0a0ca454541bd837a1b4a0aec34102ba054444841ed867e0da424e40fd81fe03f402e8b7c82fb03440fd4119823205f20afc15f03d905fe272817e841b140c2808aa6815b02b41ae8361116d05f61ba817d022e22f20ffc395060207fa101c41f0b5a10920ffc2fb060625ea01ec1ff007a00dc45a41ff8b7a2f4c30288bb05ea0d8445a41fd8c1a08f417e8978821f0c041ca8a29021d057e0c0845b08ae226c0af88d283db10bc18641eb963603fc5488b2117cd078e00b81e283d307a40a8815b118d07a6484815511a1016e07f80fd1522016a0f2c1eb0dd9078e0e8850307920f3c277404d88560e4402641e1967a03f41e089a483ab157c26282ca81f7025407d8096839b2f540a8815d111d071e25d8ace837f102407441b38a0a078c1a941a986062b3a023c32f065a011c01241a384ee06620c9c55f098106460d4880a830b106c4fa418185e2227c0ad888682ff161426c84e106462f620bec11906ea234a0bdc005057a0d0a0bbc06500ba0eba0a4c37b029105b62618c5081830df45a3837e800f052c2d8400380ea0302000c007000216cc2e480030ba1054e0688bbb14920ce209fc10d0d9104be2b6855a8207034455c40e98ac22afa036c0e900da1134121886e81d301b40a9854b09ae163434a40718e2601d40c0406d80da01c407480b10e0616ac0a5850101621bfc37d86f50de2040c37785090ad627ba058c55d186501c603684fb0b0202c407480710296136c2818501089a046c13d812f05ba05fc0b98abb0046007c0cd83c3049104be5dd810b951e0eaa074c06d01d214040a540e9816207f403684fb0296140c162814b0a062a9c59e83aa819314242be40b180da052c28186770e4213ec0928083846e09dc6098a6e80e316ac036c5b100da1c04041807103fa04f409f806d132e11444d980250e22091416040718d1e01b604185850d2a07f409e806d023609640be810b02ed01b604180e90d2a07f409f85270b0a0954207845106b6145c0c28071044614fc57f8b9f04ea13bc058816d025e251444e88ab019201b42e3860280e307f42c2817b08d6248c2b8807117bd061628b85470a7a09d45ef816d1245055e13f81568237061408d845908b626020c2c945128e115c49f40f381e624920bdc2ab12bd03a60418695132e1144074817c82db0a7c4b9895b08ba151c4b7411b930a11744c4410b865203a60dd86c308621ab2073c54f17ea0972054c18317fd020e2d8810b0e0213e408d81d102da161c0bd80e90892251c14f82ab055225dc4b1896b0a7215c44e4822b01ce020c15d80a882f7046c0e8858702f6113419584f90b0e07440d182430286251c07181908217042c0c240c986b624fc18080b107020b8c31780c9072d0616226817c82db046c0c2858702da251c154896b04a206460ad88e2830b161c21480e9180a27720b6c4f70b0e112428b8ba717c618cc0ee819315fe0dc4261816c82fb26244a3845d055626142a3896282371cac393872d0e4a15ac08d83b70c6a187422f83e90e45046e12387690856046a0bbc53702ed05ee27c89fa82f306cc19841778a7a13ba0bac319062a15220b8c6c9085a1aa20b7c2910cdd05b627b839e82af09f4025414f803629aa0a4c69f07161aa209bc20d0531049e101820d09dd037606e8553024e1ab209ac52910bd02fe21d80be8173033405c4109821204aa08cc11906d504ce0a7878a8257139426e83828237091c3b6410385ca0be438140f3854e24b2076caaf152e2b14400831f15d103ae249849109ca137460f40e7970e0a62072c2250dd1035606a88d502a2232206ac15b02f1032609b889c8183038c0a440b9966e0b82056c97d06c622e2038c15300e102a62ad828117c101e6122802480af0c541d84029815a02a403c895a801b0034098805700520324290800d0262160c07f80f90ac2008407380e5137230741be84e5005d028e580816f070500362d18695005227f40148577001a20f42238295028900360148443088e14841ad800d0b06149c0b585a30172)) (q (ReplayFast.packedGroup 6 0x134c26786270bd22a0c33a8bdb05222f5c29581a90401003634a800d084a19ac3438585140e062c204813d05aa026c009402d803a008c19681ca80531b0421c86ca804f08dc136400d8b5e003200bc01f00fd00561948bee8027000411c8a5b033500360068bf50d0d003600084250b0a00342b68be7037e00040068013084a16142b6824f17ce169c233823b025e101c11d858500222b34135826d053208540ce81a10422072c584808514a20b62009c001084a16142b68be708ce2fc4204827880230004128400d801a109412684090ada003c390870a801f00044d0400d800210942c284670ada00342048168801b09e434a400b84720b02004c11703cd00162a185b08003009c0058005001a0014000800b001e00e43988196800b00045ad80df175a069c40540018016000439881970016003c00480010e6208d409880ff07e6005400282bd0aae135c24a8577014a004402f818d002e023c213400d8e6208d2004c00900020054005800f0aaa155c2a58731082e15dc0cb8005057a155c26b84951522108456980a5002e0632004c00b0aee0004007812500122a4411a8195021200b42284009801615dc0008557091e125401d80128003002c2aa84e70922124c014800107e60fd45ad80df008a0f941748109152e0314400803f045228540e1882c80032d6c005802901d612442498c1d002a003c5578577001a01140008b4115a6155c24884950735000659881130012001415e8b670376218c420885b10e61ea43ed835f036e0002006c00b005203ac55784910926307400785550aae152c20b8033006200d412185a5001a05c43a44035901a2d143e140298016003c00282bd0aae15dc5ad802901be273401a808700e2088a01ac3d3164a155c2a5840511ce2d8451a821301da042404f40298016003c00282bd09ca037c03a802901be003c202844d0b462d82014c70f07a900562b9800a80272a44005c0270016003c0098029032a00f401a804f0aaa21ac09586b107ba049406986ba8027002c00785570052004c01e8035002a018c02a817b189e06bc58581c500a1018e2ab848f092a005c2d58c2d1616014605280f6802b038c2ab848f092a088400a80f9014a01940318c2d00de2dda027cc4f16162aea01ec00b16ca00a611a8029006a002c2ab848f092a00f400b8c2d014a03f201ec02909ce155c145848f092a1c2c01dc0a5152a20b201bc347137500b62cf89d4805308d40058029002e09dc07e402989ce155c14582770e15002e0058027801e05aa005c00f000a155401480df00160564433804507be1f04437880b0fae0f1422c83cb0ea1002e5ad80df0052003c2aa8491092600e4022886b07be04640058b1d05de0d6c09580ed152e20045628333005a16c45788215004e06b2016c4dd09ae3062005c555008a0f7c4358005057a1374272848f0e720df40698aaf0ec219443a8873d057e02ac01880db0f461ea43d0879300161e92014c005092200dc0ac886703220114014806705da1f043eb8857078a0f343574029806e05640c88223008a001443382fd057a13941f6850701b600a41e3880b0fae2cac0504029806e05640c88223000a0af403a84e507aa0fb459480cf106e01845628017008a0464004886705fa003c01684dd0aae154424884950a960ae4598803b0af621c45d88121026a089c0fb85b1179e167c014403b819e017c2ba8b76806f003c01b8b5b0073041c00b80f4806f003c002802d057a13742738557091e12542a580df080a2d8420f85ab002e168c199817b1002260c5d7804500ea017c0578c45023201440c7857b16ce036c0a2844f089a0a1450e835b078e098406b803b009e01a42f987c70faa1f4c22e81fe80671e543cb814d0f21003e01b8487006600dc398800f08f2045201bc037091200e4019800f022a16bc099403988fa00de019800f006e115400284e50aaa00e4208848b159a2f142d3812d07be2d040b388670f1621bc42f87f1018e0bf405f8335159e1e9a01cc5af006604cc01b8005057a003c27284d706a615542ab854b082e080a019c00f00660564243800f0066056401b8489000a0af427284d706ae155420884550b4e2d04433878b0f8221bc42f80bd078a047419a872f087610e4087403389022d6c007c039001e0fdc01980f9003200dc248849307e2307401e8483022100f64378acd09ba13945628093070e034405681610d4500ce2488493001e0fc460e8037000a0af427285550072104401e819100ea16bc2d3857309062d0404380eb07aa2b1406780330e6a1aa201ec487001d00e623c800e806700c405f87a8801f02dc0078013802a2c3a007c0b700ea001415e84e5001e004c066848907a9004e05b800f09ca155401b8411008a00241ef8455000a00b408c848b01a2040c09483a31662034c51a886717da069413782070271003e24080b7175a00dc022854b0b4e2d0405c857b01c20ccc20c8145006617ec2a5857b016e011408c80370aaa0f7c22a84910926003c177835b025606d4009803d024220ec0d88812806715541ef8005007200cc3d687d5078a18da0dac75f035b00ec01e400f800a0af45b3854b0af600dc22a800f0462035a070c0b70172152c2bd8aa70bf6139c26b8716817300dc05b85af0aea311455c8419008a31142aa83df0922124c58e8bad09ca) (ReplayFast.packedGroup 6 0x5ac4ce8581021604da068c5a3133a16b406885a30b5a05ac09b40078b4616b42d580070b5a05ac2d1899d01d616b42c082390217035c03640eb8b5a05ac2ae803302aa0ca40eb80eb00a6042a0aac22f03ca248a0a5c16f0d2d04de2ae85ad0b0226740a5806d014a0eac10680d4823709ac1368299042a2eca070c5ad0065032e2ae8b7b1866197a00fc01f00320114065406b808a038402f404383d201ac0ad81551216115c48740118022046c021859d0532085c33b82370e4209dc5df411b80220a3c0d186768023138c08d804300222e1a08dc4e315d5004608d85890b02011400882cf00ea038405c40118b02046c2c585890b3a057c56680e3002215ec0c2826d046e0a043758137039106161338217095200d4628840914fd05f605b828300ce0b6c01c40d78aee035a0bdc525006101ae1c4806b08b6115c4694177817e15ea0b8ca81051505a62b0854082cf04c40364165962a2eaa0b1c23f02890586343805f0d29056610e8298822326a408884091365010e0218933186a24da0abc1451502003a014c0290dc9001e2818006828f02bc11740d1868a034422641078ab2041a072c0e50ded032623280c8816f051c05b41538a9a00fa018c067006105462c381e281d703ac1b2411389aa07b2054c54d0ab2040c1438409150102260898089015203fa06dc2b301b504d618583f8821b054c0a8815b118901de29080768017280c005400d801a16ac35a400d8cc62f042d686630a06052c006841e81cf0a3c086407f8b0208e403f40c5863e026a031c5ad001b1574293833300c600342c08bfb03d603140e8823f0516113c022816b01ba050c0468180818b1604293833300c600340f58bfb02d6051422780dd006601be487815511ad00362c08237001a1c8413b8a6f159a00bc01e89b71612039a006c5810ac208dc006872100de2b34017803b007e004403f80a917ea05dc13682b5019a12a40624063826a055c2c080630a4e1a5c0ac8bbd047e0744145858101722a0407f808d03c62a1401e87210d11056620d8ac90d11055e09a85ad0b02018c0ab823f03a20a2c09d8999051e149c2c0855d01722fec02283b3028602340f18a85007a1c84000810d0cfd055e09a85ad0b02018c14c816f034605ac2ae85270b02055c20d81e1153a22840468119006a0f040a082fe82af05ac2ae8581028a07ac1838153920e05544674135826a09dc33c414d808a0b3a09cc5ad02d504d609984550a4e140c09a841f000d04d633c832915d206640748a07053104ce2d68000801b0034564412f839e2f72095c0ff0175048624f8298820f280c1df8121020e0442094c1d1170d0036233847d090211e400640798a0202dc0c24027804e01e2044c02701110036013800c805b009c0164127804e055a036c02700d9049601382c28017009c0054121804e0b3208ec02704f104660138240822f009c1394115804e09c2089c02704c50446013825a821f009c1b94109804e07d2083c02704a9041601382188207009c10940ff804e083a07ec027041503be013820881d7009c10240df804e07e2066c02703b1032e01381ca804b009c012404b804e012a021c04312ea11744b8404388b225b2020c5a70001009e3208043008209dc013407981de01e40a040998b160eaa044c56104c600d2019c165000100c602a808880031b5400080330c861a3c12a80b880031a3c36280330852037c00086b3051e167c1498099076a1b5c338835b184a0334018863909a628ba000c0cb00661a040008ae4819700cc22685a30da900ce332868f03a208fc07e80cb0d4e1b1434786650daa1acc2d189990dae0a3c01940cb8cca1a3c0e8858701be27f436b80cb0a121aec07f86c505a61b5434e816301d503fe347823f0cca074407ec6d50a0602e42ae828b08121632065c68f13fa1b5c33280cb01d71b4406f8999052619c403e868103161b3a074c5810176102456440e18812050a06fc6d30b561b52064c31700ba0cdc064817706420db401c40db803a0adc1ea40d7805e2732006c00d0915034e5db8ad681a3103405d40cf96020dfc28e8c1c819b18b42db863d184900362d6800c805b0c4c016400d88fa0032000c0010379012600080488193000429a40c7800205f2062c001036502fe000812e8153000405440bd8002054a05dc00101d102e60008c36816f000460840af8002049a056c00117f102ae00082a0814b000416340a1800202ea04fc0010209026e00081b8811f00040ef40878002097a017c001005d021600085dc80ff00045ff4077800218ca038c00117cd01be0008c0c80d3000428c40678002129a031c00115bd017e0008bf080ab000403b40518002274a027c00113b501160008ac2807f0004127403d800226f201dc00113b100e600084ee806b00042ad403388761d8c1d68c268063089428983b50b2e18ec31c85e90c02184c58383ff07fa133c29581a917ad004e21d87070ec5003600684190d961a54009849b001a00c431d86390c2600cc35b8c070d5500ce310856708820c7c2d786870dbe2fd425a848d0cd60b5c0c58a0718860302018c0130936003401886ab087616444ff819f0522016433a40318ace1b7c2b48c09046219d2009c455001a106419985af09361b2c37085090d6e1b0434a8029076a0c742b580c9182a2f1c31a813b0c76))) (q (q (ReplayFast.packedGroup 6 0x109c210806902d9002611b8277159a09b40018183031213e42b0803f024a012c26f84eb0af6003c0ba80730e11001609681668007001c13b82370ac2040400881690af6169400284c3098e000c58e82b9004213ac2c281ef01f2108402e80da8007001c00882770ac215ec29984c9098616940028169035608dc08084f9159a09b44e581ef000602ec01e803b007201740bf8bc88007001c56685850842000c42c8839103621840bc87f310d21f6401580c30011004613b8237020204c409a8073002203e45668016802309dc11b8101026200bc26f84f902ea0fe2007c30b15c500362d88007801a005400385ad083e032a006c0150172005400e81db002a00740ee81d7001e01fc2c082390156158406b8501158e004400f800d01220d2c02e818d007e15d40cd400d802216ac2d6822f0036001c00a800d027207340ae80e507d2199200fc01b000e2a0200ec00f002a08e400d800702e1006e0078015047215840828011000e14045638bbd02e6160402f80f1022a05f41dd80fd00fe02ac06b801b067e044c0c6857503362b340a980c907c5006e0078015047215840828011000e14045638bbd02e607542c080d7022a16ac02f80ef028e01ac03a807b00fe04e41a980d9056a049c2bd401580221982007c00f0b5a05ac00a801f049900562d18b3d000e16b400d855d0b0201140a1844f001e05ac2d580110029006e00385ad02d603842d58011003603dc4e2805b1316090c079401b8aba001c00785ad02d616ac0088581030203740228143002b00540bd822f045602ca00ac00f0b5a05ac04c400f800e1604007807502861574022400f8036004440085ad02d6160400e80bd0b461574011805d002a0254007823f00a200940998043020a1c3a012c0070b5a113c226831f07ae0e0200ac01d004616b42ae816b0b020154045858b0029008e0088581012e02442808054803b138c5c3801b80221baa00cc105020604ec073401180321574008800702ad00662d6816b000e168c2d68011003203842d580010cfe19f4342804d00c619e200cc7210346281c2d580190b4615742c0823717ea09dc4db803b01f22b340908b088033160400c823701ad00662d1855d0022001c2d685810486029422680e100dd004600c800702c6004409486768033168c00c83bd0b02008a00cc0190b5a001c20f80b080330064031801d0035008e2ae8034803b0744145401b8b561a4a00cc503000e16b42c0813b028a29fc55b814300ce293403a81c9051e07cc0e08123006a30cc29c83b3083e018c000813f0dc5004628180070b0215845648019046e004401a820301560ef41dd801b01fe0334084809f064a047c0578a85007a1c8200cc0250a06008c0978ac90b5a160400e801903a604240f98539011e033402440258046140c09785810255008e2c080bb00372b2400385ad0b020ef41dd8011004a023420f40118046006c04440078b46001c33686970d1203a450340078b5a00cc0b580010022001c2ae85ab17f60e9c0a48931005a250421a81bb0d1a19ec1dc802705022a4a016c5ad000e052400080110b0210a422883b901760bdc4cf40278aba0212008c28f0346001c00889a30b5a16ac1d3816b003e05240f4401f8aba16040384015814e035461980fa802300442d6840502d615740298b3d043d00462d585ad003e168c0a58007182e0b7c1d3828f02d600b409980270b5a05ac0368007182e0e9c2c0858903460054375801114d900b62d6816b003e001c60b82df074e0a3c2c083b9004e0a6c1ef8571010d009e14785770535007e08e813d051e2bf406f811100f2045a00ac4ed09c20cbc19684a10232011c1e08034800f00542c0855d0b5607ac2d5855d000e0054566841b065216b400f8027005a101455d80e300ca017413d80c100620c4c0a082eb00f614740514031800e00b4202855d0b0226a4035402d802a2b342d18329005a2ba4094829915c900b613b8a6f002a2b3404180150496001c2d585ad065200b407c841b04f60194566801f004e15742d185810326061c01880bf0572041c08d4031803e2fd2016c581078202ea00fc0150b0200ba00ac7210aba00542d1800708360ca42d685810062007c2228403009e2b4c387800f012e024c2818ae903a607ec14c8378803f001c07685ab0aba005420d83290b5a160400f802d0172102408e402d805a0b3c4cd870f00ae033a018c55d0b5a001c0b5824d0812003c33b4027888a2a9200ac721002a16b4003816b083616042c58027043e0db455580c6804f005401380070b1616ac20d83290b5a160407a8bad16222dbc555803715aa031c5748c231326006c5f98bb702c9009e2d580150b5a001c20d8329004e2ba433b80d302a1009e00385ad02d60934204858b0b56157400a841b0652160450c80b303ca1494018809b005a02dc01380a102ed00562d6801501da00042d6816b043e057a00ac081002a001c292832915d216b40b5841b0b02087c2c580ac8103168c0038081053202e42048403023902062ae85ad02d6160403c814b021a053410d4079815202e2003c99d065216b42c085a3000e2a742d580d1082610440a783c1004a0b3c040807b01d62ba42928015135601e450c8309013a056405a40eb8b5a00cc0b5829902962bdc564822f0456247a068c32901a210542ac85a30b5a) (ReplayFast.packedGroup 4 0x8c02c819f018a007c0098024800700a4010801d004e001c2b583b7063a18d40128627001e005c26984cf09a20c6c513857d002218ec09d85050bd2000c0068455000a161c11f81d115060a344e3802300560a3c00d852b17ae071c583400d80520032001c02d0006005200bc027004200745ce8bc70a26143c011802f0035000e00180168057149c015402f8eb6005a006c527001900b62d78016803b0074014c5a7005e1694014802b005a180400b8001001e00c4012838f06ee12d452f80148063003c2d28029005600b430080170046143459f801100ee0012017c5a5005200ac0168601002e008c286800909e214b400285a700022cfc017402d808200142d28017005a0e44017c011071e009403b800e805b00140178429005a008421689fd004900b600f84550c3e00cc23183e9004e0ee4016402f8c3e118422a8032805308c4002400b8472002a003c007005100b600381608057001c5ed4027800e1b02012c0070d55008e00386748043001c365401f800e1ada00ec0070dc9006e00386de802f001c3704015800e1a1a008c0070d41003e003866a8013001c36d4005800e1a52001c27714e6001c00185a50306062413b84f9046e1584566826d000a00fc00484eb0b0a0184116870f03e21084087806c800b001c09880050af6)) (q (ReplayFast.packedGroup 2 0x1804279801d052214ac28589e3096a009453b819e8013008400f8401027604a2003c01d0042003c0038009001a0092004c0130046003c282801d000a161c0e889c7003601f4004818b0029004e0078505002603140024013801e009400e8021000e003661386390c26301c00f40078a0a008400e8291000a) (q (ReplayFast.packedGroup 1 0xa2c09e800b0029000600e80210006001c0168001000a08fc00f83b5002a158400c4007801e001c0018005002200240068231004500362db863d0c2a) (ReplayFast.packedGroup 0 0xa003c000823f03a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16970 : (runProg 6 (evenMask 217) (s16970,get4 s16970 0) p16970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h91 h96 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u14 Z1503 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1512 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1514 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1516 14) 30) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s16970 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6314,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1153,(R Z2320 u46 46),Z3651⟩,⟨⟨(R u65 Z218 65),Z6739,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1485,(R u128 Z2496 128),(R (R (R Z4945 u15 15) u26 26) u79 79)⟩,⟨⟨Z493,Z7280,Z493,Z493⟩,(R u4 Z1836 4),(R u117 Z2787 117),(R (R Z5176 u22 22) u62 62)⟩,⟨⟨(R (R Z890 u22 22) u26 26),(R Z7833 u46 46),(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,Z2026,(R u121 (R u117 Z3136 117) 121),Z5986⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6402,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1181,(R (R Z2397 u78 78) u106 106),Z3789⟩,⟨⟨(R Z306 u15 15),(R Z6852 u46 46),(R Z306 u15 15),(R Z306 u15 15)⟩,(R u32 Z1611 32),Z2611,(R (R (R Z5000 u15 15) u62 62) u79 79)⟩,⟨⟨(R u4 Z564 4),Z7428,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u117 Z1903 117),(R u117 Z2846 117),(R Z5538 u29 29)⟩,⟨(R u91 Z961 91),Z2061,(R Z3263 u123 123),Z6074⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6522,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u121 (R u91 Z1276 91) 121),Z2432,(R (R (R Z4060 u15 15) u26 26) u79 79)⟩,⟨⟨(R u4 Z352 4),Z7048,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1729,(R u124 Z2694 124),(R (R (R Z5027 u15 15) u62 62) u79 79)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z7476,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1962,(R u128 Z2902 128),Z5720⟩,⟨(R u68 Z1008 68),(R u121 Z2128 121),Z3357,(R Z6154 u46 46)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6660 u46 46),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u91 Z1372 91),(R (R Z2478 u46 46) u64 64),(R (R (R (R Z4907 u15 15) u22 22) u29 29) u79 79)⟩,⟨⟨(R u65 Z415 65),Z7164,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1790,(R u117 Z2744 117),(R (R (R Z5052 u15 15) u62 62) u79 79)⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z7678 u46 46),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,Z1986,(R u124 (R u121 Z2976 121) 124),Z5796⟩,⟨Z1105,(R Z2239 u123 123),Z3500,Z6234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6330,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1161,Z2328,Z3725⟩,⟨⟨(R Z251 u22 22),Z6749,(R Z251 u22 22),(R Z251 u22 22)⟩,(R Z1497 u94 94),(R u128 Z2500 128),(R (R (R Z4951 u15 15) u26 26) u79 79)⟩,⟨⟨Z523,Z7301,Z523,Z523⟩,(R u68 Z1851 68),(R u53 Z2808 53),(R (R Z5334 u26 26) u29 29)⟩,⟨⟨Z901,(R Z7843 u46 46),Z901,Z901⟩,Z2030,(R u128 Z3196 128),Z6010⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6438,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1209,Z2401,Z3829⟩,⟨⟨Z330,Z6940,Z330,Z330⟩,(R u32 (R u30 Z1618 30) 32),Z2646,(R (R Z5008 u15 15) u79 79)⟩,⟨⟨(R u68 Z580 68),Z7438,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u117 Z1911 117),Z2878,(R Z5568 u29 29)⟩,⟨(R u4 Z976 4),Z2078,(R u128 Z3298 128),Z6090⟩⟩,⟨⟨⟨(R u4 Z153 4),Z6606,(R u4 Z153 4),(R u4 Z153 4)⟩,Z1316,Z2448,(R Z4175 u22 22)⟩,⟨⟨(R u68 Z366 68),(R Z7064 u46 46),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1744,(R u124 Z2710 124),(R (R Z5032 u15 15) u79 79)⟩,⟨⟨(R Z650 u78 78),(R Z7484 u46 46),(R Z650 u78 78),(R Z650 u78 78)⟩,Z1966,Z2908,Z5734⟩,⟨(R u68 Z1015 68),Z2194,Z3385,Z6182⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z6676 u46 46),(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R u91 Z1389 91) u123 123),Z2484,(R (R (R Z4917 u15 15) u22 22) u79 79)⟩,⟨⟨(R u65 Z424 65),Z7191,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1814,(R u117 Z2749 117),(R Z5064 u22 22)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z7719 u46 46),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z2009,(R u57 Z3010 57),(R Z5816 u62 62)⟩,⟨Z1118,Z2243,Z3540,Z6262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6350,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1166,Z2342,Z3733⟩,⟨⟨(R Z275 u78 78),Z6774,(R Z275 u78 78),(R Z275 u78 78)⟩,(R u32 Z1562 32),(R u121 (R u117 Z2544 117) 121),(R (R (R Z4974 u15 15) u29 29) u79 79)⟩,⟨⟨(R u4 Z548 4),(R Z7339 u46 46),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u68 Z1859 68),(R u53 Z2820 53),(R (R Z5401 u26 26) u62 62)⟩,⟨Z914,Z2044,(R Z3232 u64 64),Z6030⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6466,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1232 u96 96),Z2406,Z3868⟩,⟨⟨(R u4 Z335 4),Z6986,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u1 Z1663 1),(R Z2661 u123 123),(R (R (R Z5013 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z587 68),Z7455,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1919,(R Z2885 u64 64),Z5674⟩,⟨(R u4 Z986 4),Z2082,(R u128 (R Z3314 u96 96) 128),Z6110⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6622,(R u68 Z160 68),(R u68 Z160 68)⟩,Z1330,(R Z2452 u79 79),Z4596⟩,⟨⟨(R u68 Z373 68),Z7076,(R u68 Z373 68),(R u68 Z373 68)⟩,(R Z1762 u106 106),(R u53 Z2728 53),(R (R Z5037 u15 15) u79 79)⟩,⟨⟨(R u30 (R u14 Z655 14) 30),(R Z7601 u46 46),(R u30 (R u14 Z655 14) 30),(R u30 (R u14 Z655 14) 30)⟩,Z1972,(R u121 Z2939 121),(R Z5754 u106 106)⟩,⟨(R u117 Z1058 117),Z2220,Z3425,Z6206⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z6694 u46 46),(R u1 Z186 1),(R u1 Z186 1)⟩,(R (R u91 Z1393 91) u123 123),(R u128 Z2488 128),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨(R u65 Z431 65),Z7212,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1818,(R u53 Z2754 53),(R (R Z5150 u22 22) u106 106)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z7784,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z2014,(R u128 (R u124 Z3091 124) 128),Z5954⟩,⟨(R Z1126 u94 94),(R u124 Z2274 124),Z3614,(R Z6278 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6386 u46 46),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1174,Z2376,Z3754⟩,⟨⟨Z281,Z6787,Z281,Z281⟩,(R (R Z1603 u79 79) u96 96),Z2598,(R (R Z4991 u15 15) u79 79)⟩,⟨⟨(R u4 Z557 4),Z7405,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u68 Z1864 68),(R u117 Z2836 117),(R Z5521 u29 29)⟩,⟨(R Z941 u27 27),Z2055,Z3237,Z6046⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z6480 u46 46),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u121 Z1268 121),Z2413,Z3882⟩,⟨⟨(R u4 Z345 4),(R Z7023 u46 46),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u65 Z1700 65),Z2670,(R (R Z5021 u15 15) u79 79)⟩,⟨⟨Z595,Z7462,Z595,Z595⟩,Z1954,(R u128 Z2894 128),(R Z5708 u106 106)⟩,⟨(R u68 Z999 68),(R u121 Z2121 121),Z3351,Z6138⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z6640 u46 46),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1338,Z2461,Z4676⟩,⟨⟨Z384,(R Z7114 u46 46),Z384,Z384⟩,Z1782,(R u117 Z2740 117),(R (R Z5042 u15 15) u79 79)⟩,⟨⟨(R u14 Z663 14),Z7641,(R u14 Z663 14),(R u14 Z663 14)⟩,Z1976,(R u121 Z2944 121),(R Z5768 u106 106)⟩,⟨(R u117 Z1065 117),Z2228,Z3489,(R Z6220 u46 46)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6727 u46 46),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u124 (R u91 Z1429 91) 124),(R u128 Z2492 128),(R (R (R Z4940 u15 15) u26 26) u79 79)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z7245,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u4 Z1828 4),(R u117 Z2783 117),(R Z5164 u22 22)⟩,⟨⟨Z859,Z7806,Z859,Z859⟩,Z2022,(R u124 Z3098 124),Z5970⟩,⟨Z1134,(R Z2290 u106 106),Z3644,Z6294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6318,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1157,Z2322,Z3689⟩,⟨⟨(R u65 Z219 65),Z6742,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1487,(R u128 Z2497 128),(R (R (R Z4947 u15 15) u26 26) u79 79)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z7290,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,(R u4 Z1837 4),(R u117 Z2788 117),(R Z5177 u22 22)⟩,⟨⟨Z895,Z7834,Z895,Z895⟩,Z2027,(R u121 (R u117 Z3142 117) 121),Z5998⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6418,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,(R Z2398 u78 78),Z3794⟩,⟨⟨Z323,Z6886,Z323,Z323⟩,(R u32 Z1612 32),Z2623,(R (R Z5003 u15 15) u79 79)⟩,⟨⟨(R u4 Z566 4),(R Z7430 u46 46),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u117 Z1905 117),(R u117 Z2847 117),(R (R (R Z5549 u29 29) u62 62) u106 106)⟩,⟨Z966,Z2067,(R u128 (R u124 Z3291 124) 128),Z6078⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6570,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u121 (R u91 Z1277 91) 121),Z2435,(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R u4 Z353 4),Z7053,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1734,(R u124 Z2697 124),(R (R Z5028 u15 15) u79 79)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z7477,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,Z1963,(R u128 Z2903 128),Z5724⟩,⟨(R u68 Z1010 68),(R Z2131 u106 106),Z3359,Z6158⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6662,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u91 Z1373 91),(R (R Z2480 u46 46) u64 64),(R (R (R (R Z4911 u15 15) u22 22) u79 79) u106 106)⟩,⟨⟨(R u65 Z418 65),(R Z7167 u46 46),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1803,(R u117 Z2745 117),(R (R Z5053 u15 15) u79 79)⟩,⟨⟨(R u14 Z773 14),(R Z7682 u46 46),(R u14 Z773 14),(R u14 Z773 14)⟩,Z1995,(R u121 Z2977 121),Z5801⟩,⟨Z1108,(R Z2240 u123 123),Z3503,Z6238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6334 u46 46),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1163,Z2330,Z3727⟩,⟨⟨Z258,Z6761,Z258,Z258⟩,(R Z1498 u94 94),Z2502,(R (R (R Z4967 u15 15) u29 29) u79 79)⟩,⟨⟨(R u91 Z529 91),Z7302,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u68 Z1853 68),(R u53 Z2809 53),(R (R (R Z5338 u26 26) u29 29) u62 62)⟩,⟨Z908,Z2032,(R u128 Z3198 128),(R Z6014 u46 46)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6442,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1212,Z2402,Z3830⟩,⟨⟨(R Z332 u79 79),(R Z6942 u46 46),(R Z332 u79 79),(R Z332 u79 79)⟩,(R u32 (R u30 Z1620 30) 32),Z2649,(R (R (R Z5010 u15 15) u62 62) u79 79)⟩,⟨⟨(R u68 Z581 68),(R Z7440 u46 46),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u117 Z1913 117),(R Z2881 u64 64),(R (R Z5570 u29 29) u62 62)⟩,⟨(R u4 Z980 4),Z2079,(R u128 (R u124 Z3301 124) 128),Z6094⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6610,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1322,(R Z2449 u79 79),(R Z4291 u26 26)⟩,⟨⟨(R u68 Z367 68),Z7070,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1750,Z2715,(R (R (R Z5034 u15 15) u62 62) u79 79)⟩,⟨⟨(R Z651 u79 79),(R Z7518 u46 46),(R Z651 u79 79),(R Z651 u79 79)⟩,Z1968,(R u121 Z2932 121),Z5737⟩,⟨(R u68 Z1016 68),Z2196,Z3386,Z6186⟩⟩,⟨⟨⟨Z175,Z6678,Z175,Z175⟩,(R (R u91 Z1390 91) u123 123),Z2485,(R (R (R (R Z4919 u15 15) u22 22) u62 62) u79 79)⟩,⟨⟨(R u65 Z427 65),Z7196,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1815,(R u117 Z2750 117),(R (R (R Z5074 u22 22) u26 26) u29 29)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z7727 u46 46),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,Z2010,(R u57 Z3011 57),Z5822⟩,⟨Z1121,Z2264,Z3550,Z6266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6354,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1167,Z2345,Z3735⟩,⟨⟨(R Z276 u78 78),(R Z6775 u46 46),(R Z276 u78 78),(R Z276 u78 78)⟩,(R u91 Z1590 91),(R u121 (R u117 Z2550 117) 121),(R (R (R Z4975 u15 15) u29 29) u79 79)⟩,⟨⟨(R u4 Z551 4),(R Z7366 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u68 Z1860 68),(R u53 Z2821 53),(R Z5403 u26 26)⟩,⟨Z917,Z2050,(R Z3233 u64 64),Z6034⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6470,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1233 u96 96),Z2407,Z3875⟩,⟨⟨(R u4 Z339 4),(R Z7005 u46 46),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u65 Z1689 65),(R Z2665 u123 123),(R (R (R Z5014 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z589 68),Z7456,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1924,(R u128 Z2890 128),Z5675⟩,⟨(R u4 Z987 4),Z2083,Z3325,Z6114⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6630,(R u68 Z161 68),(R u68 Z161 68)⟩,(R Z1335 u94 94),(R Z2453 u79 79),Z4600⟩,⟨⟨(R u68 Z377 68),Z7077,(R u68 Z377 68),(R u68 Z377 68)⟩,(R Z1763 u106 106),(R u53 Z2735 53),(R (R Z5038 u15 15) u79 79)⟩,⟨⟨(R u14 Z657 14),(R Z7619 u46 46),(R u14 Z657 14),(R u14 Z657 14)⟩,Z1973,(R u121 Z2940 121),(R Z5755 u106 106)⟩,⟨(R u117 Z1059 117),Z2222,Z3427,Z6210⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6702,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1394,Z2489,(R (R Z4933 u15 15) u79 79)⟩,⟨⟨Z436,Z7224,Z436,Z436⟩,(R u4 Z1822 4),(R u53 Z2756 53),(R Z5157 u22 22)⟩,⟨⟨(R u1 Z814 1),(R Z7787 u46 46),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2016,(R u128 (R u124 Z3095 124) 128),Z5958⟩,⟨(R Z1127 u94 94),(R u124 Z2276 124),Z3633,(R Z6280 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6388 u46 46),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1177,Z2382,Z3756⟩,⟨⟨(R Z302 u15 15),Z6788,(R Z302 u15 15),(R Z302 u15 15)⟩,(R u32 (R u30 Z1607 30) 32),Z2602,(R (R Z4993 u15 15) u79 79)⟩,⟨⟨(R u4 Z560 4),Z7417,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u53 Z1879 53),(R u117 Z2843 117),(R Z5525 u29 29)⟩,⟨(R Z942 u27 27),Z2056,(R u128 Z3245 128),Z6050⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6486,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u121 Z1270 121),Z2415,Z3884⟩,⟨⟨(R u4 Z346 4),Z7028,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u65 Z1703 65),Z2672,(R (R Z5022 u15 15) u79 79)⟩,⟨⟨Z599,(R Z7464 u46 46),Z599,Z599⟩,Z1957,Z2897,Z5717⟩,⟨(R u68 Z1002 68),(R u121 Z2123 121),Z3352,Z6142⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6642,(R u68 Z165 68),(R u68 Z165 68)⟩,(R Z1339 u94 94),Z2463,Z4679⟩,⟨⟨Z387,(R Z7141 u46 46),Z387,Z387⟩,Z1787,(R u117 Z2741 117),(R (R (R Z5045 u15 15) u62 62) u79 79)⟩,⟨⟨(R u30 (R u14 Z664 14) 30),(R Z7656 u46 46),(R u30 (R u14 Z664 14) 30),(R u30 (R u14 Z664 14) 30)⟩,Z1977,(R (R u121 Z2945 121) u123 123),Z5789⟩,⟨(R u117 Z1067 117),Z2233,Z3491,Z6222⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6732,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u124 (R u91 Z1430 91) 124),Z2493,(R (R (R Z4941 u15 15) u26 26) u79 79)⟩,⟨⟨(R Z490 u106 106),Z7262,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u4 Z1831 4),(R u117 Z2784 117),(R Z5165 u22 22)⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z7810,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,Z2023,(R u124 (R Z3102 u123 123) 124),Z5974⟩,⟨Z1135,Z2295,Z3645,Z6298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6322,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1158,Z2325,Z3691⟩,⟨⟨Z225,(R Z6744 u46 46),Z225,Z225⟩,(R Z1495 u94 94),Z2498,(R (R (R Z4948 u15 15) u26 26) u79 79)⟩,⟨⟨(R Z515 u15 15),Z7295,(R Z515 u15 15),(R Z515 u15 15)⟩,(R u4 Z1838 4),(R u117 Z2789 117),(R Z5266 u62 62)⟩,⟨⟨Z897,(R Z7837 u46 46),Z897,Z897⟩,Z2028,(R u121 (R u117 Z3148 117) 121),Z6002⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6422,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u32 Z1191 32),(R (R Z2399 u78 78) u106 106),Z3823⟩,⟨⟨(R Z328 u79 79),Z6914,(R Z328 u79 79),(R Z328 u79 79)⟩,(R u32 Z1614 32),Z2634,(R (R Z5004 u15 15) u79 79)⟩,⟨⟨(R u68 Z574 68),Z7431,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u117 Z1907 117),(R u117 Z2848 117),(R (R Z5557 u29 29) u62 62)⟩,⟨Z970,Z2071,(R u128 (R u124 Z3295 124) 128),Z6082⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6578,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u121 Z1279 121),Z2438,(R Z4143 u22 22)⟩,⟨⟨(R u68 Z361 68),Z7059,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1735,(R u124 Z2706 124),(R (R Z5029 u15 15) u79 79)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z7479 u46 46),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,Z1964,Z2904,Z5725⟩,⟨(R u68 Z1012 68),Z2151,Z3375,Z6162⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6666,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u91 Z1375 91),Z2482,(R (R (R Z4914 u15 15) u22 22) u79 79)⟩,⟨⟨(R u65 Z421 65),(R Z7168 u46 46),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1808,(R u117 Z2747 117),(R (R (R Z5056 u15 15) u62 62) u79 79)⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z7699,(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,Z2005,(R u121 Z2979 121),Z5802⟩,⟨Z1114,(R Z2241 u123 123),Z3505,Z6242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6338,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1164,Z2334,Z3729⟩,⟨⟨Z264,Z6764,Z264,Z264⟩,Z1499,(R u57 (R u53 Z2518 53) 57),(R (R (R Z4968 u15 15) u29 29) u79 79)⟩,⟨⟨(R u91 Z535 91),(R Z7303 u46 46),(R u91 Z535 91),(R u91 Z535 91)⟩,(R u68 Z1854 68),(R u53 Z2810 53),(R Z5369 u26 26)⟩,⟨Z911,Z2033,(R Z3209 u94 94),Z6018⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6450,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1224,Z2403,Z3854⟩,⟨⟨(R Z333 u79 79),(R Z6967 u46 46),(R Z333 u79 79),(R Z333 u79 79)⟩,(R u32 Z1623 32),Z2658,(R (R Z5011 u15 15) u79 79)⟩,⟨⟨(R u68 Z583 68),Z7441,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u117 Z1914 117),(R Z2883 u64 64),(R (R Z5586 u29 29) u62 62)⟩,⟨(R u4 Z982 4),Z2080,(R u128 (R u124 Z3302 124) 128),Z6102⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z6614 u46 46),(R u4 Z155 4),(R u4 Z155 4)⟩,Z1328,(R Z2450 u79 79),Z4499⟩,⟨⟨(R u68 Z371 68),Z7071,(R u68 Z371 68),(R u68 Z371 68)⟩,(R Z1760 u106 106),(R u53 Z2721 53),(R (R Z5035 u15 15) u79 79)⟩,⟨⟨(R u14 Z653 14),(R Z7553 u46 46),(R u14 Z653 14),(R u14 Z653 14)⟩,Z1970,(R u121 Z2933 121),Z5738⟩,⟨(R u117 Z1053 117),Z2198,Z3422,Z6190⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6682,(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R u91 Z1391 91) u123 123),(R u128 Z2486 128),(R (R (R Z4920 u15 15) u22 22) u79 79)⟩,⟨⟨(R u65 Z428 65),Z7197,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1816,(R u117 Z2751 117),(R (R Z5084 u22 22) u26 26)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z7782,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,Z2011,(R u128 (R u124 Z3089 124) 128),(R Z5837 u62 62)⟩,⟨(R Z1124 u94 94),(R Z2267 u60 60),Z3585,Z6270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6370,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1172,Z2346,Z3738⟩,⟨⟨(R Z279 u78 78),Z6781,(R Z279 u78 78),(R Z279 u78 78)⟩,(R u91 Z1592 91),(R u121 (R u117 Z2551 117) 121),(R (R (R (R Z4977 u15 15) u29 29) u62 62) u79 79)⟩,⟨⟨(R u4 Z554 4),(R Z7384 u46 46),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1862 68),(R u117 Z2833 117),(R Z5404 u26 26)⟩,⟨(R Z938 u27 27),Z2052,(R Z3234 u64 64),Z6038⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6474,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R Z1234 u96 96),Z2409,Z3880⟩,⟨⟨(R u4 Z340 4),Z7017,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u65 Z1694 65),Z2666,(R (R (R Z5017 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z590 68),(R Z7457 u46 46),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1937,Z2891,Z5676⟩,⟨(R u4 Z989 4),(R u57 Z2089 57),Z3331,Z6122⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6634,(R u68 Z162 68),(R u68 Z162 68)⟩,(R Z1336 u94 94),Z2454,Z4602⟩,⟨⟨(R u68 Z378 68),(R Z7078 u46 46),(R u68 Z378 68),(R u68 Z378 68)⟩,(R Z1764 u106 106),(R u117 Z2737 117),(R (R (R Z5040 u15 15) u62 62) u79 79)⟩,⟨⟨(R u30 (R u14 Z658 14) 30),Z7637,(R u30 (R u14 Z658 14) 30),(R u30 (R u14 Z658 14) 30)⟩,Z1974,(R u121 Z2942 121),(R Z5756 u106 106)⟩,⟨(R u117 Z1062 117),Z2224,Z3430,Z6214⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6716,(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R (R Z1418 u26 26) u27 27) u60 60),(R u128 Z2490 128),(R (R (R Z4935 u15 15) u62 62) u79 79)⟩,⟨⟨Z440,Z7235,Z440,Z440⟩,(R u4 Z1825 4),(R u117 Z2780 117),(R Z5158 u22 22)⟩,⟨⟨(R u65 Z840 65),Z7788,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2018,(R u128 (R u124 Z3096 124) 128),Z5962⟩,⟨(R Z1128 u94 94),(R u124 Z2278 124),Z3639,Z6282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6390,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1178,(R Z2395 u106 106),Z3758⟩,⟨⟨(R Z303 u15 15),(R Z6789 u46 46),(R Z303 u15 15),(R Z303 u15 15)⟩,(R u32 (R u30 Z1608 30) 32),Z2607,(R (R Z4995 u15 15) u79 79)⟩,⟨⟨(R u4 Z561 4),Z7423,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u53 Z1885 53),(R u117 Z2844 117),(R Z5528 u29 29)⟩,⟨(R u91 Z954 91),Z2058,(R u128 Z3246 128),Z6054⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z6498,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u121 Z1271 121),Z2418,Z3885⟩,⟨⟨(R u4 Z347 4),Z7038,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1712,Z2678,(R (R Z5023 u15 15) u79 79)⟩,⟨⟨Z644,Z7468,Z644,Z644⟩,Z1959,(R u128 Z2899 128),Z5718⟩,⟨(R u68 Z1004 68),(R u121 Z2125 121),Z3353,Z6146⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6654,(R u68 Z168 68),(R u68 Z168 68)⟩,(R Z1340 u94 94),Z2472,(R (R (R Z4904 u15 15) u22 22) u79 79)⟩,⟨⟨(R u1 Z389 1),(R Z7159 u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1788,(R u117 Z2742 117),(R (R Z5047 u15 15) u79 79)⟩,⟨⟨(R u30 (R u14 Z666 14) 30),Z7658,(R u30 (R u14 Z666 14) 30),(R u30 (R u14 Z666 14) 30)⟩,Z1982,(R u124 (R u121 Z2973 121) 124),(R Z5794 u62 62)⟩,⟨(R u117 Z1069 117),(R Z2236 u123 123),Z3495,Z6224⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6733,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u124 Z1435 124),(R u128 Z2494 128),(R (R (R Z4943 u15 15) u26 26) u79 79)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z7269,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u4 Z1833 4),(R u117 Z2785 117),(R Z5171 u22 22)⟩,⟨⟨(R Z887 u22 22),(R Z7819 u46 46),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2024,(R u57 (R u53 Z3116 53) 57),Z5978⟩,⟨Z1137,(R Z2316 u46 46),Z3647,Z6302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6326,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1160,Z2326,Z3696⟩,⟨⟨(R u14 Z243 14),Z6745,(R u14 Z243 14),(R u14 Z243 14)⟩,(R Z1496 u94 94),(R u128 Z2499 128),(R (R (R (R Z4950 u15 15) u26 26) u62 62) u79 79)⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z7298,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,(R u68 Z1848 68),(R u53 Z2807 53),(R Z5283 u62 62)⟩,⟨⟨Z899,(R Z7838 u46 46),Z899,Z899⟩,Z2029,(R u121 (R u117 Z3149 117) 121),Z6006⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z6434 u46 46),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1205 u22 22),(R (R Z2400 u78 78) u106 106),Z3826⟩,⟨⟨(R Z329 u79 79),Z6917,(R Z329 u79 79),(R Z329 u79 79)⟩,(R u32 (R u30 Z1617 30) 32),Z2645,(R (R Z5005 u15 15) u79 79)⟩,⟨⟨(R u68 Z577 68),Z7432,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u117 Z1909 117),Z2859,(R (R Z5564 u29 29) u62 62)⟩,⟨(R u4 Z973 4),Z2077,(R u128 (R u124 Z3296 124) 128),(R Z6086 u46 46)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z6602,(R u4 Z152 4),(R u4 Z152 4)⟩,(R u121 Z1280 121),Z2441,(R Z4167 u22 22)⟩,⟨⟨(R u68 Z365 68),Z7062,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1736,(R u124 Z2709 124),(R (R Z5030 u15 15) u79 79)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z7483 u46 46),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,Z1965,(R u128 Z2905 128),Z5731⟩,⟨(R u68 Z1013 68),Z2189,Z3382,Z6174⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6674 u46 46),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u91 Z1378 91),(R u128 Z2483 128),(R (R (R Z4916 u15 15) u22 22) u79 79)⟩,⟨⟨(R u65 Z422 65),Z7173,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1813,(R u117 Z2748 117),(R (R Z5057 u22 22) u26 26)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z7703,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,Z2008,(R u121 Z2981 121),(R Z5809 u62 62)⟩,⟨Z1115,Z2242,Z3506,Z6246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6342,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1165,Z2336,Z3732⟩,⟨⟨Z270,Z6767,Z270,Z270⟩,Z1553,(R u121 (R u117 Z2538 117) 121),(R (R (R Z4972 u15 15) u29 29) u79 79)⟩,⟨⟨(R Z541 u79 79),Z7304,(R Z541 u79 79),(R Z541 u79 79)⟩,(R u68 Z1857 68),(R u53 Z2817 53),(R Z5397 u26 26)⟩,⟨Z913,Z2038,Z3211,Z6022⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6462,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R Z1230 u96 96),Z2404,Z3866⟩,⟨⟨Z334,(R Z6978 u46 46),Z334,Z334⟩,(R (R u32 Z1631 32) u64 64),(R Z2660 u123 123),(R (R (R Z5012 u15 15) u79 79) u106 106)⟩,⟨⟨(R u68 Z586 68),Z7442,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u117 Z1917 117),(R Z2884 u64 64),(R Z5664 u106 106)⟩,⟨(R u4 Z984 4),Z2081,(R u128 (R u124 Z3307 124) 128),Z6106⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6618,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1329,(R Z2451 u79 79),Z4520⟩,⟨⟨(R u68 Z372 68),Z7073,(R u68 Z372 68),(R u68 Z372 68)⟩,Z1761,(R u53 Z2724 53),(R (R Z5036 u15 15) u79 79)⟩,⟨⟨(R u14 Z654 14),(R Z7574 u46 46),(R u14 Z654 14),(R u14 Z654 14)⟩,Z1971,(R u121 Z2934 121),(R Z5745 u62 62)⟩,⟨(R u117 Z1056 117),Z2207,Z3424,Z6202⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6690 u46 46),(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R u91 Z1392 91) u123 123),Z2487,(R (R (R Z4923 u15 15) u29 29) u79 79)⟩,⟨⟨(R u65 Z430 65),Z7199,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1817,(R u117 Z2752 117),(R Z5131 u22 22)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z7783 u46 46),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z2012,(R u128 (R u124 Z3090 124) 128),(R Z5845 u62 62)⟩,⟨Z1125,(R Z2268 u60 60),Z3613,Z6274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6374,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1173,Z2347,Z3739⟩,⟨⟨(R Z280 u78 78),Z6784,(R Z280 u78 78),(R Z280 u78 78)⟩,(R u91 Z1597 91),Z2576,(R (R (R Z4978 u15 15) u29 29) u79 79)⟩,⟨⟨(R u4 Z555 4),(R Z7393 u46 46),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1863 68),(R u117 Z2835 117),(R Z5407 u26 26)⟩,⟨Z940,Z2053,(R Z3235 u64 64),Z6042⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z6478 u46 46),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u121 (R u91 Z1265 91) 121),Z2412,Z3881⟩,⟨⟨(R u4 Z341 4),(R Z7018 u46 46),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u65 Z1698 65),Z2667,(R (R (R (R Z5019 u15 15) u62 62) u79 79) u106 106)⟩,⟨⟨(R u68 Z592 68),Z7458,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1952,(R u128 Z2893 128),Z5679⟩,⟨(R u4 Z990 4),(R u57 Z2095 57),Z3337,Z6126⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z6638 u46 46),(R u68 Z163 68),(R u68 Z163 68)⟩,(R Z1337 u94 94),Z2459,Z4674⟩,⟨⟨(R u68 Z379 68),Z7079,(R u68 Z379 68),(R u68 Z379 68)⟩,Z1765,(R u117 Z2738 117),(R (R Z5041 u15 15) u79 79)⟩,⟨⟨(R u30 (R u14 Z660 14) 30),(R Z7639 u46 46),(R u30 (R u14 Z660 14) 30),(R u30 (R u14 Z660 14) 30)⟩,Z1975,(R u121 Z2943 121),(R Z5757 u106 106)⟩,⟨(R u117 Z1064 117),Z2226,Z3488,(R Z6218 u46 46)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6725,(R u65 Z207 65),(R u65 Z207 65)⟩,(R u124 (R u91 Z1424 91) 124),Z2491,(R (R (R (R Z4938 u15 15) u26 26) u29 29) u79 79)⟩,⟨⟨(R Z487 u78 78),Z7242,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u4 Z1827 4),(R u117 Z2782 117),(R Z5161 u22 22)⟩,⟨⟨(R u65 Z845 65),(R Z7791 u46 46),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2021,(R u128 (R u124 Z3097 124) 128),Z5966⟩,⟨Z1129,(R u124 Z2287 124),Z3642,Z6286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6394,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1179,(R (R Z2396 u78 78) u106 106),Z3761⟩,⟨⟨Z304,Z6790,Z304,Z304⟩,(R u32 (R u30 Z1609 30) 32),Z2608,(R (R Z4998 u15 15) u79 79)⟩,⟨⟨(R u4 Z563 4),Z7425,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u117 Z1900 117),(R u117 Z2845 117),(R Z5535 u29 29)⟩,⟨(R u91 Z958 91),Z2059,(R u128 Z3247 128),Z6070⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6502,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2423 u15 15),(R (R (R Z4058 u15 15) u26 26) u79 79)⟩,⟨⟨(R u4 Z351 4),Z7042,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1720,(R Z2690 u60 60),(R (R Z5025 u15 15) u79 79)⟩,⟨⟨Z645,(R Z7475 u46 46),Z645,Z645⟩,Z1961,(R u128 Z2900 128),Z5719⟩,⟨(R u68 Z1006 68),(R u121 Z2126 121),Z3355,Z6150⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6658 u46 46),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u91 Z1370 91),(R (R Z2477 u46 46) u64 64),(R (R (R (R Z4905 u15 15) u22 22) u26 26) u79 79)⟩,⟨⟨(R u1 Z398 1),Z7160,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1789,(R u117 Z2743 117),(R (R (R Z5049 u15 15) u62 62) u79 79)⟩,⟨⟨(R u30 (R u14 Z669 14) 30),(R Z7674 u46 46),(R u30 (R u14 Z669 14) 30),(R u30 (R u14 Z669 14) 30)⟩,Z1984,(R u124 (R u121 Z2974 121) 124),Z5795⟩,⟨Z1103,(R Z2238 u123 123),Z3498,Z6226⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6736,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u124 Z1436 124),Z2495,(R (R (R Z4944 u15 15) u26 26) u79 79)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z7275,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u4 Z1834 4),(R u117 Z2786 117),(R Z5174 u22 22)⟩,⟨⟨(R Z888 u26 26),Z7824,(R Z888 u26 26),(R Z888 u26 26)⟩,Z2025,(R u57 (R u53 Z3122 53) 57),Z5982⟩,⟨Z1146,(R Z2318 u46 46),Z3649,Z6306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16970 ok16970)
