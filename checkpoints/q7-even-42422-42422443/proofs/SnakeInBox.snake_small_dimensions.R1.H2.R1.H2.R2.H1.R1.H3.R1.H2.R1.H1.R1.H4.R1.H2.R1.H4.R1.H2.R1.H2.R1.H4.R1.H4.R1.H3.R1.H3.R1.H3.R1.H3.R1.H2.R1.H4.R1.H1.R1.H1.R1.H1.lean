import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s29267 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 1417387) (lf 1080977167783460942) (lf 1417387) (lf 1417387)) (node (lf 121510062301381) (lf 1022439175700070488) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056395) (lf 972881983452151870) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793767374980) (lf 1080989263955099748) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030833297) (lf 139652339056726) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855378520966094717072) (lf 5534689832924518449166) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974931) (lf 999920074561929252) (lf 974931) (lf 974931))) (node (node (lf 3556941843) (lf 927843783054671924) (lf 3556941843) (lf 3556941843)) (node (lf 9224227824150620029098) (lf 124809334865934) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295948) (lf 7674566191972782178324) (lf 138553499295948) (lf 138553499295948)) (lf 1148555360443678942)) (node (node (lf 1288081174635397134) (lf 138550679928886) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 97926681115941660810297348) (lf 1022439171941974048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430971941) (lf 6936723451720333836310) (lf 59930430971941) (lf 59930430971941)) (lf 3440955))) (node (node (node (lf 1335435) (lf 1080958476085460999) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 8855464089352839921742) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 990873291277369356) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177933) (lf 990882088712699936) (lf 16175177933) (lf 16175177933))) (node (node (lf 5167751181) (lf 1008900880973856812) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025198314593337380) (lf 139653010145376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 792718206342397966) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8560289146082511536176) (lf 1859795) (lf 1859795))) (node (node (lf 963870386017198214) (lf 1144027563506122804) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107373) (lf 1022439171136667668) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 6936804515414115024916) (lf 8523604059) (lf 8523604059)) (lf 3383707)) (node (node (lf 55528894275619) (lf 12482936890) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 1022421580158320678) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 8560136009401529499670) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457357))) (node (node (node (lf 188423) (lf 1144016568994218042) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 737364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131406606491847) (lf 120956614967308) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175194343) (lf 990899680899006496) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473615) (lf 9297996777246626889772) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091751) (lf 139654889193596) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 6789140487533087719438) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800631) (lf 8191237177614407335996) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 1144039658134208564) (lf 14563877015) (lf 14563877015)) (node (lf 12819325111) (lf 1130525562327777302) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018337) (lf 8191210134026410508308) (lf 53332690018337) (lf 53332690018337)) (lf 3490077)) (node (node (lf 15503532199) (lf 126456320278586) (lf 15503532199) (lf 15503532199)) (node (lf 7047159881) (lf 1022421581366280248) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 855771900465889312) (lf 132506789404841) (lf 132506789404841)) (lf 3391835))) (node (node (node (lf 598057) (lf 139646433132549) (lf 598057) (lf 598057)) (node (lf 1071953479747289230) (lf 1144052852273938516) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 101553901350691461298454544) (lf 990893082486964236) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 8560081973902582349860) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (node (lf 1405154423445192728) (lf 124809334849548) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 123709622509721) (lf 7010438369321756573716) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056379) (lf 999920076843630662) (lf 2056379) (lf 2056379))) (node (node (lf 156134677938196) (lf 112162400469046) (lf 156134677938196) (lf 156134677938196)) (node (lf 104466222612640) (lf 16846127258) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709890896033) (lf 972862191974416406) (lf 123709890896033) (lf 123709890896033)) (lf 3244337)) (node (node (lf 7046832169) (lf 1144026463994544204) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 1022425980218163268) (lf 13893214411) (lf 13893214411)) (node (lf 909355) (lf 120958091477040) (lf 909355) (lf 909355)) (lf 3391851)))) (node (node (node (node (lf 286727) (lf 3539325) (lf 286727) (lf 286727)) (node (lf 1400995) (lf 8265105228598277226574) (lf 1400995) (lf 1400995)) (node (lf 121510062301325) (lf 1044959923018727518) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194661) (lf 120959433654340) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 1135039056553410672) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 15301640282) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 7674512145478718750734) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 990893084231794726) (lf 679987) (lf 679987))) (node (node (lf 83572884127876) (lf 1026922976333217844) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 124804905730068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034775) (lf 8560009907512451268628) (lf 53332690034775) (lf 53332690034775)) (lf 9408965512754617893054)) (node (node (lf 794657) (lf 918836584605384762) (lf 794657) (lf 794657)) (node (lf 1026930679425286276) (lf 1022418281489170468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076771388835266596) (lf 8191147084731138834454) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3350935))) (node (node (node (lf 1597603) (lf 425989) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 9371981930616901648462) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 6936651388628737638412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 990888685782564896) (lf 15906676909) (lf 15906676909))) (node (node (lf 918813498284261508) (lf 1144008871808237612) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 9372026978707803340900) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 882790198889971726) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 8191201146618365050936) (lf 2007157) (lf 2007157))) (node (node (lf 2214797335) (lf 688180) (lf 2214797335) (lf 2214797335)) (node (lf 138551150198956) (lf 1022407285433204758) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523604047) (lf 990893083023835156) (lf 8523604047) (lf 8523604047)) (lf 3260681)) (node (node (lf 88253503491431971867082756) (lf 9298122885732774887482) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093574) (lf 1022435873809694758) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 8191237156723686408214) (lf 128108608413863) (lf 128108608413863)) (lf 3293521))) (node (node (node (lf 1237127) (lf 13691314252) (lf 1237127) (lf 1237127)) (node (lf 12819243175) (lf 15033172052) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125297862) (lf 990879888347234316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 8560181050895361425440) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 9371864818334892130348) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 124804905664524) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 990896381156114446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 990906279847919676) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 16107044916) (lf 12416458905) (lf 12416458905)) (node (lf 12819341497) (lf 124805576867876) (lf 12819341497) (lf 12819341497)) (node (lf 6510288977) (lf 8560226080294565445652) (lf 6510288977) (lf 6510288977)) (lf 3178789)) (node (node (lf 127005875298467) (lf 138550948364346) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 124809335210040) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461608) (lf 120957017735200) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3539291))) (node (node (node (lf 1384583) (lf 1026938371845161046) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 1135024762163773526) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 8560136003903971360780) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057660081) (lf 8560118002699601379364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570207763) (lf 126455380754476) (lf 5570207763) (lf 5570207763)) (node (lf 101717040758936) (lf 1022399588314824718) (lf 101717040758936) (lf 101717040758936)) (node (lf 119311374549144) (lf 720660612706992148) (lf 119311374549144) (lf 119311374549144)) (node (lf 139104664395965) (lf 1044956073788506192) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4228128791) (lf 1035927976699134006) (lf 4228128791) (lf 4228128791)) (node (lf 4765294659) (lf 1022407286104293408) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 6789122477532624715798) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375413)) (node (node (lf 12416524455) (lf 13690945612) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 1022439174357893188) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 855785094605422648) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 9298122896727891165262) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 990869992742436876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 120960238960720) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 16912523388) (lf 13624270987) (lf 13624270987)) (node (lf 12282388643) (lf 1144046255204073562) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 5903633721598635327502) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 990893084902883376) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 1144016568389681204) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 1022418280415428628) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338135) (lf 990882087907393556) (lf 6510338135) (lf 6510338135)) (lf 8389533793)) (node (node (lf 2617548835) (lf 927843783457488954) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 1022425978070679588) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 8191183113528157863958) (lf 128108474179749) (lf 128108474179749)) (lf 3162439))) (node (node (node (lf 303109) (lf 139646432870405) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 138552290541646) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 8191029985643268849676) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007367613317292) (lf 7010609512704666730528) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171471) (lf 7527109346167288709164) (lf 1171471) (lf 1171471)) (node (lf 65425170178103) (lf 131956831289446) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511432038389123694614) (lf 999883789201817614) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564565) (lf 990899682509619256) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410069) (lf 131948912263220) (lf 3825410069) (lf 3825410069)) (node (lf 8523341883) (lf 1022420479572934678) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579599) (lf 7674692292762348781588) (lf 140202699579599) (lf 140202699579599)) (lf 3244303)) (node (node (lf 1026913085091496068) (lf 1144016568389943354) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416071) (lf 1022424879364341808) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 8560226081394077073430) (lf 1908841) (lf 1908841)) (lf 3490133))) (node (node (node (lf 139271) (lf 113258758094926) (lf 139271) (lf 139271)) (node (lf 12819194023) (lf 15435874388) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125265038) (lf 990882087370522636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2089199) (lf 8560226086891635212320) (lf 2089199) (lf 2089199))) (node (node (lf 82209907429036952849072140) (lf 9371873825534146887724) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925158) (lf 1022413881831981068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 8191327224318187470862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 990899682912272446) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403070090) (lf 17046683700) (lf 10403070090) (lf 10403070090)) (node (lf 12819308705) (lf 124807187480636) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212121) (lf 720660612841209878) (lf 123710025212121) (lf 123710025212121)) (lf 3211559)) (node (node (lf 2751782949) (lf 8855365009061525962828) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 1022431477239513148) (lf 14564335817) (lf 14564335817)) (node (lf 1080992018976014504) (lf 855774099489144868) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424613))) (node (node (node (lf 1384581) (lf 14362386518) (lf 1384581) (lf 1384581)) (node (lf 1450157) (lf 8486529212276024311894) (lf 1450157) (lf 1450157)) (node (lf 123709085556937) (lf 8191210129628363997196) (lf 123709085556937) (lf 123709085556937)) (node (lf 8892402629997261095088) (lf 990895283120865316) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161191059) (lf 138550008840236) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751533025091634) (lf 1022407284896333838) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1558312547588464722) (lf 855768601528352788) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 1139548161054572732)) (node (node (lf 6375858209) (lf 9298122883533751631926) (lf 6375858209) (lf 6375858209)) (node (lf 14161600707) (lf 1022420480244023328) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 7674566193072293806102) (lf 843875) (lf 843875)) (lf 3424567)) (node (node (lf 15637749925) (lf 126457528238156) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 124809335324742) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941707) (lf 882808891392950332) (lf 1941707) (lf 1941707)) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 3342721) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1135020364117262414) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 6051198665889813790732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 999917874867585112) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 17046683655) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 125359358771296) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 7969669057857863204878) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 990906279042613296) (lf 2023635) (lf 2023635))) (node (node (lf 118209782161559) (lf 1144026463994478644) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 1022425976996937748) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451415) (lf 7010555462912068419604) (lf 69825364451415) (lf 69825364451415)) (lf 3416479)) (node (node (lf 12013838499) (lf 9371873833230728282170) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 1022439172210409508) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074083391570215076) (lf 7674692293861860409366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293511))) (node (node (node (lf 1351813) (lf 12214919222) (lf 1351813) (lf 1351813)) (node (lf 130304812884109) (lf 1080981565829988436) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 846761401736724492) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 7674701306558673305632) (lf 7584211023) (lf 7584211023))) (node (node (lf 927820697673220230) (lf 837764094731173932) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638307581975) (lf 9372081023002843512934) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 7969714093854136991758) (lf 135804653084887) (lf 135804653084887)) (node (lf 16913440996) (lf 999920075904106552) (lf 16913440996) (lf 16913440996))) (node (node (lf 5973155865) (lf 1135030259721961524) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 1022431474689376278) (lf 17114325179) (lf 17114325179)) (node (lf 139652943757518) (lf 8560136008302017871892) (lf 139652943757518) (lf 139652943757518)) (lf 3277079)) (node (node (lf 10846928731713944436742) (lf 9371954898024021098554) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5973286981) (lf 124809335144496) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960214593576) (lf 8560289131788860375062) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3178841))) (node (node (node (lf 204817) (lf 688133) (lf 204817) (lf 204817)) (node (lf 16040583335) (lf 1135039055815114836) (lf 16040583335) (lf 16040583335)) (node (lf 62128917192783) (lf 7674638245168773726220) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210993) (lf 1044956070567280672) (lf 7584210993) (lf 7584210993))) (node (node (lf 14026940559) (lf 1144008871808499756) (lf 14026940559) (lf 14026940559)) (node (lf 9076653868811560468630) (lf 1022424876948422668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103971162662587912732344344) (lf 6051207677487115059220) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 8191327250706466537534) (lf 1007707) (lf 1007707))) (node (node (lf 2214764557) (lf 102266795671606) (lf 2214764557) (lf 2214764557)) (node (lf 12685025441) (lf 124807858569286) (lf 12685025441) (lf 12685025441)) (node (lf 123710025179297) (lf 855768601662570518) (lf 123710025179297) (lf 123710025179297)) (lf 3375405)) (node (node (lf 3288670245) (lf 112156226519116) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1022431477373730878) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 999890387076890662) (lf 892971) (lf 892971)) (lf 3424615))) (node (node (node (lf 1646737) (lf 15033475168) (lf 1646737) (lf 1646737)) (node (lf 1974449) (lf 131955757547606) (lf 1974449) (lf 1974449)) (node (lf 132506252353737) (lf 8560226075896518934540) (lf 132506252353737) (lf 132506252353737)) (node (lf 958563) (lf 990896382632509476) (lf 958563) (lf 958563))) (node (node (lf 12013756563) (lf 100061195714612) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 1022424877082640398) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218701) (lf 999883789604470804) (lf 139103322218701) (lf 139103322218701)) (lf 8523735103)) (node (node (lf 6375858191) (lf 8486529194683838267446) (lf 6375858191) (lf 6375858191)) (node (lf 55530505183301) (lf 1022431475360464928) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859779) (lf 8560009908611962896406) (lf 1859779) (lf 1859779)) (lf 3277113)) (node (node (lf 1400875) (lf 138552156323916) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531337228) (lf 124809335406672) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958091) (lf 120958896783420) (lf 1958091) (lf 1958091)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 11611234467) (lf 13825114190) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 1044959922616074328) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 120959031001150) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 15301910628) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 9372081014206750490710) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966672) (lf 693635716005134350) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974899) (lf 6789194543922755797030) (lf 974899) (lf 974899))) (node (node (lf 3556974613) (lf 102260219002932) (lf 3556974613) (lf 3556974613)) (node (lf 9224227824150620029082) (lf 1022439170734014478) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913244364) (lf 7969714097152671875092) (lf 16913244364) (lf 16913244364)) (lf 1148555360443678910)) (node (node (lf 1318945) (lf 139650191573046) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1044959918857977888) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 990883187553255446) (lf 57731139018789) (lf 57731139018789)) (lf 3473723))) (node (node (node (lf 1597579) (lf 11543814188) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 125358150811726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784527) (lf 8191020978444014092300) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177901) (lf 990883188224344096) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 1080958476085526572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 9372081019704308629600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775721031) (lf 828747003361427470) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 7010609525898806263864) (lf 1859763) (lf 1859763))) (node (node (lf 963870385950048390) (lf 6040485940) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091067) (lf 1044959918052671508) (lf 16980091067) (lf 16980091067)) (node (lf 69825364418639) (lf 7010591491709087449108) (lf 69825364418639) (lf 69825364418639)) (lf 3178761)) (node (node (lf 29140078370853) (lf 1144016568389894202) (lf 29140078370853) (lf 29140078370853)) (node (lf 7896134315035445444742) (lf 1022424878693253158) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 7305766419586253045782) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408207))) (node (node (node (lf 319495) (lf 112159246417996) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 138546787336276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439662223) (lf 999883789067599884) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114734831) (lf 7674737335355692335136) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957263) (lf 9371783753541599313964) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091735) (lf 1022395190134030348) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 6936804512115580141582) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 7969885255928744820796) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 1080990361923141684) (lf 10805780629) (lf 10805780629)) (node (lf 140200551866551) (lf 1044959918186889238) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338129) (lf 990900779605344276) (lf 6510338129) (lf 6510338129)) (lf 3522845)) (node (node (lf 127005875314855) (lf 131953878499386) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512069) (lf 1022424879901212728) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 882793498230161440) (lf 132506789388489) (lf 132506789388489)) (lf 3440987))) (node (node (node (lf 79791760605869320014184452) (lf 139646433132551) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071961176731369614) (lf 1008923970718351446) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 101553901350691461164236816) (lf 7010609501709550452748) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7583965233) (lf 7010591500505180471332) (lf 7583965233) (lf 7583965233))) (node (node (lf 14027071633) (lf 9298167914032467279916) (lf 14027071633) (lf 14027071633)) (node (lf 1405154423310975000) (lf 1022439170599796748) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123159866687688) (lf 7674521155976508391444) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072701) (lf 990910679236673616) (lf 2072701) (lf 2072701))) (node (node (lf 156134677938188) (lf 113261912113206) (lf 156134677938188) (lf 156134677938188)) (node (lf 104466222547104) (lf 124809469182046) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709622460577) (lf 120956615049238) (lf 123709622460577) (lf 123709622460577)) (lf 3260721)) (node (node (lf 7046897705) (lf 8486466156383682871372) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 1022431477776384068) (lf 13758980291) (lf 13758980291)) (node (lf 811083) (lf 999895884635029552) (lf 811083) (lf 811083)) (lf 3441003)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 1532075) (lf 8412679181188222074958) (lf 1532075) (lf 1532075)) (node (lf 130306155323533) (lf 693632417335984140) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 999906879751307332) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 1144046255204073479) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 15435874394) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 990873291411587086) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 8560118003799113007142) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83572884127876) (lf 1080966172666970164) (lf 83572884127876) (lf 83572884127876)) (node (lf 1548349) (lf 1022405086275698708) (lf 1548349) (lf 1548349)) (node (lf 53332690034767) (lf 6936714443421567451156) (lf 53332690034767) (lf 53332690034767)) (lf 8523849841)) (node (node (lf 15100813465) (lf 8855355991966666555450) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878448541828) (lf 1022420480512458788) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132933) (lf 8560081966206000955414) (lf 130307766132933) (lf 130307766132933)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 1089588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 131955220676686) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 7010438364923710062604) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484301) (lf 8560081971703559094304) (lf 16980484301) (lf 16980484301))) (node (node (lf 7527046280383705464964) (lf 6863008545114027376684) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638441930803) (lf 138553766936676) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232641372183) (lf 891797398144729102) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566565) (lf 8560136028093227171896) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 139646433132596) (lf 3825410071) (lf 3825410071)) (node (lf 1564735) (lf 1022408384944848918) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 8191183112428646236180) (lf 123710025162959) (lf 123710025162959)) (lf 3293449)) (node (node (lf 88255274378863047984037892) (lf 9371909862027747311674) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 124809335062566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 990900779739562006) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342673))) (node (node (node (lf 1368199) (lf 1144026463994478597) (lf 1368199) (lf 1368199)) (node (lf 11879637135) (lf 1144037459110920276) (lf 11879637135) (lf 11879637135)) (node (lf 8191291231262545068174) (lf 8191075021639542636556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 7969930276531855818784) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 7896134299634698403884) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 1022405085738827788) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 8191210130727875624974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 990910677894496316) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 1135039055815114804) (lf 14563942553) (lf 14563942553)) (node (lf 12819341489) (lf 124805711085606) (lf 12819341489) (lf 12819341489)) (node (lf 53332287299617) (lf 990910675210141716) (lf 53332287299617) (lf 53332287299617)) (lf 3195173)) (node (node (lf 15503646887) (lf 139650460008506) (lf 15503646887) (lf 15503646887)) (node (lf 14027399365) (lf 1044959920468590648) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 999887088542007328) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3318163))) (node (node (node (lf 1646727) (lf 1035945571099918422) (lf 1646727) (lf 1646727)) (node (lf 1369121227708629008) (lf 1144031961552732246) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 132506252353743) (lf 7674701295563557027852) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 7010609514903689986084) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 131952938975276) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 124804905680910) (lf 1531963) (lf 1531963)) (node (lf 1008925627905540248) (lf 792718206745051156) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104127525053) (lf 8560289163674697580624) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6375612439) (lf 12214501430) (lf 6375612439) (lf 6375612439)) (node (lf 13356277955) (lf 1022408385615937568) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976446263456) (lf 6936696430122569564182) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424565)) (node (node (lf 15637749927) (lf 1144026463994593356) (lf 15637749927) (lf 15637749927)) (node (lf 927853687049044106) (lf 1044959921273897028) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958125) (lf 120958628347960) (lf 1958125) (lf 1958125)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 9371909873022863589454) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 8190993956846249820172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 999913476821074000) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 16912449543) (lf 11476885643) (lf 11476885643)) (node (lf 12282388627) (lf 16912449626) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 6936651389728249266190) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 8560118009296671146032) (lf 2007251) (lf 2007251))) (node (node (lf 5838921751) (lf 112155823800372) (lf 5838921751) (lf 5838921751)) (node (lf 4094124077) (lf 1022420479438716948) (lf 4094124077) (lf 4094124077)) (node (lf 6510338127) (lf 6789149498030877360148) (lf 6510338127) (lf 6510338127)) (lf 1729451534465237088)) (node (node (lf 2885984291) (lf 7896134307331279798330) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 1022431475628900388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 7010609507207108591638) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211591))) (node (node (node (lf 565253) (lf 139646432870407) (lf 565253) (lf 565253)) (node (lf 103915728511117) (lf 139651802185806) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 720660612170121228) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 990895282852429856) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 7600896322462261133356) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339772698647) (lf 9298240003512342544486) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 6936696425724523053070) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852564533) (lf 990900782021263416) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 737332) (lf 5972893717) (lf 5972893717)) (node (lf 8523341879) (lf 1022421579084578838) (lf 8523341879) (lf 8523341879)) (node (lf 123160269340878) (lf 7969840197942238478356) (lf 123160269340878) (lf 123160269340878)) (lf 3408145)) (node (node (lf 1026915284114751620) (lf 8855446063959214129210) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286983) (lf 1022425978875985968) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 990910675344359446) (lf 62129454243941) (lf 62129454243941)) (lf 3408215))) (node (node (node (lf 204807) (lf 13825531982) (lf 204807) (lf 204807)) (node (lf 11476983951) (lf 1135033558256894036) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 8191093036038052151308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958095) (lf 990910676015448096) (lf 1958095) (lf 1958095))) (node (node (lf 9731956877) (lf 94564040474668) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 1022418279878557708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 999920073085534222) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 7969930293024530235454) (lf 16577650871) (lf 16577650871))) (node (node (lf 12483518610) (lf 1144052852273938484) (lf 12483518610) (lf 12483518610)) (node (lf 12819243169) (lf 138001327013948) (lf 12819243169) (lf 12819243169)) (node (lf 123710025212113) (lf 792718206879268886) (lf 123710025212113) (lf 123710025212113)) (lf 3227943)) (node (node (lf 3288670247) (lf 113263388508236) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 1022439173821022268) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 120957286170660) (lf 909421) (lf 909421)) (lf 3457381))) (node (node (node (lf 1646725) (lf 14362402902) (lf 1646725) (lf 1646725)) (node (lf 16174686381) (lf 125358687682646) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 990899679556829196) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919390896) (lf 8191201135623248773156) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403111059) (lf 139649520484396) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751533025091626) (lf 1022408384407977998) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1558312547588464714) (lf 936833394821169172) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 1139548160517701820)) (node (node (lf 4228046863) (lf 12214550582) (lf 4228046863) (lf 4228046863)) (node (lf 8338874188302428700867) (lf 1022421579755667488) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 7969714098252183502870) (lf 811075) (lf 811075)) (lf 3473719)) (node (node (lf 12416589993) (lf 9371981929517390020684) (lf 12416589993) (lf 12416589993)) (node (lf 12248998395249496195084) (lf 1022439174492110918) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941675) (lf 891816090647707708) (lf 1941675) (lf 1941675)) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 94563637493767) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 1144027563506221134) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898083468) (lf 6936642381429482881036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 122060555894878) (lf 7315497005) (lf 7315497005))) (node (node (lf 5167489035) (lf 17046757502) (lf 5167489035) (lf 5167489035)) (node (lf 33538930286613) (lf 126458870415456) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623812) (lf 990874390923231246) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 8191291214212866113584) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 1080977167783411764) (lf 118209782145171) (lf 118209782145171)) (node (lf 68723570810925) (lf 1022431474555158548) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376087639) (lf 7674638249566820237332) (lf 6376087639) (lf 6376087639)) (lf 3449251)) (node (node (lf 12013854883) (lf 963872580610719802) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 1044959919126413348) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 7969840199041750106134) (lf 1892455) (lf 1892455)) (lf 3342663))) (node (node (node (lf 1613957) (lf 963872583899070522) (lf 1613957) (lf 1613957)) (node (lf 6936768500368374268044) (lf 14362001492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439695047) (lf 855768600991481868) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 990896382364074016) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 8264979109117012951084) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 138554572243056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 990879888481452046) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 990896384243122236) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 1144037459110920244) (lf 10268893333) (lf 10268893333)) (node (lf 1564855) (lf 1022435872735952918) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 7674701299961603538964) (lf 1843297) (lf 1843297)) (lf 3326231)) (node (node (lf 10847144904496058220550) (lf 8855464078357723643962) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028805) (lf 1022439173015715888) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 792721505682587680) (lf 132506789404901) (lf 132506789404901)) (lf 3277145))) (node (node (node (lf 335889) (lf 1089620) (lf 335889) (lf 335889)) (node (lf 16040386703) (lf 1144046255204073556) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192781) (lf 990888684440387596) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 6789149506826970382372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 117659287601196) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 1022425976460066828) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 6124994653782087483412) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007675) (lf 999920076306759742) (lf 1007675) (lf 1007675))) (node (node (lf 4093911061) (lf 9297996782744185028662) (lf 4093911061) (lf 4093911061)) (node (lf 12416589985) (lf 124808529657936) (lf 12416589985) (lf 12416589985)) (node (lf 123710025113761) (lf 882790199426842646) (lf 123710025113761) (lf 123710025113761)) (lf 3440941)) (node (node (lf 3825541157) (lf 1008918473160163404) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1022435875420307518) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 846773497304154160) (lf 909411) (lf 909411)) (lf 3457383))) (node (node (node (lf 1384601) (lf 15033491552) (lf 1384601) (lf 1384601)) (node (lf 132503030833321) (lf 9298239994716249522262) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353681) (lf 990910674673270796) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 8191210142822503530532) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 12214255668) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 1022425976594284558) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553499295948) (lf 1044919785878257684) (lf 138553499295948) (lf 138553499295948)) (lf 8523604031)) (node (node (lf 1288081172622131214) (lf 125356540198966) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 55531042086981) (lf 1022435873407041568) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 6789140491931134230550) (lf 1859747) (lf 1859747)) (lf 3309881)) (node (node (lf 3959791659) (lf 139651667968076) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301387) (lf 1022439175163199568) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 999902481704796220) (lf 1958059) (lf 1958059)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 12550774955) (lf 1135020364117213262) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 124809469722718) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 999903581216423998) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9597722763) (lf 15301927012) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 15033172058) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906933904) (lf 5903624714399380570126) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 8560081975002093977638) (lf 811091) (lf 811091))) (node (node (lf 5704458261) (lf 102260621656116) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150619963546) (lf 1044959917650018318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499295948) (lf 990879888884105236) (lf 138553499295948) (lf 138553499295948)) (lf 1148555360443547838)) (node (node (lf 270361) (lf 9372080996614564446262) (lf 270361) (lf 270361)) (node (lf 918844288368394372) (lf 1022408385884373028) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 8191102048734865047574) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506491))) (node (node (node (lf 1335443) (lf 11543085063) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 8855473096552094679118) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232104501263) (lf 8559955859918876213260) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 7010555469509138186272) (lf 16980484325) (lf 16980484325))) (node (node (lf 112711552835723) (lf 11543150636) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025196665124454420) (lf 126459138850916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65427317923927) (lf 846761401870942222) (lf 65427317923927) (lf 65427317923927)) (node (lf 1728691) (lf 7674692312553558081592) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 125351037141044) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 124804905746454) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376054863) (lf 7674674278363839266836) (lf 6376054863) (lf 6376054863)) (lf 3211529)) (node (node (lf 55528894308389) (lf 8855401027962940342330) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 1022425978204897318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 990896381692985366) (lf 131407277777063) (lf 131407277777063)) (lf 3457359))) (node (node (node (lf 581639) (lf 963882479503720524) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 139646433181780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 1044919785341386764) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 7969885240535582031904) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 918828887621337132) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 1022398488668962828) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 7010609502809062080526) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 8191246184813662093372) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 15435874356) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 124805308432416) (lf 17114325179) (lf 17114325179)) (node (lf 53332689952801) (lf 7969930269934786052116) (lf 53332689952801) (lf 53332689952801)) (lf 3408159)) (node (node (lf 12282290339) (lf 9298239979323086733370) (lf 12282290339) (lf 12282290339)) (node (lf 14027399367) (lf 1022431476971077688) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 936836693758705696) (lf 132506789388457) (lf 132506789388457)) (lf 3473755))) (node (node (node (lf 1187975) (lf 117656804606038) (lf 1187975) (lf 1187975)) (node (lf 1071961176731336846) (lf 1080981565830021206) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085573325) (lf 990895281510252556) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 7674674287159932289060) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 9371954890327439704108) (lf 14027202705) (lf 14027202705)) (node (lf 12416639145) (lf 1044959917515800588) (lf 12416639145) (lf 12416639145)) (node (lf 1008925627905540248) (lf 990874391325884436) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566525) (lf 8191327260602071187536) (lf 8389566525) (lf 8389566525))) (node (node (lf 156134677839884) (lf 9371873831031705026614) (lf 156134677839884) (lf 156134677839884)) (node (lf 104465954111648) (lf 138003608715358) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976714764496) (lf 999883789738688534) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309873)) (node (node (lf 11342766245) (lf 117661435084876) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 1022435875822960708) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1044931880908816432) (lf 811051) (lf 811051)) (lf 3457387)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 1400971) (lf 8486466157483194499150) (lf 1400971) (lf 1400971)) (node (lf 121509793800333) (lf 5903597691702104670220) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 120959567872070) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 1144046255808168048) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 16107044954) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 8191020979543525720078) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 7010609516003201613862) (lf 2023669) (lf 2023669))) (node (node (lf 10000416900) (lf 12482723892) (lf 10000416900) (lf 10000416900)) (node (lf 33539064504365) (lf 1022407285298987028) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701915) (lf 7010501419716539875348) (lf 69825498701915) (lf 69825498701915)) (lf 8523849825)) (node (node (lf 15100813457) (lf 112162668904506) (lf 15100813457) (lf 15100813457)) (node (lf 1026932878649892996) (lf 1022421580024102948) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705812644037) (lf 6936804516513626652694) (lf 134705812644037) (lf 134705812644037)) (lf 3195205))) (node (node (node (lf 106501) (lf 425991) (lf 106501) (lf 106501)) (node (lf 103915460059277) (lf 9298239990318203011150) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 7969669056758351577100) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484269) (lf 7969822190140798730272) (lf 16980484269) (lf 16980484269))) (node (node (lf 918828891447050372) (lf 7527091331768779194412) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930791) (lf 139653278580836) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 936833394418515982) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 990896383974686776) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893719) (lf 1080981565829988404) (lf 5972893719) (lf 5972893719)) (node (lf 4228341815) (lf 1022413882503069718) (lf 4228341815) (lf 4228341815)) (node (lf 140202833862871) (lf 8560117993903508357140) (lf 140202833862871) (lf 140202833862871)) (lf 3326217)) (node (node (lf 774711505958748292) (lf 1026922976333479994) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 1044959919260631078) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 8191246163922941165590) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375445))) (node (node (node (lf 1630343) (lf 1144026463994478599) (lf 1630343) (lf 1630343)) (node (lf 12819243151) (lf 1080989262411497556) (lf 12819243151) (lf 12819243151)) (node (lf 8781587041621250719886) (lf 8560009903114404757516) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958119) (lf 990906277968871456) (lf 1958119) (lf 1958119))) (node (node (lf 5436088337) (lf 8855364991469339918380) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 1022407284762116108) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 990900779202691086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783927) (lf 8191327249606954909756) (lf 17114783927) (lf 17114783927))) (node (node (lf 14564139161) (lf 1144046255204073524) (lf 14564139161) (lf 14564139161)) (node (lf 12819341473) (lf 124806382174256) (lf 12819341473) (lf 12819341473)) (node (lf 6510288929) (lf 999920073488187412) (lf 6510288929) (lf 6510288929)) (lf 3227941)) (node (node (lf 8486322021408760414342) (lf 9372080998813587701818) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270277) (lf 1022421581634715708) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 1044923084815794208) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3514795))) (node (node (node (lf 1187973) (lf 1080981567373705302) (lf 1187973) (lf 1187973)) (node (lf 1369155862660448272) (lf 123159664394326) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 123709085573265) (lf 7969849200743446724620) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919587536) (lf 7674692301558441803812) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403094675) (lf 9298239971626505338924) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 137999045214222) (lf 33539064487979) (lf 33539064487979)) (node (lf 123159866572952) (lf 828747003764080660) (lf 123159866572952) (lf 123159866572952)) (node (lf 1139548161054703836) (lf 999920078051590232) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228128783) (lf 1144014369366638646) (lf 4228128783) (lf 4228128783)) (node (lf 13624713411) (lf 1022413883174158368) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 7010483406417541988374) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3473717)) (node (node (lf 11879653541) (lf 123158993305676) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1022431477910601798) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 999900282681540664) (lf 1941731) (lf 1941731)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 1008919572671840334) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 693635715870916620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 1044949473094860880) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 16912539772) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 17046683738) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 7010438366023221690382) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 7969849220534656024624) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546404981246148614) (lf 1080976068271767604) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860077) (lf 1022421578950361108) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523620447) (lf 7010510426915794632724) (lf 8523620447) (lf 8523620447)) (lf 3162371)) (node (node (lf 11208532131) (lf 113262180548666) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1022435873675477028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 7231970436092025864214) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227975))) (node (node (node (lf 1155205) (lf 963870384875814966) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 9372081009808703979598) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606508239) (lf 792718206208180236) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584211047) (lf 8191201133424225517600) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892722831) (lf 837764094328520748) (lf 13892722831) (lf 13892722831)) (node (lf 65424767508503) (lf 138553901154406) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 7010483402019495477262) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 990906279579484216) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825475609) (lf 139646433181748) (lf 3825475609) (lf 3825475609)) (node (lf 12819325111) (lf 1022424877619511318) (lf 12819325111) (lf 12819325111)) (node (lf 139653010940118) (lf 990895282047123476) (lf 139653010940118) (lf 139653010940118)) (lf 3162391)) (node (node (lf 1026915284316102788) (lf 123157785346106) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047028807) (lf 1022431476434206768) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 8191327228716233981974) (lf 57731273498665) (lf 57731273498665)) (lf 3424599))) (node (node (node (lf 335879) (lf 1144027564110495822) (lf 335879) (lf 335879)) (node (lf 12819193999) (lf 1144040757645852756) (lf 12819193999) (lf 12819193999)) (node (lf 1712209) (lf 990883186882166796) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 8191327234213792120864) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 1080958476085788716) (lf 10805715087) (lf 10805715087)) (node (lf 9076626847213796245654) (lf 1022420478901846028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 693636815919431700) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 8191291221909447508030) (lf 1024123) (lf 1024123))) (node (node (lf 12483518602) (lf 7527109351664846848054) (lf 12483518602) (lf 12483518602)) (node (lf 12685090993) (lf 124807321698366) (lf 12685090993) (lf 12685090993)) (node (lf 123710025212065) (lf 828747003898298390) (lf 123710025212065) (lf 123710025212065)) (lf 3260711)) (node (node (lf 3825541159) (lf 9371873843126332932172) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 1044959920737026108) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 999889287565262884) (lf 893027) (lf 893027)) (lf 3506533))) (node (node (node (lf 1253521) (lf 1144031962157006934) (lf 1253521) (lf 1253521)) (node (lf 1450153) (lf 8855473100950141190230) (lf 1450153) (lf 1450153)) (node (lf 132506252353741) (lf 990900779068473356) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 8560136017098110894116) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013723795) (lf 9372080991117006307372) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446281258) (lf 1022413881966198798) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1558312547387064394) (lf 972862191840198676) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 2089087)) (node (node (lf 6375530511) (lf 123157516910646) (lf 6375530511) (lf 6375530511)) (node (lf 1613893) (lf 1022424878290599968) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 990879889018322966) (lf 1876195) (lf 1876195)) (lf 3178809)) (node (node (lf 15637815465) (lf 131955086458956) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386380) (lf 1044959921408114758) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958115) (lf 936852086921494588) (lf 1958115) (lf 1958115)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 963864887317676076) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 123159127523406) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 7010429357724455305228) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 127558114033768) (lf 16175177957) (lf 16175177957))) (node (node (lf 3020038157) (lf 837764092583641132) (lf 3020038157) (lf 3020038157)) (node (lf 31339638464533) (lf 131956428636256) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623764) (lf 8191029986742780477454) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 999920075367235632) (lf 2056419) (lf 2056419))) (node (node (lf 819738705199775878) (lf 13825065012) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8389107765) (lf 1022435872601735188) (lf 8389107765) (lf 8389107765)) (node (lf 69825364451407) (lf 990888684977258516) (lf 69825364451407) (lf 69825364451407)) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 102260621869114) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 1022418281623388198) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 990895282181341206) (lf 57731273252903) (lf 57731273252903)) (lf 3375437))) (node (node (node (lf 1105927) (lf 12483338298) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 1135024762163740756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813078204559) (lf 936833394284298252) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 8191210140623480274976) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973581) (lf 8855274919476792344620) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730988573316399126) (lf 139654083887216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 8191075022739054264334) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 8191210156016643063868) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 1080989262411497524) (lf 10805780631) (lf 10805780631)) (node (lf 17114325175) (lf 124809334931478) (lf 17114325175) (lf 17114325175)) (node (lf 53332690018385) (lf 7969849205141493235732) (lf 53332690018385) (lf 53332690018385)) (lf 3375389)) (node (node (lf 88859811120682653817520134) (lf 125356808634426) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 1044959919931719728) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659657) (lf 828750302701617184) (lf 128108608659657) (lf 128108608659657)) (lf 3293529))) (node (node (node (lf 598033) (lf 688135) (lf 598033) (lf 598033)) (node (lf 855780697633505422) (lf 16912449620) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 101553310987325458780586000) (lf 8560081960708442816524) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584161873) (lf 6789194542823244169252) (lf 7584161873) (lf 7584161873))) (node (node (lf 11879456909) (lf 11543461932) (lf 11879456909) (lf 11879456909)) (node (lf 11511025036863824265240) (lf 1022431474018287628) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210304249880) (lf 6789077440436839301140) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072827) (lf 990906280519008326) (lf 2072827) (lf 2072827))) (node (node (lf 4093911053) (lf 9371783759039157452854) (lf 4093911053) (lf 4093911053)) (node (lf 855787295642878112) (lf 124809066528856) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709890961617) (lf 891797398681600022) (lf 123709890961617) (lf 123709890961617)) (lf 3457325)) (node (node (lf 7046766629) (lf 1080976068271833164) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 124809335259198) (lf 6107553867) (lf 6107553867)) (node (lf 1007727) (lf 855780696558911536) (lf 1007727) (lf 1007727)) (lf 3309929))) (node (node (node (lf 1646745) (lf 1144037459715145824) (lf 1646745) (lf 1646745)) (node (lf 11879686289) (lf 9372026971011221946454) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906966728) (lf 999920072951316492) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958515) (lf 990906278237306916) (lf 958515) (lf 958515))) (node (node (lf 7748434236364146507923) (lf 1135007169977434164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 1022431474152505358) (lf 103916399583387) (lf 103916399583387)) (node (lf 15034196172) (lf 6789122476433113088020) (lf 15034196172) (lf 15034196172)) (lf 115457101795695841518534718)) (node (node (lf 1288081174635479062) (lf 126456051843126) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 97926090784102505085681668) (lf 124809335013408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 6936714444521079078934) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 3959775267) (lf 9372081008709192351820) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082829) (lf 1044959922079203408) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 1044938477978583100) (lf 1859787) (lf 1859787)) (lf 3375485))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 1144027563506171982) (lf 11611234443) (lf 11611234443)) (node (lf 130306960662733) (lf 127558584336488) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 1044939577490210878) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 1080990363466727526) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 1144037459110920282) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 7010429358823966933006) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811059) (lf 6936804525309719674918) (lf 811059) (lf 811059))) (node (node (lf 5704687637) (lf 1008908577555300404) (lf 5704687637) (lf 5704687637)) (node (lf 9224218816401005428890) (lf 1022399588717477908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 8191075026037589147668) (lf 1826911) (lf 1826911)) (lf 1148555359906676926)) (node (node (lf 270353) (lf 918836584202731578) (lf 270353) (lf 270353)) (node (lf 8412634141899923931268) (lf 1022413883442593828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 7674638250666331865110) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875))) (node (node (node (lf 1597587) (lf 1144008872412823596) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 126457662455886) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465414) (lf 693636815382560780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 7674638256163890004000) (lf 15906676941) (lf 15906676941))) (node (node (lf 774698310208405636) (lf 1135001672419278892) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593222676) (lf 131956697071716) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232775720983) (lf 855768601125699598) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 990895284463042616) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910037) (lf 131948912214068) (lf 1677910037) (lf 1677910037)) (node (lf 16980091053) (lf 1022405086409916438) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 7969822183543728963604) (lf 8523604055) (lf 8523604055)) (lf 3227913)) (node (node (lf 55528894341157) (lf 117660227125306) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 1022431475763118118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288167) (lf 8191210135125922136086) (lf 135805324288167) (lf 135805324288167)) (lf 3244369))) (node (node (node (lf 1171591) (lf 13691297868) (lf 1171591) (lf 1171591)) (node (lf 11879669903) (lf 1026943867054456916) (lf 11879669903) (lf 11879669903)) (node (lf 131406606491791) (lf 7010483400919983849484) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974511) (lf 990900780410650656) (lf 1974511) (lf 1974511))) (node (node (lf 3288473613) (lf 112161729380396) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 1022399588180606988) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 8560136005003482988558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 8560181066288524214332) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877013) (lf 1144040757645852724) (lf 14563877013) (lf 14563877013)) (node (lf 17114325175) (lf 137999447965728) (lf 17114325175) (lf 17114325175)) (node (lf 6510338081) (lf 990906277163565076) (lf 6510338081) (lf 6510338081)) (lf 3522847)) (node (node (lf 15503515811) (lf 9372026955618059157562) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 1022435875017654328) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 972865490777735200) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490139))) (node (node (node (lf 1253511) (lf 1008923973335646294) (lf 1253511) (lf 1253511)) (node (lf 1071961176328683662) (lf 14362034262) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178595533) (lf 8191201122429109239820) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856721) (lf 990893084097576996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 125355869110316) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 1022398488803180558) (lf 12416639129) (lf 12416639129)) (node (lf 123159866687640) (lf 8191029990041315360788) (lf 123159866687640) (lf 123159866687640)) (node (lf 14020088513050675347516) (lf 999920077514719312) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214780943) (lf 1026920777310175286) (lf 2214780943) (lf 2214780943)) (node (lf 103366442483872) (lf 127558583795816) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013431976714764448) (lf 1044919786012475414) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326257)) (node (node (lf 11879653543) (lf 9371909871923351961676) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 124809335308356) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 846777895350665272) (lf 614443) (lf 614443)) (lf 3539307)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 12550758563) (lf 117661569302606) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 7674485122781442850828) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194605) (lf 999907979262935110) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 16912449541) (lf 11476787339) (lf 11476787339)) (node (lf 12550856883) (lf 1135039055815114842) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 693636815516778510) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 999920074696146982) (lf 2056437) (lf 2056437))) (node (node (lf 10201768068) (lf 1135009369000722484) (lf 10201768068) (lf 10201768068)) (node (lf 4094124085) (lf 1022413882368851988) (lf 4094124085) (lf 4094124085)) (node (lf 6510338139) (lf 7674584206371291693076) (lf 6510338139) (lf 6510338139)) (lf 8523751521)) (node (node (lf 123156108083344) (lf 9371864826031473524794) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 1022424878559035428) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 990893083158052886) (lf 134705812644005) (lf 134705812644005)) (lf 3260741))) (node (node (node (lf 172037) (lf 1105972) (lf 172037) (lf 172037)) (node (lf 103915728511141) (lf 9372026966613175435342) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945543) (lf 990874390789013516) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906480301) (lf 990893083829141536) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891648401540) (lf 100067101294636) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638441930775) (lf 9372081021903331885156) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151126) (lf 120956614983694) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 8191210153817619808312) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797333) (lf 14362001460) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705591) (lf 1022418280549646358) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 7010609506107596963860) (lf 140202833862863) (lf 140202833862863)) (lf 3195149)) (node (node (lf 8412490009117514285188) (lf 12482986042) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 1022418282294476848) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 8191291199919214952470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597))) (node (node (node (lf 57349) (lf 963883579015348302) (lf 57349) (lf 57349)) (node (lf 16040468623) (lf 15301640276) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297806) (lf 6936714439023520940044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 8191291205416773091360) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 113261241024556) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 1022408384273760268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 990906276760911886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 999920076172542012) (lf 16577781975) (lf 16577781975))) (node (node (lf 102264984453258) (lf 16912449588) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819308721) (lf 124806919045176) (lf 12819308721) (lf 12819308721)) (node (lf 6510223393) (lf 1044956069761974292) (lf 6510223393) (lf 6510223393)) (lf 3162407)) (node (node (lf 1384489) (lf 927853679062138956) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 1022424880169648188) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 846766900234387492) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3375461))) (node (node (node (lf 1253509) (lf 14362001413) (lf 1253509) (lf 1253509)) (node (lf 11216124826914660876304) (lf 9371954913417183887446) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595473) (lf 990896381021896716) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587504) (lf 7969840206738331500580) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 9372026947921477763116) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 1022405085873045518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002698) (lf 846761402273595412) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1139548161054703804) (lf 1044957174105440350) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6375612431) (lf 117659958689846) (lf 6375612431) (lf 6375612431)) (node (lf 13624729795) (lf 1022418281220735008) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 7305631311597431685142) (lf 827491) (lf 827491)) (lf 3408183)) (node (node (lf 12416524453) (lf 125358016593996) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1022435875957178438) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 855787293628678204) (lf 2056429) (lf 2056429)) (lf 3391859)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 13825163342) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 5903624713299868942348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 120960775831640) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 17046741118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 1144052852273938522) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 7305586271203111387150) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 990900781484392496) (lf 2023651) (lf 2023651))) (node (node (lf 118207768879251) (lf 13690830900) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107771) (lf 1022424877485293588) (lf 8389107771) (lf 8389107771)) (node (lf 52232909938767) (lf 990883187419037716) (lf 52232909938767) (lf 52232909938767)) (lf 3326211)) (node (node (lf 11476967587) (lf 9298086856935755857978) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 124809335046180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8707908163813707907236) (lf 7305757412386998288406) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260743))) (node (node (node (lf 1220741) (lf 12214902838) (lf 1220741) (lf 1220741)) (node (lf 130304812884133) (lf 117653784674388) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609573945487) (lf 828747003227209740) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523751535) (lf 8560136014899087638560) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892706443) (lf 7896044227642150830124) (lf 13892706443) (lf 13892706443)) (node (lf 30239992635415) (lf 139653412798566) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 7674566188674247294990) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549861) (lf 990910677626060856) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972959257) (lf 15033172020) (lf 5972959257) (lf 5972959257)) (node (lf 1564859) (lf 1022425977131155478) (lf 1564859) (lf 1564859)) (node (lf 139653010940110) (lf 8191201126827155750932) (lf 139653010940110) (lf 139653010940110)) (lf 3211543)) (node (node (lf 1368103) (lf 9298167921729048674362) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1022435874480783408) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960348811304) (lf 999920073622405142) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490135))) (node (node (node (lf 598023) (lf 117656804573268) (lf 598023) (lf 598023)) (node (lf 12819161231) (lf 16107044948) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434573) (lf 7010555458514021908492) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 999920074293493792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456911) (lf 11543412780) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651826838) (lf 1022421578413490188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 5903633724897170210836) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040507) (lf 990910678028714046) (lf 1040507) (lf 1040507))) (node (node (lf 102264984453258) (lf 8264979114614571089974) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685090977) (lf 124807724351556) (lf 12685090977) (lf 12685090977)) (node (lf 123710025179345) (lf 846761402407813142) (lf 123710025179345) (lf 123710025179345)) (lf 3309863)) (node (node (lf 7046766631) (lf 963882476215369804) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1022424880303865918) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 120957420388390) (lf 893003) (lf 893003)) (lf 3408231))) (node (node (node (lf 1384593) (lf 1089626) (lf 1384593) (lf 1384593)) (node (lf 1450129) (lf 126458199326806) (lf 1450129) (lf 1450129)) (node (lf 123709085556881) (lf 990906276626694156) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085497268139327664) (lf 7969849213937586257956) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161207443) (lf 837769590141796404) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 1022421578547707918) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002698) (lf 120956615032852) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 8523800639)) (node (node (lf 6375858199) (lf 9371954895824997842998) (lf 6375858199) (lf 6375858199)) (node (lf 55530505150531) (lf 1022425977802244128) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892579) (lf 8191075027137100775446) (lf 1892579) (lf 1892579)) (lf 3227961)) (node (node (lf 15637881001) (lf 9372026965513663807564) (lf 15637881001) (lf 15637881001)) (node (lf 12249124496039062568972) (lf 1022435876628267088) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056431) (lf 972880883940524092) (lf 2056431) (lf 2056431)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 1026915279751708679) (lf 1204363) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 9371954909019137376334) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232238784583) (lf 7231790286609372577804) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980517101) (lf 7010501426313609642016) (lf 16980517101) (lf 16980517101))) (node (node (lf 5167521805) (lf 94563637559340) (lf 5167521805) (lf 5167521805)) (node (lf 33538661720085) (lf 138553498501216) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308434414017740820) (lf 720660612304338958) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056403) (lf 1044956071641022512) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 1135020364117164084) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107757) (lf 124809334915092) (lf 8389107757) (lf 8389107757)) (node (lf 6376087631) (lf 8560081965106489327636) (lf 6376087631) (lf 6376087631)) (lf 3514795)) (node (node (lf 1351717) (lf 1080966172667183162) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 1022420480646676518) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 8191201127926667378710) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440973))) (node (node (node (lf 122887) (lf 12483354682) (lf 122887) (lf 122887)) (node (lf 8707655931444491223180) (lf 1144031961552699476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439694991) (lf 972862191303327756) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735119) (lf 8560145022098342395936) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 102266124582956) (lf 2214731791) (lf 2214731791)) (node (lf 101717107957911) (lf 9372081028500401651824) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 8560009904213916385294) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 990899682778054716) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 15301640244) (lf 12416393367) (lf 12416393367)) (node (lf 2089151) (lf 1022439171270885398) (lf 2089151) (lf 2089151)) (node (lf 6510338137) (lf 990896381558767636) (lf 6510338137) (lf 6510338137)) (lf 3473693)) (node (node (lf 12282306727) (lf 9371972912422530613306) (lf 12282306727) (lf 12282306727)) (node (lf 7047094345) (lf 1022420481854636088) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 846764701211131936) (lf 132506789404873) (lf 132506789404873)) (lf 3359067))) (node (node (node (lf 335897) (lf 1106004) (lf 335897) (lf 335897)) (node (lf 1071961176731369638) (lf 17046683732) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 101553901283135817486237712) (lf 6936804511016068513804) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584161841) (lf 990888686051000356) (lf 7584161841) (lf 7584161841))) (node (node (lf 14026940557) (lf 1144008871808548908) (lf 14026940557) (lf 14026940557)) (node (lf 11511025036863824265240) (lf 1022435872064864268) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509769) (lf 6936651393026784149524) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089211) (lf 990910678565584966) (lf 2089211) (lf 2089211))) (node (node (lf 4093812749) (lf 8486421108292781178934) (lf 4093812749) (lf 4093812749)) (node (lf 104466222612656) (lf 15235514522) (lf 104466222612656) (lf 104466222612656)) (node (lf 123709890961569) (lf 936833394955386902) (lf 123709890961569) (lf 123709890961569)) (lf 3211569)) (node (node (lf 3825606697) (lf 13690896460) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 1044959920871243838) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 936845489851727920) (lf 909387) (lf 909387)) (lf 3359083))) (node (node (node (lf 1646761) (lf 1035953267547095140) (lf 1646761) (lf 1646761)) (node (lf 16174686381) (lf 138552827412566) (lf 16174686381) (lf 16174686381)) (node (lf 8265082710607389065360) (lf 1044956069225103372) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 990910676283883556) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 1144014369366392884) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 1022435872199081998) (lf 105015911211163) (lf 105015911211163)) (node (lf 16913268957) (lf 7010483405318030360596) (lf 16913268957) (lf 16913268957)) (lf 140203773386943)) (node (node (lf 1288081174635479054) (lf 131953610063926) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 97926681079912863791333380) (lf 138003474546720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971973) (lf 8191093041535610290198) (lf 59930430971973) (lf 59930430971973)) (lf 3391803)) (node (node (lf 3959775243) (lf 113255738146894) (lf 3959775243) (lf 3959775243)) (node (lf 121509793849485) (lf 124809335472216) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859755) (lf 936853186433122366) (lf 1859755) (lf 1859755)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p29267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c3824ef78e1e1bbc30f894889cf1c344a744e389c601f427344cf899e3bdc4a885071f271b8419c8706899f133c4978ef712a2193c292891c899f3bdc4a885070dc21b2c19c87048993133c34c84c89ef319143024efd87d20f9c01547df8fbe25222d1c5710b453bde29089328f4315dc32583a10d9e16ba38ec3e11e9d1c6e36587008b2f0d1438143eb868e1c0a0cdc1eb03ca1652014c20b126618fc1ee851d0e3622943ef89490dae00a418583eb127e18540cd861f129e1aac37387fd0e421efc7bc419b926618fc1ee851d0e3622941f5893f0c2a00a418587df12921b5c0cd832304f2253c339870d0d56115449b86e708ea201448b871d01421e841fa43eb926618fc1ee851d0dae06dc1f589450ae21af42cb85b10b421f5c38c87c109e5165e3ef89490c3a066c33787df04f225221f5c7df129218740cd85bb06db09e43374029926618fc1ee851d0e3622943ef89490dc220bc1b6802907d624fc78685750d2a0a3c77e8f3d03d616521f5cef71f32253a1b6c6d70c3e18744a78f93127d00a62bb86e10fbe252449983dd0a3a18fc38d88a5083a066c41586051dee253c38689371f2e02547cc893f0b7619b4337847503ce0fac014836d035a165a7ccc6d71f273e4c2794f978dc23e5619b83049f271aac30a87bf0e421ff418f86e69def1b5c37086ef0d2a0c0419a84f311f61f663e38ef71e591c6e3ef894903360814190871b04fe188c11e866f0b7603c238dc2050fbe252431183211ea21b5c370819b036e20bc4a28efd0ae21af4180832b0dfa204438d87d90b4216c47c4c27f0cdd1c7e38f87c69f0b20043e043e587ca0f8c015448389061f027bfc02702a13df62d985a09ef715e42bd802a9eeb1fac3d04f1189f23c423efc6370dae1b8419b870b0e1e3dd44a78937127e0c8c30487df06021a5437886ef09f218b449989171252229405083db091a0dec27a8f7f07ed1f7e2b786e103f217cc10286f3114a13e44998917125202841ed837b0bd20fdc7be87de9e9f18bc7a74f799df624a27bac70b1eea0c8c4a74f778aea1adc31285948387082c13141c18aea18a47a7419b8ca225440cd894f0e163dea0cdc19b038219444a886bd0d8225140e188fa83833e247bb819b038206fc47d41c186661b5c0cd81e503d63e1449f856f0c6606dc37e88110e361f640e08647128a25247ca85a084b31fdc3ec419b8c6606dc7bc8195033624cc36c81c704b2194c3238651038a251448e894912a223ec2b886bd0a3a3e4c4a78f950b421f6438d88110dfa0cbc7c8890c9f2b16c42d98f85127d3e4e38589489f2317ec2fb832306011f863f085e89f1f0e442d14f8d84fe08f27c5c14102393e2632889509f0f1c2c4a84f858bea17ac7c24f7b8c8e25227bcc9331ef212344944f798ca2254432389491f123de4078870b1ef63dd27bcc1b70c9a251432389490ca225447bc8653123a0f7436b8f869f13194c48e83dd1ef219444a886d70c9a25143238949036e20ac0d68f879f0e1c643e084f69f0f1af42b886330bea17ac3eb85a10b6216cc385893f129e3e1635b85949f0713bc7c0c3f51eff1efc7bec80d0f393dee193894e9d43198c32e8ea09ef319444a88f778ca614a448e4f758e163cbc4a74f738f7e20343fe4f718c9a07327b7c64d1e793db645188a90e16229a7b5c2e100c61de4394c7e90e513da614986a701ee0b4a7b3c36b074903c601c81e5032a06c2053c0350466029a077c0f101de1a9a7b2c11d0da6047a7b1c08b041a18127b0c037021d3bce3688ef29ebf0f1421884809ebb1a6c35284c69eb7152433184609c870ecc1de8e429eb300dc0a280809eaf06540d64f55832a06ba7a9c04d06de0f841d14f5183ce079411e4ef187860f14208443b88763bc27a7c6e1040a18127a6c64b07c218127a5c04b03d20202084c0ed028a04227a4c3c5085e12127a3c04d07920202728c65f0cc639427a2c5770dbe1b243534f4381da04227a0cf3f015218bc11e4f3f806a029a3a5c7fb0e95005602580149e7b07940258195039900560e6801501011e463fc87909e7711c40404f398daa3cd427982f10f7e19f43908f378ffa1b9a79ac6d50efa1e14390871f0ffa1f1c27884f30cf6175c3734f338ca20cfc3814f198db60f6c78c87210efa1efc798c2f50d1213d278cc73d0f3a3c640b1475b834e0c643ad4f2f8dba189435b86ee9e5b1b5c36083330df93cae1e980809e533ca437387fd0e421df43f682ef0bca1a2a794c5d50bb21a2c1778f278fe21fdc3c04f2581d604323cfc6d706623c3c78486fc8eb70dec35880a10ade16243e8871b0eb61e7c78385e707ed3c8e03a84e4895b122c26a84ac9e4320343be44838e32203a23ec47d00f2120a78fc6e1040a0c841824f078c363c1a78ec62d064e0902781c56f0d6618547814f1b8be60c0278cc54f07e93c5e31584fc9e2b15bc1bd86b107ee162404c819f0485164e2ba85929e271b4c3534f118c561bca787c6d706620c4c0fd82f29e1b0cdc1804f0b820e342a0bec11302f93c26407877f90021dfa783c0a104493c1610583009e07069c2c44f01879e173a3f0c8010fc13bfe14682f49dfb0a3c14a81cc9df71b6477cc48d09dd202e406880a9def1c7c40a4ef58142058a779c5770c9a072c2d74ef186de0eaa2e4c6cd0e11171e2e3807f0b91) (ReplayFast.packedGroup 6 0x11bc339501b84fe09127d8c1311ed51df67d8877c9e6f1aac30886d51e6d1b9e36a86e68edb1db43aec7eb0eb940661ee8efaa02f19142358450a02b19142358672a027123c28c84f08f4b1fac3d250119b7e403e0ac8c38a01b2c5456b815916e5402e2b1818e8fa71f4c3f5876ca01300d401c8273040208fa803c5fb0ce53c9e793868aa00b07445d650038c861c0a800c33505a53ffe323836c9ffb1fac3e947278fea1c9c0314ffb88c23f6e7ed80629ff30e3c2264fdf80c63f7c0d447d18fa21fdc4014ff7827e020239ac7f90e691fbe40087ef0d1522ee18888ba9feb22a47f9c31111853fc6136877785c21ddc3b04fef88f602027f6c047009609827f5c0f104bd3fa635e86c513091dc63fb87709fcf1acc3f8c7f70fe21a2a7e8cfe71fa229a27f3c5190a462862397c7fb0e5d3f960a580e101013f8e07180809fc319ac1b34fdf8e961c923b7c77f0edd3f7626e872980c61ca43dd4fdb8e4e1fd43d34fd986aa19ba3a6c7f50e993f5e06c80809fab05340404fd384f20d920aac6e102a7055400f81529fa314745084285850a0a0c0404fcf83f60c541794fc784e63ede323826289ef0bcc77b84f69f1f0b6416880f3027e047a1f2c297052a0f922cbc6df0ca2165a78ac6d9051a0bdc2788ef78f0e1e2c3e447198dbe1b243248702899f1b1c7e342ed85da243449984cf129e3e3c38c89368f7f3c5438144cf92660bb4486802912a23bdc3df89370a5a24bc247852f123a0f7436c84cf0bde17ac19c87030d761b24366894511f613bc1c881130fcb1f0c25887b58fee1ed23dfc9330db20bb4486802912a2181c2f985ef0bd61c444a486210c3a0ce448b893f0e060f6c355869b0d960c04497830b1f6e3dcc37342ed85da253c31688a503f6189449f856f0c56245c30f89490db6181c2f785eb0f7e3f3c4a887070e020cac36486cd128a23ec31a828d12660f6c2f487e50fd61e0c17b4fcf85da253c31589171f9e0f6c4994fcf85da253c30f89490c6e18b445281fb0c4a24fc2b786db0c0e17a43f287eb0f061f1449983131e613e1e07280809e631b6c79847bf8f7e24ca3e3c78b0f0d1efe176894f0c56245c1ed85070c5a22940fd8625127e15bc30f89490db6181c3df89510c6e1f1a3dfc2ed129e18ac48b83db0a0e18b445281fb0c4a24fc2b7861f12921b6c30387bf0f8f17a43f287eb0f8a13ca3dfc5ef0c6a25143648f3285db1b6c30385ef0f8e229431486230c5e24fc4a489170ade1aac7c385070e161c444a889370a5e14b4499891d125e0f6c31c848f09e61efc3e287c3101a1fac3fb87fd0fca1fc437385e905da1a2c35d8f329f0f1f1c452862312923f447c34fcd84e2097a7e5c27104c51f6e3f587da8f8f1b6c18a8fcb101a1ff47e789511f9a25240fd86070e2224dc7e885070a5e14b4499891d125e123c1ee863909ee1f143e387eb0f9a1f943c285e90d0e0bd27e8c5ef0bd60cfc3834fcd8c0e3f327e7cfcb101a1ff418a86db0c0e1c2c4a48fcd8c3a24fc35586e69f970c543be8fcb1e1e25427e5c1fb0bde17ac77f88fb0d9a0faa77fc6db1dfd3f1679087fc9f6f123c28484ee9f4f1b6c28784f29f1f00a44a88ef70a5a24bc247852f123a0f7436c84cf0c0e18ac30f862d122e2524452845701423e0a390c6e11f891c6636c84cf0c0e18ac30f862d122e252445283db08b602841fa879d0e421efc27946f98ae23e3a014c7df129e082c37c891d00521c2c4a483371f4d1be67db87c10e321f5c3ef894f04160cdc7e586530e1a1c2c37c86f7126e252423582790cea19cc12f83330b6218740db88fb127e072c2b785a112893f2e19b86531f6e1f0438c880f0f7e1c843fe87cf0fbe253c10586d71dee133c415870d0e1624dc4a4852b08d609e449786750ce6098c35f85b10c0e188c310861d016a02dc37e88a5127e02ac2ed86ab0b0e1b9c10b821d18ad3f2606b80b89f8f044c15e4fbd8722167a7dbcfbd0dae3edc4994fbd9f7a1f7e10586e1066e0c8c18086951f861f7a7e2c3010d2a1bba7e1c61f0ddd3f06050837b07ed3efe26182d89f7b139c49b4fbb8dc20a3c19a83089f73119c2264fb79dee133c27984f107ba123c48e852b125d3ed61f084109f670f3c0404f1b8dc21bc437986951e353e7e39480628eef1fd43bb4ef98f7a1dee3e5877a895f123c2574ef79dee1b8419b8ef912923e7c4a8820b0c8e09e412f8029123a11ac33a867303d617c430e8449079216a42e64fb18e421d627d7c6210cd93be677c894f066e1b8438589510ca21c1a78ac69b06013c360a482e89df324cc77b84cf1e1a13e477c891712521efc1ed87210f3a1f3c1918f2f127e184c1bd83f701422294102862d1e293eb632386729e1b0c8c7864fab8fca17a27d4c6430e013c3637086f30de217cc34a8f0c9f4f09e47d2c64704bd3e7635689288fff1c643ff4ef98db213e448b892907b63be27cac6e104163e527cbc20b0c093c1640687be9def24cc49b86e11dee254419c8f969def3e9449b8f9d0dc23bdc34a83371e093e961918f9c9f4701e403e818e9f430e847794f9d929e24dc3708f9d0e221c344a489511f3f190c3834f9d86721c344a84f9b8226369a0bfc0b102fd3e6607981229f2f1c1c36c84cf0dc218cc32786430c9224744a4894507ba116427987c10e321e8c2138391125e)) (q (ReplayFast.packedGroup 6 0x20542ed8f2ca1cb0c6c37350e38ae21b143f850e18e1a2af286fc32d138d43763868a9ca1b707ec18a8efe838307041f28300a19f0a3486750d98d5a295a86bc72d0ff9133e14684cea1ab01fc03d84eca1a70a2448550d1822612ba867c7f509e2179484350cd8c06090251cc48f091a28e2865c28d05e1432679a82f0a18f050409050c5a186252c18789c4a1870c7418b890aa18301dc03d818ea17f17ac2f987bea17b1a3434a87030bf60c0285dc65104161efa476d0bb063a0c6447650bb92960c7c45150b980f20e1a85bc4a91dc142d603a84869b6b0be40a94cd19b6a059c66850b3827a047284ec31d213942c614582f4a15f07ec17950ad8ca618127edc2050601117e7ed845ea157022479f50a9900e1d040b150a787421122852c6c90c921c02851c33720e9428635a87f08f4f1e2c3d3509f8e3e13c284ec10702c1426e0cc81aca133041c18e849f0dce1ec4403506589f2419284bc6490d9216bc2d581eb0ba1425619b8300a1270cfc38c4f6581e63d92848c6530891423e18e86e6a11b189435b86ec8f671ffc3d943838c4e0e0c2c9508b8dce1ff478287cca1131fbc40750878e3e1a2a833c62520cd403e1bd900ea10b03cc841c13f023942060fb85caa0ff07dc2e747c187ba123c3e087d6a0fb098c1328209039941ee3da87c2a0f31d943925077828a042a83ac20b060141ce83584f28f0f0cc43c38800a0e31a34799506f8e4a1d941364f838c263e0a807d00f1e2941b6076810ca0d73dcc37350698c321b9a2d0c1e303aa168239ac1150e6a1c5a833c6b70b25419631586eca0c702347e45061811a02e282fc46507c2112282ec27704ea020282dc6510e35416619f90578ca21c1a77ac1891de9415627e86eca0a71b2c799505186463cba827c62b0ddd4136327871aa09712dc2755049891e411e1ed84eea08b193c2978700a07b077c7b5503b83da06d280dc1f50b95404e1ee84eea01f126c7e7c7ab0f853ef6079811c9f570f6c2794f8f8e4a1d941374f8386f616127adc0e1031d3d5e0fa85ce889717e42254f4186d60e9a798c1351ed53ca638a87169e2b0f6c77d4819808a40f2406c045207513de36d84f68ff71b647c147f98daa3ca23fbc3db1e611fd61968f148fe7408c7c747ed80723d5a3f5c0351e811fa63618fbc8f7f1b7c3df47e7877a3d6a2d0c5710b410fae36f83ea8fc7056c80747dd8c46406a3e6c6d720251e5e36d8fce821f00d408742f38db60bca2c2c56f0b09167e2b8859e835700c40d541a9806206a21bfc03306fd0df6019837c870300cc1c040a3805a028a08ac041022902ce01f80b28377010c0dd41bd808606f20dcc04303710e560228394872f01141cb4393808a0e4a396c80d0e591e3e3f4878e8eab1fa43aa47638fd21d8a3cac7e90f2d1d4e3fa87528f171fd43ca47478f161d1a3a1c78b0e851ede3e687b68f631f343d847418f9a1d023d7c7eb1f551dae3fb876a8f571fdc3d747898f121eaa3e5c78910311e6e3c4879a8f1b1f2c3ee47658f961d923abc7cb0ead1d3e3fd878c8e2b1fe438a47338ff21d3a345c7f30d151cb63f6868a8bd31f9c2f4472b8fc617a2068c73301a1018e39680628e4b1cac03147238e4a018a38bc72300c5004638b8010a0870dec30986b107ee0264121819f0b111e1e3c3878b2083205c37e4f7d8c6a15c47be48018a420cc417886890dae0bcc2f386830bc21bf440787c190021f0427742ef8db60bba17bc6db05ed0bc636d82f085eb1b6c17a46fd8dae1bf2279c6d909e513be36c84ee89e31b6427844f58db213d22c3c56f0b0d16262b785888eb7186c3ad436f809a0dba819c04720650a0631182809f1701247c550038dbe400a7e4c0471f91409e2339026a03b188480e4fc784023f1a7e1c6dd1f853ea636f8fa89f2719447c9471b8dbe1c6a7b2c0491ec93dc60258f70814f0374053419b8aea066a7b3c04d1ecd3e660248f989e231b74788443b809a10ea7aac1e51ea9042601b81089e8700dc7a14f338dbe3cca0e6c04b03990e9e02683a6875701341d543a5809a0e921d1c04d07450ea602683a88e0b1b7c38247038dbe1c0a383c6df0e0d1c0636f87008e131b7c38445c98dbe17220d7c039035d0c2637083088de31b7437840ad806a02b2054c035015106762bd819c86e715e41b9410d806e04322d7c5770b5d3c9601b8f24823f012408f41238092048a090c049024102e602380b8815700d405540af806a02ba085c03702150476024811c8b2b15d42ca45ad8aee16b22d5c5770b5506b601c81ac836b00e40da41b1807206c20d9c03903650e1e01d8386870b00ec1c2438b80760e2a1c4c03b07110e3601d838c86031b8418043038dc20c0a182c6e106090c1e37083068b3315d42cc46f38dba1bca377c6dd0ddd1bb636e86eca06b011c81a502f8daa40ba804c623201140fe19c81528e2b1c54008503d819e40ee1d88ffa812302443024371874e15e41b886a6a07317fc108820f0d4e40de24a84970055168631d85a0a06b0364216903286df0dbc1d25033812202e2818c615034e0882817c6d90dae2a5a816c04d09910a06140846ea05739042c18e2098df31bc69f81591c7540a60ac8c40a04f19141f0844ea04b35340ac8c7ca047012402582d8a0430dec704501f802e00640a8501d8c8a119c339446f8c8a) (ReplayFast.packedGroup 6 0x461e30e85cca30b157433944518f361cea225c44b08a1460e02280411b5946063248708a2ff01ec275517d81ca121a8bdc409090d45e606f8484a2ef17ac2fc8416a2eb235c26a88daa2e718bc88251718b6629da8b7c07f00ee12128b6c6d10c9a072c2d643fd8be2180c11e42d787fa102c30242cf85ae1a6c167516b8266039c2548114a2d300740405167880a037c01180a8a2cb162c1c3458f81f21a9a077c1f1004a03bc164c58f03610afe16482bf0d4d458e2008384a2c3021c054515f812605428aec0ef0219456e1b5838481671b2c3814083810602ca8acc58d0711455e04280d301710b56351869705a9455604480df0151454e0f681b0a2a33bf48994fb380763eca006cf9f00c61ce43cd8115001a0e4a8a7c6b10d6624a28a6c48f0916290a8a5c3bd17f945265f78ba90b3a300a2dcc7250f1a16e281bd0370995426635790989e830f0c7a05147832206a2118c231035d4516591829f17353c4e370828f1e25450e0a38f60a2830814182513f8296139403c818ea27b0c8c78b82050d2a0c1a89dc297060d44e606d80aea26f04f4090513584163eea899c64b0c0944c60438150a25f02340a8512d81a602ba108c211151944ae2f98306a2530d1410585970d360c22893c28f066a0c0a892c31f20d31ab483450fb8c2643ea891c20b061144861ed83f6a23f041c24f510f9e0a1cf285dc345217543e60e582d8a07303cc08f4a398d9a0d0c3814a2d8bf60c224c5c30b033e0a9a496c54907e1246e0cf83750b3108464968a2d0422246c2aa84f921f21f143e187c91eea1eac3a187c7147240e41858327100222f4485899f1316433e0509095820e059281cc7c90f8e1f0c3d587c51eea054c7979039134a2522844c075021540e64cf898b137612341ed90389473054c52d89f7091a0f6c844830b064e28e2844cf2f155240e6358861306f6127c1fb809902be404278bc62d124f0c9c377491b8422246c88f84f109e61a0424685df133e249c18787869237084448d4a39938e2534477828b03f60bd248dc7c90f8e2af44a489a51366267c0c4891a934b0c3c400491b8f921d0c0838161061e270a108cf1709f243e41918f2f0db21f0c38f87ab102a40e41088a39134a1bbc34a86a9219e25fc48d90e721120a2449350899292041c24f837b154d269619185f3119a25fc79685db134a42524e8c0a107ed269636086d9050e1fc44d290890d6629324d2d10f124d246e36c89a4919b0a3c19a830084230c8c79790390e3e205429582110d2a428a108c3231e5e1b7437782110c5a25fc55988cd140228844e8875b123540e63e187ab14b62aa44fb848d0d620dec24f9023820e253278bcf172201084614783350da6408c1818301042240e40098150a23f43fc52d511d8c961b3c1d085aa9e2f446c78b897ea2370c8c88cc28f219f0cd483a4f1786463c5c8674587834e1acc2c3510f8d6224f2867cf2f0f861b6437786a921a6433c36c8a5b15522534246856f05121fc2516ca2d221d445e2f382f6a21f13fc87cd0f90a56443a888c6830df928b64968a2d15761c7c40387c90f8e43644e183170dce20042ec82f505162532516d1111459445686c86e70c3223aa888d1111575444e1908fdaa223444452b871f100e1ab4373861922260c844755113866a0a3c180820511d5444619a828f061641d2496d10d125a43e4298910f947213c285fc48f09e124b6154892d0f921f1c85f832d051a0bc417b830b03f63ccc34686ef0c5a23aa85fc2a9125a270c85ec339064642f485f86eea21b25fc885c6cd1e6544261008240a20f0804131510584021812881c1a70541440652b90ff891a13c287ec651068a1c2287dc37b0b1143e627884f3091a0f7450050f785f61a9a874c28d065a43a252cc3db1f4d28b64bf8a2d125a416455f8a8f0db22964844894aa1eb3bf43024a2d945a2a323d4c7650f5128b64bf8a2d0daa433e52b90891291432618b90c8945b28b44bf90d314b6123436a90cea1e311941f090a78c96429a872c5e309dd430e357861921c928b6496905893bb021401549438d8a2ac2496cabb151a24b45168539205e25fc4a190f0934b277484489149287250c8618a751e6a20044d2890b091e1f3435790e69287140c51c83e109e21c7c40388151e5a174c319863b211e250c49385770d5a3d3c47686e6a1e329f424786c7219f13c43e1871f100e433a516ca2d151943be19b827106c5423e357908e945b13fc295892d12fe43bc55f8a2d15660f744078f8509e543be27f852b125a25fc877867b091a43c438f8a0121e70f7427950f1900e205452d8f2d1566174c847891aa1df40bc4bf84f10f861c7c403881521a628ac55990cea1a71b0455e50cfa1de2532559c63f1e5924b627f897f0a5a14bc4968a8f14f628b408986c7091e0f7427787c30ee21ed4258838f07222acc36487190c9216bc1958339036e271414682bc925b2a34496897e94eb0a34869492d925a29d436a90d91472433c4e14a758d8e29e2496ca3906721c642788a750daa1f0c38f87b5100e24b4877c2890d5e1fc42ea908e925b29d448d892d128643b60898391096129d636286c714e943ae09d811ca1d31f2438f87c7102a0bdc2f08f2c8fb31fd427885e10fb1422624686c105121ad487384ef0bbe178c8448f2ca1cf1b043e1871f0fe2))) (q (q (ReplayFast.packedGroup 6 0xbba1bec78f06f94b9e36590028b3f179c2f087a50fb6109c32e859ea5cb18841f08247204d435e847828921ad4b8e2bc85770d421a5c2638a13878a0e92132c2651426147c53542658a4a146c50d425d84ca17ec12e52e1840209c48f08240a5bf0cec16952dd8ca20cfc105826306b21efa800c28f20014b6e40b8f2ca5b3194c22652c5a58a104296bc28f066a444a96ac5790aea01f41c452d381aa4182968c2791f6d4b3e34a82d2a59b0c3c17852cb81b64b260438f3ea58f18840fa866b1f661042962c62f1e7e104a3ddcf9f0f76136a961c29d125d163e07d858ea583003c0d552bf832206e295ec2d701514aee00c8013028e0f4404052b9883a455a95bc53b031d4ad66ed80f92146054a92ac0df24a94ace21b80d901714ac62af818ea55f0a7417152ad886602e22d2c55f029613b2122c3d50b4908ee11d85f304894aae10087ea88a3045422883968b4b052c93243818b4a191c2e74061803e3cfa02fc06100be0e023c7c78f09b14aa60a682e89ee307347b885aaa54f0f3c1c452a587920e9a8edc1ad23b606c2951c65d08c54a8620680a8a53f05341ea84e8a53b036c054529b81b63cfa94cc36b07860e1294bd10b0ca21c648eb825ea52b1b2c2988444a5270ec41c9529183ee0202166c5330a6a193c366870285970b2c16686a687470f1c1d1528f810a034c054528d810e1faa3f7c07500f213b23ebc7ef0fae168a944c40d07093be60fb85cc8b5b192c2d647ed89764a2226ec4dd1df20b8a0f2c1e50fd94a2e1b4859d07294a260a09038a50f034c79f5265806a036c040442d885a10e4302504d875e0da41c9837d0e9e1e4a222c64f0e1110f6298904c849f10f42228604848f091c1278604844f0754932421f843e17641135285879216a41b752838aaa063a940c1410976047a93fc7250ef60b720dec757037903de26080f7023d49f621f9032a4f703cc7c5527988860e8a791c0791e4549de0fb81ef0b291e562219060800b1e547cf800507253cae0728f2aa2c70f2c8b147e38fc6305293ac6b70361249e3168691124d49ce11e824301ba02a2938c4a916853d467a8824905a60732937c08d1ef549b65ae854b16b549a62ff926896232c4c5c48bbf053e2c42935c0bf15f949a612191530481499e585813316f5499615682dca4c715dc916837b13ea27c62d989f0a4a715d449f5251a4a22fac1db8bfca00b494c8028b9aa28f0a7c8a35261826e04bc58e525f807200d4121525d8bfe15d42bd81b10479454e2ba857b22a5496e0a384eca4b3033c0608afca2e315d42bb8a7922e229ca914d2291289495e15988f89627495c58982991619495e14d829d171547961b491e4a4ab1024054525383ba075c5c25251877e0eec5f14fdf83223f7a927cb5102b62c22926c0c5019a2b72925c40d071549160178033162d2b569228ad502b22c4a922c15b2489492600b80650151491e911823ca48b0574562520d878e4832921d24316f62e0429e8b78a487490c5fb854117f5490e2a585451801490658e854b163548fe0a683c709d948f658c84a9160d420632a9080a477126459052398ac21bb291bcb1509322f5a91ac1431ec148ce178923182c248be3a08784a45b15d42bb8a572457293c2d98a50a3cb128c8f252298b662522913c0bd1f3d48967a1806723d9203620f880ca44715d42bd91f2a4433c843b4521f969e2d2414e8b08a43b160c5ba521b808a010459b5219803e042a907c6970d4215dc2bc84cd099610bc1d2520ba416483a90bc5e709e948562ba857b03e206c2909c509217d48462ba85790711483e5bc854916f51e363c68724a41b15dc2bc84b7074d482e2a6854f17ed4826200920787960e1a902c27b03ee19ba871c48f21c5480e1598b26a3db00dc8f6520197362c8c14e8bcaa3ff05147b051fd95c2056458f51fb9712160c5e151f9839a097a8bdc0df22f541e683c826aa3ef2ff43318bbca3eb037c23f51f383de06c28f8cb6f16d20a7458551ef97e630042548b3e9033108440c51ed81da021c7bd45cb8aea15dc03e807b0b9547ae34886eca3d31f243e382f0a3cf039424247298e5213628f2c3bd0a7a107c1c991e38f4e11728f0c5eb0be6098a8efc7950f75477607887ed23b718a42c951d986d60e221c0c4d907021e3e3c787baa3af07a40e651d581ba3cfa8e9c295041e0c028e8c59903e2164a8e7c1471e8519a665e8d7702e638f2332c6690cca18128e6c48f09dd472e1f08467214d47260a084eca38f190c8e04677850a19d633b85eb0ce91fa62b887e8a38b197421351c385121b1c39651c186721c0a8dfc6cb0e0946f609f81209ff33fe425851bb87421b3c26351b98c5209028dbc32311993d362bb8f4ca36b0a3c18051b38b76190433651b18c861c6a8d7cffd0f8946b60f881b4a3570f3c1c651a98f4a109a8d3c19f0b3146960fd82ee9f6b11947da51a386ea10620bec33302f946860a384e4a017038c8054117804a007c08b9036a2670a740d44f53874e0e8c7a99132a33f03dc07a86a6a33b02140698f3f0152455c8cdc3e10ca645ca8ccc64d04bd106e2f585f90829104e20d85f108250ffe20783ff0c09465e14a820f060d46560a1810aa32716740dd5191827e07a416282e8a31f1ccc0dc518d805a032438b518b8be6180c20b5165879e18848b251898b9e) (ReplayFast.packedGroup 6 0x1e5e7e2879694c7149c53153ad8a3a40629d1cf8521c94e361c78ef2943f119c9c693a28907120c8094a15943e14a42908a14943f2a1c28f8a1e9f2f191c7cb53178c8e4c5a9d5c3cd09d94b96972901ca5e3132c264869f0d42125c24a804d25e14ea636f86511f2d4e9e34886eea74b0bf430252f1a5e218129d1c62108ce4d7271dccc91b4a059c71d53a188ce4e7e1f08414871b0f2c1c6539d82be30ca9b5d2fb07aa4daa9cdc6490b554416316892722094e661e6838ca72f1adc3128598807700ec01c8598a72b141c27753938a164062807c48d201d4e462b8863d07ba1eba9c7c11b092e03f29c6d28708994e2e3fe93899e0a4d323fcc28d0d5a1fe29c3c3c10f754d6e9ad82f4a6c31ab436a848b26c11fe624587f8894b12943f8437f8b060dfa91bc653089d2f6e91b8bdaa70b0ee43dd47f98d8e1fe29c1cf211e0a12349bb5381809601342d7537f87b60fd29bed06104c54d862b89360a5e30834978465786f61ac42b783db0c1a3ff47ba87af1f06195c1f8537b8932394a345c49b0f621a2a9bcc29300554dde27a85e705e54dd62f382f4a6e73c143b4537183960b42992d16d264a3bca9b7c74302c14db603e936b80f617429b4d34d221e0592980d30126994d9e78284f4a6cb1e0427a85e30fe14d8e100933726663dbc11e53618d861fc29afc6db0f861f243f887c70bca0bda3e0c7c10fd1172601c803504750d1e32883470b91055e0118156a6bb0f8420b4157804e055a9adc6870f5d38ce75a83ef18c1088e050861b0445319669a8c6502b238ca65ccd7302ea32e29acc15f1c654d5e65d8d7502ea395a9aaccd71a0e05d46425353891a147c809535184160c129a7c34522454d1e358837b268e4d36246934aa0873ff47ba9042984b056c0ae8c24a6970f6c27a53499ec602a2939d273010e090a9a3d1af0b114d1606e80aea68717ac2fc8410a6834ca478083849eff008c7bf533f80c61e2422e533d81be4b22006c25f001a09728ccc1cb233143e636890f88b1f163c0a8533b9d6e34a424c8eb0a6731d6c4fd533784824a3c12e5335891a13d2999c241251e441a998c1e50b314cbe12f8fc904cd4cb67ae8f8b09a14cae01180b8a3a30a5498a83088b2b173c2ca4593a3a2173c2c94f01a65201fc1e781ad0b291f5e0cd85951e0216623dbc6c70ae20e443eb868b05721edc25853298b3247440d650278c4219141f0902708924a1c8ec84148bd30f6c2f487af0f8e1f143fb5327810e02b2992c1f707921742991c27f2643188c339496d865a25b282dc52d20b54c7e4ef80a111ad3cee23b8f3aa63b188c98dc2050479465e98a9196a633191c10082730c46097c078823ca62f08043118604a62b00840128150a0e70f6c83953138de61bc42f5868d0e054c4678b868d0c5a190c7d4827f0aa619ca987c0a10632313a986c62d040a1c827f7c4791fdd4b3614592cca34b0a2c18691a48faf15c43eb44dd827213728a8c57722a100061d980009b2b00ec6ca437d87720df292ec5ed24b91f0628f87c0a1cf1b5c8734371809a0dc23fdc3db0ff546ce31391b2a61704e4170417d8a4e05f208bc06f022d1f6629087d88f0f14843c3500f8d62403a3b7c0490edd4a2e1dd928a870307ac1c0514783a2451a902c6232409464e0eb9192a267076c899518987aa4622108c507042143a629090e8a1df0c8487750e18e22438286ec70b21b91f9e06787e68b2307c42c8528987a64a22164c1f105914c260fb92a8a4d317b493447e98c7a1fa28acc3cf22b1020e05e8082846307b411845a18d7a1682559c5291565043e0a1810ea50f0214943530782863d0a8ecc3c323b146d61e69210a3031b248c04f6787863d9a7aac0391ea90d0e1a191b483830814328834503814c1628e84f2a36716ec8d984010b254c0e10283210f7f0ce43df53019dee0bd297fc4830df90fae36683eaa5fb1b442d752fb87aa13b27dfcef303963efa7eac1f31fa94be60f681aca5ef0f4c33581f50ba14bd606f80aea5df0f4427451df8ca6455a006c65320c10016251853d000a477c26c40058946107c1c94001808a12a4006800500021ce408a41ab83ae160c0c881aaa5db083412d8090a2d3036421b90609b3317c422745918b2206c26cac47508f645a41c24d6b81ba4b222c6c5fb0c06114a201d2ed080636541db8d990772366c97785631ad6155c6cf80d90b194bb62018d95076e36641dc8d9b25de158c6b585571b3e355c1d792ed1b2d4bbe6ab84031b2a0ee46cd83af1b2e0edc6cc83ad09da138c03a814b096e4bbc6b552eb81c6063a95dc0df081245828b1c14b031d402e0a5900aa12f425c2e34d9d828e4aec0854403a2c6365c1d88d990766366c201855d1b3936862f585fb047916360b78c928807458c6cb83b51b420ec46cc83ad0b1a100c2c5838c8b1b458c6cb83b51b420eb4975838d0b1a36743778504a5d7458c6cb83b125d63662795c1f51e554bce04a80930c094bc6104802aa5df367c976c16f192610cc830529981c6121a8b1d29922c54a263358f56a2c70eb41b59163251236728b1c3ad1b320ef46cd8c291b3a16948b18d6aa5334a64975c4011b39458e0ac8d5719be36748e78d9b07720ecc1de8d951b2e36641b59162a5d310dc06c847e9fc719141f0878f8c4218123b7c13d1fc50af614682bd0ede)) (q (ReplayFast.packedGroup 6 0x18ec37e880f1f0a1ffc27985d7211d1efe32187be9d930a2435786d50c161c2c8478aa110061ff419c8ec91e0a1fa27e6c617211d3d3e3288fcc9d931b2c3648a6d21c62a6a3f4c44509e613c41ee848f143a4a5453643e586422a1419b87e91542148410283e5153e18b439043e587ca27b430989370d660c7483947e987ca27b430987e8888b141c28f844514391fa619c91130d36471c85e8a9f13da24dc18e908f0ffa3c143f4929514da515454247e993da2a7450e847d08ae140476443e58afa24dc370887b10f2292408387e90d2a0a1c34d86a3051e0f948ae89751e9e471455090bd238e192454f8a9d1536171c18e85b31a71471649b86b30ade1b8436b86c1150a12343f887c3275a466c50e47e9926e2924359820506020ce455092d712ea0a249f98a848fc3021c01547a3864e4f4a395c33128b9096631e83910ae21cac3f082590f4647143f45477865a442c4ba547586622a82a39c1d904d61d843a68727001206a27efc0431fbd51c617a946f8d1213c2a36c4ef0f921d1c0c0546b87920e92a34c17102c5286e7c193890f9d144e2898a1aa8cf0cf438c5465830e027c0b14a378a42149c51b54638c8a1122110c225018e0882a30cedb02da334aa2fc51f2031517629486fca717054c8b08205048108562f382149f9f0dec308912127161b9c0af934d1f9e127aa2dc50f0a3629b280cd06b2031516618b8f389e4f1b1c79351118b9a19d224fc48d06f6127a813d3dd204d1ebe36b863f07b21ebc3c1881322220bbaa2bc4d514fd515628d9048a8a741144e947978f2e44929b8c6950d1a4dc297fc51925fe1f32807d0f1156924b62d98aaa842b08541fb478d9e2a1f147ba83db06f6184c496900e8b6f1e342db5451820e02849b451af9e2a46bc87d544f8a1e43faa26c3c7074d512e046814ea89309fc9dd5447867a4f12948c3d32521511630d80a10ff50e661cc844a9fbf07447ef5443845e0792a20c2331ad550fe14b8308a87b4c9c9a28de0a8770f842338410a113007c8444005876600129fdd0c30636069c9fd8802a15b082c8565013891e145c80950f38a1643ca9f3c647040209cc9f38260a85f1884a17520587b61eba13dc27b24093e5e3708f9686ff0eec1bf535982b24d628e8c20f23a14c2e0f1930a822f019c08b54078d7e501a9dac33b276943ee35890fa8b471af42d153a18c424e82882c6dd22093e0e3588f828b0f18542c3530d864a4c328f9c3d520fd06660cc91f2a1af1abc86b541984e25062a1cc0770ba150de310866ea86b41c478b5025a04a395aa19c6e728661ff277dc7050e0e1a342f586ee8bab123487286e70baa175c3f887c31df54e6e364939aa8673c84a115431a03a14caa17c4750ce550b6a008a90a857123490b45e58f861f243f887c70bca0bd2963c6210cda4b1c3395429861a23d2a13c643264500ee312803aa84b16c4a065423851a0cb41785217865a485a8d8c52d2361503e367940e86d70dac1c351178efe3e1488b4f898c46191c7c454218c8a113287ac64521e9445e88b84eea83f09fc783c6232029246e48d8f06a7ff1b749ff4483a8161474241518983ee4622a0ec46727ad4cce1009332a837140c2b454178c46505a451c313061e228aa0bc27f04763684a0b5419840208f2a0bc23d22aa4c8aa0ac653220d29a62938a68a8271f1c40b87850e3e123c28c86fd0bbe13baa00c4752801504630f901493a30f6c30d89d0a81f0e842684faf8c8a3ebaa06c61f1ffd502e31f851d0df9502623593d6a80f18fc29186fca80b0d9ca01c07700ea0ba2a00c62127ad172610085c90c46191c9eb8fff047a3fb40f88fee8b5711d433a439b8b7e1b3c320839b0b551a2e2b7837b0d1543c629590f0a37308148dc4a1f87c2287a9ffc65322094fe629090fea7e712349f95365861e24e29afc01927f1485e14686d926be4d9490b40f581ea048a9fec6230cdd3f161778fc50dcd16ee32085ba9e4f146c7934591840616429fdc76b05414ede89293b70ff93f2e3288fcaa7f3019c08553f783e63d629f9c52127e54fd60838d4ca7e7439c27853f1873a0dca9f7c149031d4fb604c83f4a6c709c49b1520583de368490253eb804a053a9f4c32706c50a8e083872d0545255e1998956a1cb200c3fe87f11e0a43923dbc63d0f6d3ebe2338faea7cf4a3c11f47f9862e1fe29f2c25d03d641f22ddc61d0b754f8e1e9847ea7c33cf412f5217a42e0bda83dd06d021a0a5c18142a38ed20a8a257c1130a3612bc83d84f0a4f749ec2684f27865a0a3436d848d26be13bc2f385e31e4e0bda9afc32d051a4d7a9efc52109e14f7613f901ca7b7050c0c7502788ce409a9adc31303f6183c9ad529d810e4a723e9c1a70b0e1f4c1524a1f8c8a119c50f91d90821488614581fb034e0bd491082a4a7b309e480e4d0b834e0c6468553d784f23eb29eacf0f245f48bc0b253d38c5a1bca9e8c7f10f8613ba9e7c49d1f9e13ba9e6c60304c54f2e30f86f2a79302c413353c79e421f3a2ddc5bb0cdd4f1636693c38e061c143278532a78309e412e53bf8bf609029dec8030f5612729ddc62304814ee6138824122ae441a2d1c63b0b4548fe265923f09a14ede78290fea76b080413891989e033c8417a4595835a3c042ca53b381aa02e29d8c6cd067a400a9bcc29126f14ebe97a93450ce5) (ReplayFast.packedGroup 6 0x204c88c8943866625fa409c08306461c3455d4771836e4f22398c28f039644d487c8fbf05a2174e09f90388b473afc69a84991d950e56196910c81071dc404189c306622a3452b848d0a4213c43e487c71e19020e52b808312fe070454687710a424b5c47593b7129242c455d408394ae1dc40418a2b1566203c7c293ad1519020e3b88a8d0a42020c53c8395138643a42d18ab10c763cb4407877f18c5168e0e08a8d21e227d49a68a56872b020c53c87710d820ccc5468521072a1c7c40388150dfa18ec55883a10ba50e560418a7903822a343b88521072a2ac487889f51e2a295a1caca8d0ee2148431d8f2d1026203c3ed87ff072a168c1c785d38382020c53c852b0ee20ccc1548a8d0a420cdc0be8e0521461a6c352927b1eb90e560e08a8d0ee21484796880f0ffe082c329808314f214ac19981b7066e05f47028267214602dc0c0c0f902a105f618583230642445455d408382262a34247877106661484041818128da1d1c2ef92da8107194c08981c1151a123c20e87710d820ccc29080b1128613bc3e287c30f921c7c7ba87b50e8e205486884b102fa1bf4269838f0306174c31d8ff913ea020c22a856b042215b2041c3b3222e0e543c5873101060fd288bc36907e13fe61f084650899250e329811303822a3424787710d8214841eb85df07b63cb44fa881108ca1ed47fc477183822af43b88a2b0fcb14bc82c4771957a1dc48298a788ee32a3428f83dd0fca270c55e910b12fe0a34196848f09de1f0c3e487710f8e133c17b81b703f60cfc1f288ea8fcb2af40e083392216416438c897f0a0e14b44a18a7902260d14546848f1f261c642978ab114560f741c887e509dd438e1938f1085471b6424686b5054542c61918f2f1e222a9c52b875b13e9428630c831f0dcd422e19286f29e1b4b344a44eff85162522631c28d065e0bc41878948954314b438244cf865a133a54fcf8521c52a76a018364953705646314a85a26e0d92536c70d0381292628c848f2826445c17b880f143b178437e49ed89e213cc24783dd136b29e494a8a2a92eb0f8491b49378516041c91782f491c30f141d347e9867e3f4a0e0c1c115091be636186f88cf71af437e41c983924bf20e0ca4903822a84786871f27f1129624690a0888b0c3c85843f98a3e13ca0e0c1c111c20fe4a1a8a9e838311140e089b503f624dc145830d094a19ec4ba8a1d0fd21e0417a49759e1a1c7c9a98a488fd307044da86db0c9e10f4536848f0fe21aec3638703067a25d2252c1c1136a0a2c36d8f0d0f621c7c2f183dd143a10f45248a6d020e123417a849d21fe12943c0467b9e1a1c7c2b8868515364e548524445926e1ad452443f9838226d449b831105163c3438f83f90ffa3c8417a880105e2179c550832b088a13ca1fcc1c1136a19ec49b83110d5e3c3438f86e70bae185c30584f313da2a7428f83f88cf7238433d8f0d0e3e3bfc4ba86cd067a1fa277fc1c1136a19ec18a81fb1dfe3cd47e2c50720b119ee8458a9d154207044da8f0d0e3e438c50e867b07b64f644f6467b8c320c540fd84f509e619ec34486fb1f890fe69ee8a1c87e70fe42eb83f2a1cb15dc2ba85cca1bb185c9bf50a9900a3ff42c3508b8e162a82786c1c1136a422c7869474a1171e140e089b5259a24da786c9370f0a07044da8f0d259919f618a861903f61e1440386e70cfa0bd27a7c6bf0a4e1bf2786c1c128ee26d26e8c1e91e190f961008f4e83830bec0e08f94857707dc17441c185f60f940e088e106462a7c49b820b066e44a455090dd0c8e09e412f81e5057616ec54c81a71ba10aee1918a9f05f644a455090dd04f20cdc1058309050e44d44ba83e52116200c3b886c10c8e097c0db82bb05b60d947a290c10399422e1918a9f03824c144704f45852a083c1844ebb9ec6029a43cc6af0632449408388030ed60a9a405d0a921850bee17d8a84888b1114365945a85f7202c55081c111c21b8419c90bd153e186475d82fb126e21e486187fd1e0a422c34686991e89422e19c87e89e8b1b643538f450d761b2c3668a9b14da25d42b8848f21ad3aee85e8a9f0382238418f833907ca13fc75d480b8a42202a43dc1a71cd521e649b83e5038223842bd857503662a640d38b8c9017202c43c8a9e90170f940e088e110161ff4982480b9e0a202c27984f10bbe1a0437e4879838223841918f2f126e29248368a99020e342c98a81b28df318f437c43e5926e070447083e5153e1864195887b10f20c6c35790e515420ccc4ba820b226a44ec86e864704f2098c8cc9061011a2a1429b8f7f00f201d406a80d902a2422c1d2867706ca4f5c0798a6d2312132289dd0e515420f9454f81c111c22a14357831b0c32148483989ed27b24372872d1c5143a193c89d832b238a28741f28a9f252a29b436382890d5e1b540e088e120b2141c542848f21ca430a8e2c32b07ca2a7c8e2897505121abc36a85970d961b245368a9b0a4a1edc2458a48a38b070447091c5260b449452451c58d9a1ff478287e9150944ee51c8974a1c70f7498243e5a17a2a841919119066625d20e0c3e51532070454f83251e5d3b2635a810705491efe086906d2275070696b897507ca2a64314887b10f20c843df832b06662a840e093628f7f0c84542897507ca2a6449b82051d922a7413f87bf15421b0429085bb1536)))) (q (q (q (ReplayFast.packedGroup 6 0x18445544b3185de48bc55e4b138bea17fc12f8bbf17bd1f2e17582ef0eda0ca47e187cb0ece0bac2ba85770b8e43c23e5c5f50bda19bca179215177e4f9a3b3c5ed0b623ffc87c47138b8e2f7a177c2ef06da1db45e0834d16de15d4493857b03660d2c2bb87130b8e43e45e5471386da2e245d781d901961b8c32a826d0ece1f2c0c4871285df25442bd89270aea06cc177876d06da3f0c58a83231e4a2ccc1598ba1177e2cc2177c76d06461db4177834b0af6249c2ba81b31f8617d42ff8b31177e09849438b1311e543660ac8acc977f15dc2bd8b5183d60732598c5750bda3ffc4e58aad11e643e49d342ef8eda249c1858fc30bea17fc2bb857b0d222444454828d03f60d2c17787850e822cc404c928702c609840c481cd127601dc94a4b31924e22a42bd857503662c4e0a993048edb43644a8836d1f8615dc2bd876d173e073479e807b16223d0c5a8476d86da2efc7e185750af60acc598876d023a01ec09d81b116254366351911521463fd67f98953062e24427f9c31d061e27327f8cff5139a50a44a94b4f96562d0c2ce8b36964b2d2c59282b3169d2abe9018b6a8edb03cc5a8436da24a3fc41b68bd5221a1db41ad910117051db67f8836d224a2f5434885ed0dde17fc351857524462e6c11e90a3155d0db686c945b0d4644942ff834f060209a434885ed0dde0b6c2ba91531fe60db455489c7129a09c4188876d11dd516e2f68ff10bea19bc87c510d9fe20db487c8fc3221a2fac908914580fa01fc174510da4463fc41b690f9180644948869144a24b3f0c8eb85f50bfe0d54892436d9fe20db2a09c5750af21a44832838aa7f34fe45f653f3a7e62dda8a5d14b07820efc5fb514ba296300a904c5750af248229fccbfd0b3a2e9a9f9cb6b0b3a2e0a9e9c3bb07822f928ebc5770af6475a5c8cbe10b062e429e4cb9509322c329e3cad915be1264562514597aa4514591849912554eb624c8b22a27744ec5c15295a0ca02ba874d0e9176d44961a4825ea1a32aa4868894c9fe715d44a989cd04e244927f8c5770aea07dc7e185cd1fb301f41744fc38d223fc47ec8fc306da4a540fb8f5f1fe50db62fa85ed06d94e9e2c393c723494e561ea921ca6ff2d149b1c159161148960fb8f5ea43b07d487241af8aea15ec0d74fd9a52a3f640fb8ff10bda3d7c9eb4ff38bea17b41aa86729fb34a5490e8ff11fe648947ec936317a9489694a921d1fe217fc9128fd917aa23347fa5225a52a3fc42ff85ed04fe3f649234ff3a52a3fc47f98fd98bea17b47ec4ff3a52a48747f885ff0d4615d45ea922317363fcc91283071f1a2abe7fa8aaf12a53fd69bf8ff49f1b17fc2f68f8ca6ff0c6c18a89109fe7487494a922317362f542ff85ed15ca090c10e88f5115223347f95363a44645144a9532d964a2bac0b38b44a60b2d245a6821915914bf61ea90e4a1433dcc85052db80f201dc87252959fe209e419d8ff10d2e1a8c16885f50aea17b42bb86730cde0f4c0f585cc962b2e345e0829d162949ee19d8fd287f30f741fc4387880a0e1a937c5770af212f41d345b78b3a16da91bcb850b062e8a917c5f50bda19ba90ec5b11fe217d42f6866f04f23fc28e2c6970d460b4c12482d4a27748745b45125955e23d41868b8aa22f062455151158bda4e9a886c10916cd2abe55781a711e944060ad8b67239e2c8a878c15316cd3fc687c90f10d2e1a8c2ba922301e23fc287cd0d902f943c62ba857721e247fc2e38f5d164543c634b86a30aea15dc2e3895124023c9496f50eb882a140a874cb0f09322ec2870c5770af251aa86cc57721b216cc55b50d98aea2ab2117c5750af608bc0d7c1ed035d43460d388ee8edb0a2c35981fb034e40c43b682a0a1632e5c2c18be6a15f17f42ba85ed0af20f2c811c41707153fe6079926e9fe30cec1684fd781aa098a738c29b053a39c27dfc7ef07a212127dcd02314b53d7e1e990e49ebb25440838a5e9dff3bfc2a7854d1dc53c360be8711125b24b455a4eff9ca615247264ee792a6041c53045fb8be617ec3374ecb8e1605f275fcc63157b2af40e04c639b32070217dcc6305f63666387817c98c70bec55ed0e115812a9e1e88fd6953f2a7c4074a8d8132059245bc5eb1b3122ce45b8a8d116522de45c85210a36230c21e88b6951b147c45c4a799dce334c2108ee09457119422549f58c9e0f8422949ed8c8a013402383e11f71192632486c9270126d6033806b09d125261e383d1089123ae29790569027012402684d08d4f1a6c99644ef84e208fa148c6d305221a9a1efc3df09dd1fc61e28f5f090210ac30246f781d643aa285d40306b91426287851515290e5620386048547077c7f8417d951a0a8c0be90bd13861bdc28488eb0f921f1c1ca8f0c82fb1bdc55d88130e3e201c151850b0fe2270c0be90ba8fe329e424788130f860a8c36c8719156215c436190d91dfe1fc2285c2a30d963ccc15145098546020c2858509136923ae4f682a290270a8c04190f314561bdc94a921314f11bde19f82a39026270c0418abd0a1a438455d91010f921f1c78686f711d60cac15148eb86160c9c4a488ea85470a8c4758313129307ec77f82f485473cbc553856f04e225241af8a57061e0a2c16d82a290f70c4c85748138106204c8708abb06463cbc553833723a64c344a488eb03660c6443d4813957a) (ReplayFast.packedGroup 6 0x6e40018bb10bea17b41da8be683730b7c56c80db0006003c5e180ff0aea15ec860818f043a04f45d18b3505aa06c415981b885bf05640af8b75179e0d34007800302b22dd439382df218208762fa85ff0aee15ec0e6821d06763f5a393cbe702b22dd40018bb10bea17b41dac56117c619cc171c66302f9087634b86a3031e04f496f400380062b640ac815f165e2dd2001c00f178615dc2bd80dd0e4e000c5d1824903ce073410e8bd7238a0ed409e8be305c6063a393cb7516ae056ca208bce843b08740078bc322a62e3c14e8727026200bc2bb857b03ce073415491c5170a49fa10ec043007e0872393c00f1786077c0ed8bb122a62e3a37bc57b0af200d43f043b5801e2f0c06780c30769087610e8af8876b2ec457c8003043b092c5d1400f801e08745ba400f801e038c1a88bd727de0b8e34b85f50ab62a645f4421d96ae003c0ac8ad925762f9a007c00f0e9600bc1718ba300861bdc10e8bb103a61c9c5ba812f17c6198c1da906e8e4f0874171835105bf17d42ff825e843b0b7c10e8af902da43e210ec35b16ea087458a8fc2843b0b8c5d1800f0e96488c5c78ad9043a0d545e7421d843a451a37bcbe30aea15ec06780c301922ec457c8ad9162a08c45928bcf171e084c8a342e3876a2f8c17180cf01862ec41258af8876b0eb487842e385c6475c1628b35024e1bdc01787270ec22ccc1368bb085c7475c1608bd7058a2cd41718bb104962cc2171c1d924462e3a007c02f0bea17fc39b800f23ae0b141608b3305521bdc59a83b517ae2ec4131812701ce05dc0b4811517d22dd45ab84a101aa45a43ca8be317c2033c8b5872317ca078494f8bea801f2e8c5df8b35024e0b8c0178043076a1c8c3a8800f17c51d4606780cd05be2ec2007cbbf076a2cd45d187510f262d541e883c507a62f945f08beb0952464c2ce800f072d2d565d18bbf166a049c171802f00861cdc1da87230d2e1a8c34e85770d222d545f2920f06e22f84840916a96ab2e8c5df8b35024e0b8c01780430e6e0ed4391814d220212845aa8be90aae1392880c0e7024e0454840c2b917ae0d3c8408bb0876b2cd42bb8579075a43c49128beb076a2f841d2842f08662fa40ba8af8a1e315d42bb9100977f43c45eb8bbf069e2ec25dfd0f117ae2efc840c0cb22192efe5d181d321e22f5c021875f005e2efc88a8722977f15d42bb83ad177e42045f55115825e44361a88b74a2033be492850f9869e2f5a136c0cf0cc609b2878d0f10bea17fc195825ea103420413650f186b60d545ba8fc382b62f3a171c5750af607440e98b8f176208bc11882e315b12d5625085770af2129c2558be5289a2f82599c1f30aee15ec0e68249058a092c5eb8b35166305cc57c46f7808601045d182c516690b8e0af8bce85bf0d6c5ba41b9971e2c5c14e88fa8007075402185750af60b8c59986f716aa3f0c5ba8b3105be1dd43bc87330372000c0c88f9f171e08c456c80bd21972be4023880916ad3f0e17186f716aa2ccc0ea80430aea15ec17087750ef21ccc0dc800303223e7c5c780c504622b625aac13502562dd459a80eb23291bde17182a905661bdc59a4b33970a2cd41598b3285c7454c5aa82b3166a0b8c5c2c3ad177e48745f542e3a2a62d541568bd7170a2dd47e18b17171e0a74098924503aa010c7cf877905c53f0e05f824d15f12efe1d693d3076a49bc5f04b85a2a62d54156835317ad2d5658b813103aa2e3c0c8829d03721ccc3ba82dc966707548a98b8f032206e4399877516662dd45988b55162e04c416e4b55a2a62e3c5998b75166207540c881b90e661dd47928b3502560b7a599c135171e06440ea81b90e661dd41704b31a2a62e3c14c8b2f86b22f3a592c08523a92c5604280a695330cac38487cb8df608fa3b6c0bf01962bd23b3c17d0e1e2a62389cecb15550db60f58f5e85df16cc0be423f85de0cac7e18b150aea0bbc38987670f960cac1b68fc30bea17fc2f68577065a24444e08b2f0eda09c411f9107251e455c5928faf0b66271a3b6cfc305de0cac3b38713065a2cbc48885750f960db43b688c28f970cb44df47678e260bbc195836d0bfe1a8c2ba857b06020c840d98b310f9625043b38b2496630bbc1958fc316291f2e17785ff0d460cac18083211662254438982ef055a0abc2ff86a306560c242bd857506020c840d98fc3112e226c47981a716522e1437b8ff9155e1f2a598c57b0aea06cc1b68b8912a2069c4794b2f8bea17fc2bb8f3d22a6097a592cbcb24020abc7928b42962b17d42ff85750aee2efc12f82790b8d1db60d387670ed92c4e15c8b2e8edb2e245cd82ad177e2e12177c2ef0e273f0c4c142ef8aea15dc3b682ef069609e43b38712955f15dc2bd81e70399172e5578b6e85df3f0c589876d066e172c177830b0aea24444a086110d5650ca177c5cb05de254a589c7671625172e2ff85f51fda0db47e185770af6172c7928b1504c207345df807b1e861d9c5b34b1590122d5412b8b24901300dc2bd8579011a03b401547cb86da3f0c2fa85ff0aee098479e8bbf0ece48022e5c5cb1f8617d42ff85770f963cf412f833713951f2e3b6836d162a36d490f45cb8bfe17d4177876d06160db47e185750bda0bac3e583290ece2c4c1a68b31242a2efc2778261251e455c9ee85cb1ec247c488b86af21961f1c40486e70c16)) (q (ReplayFast.packedGroup 6 0x488c5c3440d80c6152c0a28f4316ce488c0ee8b4880c7152c031840d028a3d0c5ae440d80c6000c1c385750af22c741c5840d17ae2b7a031c003070e482404181832416000c2ba857911ee000c1c392090106288c1c380032412452c2a5886f141211745108083026e0b6c5838b31144a018c3c48b09163204245ac4b09a4122c240a292a317c12c2620e8b1b1612118c210866115ce418c5874b07870e000c904914b0a9621bc5048a21010604dc2ba8579005e018c3c48bd72496000c90492a315b911765108083026e0b6c00192090aea15e4908838b00fa10349268a2500c61e2422e8add02b22f82512c031005a2892510cbc31442486a511c0bb16ae493404292a090df21bc58b8ae490df000c58383868a97000c1c385750af22e24511854b24962b922a5c003070e2e245118083177e48248a585750af20e2c8ec83ed081a2b6c56f8add008a152c066886f1e4a2b140178be290df2b6c0228adf0d2e1a842668ac7095221bc3dd4b89973607840f181dd175e454c5c44b9b9796077c0ed8bbd22a62e6a511ca23162f020c001815916462c5c5b34a239446020c5df8003070e48248a58bd70106031401680030aea476490485750af248441c5807d07da2f845f1804524363c9458c4be380c61e249514be196363d0c5ad4bd782b2020a511c08300060e1c9048a2302b24902504ca090005288e0418003070e4824908807d1e8649b21c3c00314460e1a5d1c1f71f652896566922315a50e1e00185750af217b41c385fd20450e1e0018a25070e2e8a075c04901d5289651280028fa71acc3e94bcf819603145684b3b826e04a459d4bc3808a010c5d24bc18b6a2fc25dfc13716d304d45e34b57819a49aa59bcc0324e22fd2589cb9d16262f02506c5750af6264e86081b091ef0fb41c542d996e62da41258b6b03222c2c34b86a10bfe1a8c59380fd05b20ae4a20918f16e20c043a4829f228e0c4c47b40838106000c4c98a2314192be632f817c944f07dc7ac499380062be40018b57132646d434b85f50bfa1a842ba85ed28261554380823f144a19b48ec84c708922d524c9c5750af2264c9538b3693274b542fa85fd008e03544c9928f144a4a1c9638271144e05f45d8c65d23ed264e2f685fd13252e8e2f685f50cda2fe459a8c06971f15dc9149252970b132c5bac13d031d2d5e511800296ab15d42bb87131d963f4460482ef15692cde58285ed0bea19b457e8b358cba05f2599c6970bea0d4c38147938ab61e4a597c5750aee11d42e3466b8aea15dc335901a94430b148eb4993882e264a2dacbff09522cf222fc6730b8d020e001845f010616d41c38a0da36a28822dac03f016217d42fe85750af22b2c016937f017a46d45be8b7b241228248ff8e4316f211345bb838b254e2dbc21083ed170604e42da408388be28340018083141315d48ec4083800628249048b5b01622d64210921116b217f400192090bea11348da8b5d0d2e1a8403c807d256e4a0c2638b630946020a508c6a10d2e13345f88b2f17fd20d61598834941b02c400185f50bfa15dc06d8387141a3d9c7a0844f0a564b540c74a0d8006283400185750af2492c8da85750af24a9c5088993144e2ffc1d880c307da00fc2ba857b180e2ccc0d88b970062077490892351f462c7c29d8133267d2cce03f92109663000c583c5750af2492a508c5750af228441c58a27870e10345fc4a118aee10747b38421141b264c2068bf0941717d42ba85ed0aee171c90e8672932715d42bc838a870f15d42bc83cb070d117e22f8a2713261bdc0018b07180a05d459e49938006264c504d0af2421264e05880030bea17f42bb9209089e3d9c4c987e18fc22fec2108bf29327000c8da85771ece1a8434b84c70b0a232c50740838006482450494130105232e50591ee810717fc35185ed1422020c18b831f0616264c465830106a60902505ca0b0946129c59b4a0b97de12ac59d4585827a40e2041c5f50aea17b42bb8a0b141a284430886ab0dce20147fe85850b6216cc3368082944f117c05880030d2e17d42fe86a10aee2e04513844f16f23d9c2118b77236a2dec92184c7094615ac5044b078aea15e4043840d21724a8237bc04901e61bda513d20916f9117e001845f14470f2c908445f9662000c2ba8a2323b2289c22f8af99f46484222fc5fd0bea02c4226803f0aea17b42bc85550ab248441c592a700d60eb485783ed0cda1bdc0798b0716862cdc59c8b3b005e04cc32e84210186117a513c5fd0bea02c422686970d4204448da84cd0d2e17d429c91c102a5288e00191b5144528962ba8579254d288e0018a2195f2484222fc5750aee288422f8a248b6b15d42bb8a27144616cc22fc5b508bd2be61e78b8316f217d42f6920b15f12cc60018b1781da2c5a597cc07167a12a48b84b17a42201f408547e1884610945f6400396ae1f845ba8003260e2c5a57cc66d0cba020a56cc6970d42012402684cc93bb011c4ee44e587a2139254cc0db031d1f860018b171e4a1f82470c4090a0920264e089a7072226523f0cb3500062c5c0b390ca8f27050c97547558a920702075c0eb1ef51d4690c8f3e8e6f1d543bc472788124bd21dac0db1e7e0b7e00f919485ab17b48f5421d808e20220dcc5770af22382007c40909f9000e0dc800f00060d940dc8b7502b62f3c6da8b568373) (ReplayFast.packedGroup 6 0x3ac0dc808300b2017402d80030b960d6c5bd8b6b27e62ddc1b484a9072e11443cc800b0379172e26c808306b62c9a26cc73b081a033404184d9238a2abc1c380eb0372454c2ba857712f625f44b78709166d13668e28aaf070e03ac0dc85cb0f3613640d781c10f2a0acc157835317411e5649385750aee2d0c13f8f0c89b315d42bb874916862d3c26c8aa48e931e543a4479ba38a2abc1a98b128f2b000c1ba857505662e945d69237095229ca075c6970d4203ac266476d800615d49e48499164648f42c18a728e932f1c1598ba889cb000c2ba85770eda4f243a4914909ca300a3b6c5750aee259c4b488f90e1248023a4c003093248f44b7473b819a02fc06380bd0192020c5bc8b3915fa2ed41258ba706b62f148e282b30bda1a441ac8b330dde08fc5368980881b02fc06380c9010610345bc8bb506b61d241e380bf019210340638bb5017a2bf41258ba7167217d42ba85ed178a4714159921d17fa1cec33682ef12f51d2605f80c9081a020c5bc80c7176a0d6c9ca80bf018e03245da80bd15fa092c9fc873b817e03240638bb5017a2bf41258ba71672000c1ba85fd0bda10542bb8bc5238a0acc04f895e89cb160c4bc440d819a02ec8b1840c89b3000c1ba8583246e47ec1598b28881b0f4405f80c7017a020c05d800306ea15d42bb8aef16da011c3b6838704962dac9f9840d1faa00e489d887e881b2c9c2bb8b6f238a0acc4be40cd817e020c066840d0ac615745be440d818e032404186970bea2de45da855917f61c0411f86fb06a62f62066c0bf0192020c00183750d2e17d42fe86a10aea17b434880cd099a132c296852b047e1174870841516f22ff42aa86ed0e75033605f80c70106033420684e50e92136459387938ac22cf23a4cb7b0ac22ffa272c00306ea1a5c2fa85fd0bda106423a846509f215842a98b6d0e020e1c5aa823e89b314ec06380bd0106016402e80030aea15dc2728aef16da2ddc1c3824b06d212a49f9839713c629c43c8837b0f721362272c6970bea156c2b08701047e30145808003146e2d7c24c821d163d103606680bf017a032404185f50bfa2de457e8bf90aaa112405d906116b5033605f80bd0192000c2bb857903720eac59c8afd17ee110c5fd84a716b6087458d8499147502fe0418acb017e2b6c066839315ba030c2068ac28727158c1c9440d817e2b6c066840d01062b2c00183750d2e17d42fe85750bda1a443b6841515ba033c56884e5078e157c38086ed047e4874572873b8cda498c38944e580060dd45718ac70d2e1a8456f84cb094e2b2410e93c7147510360418acb0176156c56e80c315861e545644393837203ae1e2920e819b02fc56d85770af203345718393037203ac1d54393817e2b6c0668ae3241a020c56585770af23e8c1d2920f01d7110c56e80c31585033605f8adb01062b2c05d86970d42141c06691630995033634b86a30d3a15dc3488fa306e102fe56380bf158a039c0668ac901d605d456140eb8956000c1b480831596016402e80bb20c210741c981770f362b5c39d8257022a2b3c159835115a5033605f808315962b8c0668ac301d62b740678ad104962b3c272840d0aaa2b82272cac5158e000c1ba81490296454c56991c5278e2b3414e9256881b020c56580bb031d03ae57180cd158645a456440cd95c602fc56380831596030c0608add15a2033420680eb15c11036562807d0292052c907915315a64b0c56640eb81062b2c05d9282819b030c56e8ae301062b2c2ad84a109522b7c0a584e4817f2b1c0418acb028602fc25084ab09522b8c56f8559019a2b0c06184e515b9033625080831596103456e80cf15a22ccc29a40bf817e2b7406180cd158502fe0418acb019a02fc561838f0d2e17d42fe86a10a0e10942688453141d033610e8ac8817f1e4c5714083818a02fc066924d1586020c56380eb159110363b68adb094212ac2548ae315be155c1e891a081d745a40b58ae2810703140668083249a0e1c57280bf1586092c567876d15b6167420680471ff203aa206c0030aea15dc01c887f0b062b32075c0c51592033604180cd081a2d5c58a804704962f445d380eb16b615ec2ba8231172647b458d9147042635aa075c0cd081a15ec041857504622e4c5ab824b174e06440428b1500b61d240758b39231e1f2c1598bd9069e2f12075c0350dee03ac92747cb80b60ae48c7440d810602fc20687cb049221bc37b8aea90df2bdc0b48ae88f9702fc20687cb15f6000c0418387160a15ec2ba823115e2160c2bb8af30b3a2a923e5c0bf081a117421787cb017e020c2068003070e2c142bd857504622bc42c183c508ba10bc581926f15fe150457f8b05000621bc24c8f2515cd21be2ba8577148e11ac9158a4c8f972c0c0b58ae88edb10cc22e440d881a020c3abc2711ad51c2600183751722167491b454b8d820a34524440d810a020c2068fc888bb15dc2bc8a12881b020c1c386970bea10dc5b1840d049a1c243e58bde881b15ec041857504621074219824b00062d2c5a48b59251606443cc875723250e1e1e9866a81970da41c9408381961db45e780cd176a020c0b59157086e2eea041cb2d0dee2d32031c5f50bda197c337817c8007000c8da80030aea15e49538003070e15d42bc924b01061034031886f03ba152c0f0845d15aa08bc86c8b0c88bb))) (q (q (ReplayFast.packedGroup 6 0x35142a78d0289b3056461a44518d66440a02dc05b1d560a7c69643a98db217a21bfc61f0c8619ba127c61f0ce508de68c8c5702b23892037c29f053a317a02dc29900b5015614482368077430c3e88f02806f186c7e04013806e004c01d882320123b2a01dc85b006e004c76586e3049e5004423803b20d2201c3a090cf105500ee01b831b105500de01b889100aa208a01bc891007600dc4414039866e1c8201bc85b0d6220ac0d38037064620f4083806e806f20ac18c885b006e00e4785436f8142041c610436b80821cd212dd135051e3e840e586d10fe5095e1d085cc849f07043868890849b18742cc42378ade3f9a10bc1a7261d07167d385e728e1035e30b9072814715443804073a3d213c2038ce4126f63412037c319244101b68158e588027004c44b4015826a349a009c01310b620f4885883700de01b40388073067e416479987190d96005443883e50916208c0fd85070fea21da009c8972252225c051834504161944037806d00e201cc38c80150026099a055c2670e320732009c013225d028e3288a3880af47849eb403b8d6e00ea02ac327040218b492f40518a4214a4428404f8a422192004c58325820dfa003c03f193a001c61880d30011001e0038213007e32740218d850496362410c81e51afd00260038213007e32740428f3e800f015c06b803f193a001c61880d3010a08e410b80aa800f015c01f8c9d008636141258d8901ae0024003805100aa09ac3b0875f0e9a1cbc051804f19ce05646bb83571b2244cc6bf823703c9013e8c1824d07da010c6c2804f037e072c0e2803f193a00f401b824f1b5e0364219808108fe0e941d484e100461b4c81b424f849a0fb41f7915b1b5109361e283c31b5e0fbc6d44057809e00fc64e8d9f2232015c618815f19ce3594076944a80af010c6c2803f193a092c6c48057251e085e0218d85007e32741258d8901ae17cc2f58b41167e0b5c31786211b5e198c410405781ae00fc64e80431b0a084c10b821b1afe30c47aa86272259013e01f8c9d0086361412580d70be6093c79e8257009e08ec06980850fd5013e12b803f193a035c11c8c31009e35dc6b2808d049a014e190814e809f095c10980431b0a093c79e8d7f007e32741258d89009e0144029805706ae51cc6c8829d246a339a12bc0431b0a093c79e8d7f007e32741258d89104a08649438c30849f010c6c2803f193a092c6c480d70be2460c5a08b3f0b5236e412793170c4218747aa912d1afe30c410c881f0b0636a41e1836a849f460c0218d850b5236e401f8c9d04ae46046d3824b1b12197c26c40d7807e32740218d8523062d0459f824f00f2035c06c8daf04a6095c12d80b51b4e1814942836f1b7219c48b6918108a213664bf83331115114622886611b11093e01f8c9d008636148c18b41167e094c976824f0171114601f8c9d0086092c6c2440d805a00fc91343938cc20efc837424d82b2339c0768d64837b1b3482240bb845242aa02dc29d1a7100d619e8aa0801700d4005805b01762ba49479287037a2cb40678b3908122cf20dec5750aee09fc2e340bb806a030c0608b39070e2cb202dc05b006a002c05d8b390186033c5748b2d250e249c5a185750aee09fc066cf0d038102ee02d8083006a2c9c00580bb081244e44938504817700d459e405b810600d45938793006a016c5a185f50bda2ce43368b3480b7020c01a8b2700b6157c59e405b810600d4593800b00060dd434b85f50bfa1a842f685770af21e4c59c80c315d24a3c208855509964a942249156806b002c02d803501760e4c2ad85610ac6232c0de83d30cd62cbc94780cc837b000c3508697099a15d451d8a7306f6284423a89e48177002c01a824d25ea102494380cd001600d412692f5081202ec79f801f037a016c2ba857b04620e1c8e28aaf22c603ac8ca81b909ca1d245e4424d80b602ec8b1824d006a016c00585750af603ac0dc8bff17e216d42068231070e48d43b68a3a881b016c20685ed0bfe283411e440d806a03ac0dc824d0006016c005823317722ffc5f880c10b6a2c0494783ed081a126491a8b1e881b000c95c904c849b249c01a88e1001506f602d81bd0bfe17b41ad8357248d06f6005803525ea1024943805b06b603365dc80c1160100d602d800b037a093401a80cd0d4217fc351805901fa0d441ab82d98602054a126c00306ea17f42f68411251e2fe40618b00817f249c2814035837a016c00585750af600d411880bf0abe15541ac8b1112520d4c10ec6970bea1c0411f800306ea2f6c37d923b180102fe01a91c5155e002c02d85f50bfe02fc592835304cd02fe49384fe806b06f402d800b006a1a8435180bf00b24a1c07e892722ae13fc34b85f50bfa17b42bb85790abe15540a992f108920e9c03f832124b906f691a805a819b0d6c05fd25915ea030c5da405b8016020c02d85750af602fc0668b790186033c5778b6d00b20874118824d05b1033600580bf01064aec5be40bf81062d1202ec42f08b9016601a857b0af22772005c0bf018e0334206873b01d606e40058bb3165a031c5db84a901062db405d93db018e02f457a80bb00060dd4874809f169a413420e9060801702fc05e808309b2002c1548aaf06b62c9c5778b6b057209345b9400b89b202fc05e80830016092c1ad8aee8017136439d8387081a) (ReplayFast.packedGroup 6 0xea60fd861b0751224605088908b73160c1dd85b895fb2574144891084ab095481a86048eff041c44141c58efe3e140e24af79cd63a8c14e8d2e95372a6c6974af5867225e2579d1a90f892bc62d985868d8b1b1485e895095d70c8c528c4fd27951b161918f2f0d8924f669b829d1ce51f4e67f815d18391b16362833726191b1685e8a95217a2ab449e8aeb14a22bc40e0848d034e1acc2b782890db242f47ae8319054a1f4c3b485b11e0a1cb49c986c70d8a28cc540911d156d2bc685e8af126712bae85e8a5e94a342f488d8982943b0c64a28493da17a23ca48ad3890f591d1e37886f30d2a44aa344c64d04160d040e5913504b619ee997808d04cd178603e90b48bb7453c49f86b5149d16ee0f981ef04751436202838488c7037c115842b9ec64af220dc02d018e3e7a1cfc663019e118a1c9c5df0bb64f42178d1d9083500e601c850d213d0a1e0f0839282ff082c19b826280731c3c0be82870a1a205427d870d05e205fc215841d0a1a0a1c386853b0dea05fc4c080390a6e0cec76d417f8a1a205427d82870e1a2ad432087850d821bf42f085df04f20e7c0c489c909e60cdc10587c904c61d1c0bf42f18a1a205427d82870e1a2ad401c87850a761bd425086bf280e1bf451885e105e226041cf89c9066e14d476d439f851a0bda178c27922da072c779833b0b7e09741cf92791db50a1e30f80390de60c2c846850d0faa1e8c19182f1284a0a1a179c31912150bc640a878505e21a2417943fd8d120bc201cc50d102a1c3c0be867b122a187c01c84fb0faa14ec51d8a5112521b3c13c8fff0b7616c4527858711ae0c9c10083fc922b2054387817d007209e4a03853b14061e3680e84fc8cf700e4256c70d14b9120e80e8500885724f455a4287937a24342c388be807314ec27f80390a1a10ac191870d1392205427d89c10faa1c3c29d84fd0dd205f4193940d2366243445f85b10b0e26f201cc42b0cf61c3424687d50072120c3608287223228744c042878e1a27247978959137a4ed48b688bf0b62161c4864039902a10ac286867b0e1a43fc3e187b5095a1b0437e85db007227242868f2f1b3226544de82790f1a40744c640398d821c3c2868aeb1e5e00e431d90a3050e129448a4039841618ac01c4aeb8a7613fa256c53b095a13fc50ec70f02fa18ee105863a895b287435f84ad071e3bcc4ac4a1d934e26547d08958927b29fc4c08fa1146119ee21588150a1a13ec4e0870f04161c345588ab50c77187c01c44fb8c7619ea215c7850856178431b863b0c7e0bdc145828d0e1a251429d893d09f6252c310941d146124f650e817c922b24f43c68914943b187c47d891d1de6072c13c833b27ae10cc12e442b891a143440a878505e60c2c29d86fd0d061aec35e86c10e1e0bdc0fc81fb143a13fc6cc8af307fb187c2bb8aeb0c823cbc13f932307fa19bc78e83d307f603c48fa842b0b5d2bce45782790676466250ecab109fe3cbc4be88e906764c62179c07305e61a0c50e4af186463c42577c61f0cd92bae36e86410c3e181248dc5a71e790fce0508f750eba246c1f94541893a43fc2a0816095d31b649024ae7815a42240574adf8796120215bc7b509164d8415b84b095bb00c401986b30b112a9e32393228027004c5534677802619da56dc01321e92b5e009937895a7004c79d4ad180263fba3b7c0130edd2b3e0098fd4959b004c7954ac780264542562c013206d2b0e009905c954b004c7f2428580260a12550c0131df929ce0098f4a94e3004c7a3402b802600aa040c0130101293693a86ee9493004c1e88f8690170c744054a478d623f3a2eac6d50ba9129636c84a4946f0304135400983ba0022031c26900c528967658a5c8d4f1a943534a2380623f7a510c6ad28bd08562ec8214943f1afc97f4a138d5e4fea506c6ad20312826356942a895f1b1c25747d38c2a1f4a3a4c4570e911b2e37090ac806b1b2c01a49e388aa2ec2148c57b05211cae31f872a893f1ac424f4883861a220a4eec613268d0fa606c92ac81970ebc065409787d2025a12dc34104b507460e892be92f31b2c55043df89220f7a24ac49527e10f9619f83e490e30cfc438429385264e3a003c041000d25a613f832126391a2e358868a92cf08049dc495f8db64d6a47bc201266d225e36a90d68b9309cc2e4489186264f52257c48f095d222e3108a1e91071acc91046578db2195a000c12d000121fe23c8d9490ef498c001487184023f2a437c01307aa07d47f2485b858a420a423c9511eba23cc6858aac907b0c5ca1148378d9e4e02415c3e125b1208e32393d704f217cc7f6482182da05cc6b8481f8d1a1a4c26647f3989239341f78e408fa336b42108dae8f9705b40b48c9c8f373ebc80e81f508ce19141f0844925ca0f2487242bf888e10fc302411d8976431a07bc13f01ee0afc08e8121098a467a3c7d0350172121423f808f0c8e1e3a3ccc01325210b76098829d05b91e560ec92be8f2701e403b85ce8edb1abc7ce475f9a82321c0ba8ce08e9b00bc0168c168e930f6431c84268e7709c4883825d1ede368239ac0c1018e304204bc20d016e025a397c3410c8e1c26105825e8cd718b411d8241032e06c2330c01300923fda2f4c6ad20d64cd22e5cc2702ce302a2dac60308291666388817c8a0b123c27a44e589ca15242a68d0089cb)) (q (ReplayFast.packedGroup 6 0x2f925f1c339197e2f8c6374db98e32418483180772216194410591f8997f32fc32e8c009b630d84a20836498d731ac71c4daf803e4a02683c7192216341a6d4cda9150d36b619f8a8687c7104c315908d082e0f8c1c44da986962fb26ccc62f045a181226cc4d91b75175635685d4988b33ec0af8c449b2b18bc1204d919abe32b40b98dfe9aff19545ed4c1789c615442ab8d91067e195438c8d371afe305c32e8e109b23156489f4d2d9bc2198c7084c579a5a372260ec66318ad305e6928c1697c3307432f8be09b17197c6d840aba21619440554d89887e091a275c3d10aae17842754be58e3241fc1b24bd997ca197c5ec4d699ae235a26bccbb90cc62fe2654cca91b852fb65c88d7917da353a6c2c233268935fe88590c69ae3198c6b84d7b87a2121a6bcc663172135c632e8e9e9ad33a6432f8ee899fb39f467e8d469a9f198c6e24bb5976237224f1d1f713c6197c5da4bf59ca22fd269dcd7502e632ea692cd251c0d31ae63581591a7516d62f985b4998f331c2108ec69a5b34b46fc4d499a9e056463f4c4d9a9238a2047c08f017130966128c4c9acf01046d54d5b99f605646224c3d82b230f2608cc111915352662d81591a3910462f685fd082135162f685fd0831163e36f858e99d701fc6754d3980f201d42744d3787aa173c675c07b09d12d3e5a78d629907354c0b58de2990332046418e5d03ba3a4a5d8d02919ed1f8e3f18bb1273a33a226cc4d919d531a661b815919d930966128c6902b234e2698c07f22fd2b269bf8acb26c62b22696c15d1881349e617815919c934960b48d6697c72f8c0b68c1098eb056463a4d1f855e3daa68dc021036108a611482350c09346696280a89a1317c48664c658bd64efa62ccc6518b23412632cc6502ba056c6104c59a6b23122626ce371a12057c626412982523162685cd0b1b99343e8c08651068e4f82685d0291a9d30460ac8c10811f008404791f89a0f194483e4d01852e00aa673cd8d1d460ae474349d393a6070266bcce719ae34c414e8e6c99fb0a7475a4ce799ae0a6c14c8d0e80b7016c73a4cd79cca349414f8ea4983f00bc019802d183d316662c8cd7025633f2640cc83190130660178031005a306265fccbf19ce35e267fc3c72095339e0b98e3e99130abc15c8e88950f2a1c6444ca99952059c6ad4ce382de323a327c64f089e112c1f383a6996f384c0b58d5e9913370464f81731aa1321e0b4816b1c0904a60978128990707840ec81df178a39a2640cc81178b073c8ee8bc49903076c0f18e6083cf012c0f3808098f331e46bd829f1b1931e614d829d1af9319e247921698bf37740b98d52963b151c58e40159742005262ec43d15793166098812f024e35a2543ca8702da05a46474c578cba362a60ecc5d0cba3162600cc01196d305e6e6865d1b8930064108e38825304d40948cdc97f7011c069808097eb389c32e8e2a97cb347c32e8d1a97c72f945f18c809137226c44a47118e22070244dc6551d96226a5f9cc8319d2059c66a4091841a02441304bed995a059c6af4beb8b6623a25f4c16f02ce339a5f3c16718612f960b3816d19c12f8e0b48c8697c3198c63c4bdb838216644c04abd8caa2af40e04bd98cc635225ebc62128752f4637086dd0e1a2722289c50f0a252f3e2f685fd08292f1e5e38e9103b2399a5e3c1db03be397a5e2cbc5178e07840e98e8a978f2f1474181d71d252f160ea81e303be3a125dfc29b053e398a55ec53b0e1e2af25dec1db255d2eee38781c08d4f0a5c35347e3976205743f149d382fa116c22c89d2976f1b3c2664bb38142448227bc3db09ed2ec68088cee950f35646e08167194d153e543854e975f327c6a881751b95275e8608366939f275c21e89ce974f1ad488f47998292038c3cc44f1891e146c2784629840215d43148604974b43fc7b990688027011c009422b8456065e0cb81ac974304cc09b813919f9024e046809304c52e6e06a927908864caa5c9c37b11cd2e466508dbb02ce354a5c4cce31a02059c6444b8788ae51125bcd2cd1e123d3a5bbce791d5a0a7469f4b738d7e149c3cf4b6b89161b1c8764b5999e237040ac8c3a8ff7123c28c90470f8a3dd43ae87fa96af167c12c47fb8142183c28c87fb2242198c1ba91a7043d2d3e6e48167195d2d36331906e8a9f372c2a78e12950f150c2a38dc494d737b467c829d1ba923fe145828d11fd15c62b886350751298e5358a6314de146c5434b4b87c2192c2264b498092012c1674b43820e2cc24afc0a10c1e07ec1ed934d0f8a1f247ba875d0f8e0fd4111865b12bd1f6624687d89683012c0f58080967f041c59cc189289e4dbc3e44b31831248c417a4b2f820e062491894229123041c4484b2d8eb6267a594c3370fa52c960af815d1a0d11b6236846901012a6e2f885eb008e013422946b18d621ad44a04a638a42298a3e9c7d3188e38c40af8cfe8fa72a6c0ad87d2963b153c2a68ee485ef0a340fd82f69637319c69b81591c6925de198897696333b0469b84991d992c5e1bd87c50f863dd43d5912102be127a179c2f311792c560bb8d5696272c4c331865f1c292c4e6ef865d1bc92c3e32f8e9a87530c4c1d44977961e25da535c5150a22143c5354b0f865a26e2586c4fd21192c2622a93d6960f040c7944b058142227a580c3af1f1d2bfe6b281671961) (ReplayFast.packedGroup 6 0x238c18c8938861b26dc186831b117526de49c8907062a2282186c8e3061a26da1e0c3c11c910b5e06f92f521560b5a713c70d14fd1f7613f86230fba09042dd82030361228e72b815b1a990bce45182f29b5341b462c4943928636a24cbc30f132d389606f91609c4701e4a1c4da9a1be25fa492c1cb059d1aae35686ab0d5e24926ccd1691af7082c19b92d092b70cc4199895a9af30b9c17280809aef0c7c44e4d758a9a2ffa345c48b0d15151e6ba853f0a8e394a2dcc1dd0b7135d6776854d1cad35766a08eaf053a39ea65eccbd02e635da693c6231ef125d6322846712ea407265dcd271ae930466088cba9a2f0b5c3394c5598aa345c0ac8e2299c7338c6e54d4f8c8a093a671ccf9195705646214ca397c64442256c4ad14bd317e2fa85ed141619b23c7c0d90f1d31763219320983b05cc6b14c178c8e4f943374bed9aaa328c0b38dbc82d32fb40b4816719912fb66d2816d19352f8e1ea83d10ce92d2e0df82ce95db006400b8047009205449964975848e1132415c047009a112a31fc049008e102a2fcc48d279d17c66f28e248bab17c42fc86728b27188433944b98512175222cc3fb0ce50f3601093ea84a318fc30d81fb234a1ebc3e3867f2081014e02982510d2e17d41a58703177608fa128c4590b260944029835906461fbc8a186530972054c1e68d8517690f3636e83e10c5636641e644b98dba1bac25c84b71b1220ac27e44b989fa0f84123897488b3116425c8f330a6e11662c9914300a60d2c8df832304a2054c57681c10e1e11645194aed97c633ca2d2c39d0055164e8298abc882f13fc20b440ba6ae38c46db816719a50946205825108630c8c0a9440b8caa014c1e891e706960d648be83e10b26094436e862b04a90946128805284ab091c54342518caa0f4462e91e680a7014c20582510caa278c1e8917b2286169412a843109d916961e885a484ab09545b3459387a24722128c65500a646d434885ed0aee164a029c05304a2052c97d458b98be3282128c05304a24bec218c14d086110e61d08b4a84a3195402983d5081609448bd92fb02822bb46d4425180a60f5432a8c1d26d6162c60b92fb029a0d9403d85cf02821b3c65586dd17da10e41288f330a6d09463d08251057d32ae7998abc983b305c02992fb0caa05049b587ef081613f4313841515ae36a260bc05325f619541ea807b0b9e4dac3f7840b1f7e35ec21e87a10c4e100455e86e9064e4cc25facaa121212ebe65581671ab92bfe5d78aff02d6338a576cdbb09fd2b5e1f0903288732b5c21c458f96ca05bc57644399a9e163a12ac65f09b1014e205805307a213b40a685a504aa10c66da836484ab195402983d10816169492d87ef1f7e13b40a6814104aa10f45f18bf284ab0f442438439080e13fc36e825480a710c45fa87ef162603cc02992c897eb10c479287ef22c62f825f1c1c10ddb1c3c7ae44318862102c25c84b3162613fc3748e2a88632c3c21887ef22c605ac5fa4053810e014a12ac25506c910c660e8be28817102c6bc840b05aa19541e88c5d00060dd48bc8d4508f9102e20583d50caa4bec9b5807b211a173c55e86cf1e65102e6b48c170caa3efc1e884ed0282052c21e87ef090e389c55e840b07c21b743768d990d1a1a4c2184e278caa0f44243840b07c212e421b84351b321a3c7134c1787a213b40a5814d06ca051c6da8c16996f03cc89843cd879a104a56bc58f0cc632da2a5cad705a500560978014865f0cbc2a54bbd8db24e42353c28f0d4d2bf60988bbc953323fc57e42f7865a0bda16ec1db05b928de0e98a368e630d04398450d82862a6224ac3cb0a190f9e1f3849489df08042774287819e0a1a71bc2f906c9389e5a781531c560be42598e2726ae05c40b58da49c6305ac0b78c9a9c57381c0a94e27a8c2395a70fc16f195d144e50a85150a2536667b18d989c2b011401f8ccc9acf3a4414e8e5e990301146b344d181c61212218c43109a1113e2fe85f5089d2f165e28c809c0f1b8487b4de5988e086470f4d83855e0ab46c14d999b323cfa587cea1161e3baa1e6d08d079a0f8c9cc4ddf8ca64f3496c4c7598ea350a6ddd157251e4a1c1f093fe8a470994291851d0a32283a291ca170a46299a2f5c5eb0be6097a6dcccf71bf2056c6e44d8b9e3e42ac1844d879a6a34a414c8d109a9339346a3815918ed34061948f451a0134de0178fb09a17182430788e699d73c7c8558304997f372470d816b1ac5320e0f792a893e327c44f7459387aa164c2e34425884a3b7261ed365136d2fae6a48e5887470e8c82c4a2d97d6239a383c7050e0e1a6c51645cb82b2172a60bcde10cbe342a212c425199d2f9651c866309b128e66798c3d1b89163e6418dba87470e8c8e78c1687470e8c60b858f1a724b222c7c4e30ab2305c1d1808702a6054407c858f28820ce47ed458f86720c841b143a3982e40fc60b83a309c614bc0a993151b7113ae88581cc874713ac60b86df0caa138c29785570aa23dfc8bb841307460dd41e68003147234dc84b91590b16163a51cc4e30a5e305c7bf83a32736155c275855122ee054c51c918b262a33ac0e6833904cd163e36492f30b1d2f865f08bf497c7362c6c344eb89d6054c60b4be197c205645ec44eb8caa138c2ac833917ca14bc2a884eb182e1fb498a8db917c52f9638c83d51eae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c9e282930d9a1c0c2fa8a8701ee4a043748ce49cbb0cf4160834917b2029479f90ab00424a5a672ceff0381322e77883a485832f6419e9287014a0b04860834d1a0d0cf65ec839d014a054c2dc8b1b0dbe0d8c6dc833d0dfe500c85580af07fe1a44571904f11812f660528bd91b7621c25ecc0a50dbe054c27f8b5f233a21c258dc0db27dd2ac60a984ff1b7116e619f835e8a1b35a40be439da3fe0e72231d2e728610e7628682c1814a080e19f8364814b14dc29a82c121823e8c28680db22c62dd405291392156407475f86dd0c56080c7a685cf03821bb45ec817c814b0b0406d8b7522c6143429a853702a6118c36e8dbb1e2e249c3d1868d0d261a5427e84cd0ca603f4204839d0149118e16080db16ea14dc0a98463069a3afc80e8501251e3072231c53702a63afc80e864527fa188c3398501282e48545b08462858314dc2dc82c106522ac403092870a6a054c58d81c10dda322c68281670a9a339425d8d4a96370184943872703821bb42728ae789762fca558cd4f203a4bd22dcc2c10a6e054c1938239045a3afc80e85b91cba1404010801f16c22d7c56d4aa9803e0432160c5350a6e054c1b3836315ce3cbc55880611b721c9c6a78aa90f4244741608dc695633cbc6dd836702a61e8c8ff84fd27ba102421c8aa98b8e2c6c5898ab105de1d9c5544ae78a6e054c7308ae71b7239942804ae795ce399680e8ebe9cc314dc0a98e611b721404731d3dd1d7d39861b3853720ee007c75f8e5d850240740544e5982a613fc60e4c37986e379a72bc2f31bdd2ede28088c11bf10b5e1d08bb6840703ac21a82d6814b02941f083ff089a080c026802a9ca34e8429b4e4f924e18b46d08f629c9717ac7cb4e499a82056471e4e2d962605f2376c6ed02f919ae797866a9b8f07dc7ec85d09b1f041c5d0c31926d12aee4998a411576237259acf2f1742171c59a8b1a9b0703ac905454b8da6152a681c2052155085e0e082ed0e1e085c48788f31aee27ea4e9c9d319ad339e6818ce71b260acc7464cf399e6371a51bc4d905c628e23a9c4851ec106ee0e98a3703761d4c3b04d5b9ab6373234cc6930d3e1a64350915c9b0319d4337864508fd228645085c50632139a699c5f3200d348e32288b70ce531b66368e95043239da689c4750a0533b636e89270177037405d4c37986e057c6764d0399ce0abc1568d80817702ec9a440619ec2043403a8060991332246c18d8e8857037c2154cfb99ba344c15c8d2299eb04e40988d3298eb1b849d2499782b2338248fcc75132e247a13ed16104fa4c9a562c4c9009a2b12212c3bd07623b7a20fc425083e108c6664cf399ea056461f4ba199e637d200ac0151742340a460c687118233ea22dccd706320c3c22d88b09a0738b409881351a05391e0f093869a1b0c3c18c88aa833306648894bbf977e343414c8d229c5f01bc10c8dce8333066498d4e2783e206b2679cdc502b633ca58dcb1b1bf9045e7b0810d2286045a48fcc75123d36f6699829d1cdd367e76684a91b3d02ee06e80bb07fd08960d386150449314e0d38c529b37123c0394d9780f202a263dcd4b1ca6056463d4d77862607ec050861b1e3134a67138a8089cf139c4a8421791ba2a2410b89e899f70c5c6bb490f8a763afc36289ca8d0f2304343890e91830c64187831d11811dc63b888de8a17142c18f831d11512d5e25184ab1b352aee544875b13d127ae05680af25ea36149d78023004201e403b86750c824d042e6498b9a5238bc0ac8c6092bf2ed417c8c6e8ee302844f547318d5e24ba02ac6c700a91be61c88b568c7b1b4439844298c7a0e443d287db08521dc437c450b92a60c6447a427d84fa142a3fbc9510d5e2b023acc1070bf1088e0fd82230eb23c1479087f687530f6c1d483130cf1093635b8f2f13160932496c48f170d1796187828b0d6a1792342c31312bd19e633c8684914f24b455d4687861e0c4c45346858d0a19fc34385e509e91ede7628ec3094e365a245c48b05121ad43db4c75863a0c5c4804c69894e128c6d543fd87fa4dda44bc6af063a1b9c44b87fd0bc64d9a625c62d184713f43794b818d5e035a408c811101e4e8c25245e58db61792592cc691b792c8663a8e4687cb06dc1f24b1b99f6056c6e64ae3a49e2dc24f6c3170c161ab4373493d97022c840ac8ae28b7327b49244295927a3aa2097c12f0b71083e58d8b251896056c611419d841e0a540ce4e43851a432271fc3231d7d38ee18483289adf129c2518d6e9c7337040bb8d509c6309fc9fe4bcf80060dd45e74e2b9c5e341414e8e20989f515c52e4c1b805e00b460d4c3583de06b25f3cbe713c9121603e8075090901be60d806f189d30767018c1d195d2c7658e8c349827342463291048c5318a41008fea963b2c746094c35963a39542a18e4a8b8b23cc38688f08b8717142e1808097d315345f44c0b9816030405e8c34981732840638c0a991b32346e54da7879e2d0269dc12d026633821e0c3b30781332e702816d196132366438d65187b05c46ac4c138a9214fc7274be98a7e372a5f3c4d513bd26de5f48c8c9147228c7674977840a51224abcc4b17ce304a45dcccb1b4e059c71e435d8dc20cdc13890a306ba08ec6848c650c520662450c8bb063a0c7c450416982d234ec71d4907987a0c5c18e8906927325dc4ab89b89177) (ReplayFast.packedGroup 6 0x1c6412a8153014e2d64592830b014a00ac094910b02fa034467980530745034613481530a0e07042a4854d14721d346a880e51e924a2402082af1ab60f044ac8973115e078c7b58173038a0274068425784aa054c0538590824709541018153014e2d645648bb506c2029401585370a6a3afc12b86dd0dd21bac5a48293024613041488aa1048e105a091c15316b2095c167824b082d029e01580a504060d8412a82d7014e007c0a982e320a6442c09142e386c2029c0428a8685af361411983290c561b740a985370a6a0b5c16a86531d750b5e11980a7010a1c9c54384bb03821bb427242558056095407093da84ab080c05282552286054c79281c11dfe0b5c3a942559e4a0954101836105020ca436e802b02a61bac79990530d2e14cc6c48a8684ab080c79281530a6e450c12a81c105ae3bfa12ac5350a6e080c1b08281065200ac0a986eb09fa3c948a186dd07c207046c1825484070294015815306a60d2c17182031b72037414080af250e1c9c207839d0dbe1bfc05d869107ce2b8a1cec1530a6e14d421c8b351d7d0b8e015834b014a0b8c8a18271067e0e721f3c6ef11810e7679285370a6a085e75f842f1e5e308c81d821702f90dfe29b85351d7e10bc62542e380c20a06138802a841314cc973853684070d4c1a587e2814b09e40154075a7420f847a08974805700ac885802b0dbe0294140815300ea08241ab8ac909b22ed41a48b5904060b0437480f705c628e416b916f090a0ba2171cb590cc625fc82982e319e6152419689b285c734c495442c1858235fc388832d13910b064bf832d138500ae052828102a601d41048357176a0d245ac82030a6e14d475f86e904ae0b9c75f86dd159203dc16b8b5904ae0a4c75f86dd1472025c015875519e500ae67f84b32756377c14883e7008e00aa12bc94312721c3c487832d13050826101828100ea02940a987e327de0d440719403059a082438c87931c59082603281530fc6035407190c10a6e3afc3358f2f1c462c4c1048e5684070a0403a80a502a6080c12b87e3176a2b241a482c10dbe118c80192e70a021a34299824f01ee0b5e21b8a8685830a0403a839d04af43049f7814904ae4ec41744281a3fe01d2101c6430c8a14da059ce3126460f4c513407581660a0416b82e300ea080c071834d0e321e4c39a407581660a0416b82e30652054c29b853500ea038c06a8e2d0f26388c21c8b0c84132c4c3298943012e098c6ef82090526169203ac53701660294140807505ae0b8c19481530582036420b42e382a60d9c0718e2d1c463cbc17142d7850202cc16b83290c3e11bc29990530a6d0b5e14080b306ce0d7c2e780e304ae1bfc2c9407580ea0a0212bc0e30cea175406a807700f214dc29a846f2842187412b428181660a0416b90c11f4611fc1bf84870b720d3438c86988b73121c0a985b91e5e1744716437f88fe0b5c14080b32762190c2e78329069a0dfc127871927c610dc9f245cf94a216e60a98bb688ff0b5c7d190c1050211fc2dc834d0e32173c39a84d1086e341a39ac1531c5916e62dc828085c7054c4608ddb05c637d223fc281067e118a20cc319061e22fa16bc203050302cc0a98537050243047d18b7522c6106416b847f090e13f40be908d0ba22c4a34cc1530b9e38b223fc0a5016614dc20c8535085e0c2c0e086ed02fa1c3c54a8b3914bd10be31586ef1e5e1a3434984cd085e47649cf42d7816614dc140916308322dd429a861f1a9e407421b842f18460d3416b869320a90b5e20c861f05ae13343698c168833054c19488c11d7e40742808df8850314dc14080b3014a054c1b38329058210dc1ce84178a6a054c0e086ed082e2b9c679441782a61534674439d8a6e054c052878d17690b066a78a3685034f6c1b2833f27b602cc1b383291e4a054c29b85350d32450c16b8281058242346f085c7067b05f432f8e1c8583029405993db06ce0a0427e85351e4a1a6429b832922860b5c0a9862b07c204347b08027004a01f403d85cf035a3ddc1c48415086e07045c8818902fa197c6e642818a6a3c9434c853701664f6c1b383292286187c6a7901d085e13343469054816702940a9839d050202cc28082c1067a2ed46f080e318ba0b8c70842c1814a0e7405985010502054c1608bb51bc243047d18417090e384428686630b9e431438c834d1bf1105e5da818f024a37ac6f081df16ea3e8c109865518ba188c3218e3125d211fc6578735085e00fc70689d7183e2c0470440b3850202941ce862f0832105c3b080e3069a13fc05944178c5e0d9c68480e3082d106619e862f050202941ce84190ec23e8c5ba834d08c613fc05984d1086e3962059d35d22ee02cc2994761814a0cf41ce81530b2313fc5da44198c5e0e740a98c651a1213fc6f08df9083216449fe8c450cbe431219ec2c100eb01d47b042c185024f6c1014281814a0e7410981530a6e14d420e84a105820cf42808bb51bd637847d18ebf157a077c31182810c8a36045ba9321086e10bc39a8e0d04de1d843c580cb1c12275e2c8834d1839164611d859104810cf6052833d073b0c9c4eb866a858314dc1608327073a0a0475f439d8a6e0b041938f2502a64f6c19e85011d7e19149908437169d0cf67318536858348d41b340a582a6029436f839d17b24a1c19e832905820d5c1a48e5d2806)) (q (ReplayFast.packedGroup 6 0x1942434087812e2e445f68ca903be021c1cac03320dd0dfe642815f18190dce2ce886a860302041cd81cc85f717d42f682fb0cdd0bfe035806921c90bee912867285e302844fd42d7a3c2305a166c64304050b0695285c114e1091e21f8645086e091c33940a784ea029a133c62108b21812104c61d0c42459490386748157260c3868980812f32a41dc83af175e3912043c135012d00ee01d80870d4617fc01580ab060e099c99e85f50bda35ac2bb8575259201dc03c85cd0ce20824140c9e30421099e043802b01561a8c2ff83010672249c75f82578bea3e3413f921527f908260018375264e4cf420840ab80560c8c04386970bea00ac8e08087015600ec2ff86a300560824184834b0bea17b45af87270ce63afa104d2870bea0be4a2081c281570c840154087810e0824191802a810f021c05542098056095c0439128824744e40579345153903e63218d16810f00ec043802b0dc203e486080db253a4b2c681862f0642048c828908b22620ffc98a82971f2206c41a987ea824700ac01d80f925960c840438257067206047ed40f9807600ac104826701f20c8c85e80630f46048c10840f984ce00ec0158257067236c4a0192c9222603e48984267807600ac370919d25ae0cd46b592c900ee341c015833500764b5c6b583630646095e75f8209805600ec370919d04ad018e6b59405259100ee01d86a300c600ac2ff83370611048e75f80d197761b1201dc06300563e54068802b06463afc01d80d180c644a4015403b8076018c055cf950055025e09581391ae500ee29b864501560d64015832300c6034489a83210dc2025c6bd820b016a3fb493e843708860c2415f916302461a94680861d06e60dd40e084e70b8a00ec3868333130100ee556803b158102ae015832301a2082413383550155099e0688fd28413018c0158bb504f20d9483b8129852e448a068c337005502ae2418536812b2b545658b7102be2c2a03ac09502a1018e05580750d4617fc01583010646018c28085f50d2e000c1ba80d10e063afa068d1c71ca1018e0688fa321820d648728c0700c62ee2068d06d017747f45be40ab805601d434882f90bda1bbc015807500060dd405583390a6e3afc9d082c0815700ac17c80750bea17b46d48fa321820d4c14090e50cdd01d601580ab01764c540688fa3218204a403a82e305e2414485e85d10a6e14d488e9119039a082c329826680eb3e8c7bf86e1058201d429b93a1041213fa094c0d11f4602ec7bf802b0dc20ce417f8537059a3afc828838909fa18ac1f0841502520e52166c2cd0581034605d80ab00560b5c06882f189fe02ea171d12f052e41d216bc2c1059a09e41b14209a0a20e2203ac6210e324b9c03a8208859b1b8419c82ff1fc614da160caeb0a0102ee055802b01760a0478d90bb05f50a0619c8ebf01a3318c36240bb84f2034405d80ab005643041af814905d24bac69988cc81a302ac9e5802b12ee02ec98383391142034205dcda9015702ac1ac90c100560be417e828125a6111c12f80bb0e324c542754281815602ec96e802a817702ec71f802a817700ac17c82fd06461b8414080bb0a010a06055835921823e8c01582f90502190c38c820322d24b72140c0ab06ae0d64983802b05fa0c8c19086e104ae45a406a92d3057e19d48b1861d235a07042738cfd0a923adc73f829d1a95095e6bd802a81570a047a180ed225e4c5412b802b05f20bf4191807b01563afa149cc6b171220846008159181d0a4620383fb18e90a06015832309fe00ac19182571d7e4c5417c82fd0502352414887550526418c2988ce5074605f2149cc6f182205a40b687ed1ca50a4675f929706c90a0675f916902d2414c8858f9884af00ac17c832309fe095c13c83650cea070477f814d25f5095e6cc802a84ab1e9c23042078042005c00f820715b508d699186750c823be20b3cd5702ce329210bc40923e9080e33a91870ce507161d783b917dd048e0918e00825310d426841238eaa37fa08ec7ef22c503460e084ad1a6a041c27340a58c821732045c5a70b8d014e26b903c8057054c015805306b60d5404591ff0fc5022e015805303e60d541ad80dd0116029414080af156241c482740bb9fc60822052c14522160ba2045c02b01ba014c1aa835b02a614dc1408f3f015e007c83b8db9081e2ac436e904f0d22194c05d40538056054c052820304aa014c7d1835901c2458c0458c3701a2442c08e8f330d1a048c797904f0dde40ec94c817d03820bb466b845b0a9236f2091c8c1058237ba08ec053005603845ba80d10406442c052808b22c60d6412a811d1e5e3c5c316868d0d26308c38193c3099a3d24178411d82a60b046f78cf102be30ea068c08b00a600ac070916316ea0d6405285370a6a085c015805306b2022c070916316ea02941bf408b8056014c07090c10406022c36f8719166646741408f3f2156008432880a789d6099a045c053005603848b18b7506b2029429b80a71e7e42ac057808b0ca63afc36e904f0c561a4430240a78a6a14dc11a8ebf0de63c5c6768441103d014e12a8203014a00ac0a980a70246095c02980d119e612ec166811c81a31c640a98b59176a07040be854914724a246ad80d10802419c91584d520a6269c19682cd12dd034623e85e10a62442c090405384060d8412b83270246) (ReplayFast.packedGroup 6 0x16602c80a300121a5c2fa85ed0e0219bc631823e80b3028c34b85770aea171c7d485f50bda19cc7af807b00b2028c0048697022e3d0c5318b6280b302cc2f686910dde01641ac80628167018c02c80a300121a5c2fa835b22a61c041ac8b1109ce070202cc5ed0d22016437780b280b3018c051800900061a5c2fa85750bda15ec05989270e0208fc02c866f069a06cc1fd80fd0b061d9a059c0a30012037402cc0630012016404ad0c11ebd018e0318095028a028c031834b0bea1a5c38080b3047d018e0a281b900c635ac1cd40638012028c0a2821d0bea17b449380630cda04ea10ed395070e490c0e041b98012028c0a282330e4e5104943844f16b62d8c34b85f50e02150c50a41afa44a3f8206ec5ed0bea19bc06e41458012028c26885f50d2e1c0411f8145124e1c9c49e85150381051600484fe827717d406ec6970e023afa051c0090075004e072801280c7002420b401387a22b3a005c14d0025002629d80090ac215742a9806301ca028c06e847904fe4fdc14281af081e04ec00540dd801217b434880dd0dde018c1c385f50d2e154c380823f0aba051206ec0a30012018c2a9855d0ac214ec1178355081e3c94005c387000600cc2bb800b01d647140dc8aaf0882232c8028a77270a4522051c063001209e40514063801217b42fa806301ba19bc23c90e500f63d8206ec5610aba154c06e846f0aee15d42e386970a76000c01983750d2247fc792840f20da045c5e281b9038a486c46587bb16b90516281846525c62d5206ed255010a4aec7928afe80c700242b085f5014650bc17d847b00c60d9c004856101ba140a051c55d0bea1a5c2a98701047e15842f68691014602fc37780dd8646054c56440bf9d9615dc2ba85c70006289445384628147102406f8063817e02ba004c0092286018c34b85f50012028c11f85750bda15dc34880dd272a19b40a286ef043a095e76588a6843b17d42f6866d179e000c5fe8ae507de06ae76589f8828b17d434b80a30aa2157c11f834b016503f660486fb17bd037603186970bea002405185510abe025406e83651b6a2b2206ec23f069202ce49e86fb2019018e0049143001202cc031855f0eae0e6a031c0b30012157c34b85f5014617b48c283670aee15d42e389e30d221bbc11f85ff0d46037422d81ab218a0c1c466806281bb0024059855f0bda0d9c2ff9246816717fc35180b31b0a5104119834b09f238ea059c00900b2278c2fa85ed230a05f202cc5f50aea17b42bb845e801317b4348800900b202cc3774059801213e402c91ff20da3c9426891c5155e0e742f686910dde08bc005840f0ad6141c493853b0aea15dc7b0807d243a317c23f817d15762d9c2468a2d0cba51144f840598012016456485ed0d2210c4377405989f2249c9a284d08013002406e93070012155402c80b30bfe1a8c18380fd09a20d4c46085f50d2e1c040a2823e81fb02cc93440dd80b200242aa80b324d213440d7835306b60874588892880b3016479285ff01ba1a8c02c86f7060e1a84004813d0bea1a5c2aa8701047e17b42bb857b0af203f494d9287003e113c08f84c7074a438403f866d035a23040d5c57509061c4a0a2cbd30df62f3207ec5f50d2e1c0411f84d126460d4c10e8a2480b3037400485ff0d46016416c835309a10166004855500b20ed413884d081bb0024059c35909a101663508697099617d4380823f0d4615dc2bc80fd00b2113c1d588cb07ce283a004c40704ae3c9412b8281076e14ec00180330d2e17d4351869d0aea17b42bb857b0d22002c1e084d10462037405991c5155e0e740a2866d03ae1c8c7b0810d00c201f400f8213015206ac1f684a106e22cdc4538b8f00120c745c54145941601f47b040b384ae47b426885f50bda02cc33685750af608c400183750d2e17d42bb834f0e0608fc7658713114e349489d40b384ae134406e81450aea17d42bb85c701661d4212bc28104ae1bdc1cd42578502135c005843f076e1a5c2fa85ff0d4615d42f685770af613941188d6b0426095c336853116223d445c784d9088d14c66b586a3069e444c0a942578aea15dc12b85c689cb000c1ba85f50aea17b42bb86730b8e278c2728a5715f243a2272c5770aea17d42f686730b8e2f5426ccb8302b62c8a26bc2810735135624c872888ff0edc00180330aea15dc2e3900502fa3f745fb865d18050a06203856b0bea15d42f6857708fe510433985c7050111fe2ff86a309a208cc23f44d18bea15d42f685770ce6171c4f1817c8967019c032818e890f232c22c44858abe458a241c0031716160c5ea41d78906078c0eb8b9c89072f2c0ea8bac825f000c0198b97163e04bc603447f86520d2c18444418882092c5e1447d9aea2df2237c08316da031c5654463a75a300a090c4c30241116e2bd8c348357000c01990050e461eec3a58b95175206ac6014459800615d4422885706f621a20e2c1c50005111e5c58a23173d0f0659d83c0881f103c5b48b7a8883011401f8afa876f000c1db83b917ed10fe93092668873290c5028a530f8228f2217cc0517f215145be441791c2249c393440f827204dc5b7440780060dd42fe85ed21d50ffe792928f15fd00263a5874f00110fee5cc86fb17190f9e3f0852916050f065bd812d164d0e76021804116550e6e9278b4484470c4c111409780d6))) (q (q (ReplayFast.packedGroup 6 0x29e19c912904fa029a04ec34b152608441a582d5013a15ac290852b06ba1c7c40a87c90f8e14845188ab313022724198880109f61a1c0d1d3b515690276108834b05aa1284281856b0a5614eca00852106ba1c7c40a87c90e861f0c3b587ab0f8a1f6c5188a2507ba2acc2468893111e253c4c08ba7020e1ad496b85f911e20c640b28161013a06149c2863d03462ad42d082a686bb0fe487f8a04869f2a349cf434b84220bfc28142119582084454a4349a802140a108c56b0a060b5429594010a0e0d0c108432f94b6182c19743438c160cbc9db90ff0e3e201c4f6908f122243bc7b6432f940e24ac1fc83079ee6423a16ac50305aa0bfc549856b05aa0bfc29c82d914fe000c31b83e10f9a287c3e2833306623ff44c0865313921c7431e86cb129e23c455a862715e22aaa17fc70b05b10b5656082d5035e50b216ac56b0a0e0b5416cd40102f90b5616a871f100e0b6217dc6ad14bd0b6652f93b713da23cc87789ca85ab43fc2788a3e856f0adc31b8a7b138a0cbc4bf42b792b6287c51e89a90fb225c2149c8111e590a0e19687f8848f000c32285f30c06091a124cab5072229fa0e1c2491849029e19c87190ca2082c05381c28493084432e829281670c8496b80b31f2903ae07587d2804f04347b080270491091e123844c850326144e68a99152e3fd4541832d1b3504ee09d81d684fb418c54e906084af2a4428d8a7c849301f41c2423f865a4322118c7e3251e3292117ca9f0e55087679291ff021a2a1c1b2801f1f91075e541851b152d07165f98499195106e66e18dc507de30ca0d7c70b1529051e36186f8828b26dc9aa413b8a4229a209ac135197205bc0b58c98826b334472a40eb81d6083a059c337064209f4059412f9b7e05ac6ab40fd991a38e46438c3c81d705c40bc837f1965037606e80eb02e205e464f40eb9996372a06ec0dd1b8205bc65340dd999638f2066ce4918e102fe5a4854a817720ac5fa40b386420d72051c32112ed02560678b4c81071b1c15b405d8bba0e4a02cc5eb11ed010e3098b16802714945b5400986622de2001c00900d6019c02e84ed000500260048043180e000c02e80130bea17b416a80590cda19bc1e88283154901662ba85770199010e02e8059000701740098043010648d40048bff00062c7c24c80a3180e0dd46a285f50aea15eca1b82312162293a041c00306ea002420880950025010e0098043246a00240598ae117fe000c58f84990146020c98f40b38146004c89c80838bea38c2021c00900ba004c96d804327b62c7a021c00901062b842bb85750b8e19540018bff077204cc05983ef17f20e1c7af836d1772073c0638042816700245ff800309324b6c00986970d42276c5f3803b17090176009800900060dd42fe85ed0aee15e405d805d016610447da855b08ea322c05f405d8026002434b85f50bda15642b1870105aa19b402e823e816700240418ae1016648d400940b380122ffc00980030d2e2c7c051849913be0fbc0598bf881770024001837501d602ec20880dc81d715dc2ba85c70026158c1ea8c5e81bb0024001808315c202ec5fc83ef002648d40048bff00062c7c24c89de817715dc2ba85c70026002434b80b38ab611ac7d48c0525c6148a041c00900264a745af401395da004a02cd0d525f9010e0048bab00862ee41ca8002802700245be808300b2004c001837509c61fbc86a84a1017602041e88411016502ee001800925fa301c1dd80330aee15ec0928147029a050458f8bc9167a039c0f1836b05520acc0e68baa8167004c00490d503821fbc05d8d9d007610ba02cc009002611f40e040138d2e1a8400980590166155c40989b481672b6417f804d009601240048577180e2eac5f88bc106e5016600982ff0bea17b4336805900260024001837508220374059401380120b54009405980120b52009c5f500b203ac34b85570e0208fc0048003006617b45be8c0500ba020c37d865508d62f7422e8bf1008a0ebc07e8c070cde004c1248bc91756075c09a85b681fb000c004845d17e20ebc022865516fa020c0199395244a3d7c5dc8bc9039e04d483740eb80b2037606e86970bea17b4336805d1e6608fa06ec5f50aea17b42bb939508bd02ee0048b5f22c202ea05fc009180a15dc2ba85c7180e2ffc34b86a1098e2fc42519170814715dc2ba85c70012000c5ff8c07163e1264916405d8aee15d42e3800904ae301a02cc05900ba00242b685ed035e3ffa02ec0090ace15b405f852d0aee15d42e3805900ba17fc051815306863e6450840bf80ba08fc05f85770aea171c0048f251421016634b85f500b21c0c6da80a380122d7a02cc0090ace15b402e80591e4a03ac051846b0a71028e00485750aee171c5084059847e00242b3856d00ba14ec05f865508d601641c38441045e2df4041812e80b308fc05f843f00ba07140048003006617d42f6866f1ebe0db40e78bc30a7212845be8bff163e020c26a40098012019403380a32562037402c800915b2028c02680490aaa13e424340b38092013417f8ad908b22cdc2ba80b280b3016406ec0a30966002202cc0a3001201ac34b85f50ac215543808c5f11360162059c8771109028e576800880b32b6417f804d009215d42bb886d1102221c1778b368013016405180090d2e17d4380823f03821c3c031c27902f9) (ReplayFast.packedGroup 6 0x944799833f0d7609242f288a484a350d445f424da86a235a11ac98d091a07ec3fa85070a361c6c4f24027800642f4004c00300120c9427c823509f2093413d861f09f20944013826513d1009e30f84f9131222e448280a1020e1d6c4d68f2f0d6e27ac0134251933a0d7449188d313b20cc41878251281227fa13dc9b1148a08d446f8771062607ec49b8934846b187c78b827f064e1adc1b394170fba09ec526802124aa08d2126c15307fe148415383ff02a6100427c82910a4243fc3e487c70f861dac3d5848d076e041c35a8ba7134a127c1dc8375056a1ad447388ab049a0b6c93d43b78f921f1c3e28f75006e0cc443d88a4806f0f6c44e80a1006e27441db89088803148427c8401054f187c27c8f1704fe0c9c35b8367282e0a9c3ee827b149a154c01082359b2e08d2200c5210802261c4628f0f06261e1438f93df09e61a042ef8786880314841ed84f30f921f1c3e28f750c3e10044d288b50142186c58483f48803240c787889e87ff054c27c8a5f07fe10044c78919061e041c13f832706ce47fc677440187fe297c27c934d0f921f1c78b827f064e1adc1b194170656067c4ee8941259a26fa1ffc4f913f6297c27c83ff020e0ad447943ffa69a1f147ba83db1152028430d803717660edc4a043b98512439a192c32500110ede30f8f2f0d6e0adc18589eb187e12649b4435d8a0e14a42b5846b13fd0c9600182e3864618ea15bcf7f262a4d0215ac0a117410a9e6e58dfb02ba056c62183ff19f1037e1458107246502ce19280b2804f009c0129315021a3052013d3292682009c7bf8c148167465c3168205227a49cc526807703da4e2a004c00309f200242a980b301be27ec148c9df131a27a4246833127be1f243e392cd122d037e06f817c824707ec22240df82a61834091863701be26bc52081c3045e0c9c132c93311222372117ca411e5e0e34544837b1be1070e187893281bf0f6c22a80df03860c2c193822f269a1f143e48f750f8e0fd40508801117d08be4d083a911ad037e1ed84550dba026406f92f522aa0fd43168f170f3a0edc34686931e0a131c9a687cd1475070e0a985211b9637ec0ae8c4282472a5422a83db0c1a297c4e5934d0d0a1f144798f750c5a09c419393ed221102ce004855309f202cc09183230d8a083c37d8b2882474aec89e92f481670c8c8368f94801315ac27c80b302a6048c004817d0a0e26340e1822f118e1f243e38f0e8013048c2b5826502fa26bc31b860d0a0e0cc400481c314ce2374295879f062607ec50b867f0f5d09960be83db0a0e18dc13283a9038613cc3e483310f8e0a0696688a484cb0f6c28389a1091a3c540e187c5117e3dd45c38037132a26f42958f2f0c4a1adc4d3830b0ff5048e09189fa849309c49f441238ad6141c09141c39e2e09c419386b716260d9c1b1833b1b8d048e0be8a9514be272c1ed8f150d0a1f14479862d1e2e080419390430d6e2ab2004c009126502ce27c86dd20a20c8c059833721463e5488c812320f60d8434a80f71b8e0b8c0e1422f93be43fc4f441e78f6e2d5c6cf41d786721c1a097c12f1bf5000e04e855320b2075c0018a9283af02746898003018b3b2c54a403381b24182003ce3706cd000e04e855304ca140c200846508ee11c423a84090006054c00380330da6075c29080c483af1b4c51a851f018b045c671403382a62b042908ce31e4a47fc6b28ded146227244c082b5045d001e0a981e7055235e40eb8fd119c6372c70c8e0b188637b4792813700660ee4062815d000e37ec81e8f311bc6076c0ea8dd5288637620ebc1d719c63c9410ec33b01f9079e15b81d70501000e04e850308ea11c423b846504ca154c00181e71582148414840038812115415383351af210447e88003043a338a001c45508223f4419a835d0f8a1e941b080030c6628c41ee84270d120922208c1d7150628d455f835d07ba18e43e287a50d12109c1c88ab8854f2b047e8829186ba1c7c40a82a68007000c148440f8006392a103c003040d101e001842a84cf000c13340f9800603e2165c003059508a6001822887f7000c69343e78006381a048c003012103de00180f6857f000c15f43d180061b2a1e0c0030f1d0ede00187f0876b000c38e43af800645721d2c0031f2d0e7600193a88737000c8cd439580064c5a1c9c0031fc50e1e0018f6286ff000c2164373800619921b8c003233d0db6001919c86d7000c7a9434b800645ca077c00301dd0d0e0018f12865f000c7b442d580061812153c17d04fb18dc796898084cb099404e850308ea3b2a132c09d0a0611d4232832f04ca0c744a8426582fa182c5108a32814f099413e8343014e296c96b93b711dd09f6185850b041e08143df40a784ca0d0c52d897f14fa029c4a642118b1e2d1a0f3c28f066a35e4369836505a20b4c08c81e6814f1b1c25c409d814e084404e8a930ad62904885852d14ce25cc14189ae814f0274885809d067247442b5852f014d084604e856b0422442c283852f06ba1f0c3da852d14fe28c48a6833f1e661c6435d8981022612c41c88ab4842302742b5850304225004885852d0a5e141c36c833f1e661c6435d827d07ba0fe43e282a712fe182c4b786f912f90a9e1fc87c90f8e1f141ee86d9107a27040be860b0df2269a13ec963140628244ca42118ad614bc19c91d12216)) (q (ReplayFast.packedGroup 6 0x6e0238d7b00ce019400d818f008e006400b814f009200ec57f401b808e09e4025864704c217cc00c801702c6053c03282471e7e0cec32a8067009a00f400d804900d201ac9eb85fb112a21fc0d682e9272e173441b85af25de1a346059239010d091e10082730c8e3fb2103c04d0092149c6db8ee109523bb20e3c335107106f6323824882c7012c02393c082834ec43218649008e01a413c833f20f9041620f8a78812f14a428f8a9680a7014c04b940f02824bec88e4097a23a4bec25a84970f421b3c32593810296025c22481c71541025e34f911d0f42025c8e58667020a13f4205410584a60dfa04bc69f223a1e84325936d0bc20f84313845304a60b52029d11d07aa1e840f586cf0c964e04270846d010202d42254037a23a1e840f58293023211b401b4043808e013441589f5012d00d68ec8246805324a4499848d00521e1438f90ff27be10244a8402992660bb401a894f00861bcc185802902c62432021c029121a014c49f8035129e24cc08281c109f224a448b934d00861f243e381639002508c20b8950820b00a40a98933006a253c36e853b0312143c01d8dcb1f4604146fd9235023a33e470c815f0a92310c1038e12820b00a448683f520b22542029c035129e00a44868829105a1adc797830b037a245c832893302a624a40e0803b1672513c08281890a1e1f246e587430f8e0d641ab811d02c6508c6f18ded1c32031c02941bd806a253c35b81bd1e2e22920dec029121a00d44a786b7211a0bb441789330752088c31982691aee19640e0817d0ce6461491c8008806b24cc37181bd125e00d40e0905309cd00d601a89511d960bfc2084035837a24bc4bc8035065623ec204839c85ff0bb417f940912390bfe0de892f2362254417f861707b600a4486851d28b10bfe0148331121906f63718029121a0bb40de895109ce3b2c28c86bf03820bfc48b90490e3e20549eb846b0e56247217fc6e3037a139c0e082ff12a106f619284090052243436d84f10f8a01cc47d9467037a4ec44a2891d02fa1b0c1ee860b0df101ce2478072864b1024014890d091e1284a2388fb00e70a3419683250dca01ca20bd10b11f5102628f851b123a10f4497439d8052390c4864029881200a40e0803b1f26139a014c40905da20bc014833911d625e438c891d125e25141c890592252442c1ce8003087623ec7cc81131b551046a008916805300a44a844098fbe1b1210ec5550439100636f8651067e21c4100827112ce0afc687823c87ff3c9440f417f8ca605fa1fac3310a2a0fae702834d1b95057606a93da8123024405c405d8d6a1234360828900b9056e6e58dfb02b6057467c8c431e4a0db457f4231825e36fc6fd8f2504610bde17b84bf218d08c60b78230878f00ec82c43b981e642ca1dbc3bd02721c921d8c23b18ca342431443a587a62d02076c0ed225d081e92a872722f6085c3118206872b07dc53843878fa232721b8c03b1dd90dae0c6818b01010d7630b86ab0dcd08a631083e10c8a40741c3822923a9027604e856c869327044cd899d0f8226421a3c921126a283449543258d8e319a17bc3711f150ad6004856681970ec41f791e30195000e2aa8551000506067ca90a304e20cdc049818085270124816405d80ba0a4a153cd7b27ae40d41d24291862e3cd40fd867d05ea1c7ca37428180760d1a13fc3171bf109ee28f8521146509266998260814f09240538347043b154400441c98ca6417a075d2c91b15029e004824904f634e42ae85510dc6140c10e86e1066a4b5c8a191351efe4b240e48ecb01d60bf406280a7145622dc1e3836a83932b5c83086890391087637185031a7215440a9821d0282047c274827f0676037213fc01f15ae02e4329894884f700242ae824904f249ec94f867484930024128855120b23b2c2698249035e2a042578982849309244bf426583d2003212bc33726120d92128c6e3069108d611a8256849b4ef4847424994fa12bc54842358a42149c53241c9a89a42420e1caa7072a40d47e340378c96429c8dd83a10392125c55040278d5a0a2c18886e70bd21ff42f38f00801300dc00184f913d200dc0018009004e290411a81c3262224cc12488dc846b009c4d780378006002401381c3006e13e44c6823509f24c4448b8265118d08d627c931104a2231201bc0030012009c0e18037038608d49d8934d0f921f1c988824d065a0bdc140424d91f609244574235a76246c498888d712d628ec18981fb065a123c28d84f6806f26849a687c51eea13e49888037143a22fa0e1c23509f227a488584f9046a26bc52081530385092618780a1045f07ec49b41c382fa24cc0e18973020e508c3c2874102ca028446e8f17064e1a3411790451bea115c50b423589f209241268251046a245c132c1fb088a1e1438f8fc521fd08d611a910b12a908d6328823484a3261c48981fb088a1e1438f84f107f2273a126c249049a0ea418981fb0c660fac1288685260229d44bf4251844607ec1d480a10c361f9412882f7088a23e2128c3db0f061e147ba871f07ea0fe432d8a00849b028430d83db049a12349a687c51eea0fd422a856b0a0e14bc6c7890b170e2402126c99f20b641643f2899b0a0e24b44c84249849213e4885824d13be123448b86b51e661a3435d8f17242e22b2126d43511610926126848d269a) (ReplayFast.packedGroup 6 0xf6c4318a612242027c1f8809901360efc0f187850e3e4d2ca2a8fab14b20fe42488493147e292c00880530f1248ac23041e38c5a11140fc8327048506960fe88630326066c09b80e903c63c842c181a503421604018828b0d6615f42b786d9042a1cb42488493040e0f6c14582eb0dc60c4413982f5100a07fc7ba871507e20fdc1df918d024a040c28181531ec233da10acf050d024d2a0fec1932712078e7908f0513c211142f3933481d308542f3821f1e0a03a499a89e081d3087c7908f05042a07f40ff85e70bb2064c145813703361acc2be938910c62184103831104e6201440188071ffa1dac3a08589054a0a841bc83770262078c07487150e2e0ff404f9469170103a607484f4840f3c847828a61061e0ff431683f912da0c9c1038a06843f08540fe81ff0bb2064c145819b0d661f3c39e8769043e162456e90fb06f20ddc431830f054a0a84081810103c61c54a328716842b08542468a5e842b08540c98261043d09ce188835c84c34d2c77b8444843f1da414589e1061e3b2210ac1931e42111209bc193026e297c10a88c90efe263a10aca5f03261d6c47941378336064c35986c50a1608544f0884d109623244fe848d020e18540d38b39211e4edc43c85e9100a200c403851b03c6179c3ae87ab0e82088424e8161026e4e1a10ac613042a12341bd875b213223d210ac86310c2236453080a1034e3f344058805030a3dd43ae90dd050e087a0eec05d13f90606190818080a7141c28f8a0709ea122402991ba8337297c0cd89fa835342a4861419b891a064c1bd8f830faa1ec45d34193923224ac50d89191256064c3e2934c832716c42be892b0d62184c1bd83db106220cc7fe8f7521f60fc489081dd01920efc0d481930e961c8c48a819a835324ac1bd86131eea0f6c1f884550ade2ba432b8633129a2bbc5238952833712341bd849f0266126a0c9c193042a06a2068c28f226a0d0434493150b2a01ec0cd9277059e3d9416840b387c20f4202ec3230d8a098431b805d148202cc29080d11e5a44644b540d18d8a14841918f1113be203c7c28faa81670344130405d8d8a0c8c828802901662a2402e911912f502ce191827303823c4405982610526414455d42938ade414468586c50c6e0a4c1bd85211e2a46bc3e2871f1eea2ba440a81f9042a3cb48db88ae85270c8c78886c5223200a402e8960850b0c8c19b820b22321c841af83631ba217aa139c6c50e1e098201ac0350a6d0986171817c80bb148402e4253a28648d4004424984a60924250910b12b226bc4ca86c7091e145c80987c30f6a044c25890931011094e3f283c68493414c4d34247982205e48124039820e123401c8cf906563c9491a80fc848b0c3c4a842298d1a4b3a10ecdbb1825083e0a98cee840f194c19d82712665075e8d6940c839334cc0a285fa806f0e842958053006e1322029c52b00a5071e27084df003a14ac235901d28360074a0840538742014a0e2c30906060d6469941b9866e09c439d836d076100d61c98467045200d42da4017802e08720b1c0170569053e00b836a8007005c0014009802e0022053c017014d051600b87988283005c1804135802e170a082c01708d9020600b8ba280d7005c5244069802e21ba033c0170ced019600b92c680a3005c569404f802e2b42026c01724c9012e00b82448093005c5664047802e3eca021c017158d00f600b8ac2803b005c142401b802e3d6200cc081002f005c01d803c802f0064082803d008e006c024901f169e15442a98065002e007403584f901520e149af8cf317e607142e581b91085006600d80170032054402380491b59006e01e85550ab6006c00b801902a2011c024833f1839006e00b801902a2019400d801d008e0124034806b020a42343d1885f0712174479f83e31092408460e8e1111020d4c6b8403d808600f4025882b00ce01940238049031e2bfc9af863f25760512021c017009600f44158019008e01240a88aff0ac2386a01ec04b153620ac02680470b1a012402884c900ca006400b8043039202a4027864902a22bfc2b088eb03ae0d4c1a68241007a006c436884510d6219441d85711039013e026804900a2132409a804f10e904d6026804b008620ac0288049026a15846348edf095636ca09ac051009a011c02481351ade128c253816f192d010e025804d00920144264801b00860504293851110f90506433851510e9012e026804900a2132402581410a3614944284141909e147c432404b8092011c00b801902a22bfc02680510992012c70c8d651c1e376465884a902e638141a8833b106a37b2082c01b1136053c446405180ce01940a0818f0ac6157c82c801700320544023804d0896386c0288104829f006c765889b111105060238049203e2bfa082c10510a9028e0b98d64807b01340248e171c1a12a46b1401b829e00f400d855b1045006e01e814f0036158c411401b802e01940a781c708ea02a401e8561009a01242648163069a050400d887303ce0c5c18f82071082028c41341c7809a0124264814f008e405c0b1803d069a006c4298873009a011c024852503ce0e1c18b8113038e20fa0a7c06700ca063c01ed01f0079051600c8017029e011c0248957028a083c0ac82f90cd1021e0b58cb4807b011c0248aff0076011c0248b4f008e012457f85531045)))) (q (q (q (ReplayFast.packedGroup 6 0xac7928d63024a032c6eb80c91bc2031c0e9800106a20d346f58df902560acc10d877704d500060158125028648640648de1005604940658dd71c063c946b182b903a6310406380d527b64ecc20e800101ce3842085c6631285039e7928d6301ce04b470b855902ee386a073c0e7077a450c70b4001883a158c21980011c2d039e063853b008200b483c80a1267e05dc0908e10819300ac09280cb1bae03540a193db1e4a358c0208c41005a0d641a9835b01ce37e49a8810b059e04ac0ea9195003e4ecc01e8271075a11a4686927f01923842065c24b01aa050c9ed8f251ac60104620802d1bc2031c0cf80cb1c2e156407f8e1b034a04ac6f5835102ee380a065c02d1e4a358c06a814327b63784063819f1c2214ec020812d034a2d046d383c91c12383425480cb083a04520d2ce111bc20a1c70e419f8a7601042ad8563074a386c70b8e1d025a129c723412580562aa4092400180023832092c19f256604942b6803a833f00ac7928cbe8253450c2b64125a28600aa08ac2df2765042e6448da505663ab207fc3d51681039e1ad8dea80fb050c094810a805700ac67b8c4102be37e407b8bb501aa0d641ab8de11bd6039c03e8e1d07aa0f3c1e98e171c12104c708849907de277a03ecbb5188233dc07b815f1bf20d646f083571bd604c4063807c81cf04c40ef80c70032039c6e982dd04321dd43bc87330ec61e541378dd70cbe03fa073c1f11c3a01f632f82a2805733dc620815f1bf203dc5da8125027a05246b18deb0082039c0cf81150e7201f41ac802b1bc101f60d28bb50296385c03e8b61077a0ecc7088e0d08660f020d2c18b1769067e5da814b1c2e04f46b1807d0942129c2548e1b1736383207fcb411c3903de07f8caf017a03da07fc0ff0132057c6fc8bb501aa0d5c1a6819f1bd6380c0c782af027a358a0cfc0ff01320aa45da81a51c2e067c0af8df906b20d5c1a68de11bd6380c06382af066606a46b1913712f222620d2c53b01fe02640af8df9176a00bc2b185591c22386c1ac8357069a03246f08deb1c06198c09881df02ee358c89b84bd101a383207bc0ff0132057c6fc8bb5195e06940db8e170ab2386c0bc80f6836f03fc04c815f1bf20694657803f176a067c0d4c1330a7603fc04c815f1bf22ed4017835906ae0d340c6818b1bc237ac70181df270e0ab49c28e1d1bae369c70441a5995e2ed41a68e0302f200ec70d419f89420aa408991371ac504862ad8e1a81ef0d34701402581ee1a3416281e910b6048415d80251ee1066e15682270e6e07420ccc2c71235064e8b384948303158497540e583e60f2c072866082cb07d4023411f9d7a364c0ba8cc481d303a408f816b02de30ac1b68c94823f22ec1b68c7081d338f46b68c4702ea0db465a40559c0a00d665381751ab100ae0ef841a804f15840044011802200ac0a980550076009c01a84ff16c2386c1cd8512804f15f400880270056297c02a803b0382054c24686b10dba1e6c28990ff1c361f0c3d580e90a9e2fa46e58473042e32ac24e40e9a46a3d7467c40558022500401340358a16009c008857d09fe00ec445851300a900ae36286e1004e00442be9401006a13fc81385130056142c02ac05520da386a02aca5f1a9a4fd47738611068d00ae102896906421efc8cb89931145009e015805d004d00c68b686d1264a24947d0936d26e20cbc08f4027804e272a015c951004e297c24680110056271c4e68609006218bc7f98107211e42642f48b39100e0dd41ee89b90e822664232834e80632734304848d0db2230c7f890c3035217a440185b10b660f744e0899922da44744ae8055135500ae00880310c5e15f4015403180621844074895114be05940c088d082cb18440d3831b218606a42f48805100616c41ee8ffd0ed628bc5788a2922da05944b24181860e4d4a018c0e912a2297c55f8a3500624b5c47a868926a62ae43e28ffd15e100c64c2828914be00440188ab90c9a060447a81a70afa297c3588ee70a160a949b9935280632614144848d0afa1ac42b786d91fd216cc39687cf0b0e00c447a416585123b22074c6e100220e6c4a8857d14be1ac40b2825b11e62b0407481a882cb12342b786d911e62b044c1831b1e6e06a48e185b101d2447454040318c5e00ae19b832104e206641af4027804e297c4a8877f11e5009e175815314be00ac018894d157e1844013403194be0bac0a9802b1fea0044317803112a63b9c14581370e7a1da40b28ec90132067c27741379e0a3c849ba9334806318242be86b1004e1b9c51085e9100a1ff449085e70fb63c849c1865305ea0804138832b04be1a0c47f81b703963df44a3402b85d600448718327038200ac28782451bf500460188137033616c40088f8914b5004601880111346064c0cd89df0b6216cc52a81a50ffa3c14a2a8a3f223a0fe450341a580ba3f3453040e985de2ada018c03106f6064c07487c30f56014a074d34d006312340088137033616c40c9898f0dc20814018857f034a4d4c27a84f113aa0f5c4f383fb223a03a20d2c71f100e423c0ee40e993e616cc4fb40318022263c246819300a61eb47828031091a42640ee40318bae13d2008c19b032603a42c181a50f5a004402989e0802306943fe87ad0f3a066c0748583032606842c08031033e04dc2be82730022014e2468ba68023) (ReplayFast.packedGroup 6 0x1b44f8403191821b740828d4f05e600c40ffc5c7162507f60ff835706a200140f181fc83ff0d5c17280d5031e0d44002804f1a6607fc2aa8fa5058a02ea0ffc3571bf107f606a81f586ae063c1a880051bf2376c6f7810b030212142aa8081072a37d46fb8dfb019e198c37d88ef187237c46f980a123c9042e6ed8af91bf902461ab8351000a01dc0f790c103d207dc172825d0bd63ffca0c81f502161b7c82b86510a5e02420fac00511820bcc37981811625042e00080050302042a0f6c351000a054c10582e903cf01dc132410b9bb637bc0858df483c7080412085ef076107767388e67053e3a9a0ebcb0f02f9016696b805901b608140ea83512282320c94641d5866e03820e8cdb71d1e0acc75c41bb94623b2c5194059847646e410280f11b2a0cdc02c41b38c421052032d34300c906ae108815a834f005c01d41a18c0217dc082844883334c1c0848006832306ac4fd412380d637ea086c61f1f59040e7bf83aa82030ef43dd40ef801215b2053c0a70ad1038e0c5818d000a04d433a40af833203bc83b40ad8f46235c014805d134201844ef862b0de60174846830b02a6048c3c0876b0f061d747fe828b03f6217442c8a4f0c2a069c04f88830b0e3c0c8188451044203dc08183bb2079029691a809ba28602942b3856d021a007c9599235013501863d18060814b070401d854680c30fb40368183014a01846d48c5680c34c9c0308db8814b0c8c0a9806d0312060c1f681c100022d3c7928bb125ea02b42b48daf0ad9027e0fd81230efa0892036c0a500da027c84680a111ce0fb400280af03a2408446b40af800a000484680af11aa04040718caf1bc2197c70e91ad26da171c6e983a50b36375c0c881ba82af156c01d410191aa001469640af800a423447383ed06f638246f091ab0679027e0368153000a0a12036c0a500da027c04c906d0646316204fc0a500da02641918c5680db029404c806d00022ed404dcf25169d01b684680a50142239c04c83ed02ae0f340d98e2107161fcc720806d06f20dec1bb92f71c520764050809b013e00b4582906d103606846828101160d02961f680a5015e31249938dc8815f0bac89c8153188102961f6908d014a07740579139000a316c32f866318fe31dc9b692eb0ab6017463e88b31ec200a41b789a0815f312497a943d0cc63932052c3ed211a187c0528c49000a42341f6861f014a312491a8c21279607440ea832306ae3184057829d03ae3142057c90306f62422052d2f5268a02bc9d7867500f201dc05241dd80ba423445e890b165a26ea0eace41227231ca0e8d1ab071a19d20dbc18901bd06a619d81c2834b069476a853f1da506962a485431db1067e30b83db1e71059619480e08287257c62c412d800232ba095c5e30cf1047e00b84fe81cf157401340e186be0d84002c2790009016e4e4870d139500161a98359000a016c070910b17b600ec77d40e180b60014073800506b23afc79780e106b60d4c0c793db027a08a416786ef209e03c412585e1007622dc4e9802881cf25fc5dd8982815702ac0e0405b80b6050c096405b86b20d4c1ad805b023e00a407381ed04e2426a08fc35921460384002818f027a09c402d835906b60d4c08f8f2f06b20d6c1a980291182039c0958ce6823f40ec08f405b833e0aa41ac835b06a6016c19681a51b1a0ee489b8f9502c90696088817319ce092c661405b833e016c1998029053e09c4154835906b60cb40d28f2f0d8a059489b903b18f20ae40b98e5b049633020d2c27104f200141ac8ebf21760c342cc89c8833f016c0cf829b0051067e1548359033e0ee489b8f95065a05920cfc35904e2016c09882af06b60d4c67384030496324c0958d7d03b6355c9658c29081a1de457e4165800a09e4829893912861c3c4e5405b80b604f4096c0051eb504ae13881e480b7016c1a9800501c2458c69e803b038214fc6a0405b86a60d6c1ac812b024a04b466e805b1e5e03c466c8299005104b61ad8005055e00ec0bb8d2a8257348469782af19bd049667d81251a2a0acc6704125855e0ab466d411f8052039e5df8af680df3bec00b931280d73fd401ececb00520c3c4e4400584e2001401e805d00d31064014403d86b2062c0028f6104e23c4489c82751e5e06d41ad8353007a4c4c78d8029108e01bc57b931f066222fc4c6875b137900f61ac818b000a3d8413a82711e5e06d41ad8353002e415c0148847052a1bec57b4005a46a016c0708275031600f4024816500d216c413c835906b60d4c00288eb12f2416438c90bb002e054c2d1843904fe0d22002c121031629c400b806b1bf6379c6fa8cef1bee37c46f98cf509320da400240bb9bf62c546f7406b802e054c8e9911921460ee414b86a703ce02ec51d92d31632047c0bb81791925016e138827906b2016a01ec27104f20d6401e805b918242ec476850b0e1600a418c88f0807b09c413c827503160d641ad8353007a01ac073817d00b600a201ec35904e209e413a818b007a03841ad835302fa00a4073930700b6156c82b80510ac211a456f81218b4604565128a5e80b74c1c08a91d300b5045698383cd00b74be402d40e783163d84138835906a63e5446080e680b7335c32e805a81cf37bc6fc801720ae37ec37d8f5d19dd032e36382bc81931ea4136400180022d841b640019882)) (q (ReplayFast.packedGroup 6 0x9f40868a1f09f629fc55a803703764e343a4410d866244644e440df80722b043058029211e201c3a0831d01be060c7ae816081bf00e4560860b01be2a043fb8029063a06bc085d06b09e1037e01c8655157a037c560860b0a562a540dd83f90e3e201c078d08f0051037e01c8ac10c162af40b184d314be2a5424682fb00523d7412640ad878e2af2052c2552525028e0b58996813f05dc65d40819c36385c29e8e1080cf0f741c8851715e6473202ac055014632c2030c8f30e1623c202ec0391d7d014627f80398dba014402e80611e22070401d81530072019c82c8a9480cf00a4287815b00ce37ec044829b1bd9019e287815b246a33e201cc15300521bd42848dfb061e268401c89ae80c30c2c028805d00521b7403084f9038200ec0338081051607ec04f8b431481027e185802905160bd43c287410e3e1e043d5921321e6027c51d8a03166210f43cd86ec813f1ad4083848d0a8102064d08b3f135d019e028832700c213e40e0830b0052237459f88d680c301740a98029015a041c0528cf680a301740338051131a268403089af269a1f0c3d58153091a005c01482530d6a041c24f849d19f226f426985210a363cbc00489cb134e0d344bc406780a2017427e806113190146028806701e2037c0e080811e5e0c9c01d80290216027a078c7a300c2231a06fc2eb148223744998327061e041c129820e810314ec04080df13be27ec140802912c20c3c59740df810214ec03386db01be239c46b88f3050222bc146905322ea236c363868a81bf0204193862d01be100452f40df864e00a4083830f051614ec01d862d03122cc406f816103f2179c195873f1df6410c55640818a7602044ef8029061e03c2085c30f11ae03c619881b680cf019c02880a1148200a4189822e80cf27a4028c0511e5e189435b908d061613f4014801704a60a2c07881fb0216277c0338445020e04ac3c08cf9094a148428f86bb28a627ea085c0291e5e0c2c0fd86b70c4a11141d482230f0618cc13483f308aa196c127817c81e301448468f2f09fa094c00b8029064e1adc31288d700ce041c67c8521013f4164479405180a203c404f848d0052176c1458107026e1cf43d6816100a612740c184d302162e4c463410b864e18b43d180091845027e0fd8051091a00a43bf826113dd014607882eb149e014498f88d7013e00a2028c0ad09fa005c193825302a633bc1188dfb000a1584290851f0a3608747ae8a0314760e6402840f1861e00a2057c319212902a68b4808d07d21322012c13f004902462878fab221e3bd2044c1490061020627e806080df04f40c5814b185a309c0e0853f185e30c40a9805d023d01b61de87bb0a4a3fea033cdb502a64c3415b4035806a05dc0bc8c8e80cb05e40bb8c9a80af32bc0ba8d6280a3429421e864e809b04e40988d4a80973b6c0ba8cc8806300c41ab81ed2232054a018c03101b62c6c02b806700ca01440a28081072a012c1b68085251e455c56b81a100063462025c00506a20974026803101b60144040805700ce012c032835706a233ac00282e9221601ac1ab80db06a22c6c8c8806f20ee007c955929a809b00c406d80510102015c033804b00ca01341ab835119d62c6c002822b00da03c40ca91910b7a13ac13185f7015e01ac037c0bb00060482036c351000a0972028c0650062015c033804d06ae0d4458d800500a201bc048835701b62c6c1a88ceb00da08ac04481e501e2043c054873b282a0b1408a81bb017636442c580030ab2168c1e18af9198d02a61b6928f0d1e0e0a044c25d23be097a032c05700ce0d5c797806480df0014018805700ce0d441ab8b1b00a2022406d8ceb00de01b41f6804d075a14ec6fa8dcf1bb60764064839e81231b7c1b68d06811300c406d835106ae001489c928f01523684044826280db2c4c8624051809a036c67580052016060402881050796156c1e29139251e455405487a3004201b48f0823c80db476c34686930e0a131c291812280af00c458d8357000a015c33a85ab009e44e40f7941680af00c458d80050392036c1ab835103ee051409a8081072a175402b855528c6455c7db406580622c6c06d83571e2201bc68d80a880af036c68c8065004244e40d8941680630d5c1a880050062015c03681cb03920c144608df903020aec33a406d80ce00c4174406785ca01b403b81ef2182019c037c357000a1b7402b8f112272393c054406d85ca07b2033c07706ae0d440338ceb0121019e17481f706ae0d4400285bb02164d44460405780620d5c002914505d2500c86081e903ee16ec7888f6100ce015c0368b1300ba0bca036cf2f030212043a386f100da1a342d6405780ae4f2a033c0051bf2042c02bc18100cd00c61ab8351000a0b94086805703c600c4335806f036a06340fa41b586a20d5c03782e50cd63cbc0da93ef0076388c6f78dcf1bf62c4c37d90d080df01bc1404031a216015c1ab810d00620d4475f818d25c207d20f1c357021a06046fc405785ca015c02792ea80af0014018835100ad04360188357224e0d4408641cb86ae31949fe81452645043600281e323c2097446086f303963cbc0c0805703fe0bca018c357224e0b941a8800501aa063c88581fd03c623047978f111ec200c49d9820d233201b4027810c80db2304002818305e6171c5898c450302) (ReplayFast.packedGroup 6 0x10a2012d1b10dbe299c01289a7068a42ec7c981c30616141c5d288da804b123435692170d763cca00ec1dd1b0d006e01c8502802b05545b04003810600e40128083007200542958003003a00c413c8d7b054e0cdc8ab83650bd6500c8a281e920c2006c5da403182a600045a74025800614ec2ad855903160634018808304f2156c2ea8675031a062c19b840f004a47440f58140806312840a9800104f219d40de8da7007a0122012c03901060054369801d0ab60224553900102c9007601c927b05ce0b9400e804f0139007632384e109be12dc2ab801d1de619cc8c48674802b3c9401c84c30976000c00a8e0d1dbe350c65b80f3005e04cc59090b3225e02242ad82a91c2a33347598edd000a030c212903d1d2d005601c84bb0a56000c022803300be00542b68e111dc6351c09e8cb707720ecc0178133000a31dc1548e99006202f481e8eb4802b00e429584bb0066017c00a80030ab600945da8e1719ee29040c984991c11009601c855b01620054001815502a64c5465b80f3028631648af8075065600dc0388365004a0972038c37312620c841aa816d25f238aa02fc0390006017c2ad8071195e32dc6084071a2d2000202fc56d1c224b4c6674033802a00cc22a8421007200545498039000612ec2b68183002a0444296850702f61d143ff8a951d96038c544861101e100ce2958a16802b00e426184bb0a56000c29d801522ae32dc019855b027a036c002805f1c2e32bc7068cf71c223784696802f026620640e781e1008e387202fc039006600142ad8015196e14ac8ab84c30976000c250853b0093385c6578e0d1c2234b470483b30186108403940338072000c295801522ae130c70a8cb7013212ec28384a10a76027422a8dc91c2e383467b8185030e0ecc01781931c1212641b4872906fa017c1ed8fab0c263e0200ac039098612ec26284c10a5a40bc00185070a76032c04e8b21176a31640a9931507ce050c019898b002a1aa45da84a118f60ecc26d87bd0f721dec3c880491f7a01ec03882ad05560ac462a81cd0b360e5c2b98491210e0f7a038d30b05c22fac0ed82c91a2231440ac8e2080930aa408c930b05c22fac0ed81df00920b2472f40338072000c0658bb502a6050c29584bb013a00cc6088c591b6a05542618b21008a1314250802518f631541d980df183e05b40578c4900e204cc05e80d081bf039412e40d198b214ec39481d306aa3132065c0890072032c2ad84c30976000c6f580050002384470a8de1188233dc605842503be03dc69b40cb8982054c1dc83430ab600e401b86b90167038c0be40af96fe34141ff83ae815b14442878a66814b4c540a880f31589009e3399185004d025e12992350251020e01b817c80e70da4052406b84a604a2033ce331d610186293852114cd014e04b8a190a4228d201ec675079216a40f58381040500de029803d0e2200dc36f9059067e442c32887e50a0e1c640308067142e26bc4b98a8b07220cb4089806b0bce0f5c1ec89e90696237418a90db01961e040418a4080d700f4388803720b20cfc38c80671516442c4b98061135e1f9450b850700a6182c36a8259028e07ec3b988dd07ca133a033c061006e0cfc38c90590a0e00f438887e52216014c0358067132a01cc4b1406b92fa01cc4e0406787ba00dc82c850700a600f430586d5028e1f14282406180a6128401b833f0e3200f438887e520b200a488585070daa019c50b897315160e44089806109162902033c03d00521abc01b90bb0616014c305810a80a700f4388803720b2414c88586510fca283c53380532606236c39890a107f1014e533896f0a0e269c146823e807b00dc01c803d13920ce40298a7f15ea00ec8df4053806e00e401e89c90672014c51888eb0159014e01c8037007a272419c8719156a014c54987c10cba019a030c03706721c648948f990206368a029c037007218d48498ab4807b00e40148a5d0d6a00e401b803d20a629fa01ec039007a26047938a92807b442c01bc03d01be1c2c0878655015e037c38580390caa2ad451280df0e1600e432a8abd0c6e00dc0298a31007a0184549852100d6272401490ff0f8a3ff457880b30c4e1c4a035c79f16e61af48078a7e807b00e406f870b021e2a4c9da870b00722ad435e92d7139218dc32a803d0f0d014e08780390caa037c38586371526014c96b89c9276a2ad435e806b0f0d014e32a80df0e16043c02980af80720cec344806b1392054c19483311bdd014e01c80df0e162a4c32a8529156a014c3e280ae80a700e406f870b0caa14a403086370d7a1e7c4e48037157a043453f8a9307ba183c014810f226a1b4c7fe8bbd15e2167c389838f0c4e045406893530d6a1d6434987c309a6131c26687ab002e046c65b805300ea468a086c0df007214a4087870b0dae1afc54983dd239a1f1438f881528161cac08689c906421a240308ab50c1e051a087c0df00721954385898106661b0431b8a930a421bf44078f85015f43fc5124037807202bc01b83290072037c38580af1392043c1988029259a1f1c40b827d09f6068a087c039021d02be01c80df0e1602bc087c521152502be01c8655006e06441908061014200a406f870b15263eac3e48743015e289201bc0390caa064406f870b1526037c385863700722af432a85211f561f1438f87a5102a))) (q (q (ReplayFast.packedGroup 6 0x47e08f817c804f009c0be4193839205f20c8c1b302f9061e7e9817c830b507c0be417b838a05f20b6c1c702f905ae153817c82cf09440be4165838605f20b0cfa502f90576a31817c82b72a9c0be4159841205f2045c65501150556133817c812f025c0be414b840605f20a4cd3302f9051e9dd817c828b35ec0be41418baa05f209fcca302f904ee5f1817c826f4c840be413597ae05f2099d3d902f904b632a87d682571cbc0be4129a84e05f2092c5fb02f904862e4817c809f013c0be411d8caa47ca08ad01502f9042e7e3817c81ff17040be40f98b7e05f207ac64702f903ce311817c81db18840be40eb8c3a05f2071c47502f9036e233817c81a311ac0be40cb88f205f2022c65500890326339817c818b19d40be40bd851e03d2050c1f303cd025e36f8096810f05dc043405383ee014a04bc62101f1023e039836681071b8496b8321037102067d590bf13c901fe07888e480e709e4041405da37a2a1202dc1c106660cc437d86f50e1a2f4402e80ab00b609e40d482a71af61cbc06880290c42187489681e50076032c06d80a118a5015e02b807f00a201cc7d190c10ede3e546fc808101bd01fe02b813d1f4613b202bc0510002015a039c34d00a204b40478e1a803f007c7928089069a05742b080d5090a025c03f81771abe35546b080731aa501fe0ae856101aa121403f409782ba158406a84851c32384c6f180731bd901fe6ff8ddd1c0201cc6f4401f80fe3c9404b80bb025e0d446f3856101aa12148ca801f256a37dc02f8df4812f01fc792815d025d01fe91a830b06da01fc0768c5680ff48d403dd14300120142039c2df00bf077c9d9841d01921f9a02cc67503ad010e01283648067042c49d402580764164012402b81e644ba012c27900b9008e008811c803b381467c8ded1bb237545358131033500462af8011000a0074011814b09d20f540a9833d1bc1008e00e800502962f8c274401d8106157c00881530ab2158c07180330002005402b84b505ee0b2c0568e1a8023001402c8089246a158c2af8559031a008c008801d0086389c012807f0dc2353475c8e81053a00ac071803305ee0744457897311f24edc02f402b806e3ee476580bc803b19d47778af91d3900462b180970046001402c86e1031a157c2b18089005619d407180250086389c01982f700fe00744bd89730a42004200ec073148200a40838125069a0072039c52100222ab2015c023000a016403f803700e604544bf8521091a434c03d88ef129a186444b40238046137c0a78089066a0a3c36981bf05a1008e090834d000a01640c68023051e03ac0118121069a02240628005031a15642af8563029600ac2c282cf01fe048e33a850c804704841a685590abe158c0028089226e008c76d8eb9024619d4587897f055e36da091c3d5029613a2011c5590abe052c0028563031a0314090834d004600ac17e807f02460f545a0800c824719d46b48234808706340a583d51682053c0f8819c805701fc70d8523006e08d40158d22804704841a6800500b201fc370818d0ab2158c964929b06da42ac7a28023003e010c29191370ab20152090c08903a903de13c818b058219d206cc0f70381035e070808906c501661908058816b09dc05a817e80ef01dc2cb40c382ce36fa025c04b1b4902e62888f9a815b32bc047c1791c05015e02b8e1a80c3372470f8e1a8027030c04781c1015a141c01b817d00c23ea4366801280c30184056c083018602b418e8028815b023c0e0940113ca299c061873101ad004e4b780131475023e061853b0e1a0f1c540407980f2023c2838f9300c30184540408f80f2023c0568a8100ee00ec87e40ad818629b4047c07900fe2a0432980c3011e236c18f80ad13ca299c5c08028815b082c37080c307263b2a047c0c3076a27940148617211e1ff47828fab14cd01fe1a2802080f3269c03f807915021b7c04788db07362794056910b12dd02b60618317065a067c533408f81860a44533407f80fe02b40e0407f934e01e43f28a8080f3030c38681c106623b2c13c8f0711b61e5c51d4021806e05f4010827900f1008613c910b20ae1c6447582d70242036405c855b0042083494b87e880f3442c328871911d601e403f808f1a0d048632887190ce60b3433a81eb0bd501de364869b06721944105934f078e23ac98a807709d619ea03bc07704ea4df208fc6e10a561e6a08dc11b1b6631a46db411b82363bb42558ede823731a485b40c5818a063479140c5a2c6402c04b4043889622dc021944c810b2b5c2098085258901ce01b80c500e504665b2815a810f05d4043405387aa053400c40398072014a08ac0390229016e01c805a822300e409d40ab807202aa087c039123d043601c8ff4821700e42734103807234a207bc039189d03c601c85c481cb00e425640df8072241a06dc0391555034601c88f0819700e44fc40c3807229fa05ec039129502c601c8aa2815f00e44c0409d80722b0204cc03913f901ee01c8abe80eb00e454b407380722a3a038c0390651017e01c88fc809300e44714045807218c201ec0390a0100ce01c86b880633b5c76884991a7d00960a580fe8027009414180131f260922009c0250a0e14bc12486430dbe0d1485d820b0e32070c1858031142e2a2c46e80130f6641a2018cba521fe233c47487c507ba) (ReplayFast.packedGroup 6 0x182022c045031a00440c5832b0416000498a800d006a4b4c02a80e700a62d445a0803701f1015602a856480eb0cac06b406b80e601a61058163000e0284954406780e645a401b8017018a095c2b6406180ee000478f9287002e14e45da843700d5016601d8000808b0cac04191d10416001403b86e10076055c0ca801703160634329817f057e1c2409180199b4e2d445a080850b7a011400c404d80ee013404e8333015d0136195913500c20134028c02b006901360118089051e01dc16986d30222013402880d906e1013603b820b051e44d404482d30da604448e892d7169606b411482cf00464b2c98380051efe1a24370814f075a01640ab8195002e05fc22182bf006e306400282d902b200840268c8100522f1c0be809519f9016602c8565006e032a02cc0e70036016416c808b0c4e04b2030d13520da018496b9119061601dc01b804900b605ac03a80b101da024404c406184164b5c89a832b00e6015c03080a105ce017c01cc16300e601dc0338039022200dc0b6406782c61a2481280e7006e05ac075813e80bf01dc0ca802f0ca602d4077870900be29ca00ac32b0029015e1959287196e005600a805680c344d4039800680bf00dc09d405780ee05fc0ca80688083018c0c993ef119a500a01fc56d253e031201ac037028900be0178db50ab6005c01a8c5901c6389201ac55b007d00be00191690ab6005c0b480370ba6061a016c07306c9009e08e8be080434cec03389de803303fc07c8018803b005403d4001811e009c000807d001d00060168061011e007401a836d004e001402b80110a76021c0108e011ab233c461d8d3b0082129c017815f018e37bc000835701ce37a46ff81df020100860138005011e0074030803506da00b40438057004200440bb86fb1ac2309c66a815f000202ec07383571abe355454a805f016e09ea016c027000a378c030808f003a00d41b68c43018e00b467c8d65024e015c0088e191c0a386c0af80e71bf6384c1ab83bd1bda077c06f40879bba05dc6a9401d811e009c0078087011e003c78f8f4500ae008401380891e4a00140c6818b1f760a3c2f9803702f6049408a83a51c4e0b4400e86d30a45021e105806c80c31b84007402780c2021c2fb85ef00e6009c02b4087801e021c19b80dc810f021c0568056810f003c1b68057010e039c5da4087810e0db402b8f9300e62ed4671801b17ca047c04d4087801e082c043808f866e003a043c0fd017a0c2202bc05700a20186000806080ff40d40a04055806e034200ac015010e32540b78d6c806b00d402a407b80d222ea038c53f038101b61dc943f216501a63e58cbc80cb0c84007404980fe03c4536804880a700dc062404b8096019466981731b6d00fe084808e803f091c637400f82a6003a00ac08702e205e4648400f802a003c028803e801f0054028800f00da01c41198d2d00a5003e00a806d001e000400f806d00d20054007806080a7005400f806900da018c029800f007e01c4116807b251e018203dc00f012e101409a85131c35014e00f80c500a601ec0474053802a007c034806d00a62c740e0407b82b601c2029d30900a6034c059401580d201b400f801500f60024073814d00e600dc09d80c503ee4c245fd80b395fe0b0c06e4027806e009a03dc01f002a023c03880e7006e056a00ac01f00d201b400a836d00c101a601d8017002a007c036850700d201c41168233047200ec00180b300f6141c034807102b600ec00b850700d201c403682331a5902ce36f80210dfe101c09b83a301dd01ee2038435032901b600f807b176a01b400f807b0fc601c45da8ce300a22ed407380370252061404dc167007101b600b806c80f7007c03d809a815b450c0b1407b803e01ea036c01f00a22ed2034c01f00d201b401f81a71c6901b601f801f00d2062403687e3015a06ac00b81c0815b2d4c1b6406d807e007c0348f25228604bc004803a807f007c0348c571b722d84792836d0185007e002806900da02cc0568089003e00fc0ba8de71bb6355c0ef80c11e4a04f46778181005e04c46fa84230a86198c7fd83bd021a37da00fc06900da007c652406d8166007c05680f3011201c41a68005004600d4792813d030201b46568ca10cc6042a036c03f02f237a46ee8e01034a33c46ff81df018204e4017866300d902ce00f80ad01e602240c180691bda37ec6588071007e084c002802307d6378c70c817303be03046b2826b1e4a04f43b28cf9030200bc1db8e12803f03cc00f8b65003e00dc0798069021e37ea00fc037015a001400f85ef0bee1b7c01380c9007a036c289401f800a00dc05680d5090a03cc044806906da043c00f8c1b1bee30dc6ed853f0272077c0e080290ac2052406280b31bea051c067806d235a38bc412410f80e20d340b240ad800202b2071c03701c502b607980691bf2386c1a680ac821b03cc008805681e700ec0798071069a00140108195282a00ec00b800081e700ec03480171bf1037e0208d1e80d30c2c034803701be03cc086803a81e7037c01b8069061603cc086c18b024103ce02b80df80d200dc079830b080201a401b810f030a037c086851500760c2c08c410f806e01a4185810f032e04342948119061601a401b8195032f03cc20041958a6e000c29c417d9ace34720b0c19703ca058207bc0f702f9)) (q (ReplayFast.packedGroup 5 0x34370836d00020bf400580370106000c0048077210a042407480cd0092028c05081610be1003600580050002000c01d801d210a001a005c00100060ee4002800900ee002c06a93070021002e011800100060ee401b8005001201dc00582fd260e43047d1803b00224b4c03f800d01ea01a40548013038202e4055401180761d7c014810701ca0702005c037000a0104070400580160014000800300ee1b84105801100ca00bc0398015031606340068053032a47440bf8019057d00560058077002a02d40ca401580020044002807300ca0024964819918dd004603980d680170004001806b000a0004008800b00aa4b4a005c001000a000c1dc804a800b00dc16c801a800301640028017000100160048e02800744d4028833525ae002403b80030076002c00292cb260e022416781e500460124636802900e23572005c03700060cd402180630dc20144001803b066a00741b6800901d24b5c03b82e50212033411b80a3009205846f2400380a20cd4005808905ce0b94084803700c6013c00a801d034e000c01f401580121b841b68143002e059c01c400b866a00b496b8051066a0b3c0f2828f05a61b4c29d800900ee00149659307031600440c680370016014c0a08b411b4e0eb40c8801b004200c45e38ed716ee1372005c1570ac203442918eda80130cac03b86e10416013401992d7226a446418580250eda00242838195002e00bc00180b52592002c0c18005031602242c2817f16960afc30381230dce011c3fe880708263c143a0808114824274014400b80660024012832b226a01cc00382e700bd002601980250d1244d496b804d00161b4c08b801f00e6015c00a816701ce00240138006803f00cc00586d3004a44d400880a5011a00d2005c033004a44d47bf804d006e002a00ac033226a4b5c19580570056007c7928014805700ac030400ba26a018c0a2812b037e01fc01e8163000e002c053403d83160634969810501ee0572012c033226a3dfc1958689004a00ec01b80f5028a024c015815101f6011402d8fa300464b4c1d38133007a046c03c405b8dc200cc10592d7226a00ec01b802501ea0514015805d00cd011619586d3247e02fa019c07300ea00cc01180451f464304195820b00da019403b803b006a000406a92d3250e063c0068653006e01fc09980690152016c02480ab00f6044c178806e80f7040c5374069829603142d4815c80cf0cac00e928700c341b404f9024806701d4022832b00b6010c16d80650066013202ec155007900ce03b8049006e02ac019816b01d60a245098aac808b0cac022805d00d2000202ec003008a0cac02e801500ce) (ReplayFast.packedGroup 0 0xf066e01cc00583630002002c00380050076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29267 : (runProg 6 (evenMask 217) (s29267,get4 s29267 0) p29267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h14 h15 h46 h60 h64 h78 h79 h87 h90 h96 h106 h109 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29267 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5713 u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1961,Z6678,Z1961,Z1961⟩,⟨(R u117 Z2749 117),(R Z7365 u13 13),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4680,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1224,(R (R Z5815 u60 60) u124 124),Z1224,Z1224⟩,⟨Z2079,Z6884,Z2079,Z2079⟩,⟨(R u57 Z2921 57),(R Z7561 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z446 14),(R Z5329 u90 90),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1495,(R Z6086 u46 46),Z1495,Z1495⟩,⟨(R (R Z2398 u78 78) u109 109),Z7076,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u15 (R Z731 u13 13) 15),(R (R Z5506 u60 60) u124 124),(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨Z1736,Z6338,Z1736,Z1736⟩,⟨Z2573,Z7217,Z2573,Z2573⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4175,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,Z5739,Z1098,Z1098⟩,⟨Z1984,(R Z6744 u46 46),Z1984,Z1984⟩,⟨(R u117 Z2782 117),(R Z7407 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u14 Z248 14),(R Z5081 u90 90),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1310,(R (R Z5851 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2189,(R Z6920 u13 13),Z2189,Z2189⟩,⟨(R u121 Z2942 121),Z7685,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z5372 u90 90),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1528 96),Z6158,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u15 Z2417 15),Z7118,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3341⟩,⟨⟨Z873,(R (R (R Z5548 u60 60) u106 106) u124 124),Z873,Z873⟩,⟨Z1808,Z6414,Z1808,Z1808⟩,⟨Z2635,Z7255,Z2635,Z2635⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4420,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1126,(R (R (R (R Z5765 u60 60) u106 106) u109 109) u124 124),Z1126,Z1126⟩,⟨Z2020,(R (R Z6775 u13 13) u46 46),Z2020,Z2020⟩,⟨(R u117 Z2833 117),(R Z7464 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z340 4),Z5113,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1372,(R (R Z5872 u60 60) u124 124),Z1372,Z1372⟩,⟨Z2228,Z6948,Z2228,Z2228⟩,⟨(R u57 Z3012 57),Z7745,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5407 u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u87 Z1590 87),Z6224,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2461,Z7142,Z2461,Z2461⟩,Z3456⟩,⟨⟨(R u87 Z950 87),(R (R Z5578 u60 60) u124 124),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1838 4),Z6498,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,(R Z7298 u13 13),Z2699,Z2699⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4585 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1178 87),(R Z5788 u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2055,(R Z6835 u46 46),Z2055,Z2055⟩,⟨Z2878,Z7510,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z5175 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z6014 u46 46),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2275,Z7044,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7827 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u14 (R Z675 u13 13) 14) u46 46),(R (R Z5451 u60 60) u124 124),(R (R u14 (R Z675 u13 13) 14) u46 46),(R (R u14 (R Z675 u13 13) 14) u46 46)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z6280 u13 13) u46 46),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2495,(R Z7183 u13 13),Z2495,Z2495⟩,Z3547⟩,⟨⟨(R u4 Z989 4),(R Z5671 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),Z6602,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2729 53),(R (R Z7339 u13 13) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5718,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1965,Z6702,Z1965,Z1965⟩,⟨(R u53 Z2754 53),(R (R Z7373 u13 13) u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4716,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5825 u60 60) u109 109) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6895,Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R Z7584 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5334 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1499,(R Z6106 u13 13),Z1499,Z1499⟩,⟨Z2402,Z7080,Z2402,Z2402⟩,Z3263⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5524 u109 109),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R Z1762 u106 106),Z6358,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2585,Z7235,Z2585,Z2585⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4301 u60 60) u90 90) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5746,Z1105,Z1105⟩,⟨Z2003,Z6754,Z2003,Z2003⟩,⟨(R u117 Z2786 117),(R Z7430 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z5087 u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1341,Z5859,Z1341,Z1341⟩,⟨Z2198,(R Z6924 u13 13),Z2198,Z2198⟩,⟨Z2946,Z7694,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z5379 u60 60) u90 90) u106 106) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1551 u78 78) u90 90),Z6178,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u15 Z2421 15),(R Z7124 u46 46),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3355⟩,⟨⟨Z885,Z5557,Z885,Z885⟩,⟨Z1816,Z6430,Z1816,Z1816⟩,⟨Z2649,Z7269,Z2649,Z2649⟩,Z3694⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4504 u60 60) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1160 87),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2024,(R Z6789 u46 46),Z2024,Z2024⟩,⟨(R u117 Z2843 117),Z7472,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),Z5137,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1377,(R Z5966 u13 13),Z1377,Z1377⟩,⟨Z2237,(R Z7005 u46 46),Z2237,Z2237⟩,⟨(R u121 Z3036 121),(R Z7755 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5412 u60 60) u90 90) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1633 96),(R Z6238 u13 13),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u64 Z2471 64),Z7161,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3488⟩,⟨⟨Z958,(R (R Z5584 u60 60) u124 124),Z958,Z958⟩,⟨(R u68 Z1854 68),(R Z6518 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2714 u124 124),(R (R Z7303 u13 13) u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4600,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,(R Z5794 u109 109),Z1182,Z1182⟩,⟨Z2061,Z6846,Z2061,Z2061⟩,⟨Z2901,Z7520,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5184 u60 60) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1444 u90 90) u124 124),Z6034,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7053 u13 13),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3203,(R Z7838 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z711 15),(R Z5468 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u1 Z1663 1),Z6294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u128 128),Z7191,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3563⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5684 u60 60) u109 109) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),Z6618,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),(R Z7344 u13 13),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),Z5723,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,(R Z6727 u46 46),Z1971,Z1971⟩,⟨(R u53 Z2758 53),(R (R Z7384 u13 13) u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4722 u60 60) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1276 121),(R Z5834 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z6902,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),(R Z7639 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z493,(R Z5339 u90 90),Z493,Z493⟩,⟨Z1507,Z6126,Z1507,Z1507⟩,⟨(R u15 Z2408 15),(R Z7091 u46 46),(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u1 Z814 1),(R Z5532 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z6374,Z1782,Z1782⟩,⟨Z2602,Z7245,Z2602,Z2602⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4309 u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R (R Z5750 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2009,Z6761,Z2009,Z2009⟩,⟨Z2805,Z7444,Z2805,Z2805⟩⟩,⟨⟨Z281,Z5103,Z281,Z281⟩,⟨Z1348,(R (R Z5863 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2215,(R Z6929 u13 13),Z2215,Z2215⟩,⟨(R u57 Z2954 57),(R Z7708 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5393 u90 90) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1569 15),Z6194,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2444,Z7131,Z2444,Z2444⟩,Z3385⟩,⟨⟨(R Z914 u90 90),(R Z5565 u109 109),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1825 4),Z6462,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,Z7281,Z2666,Z2666⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4524 u109 109),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 Z1166 87),(R (R (R Z5780 u60 60) u106 106) u124 124),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2028,(R Z6802 u46 46),Z2028,Z2028⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7477,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z358,Z5147,Z358,Z358⟩,⟨Z1389,Z5982,Z1389,Z1389⟩,⟨Z2241,Z7028,Z2241,Z2241⟩,⟨(R u121 Z3040 121),(R Z7772 u46 46),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z5416 u60 60) u90 90) u124 124),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1638 96),(R Z6254 u13 13),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2481,(R Z7173 u13 13),Z2481,Z2481⟩,Z3500⟩,⟨⟨(R u4 Z973 4),Z5659,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),Z6546,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2718 u124 124),(R Z7311 u13 13),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4610 u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5802,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2067,Z6853,Z2067,Z2067⟩,⟨Z2908,(R Z7527 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5190 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u13 13),Z6046,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2318 u13 13) u46 46),(R Z7059 u13 13),(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u15 Z715 15),Z5479,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1700 65),Z6310,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7196,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3575⟩,⟨⟨(R u68 Z1012 68),(R (R Z5699 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),(R Z6638 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2740 117),(R Z7354 u13 13),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R Z5730 u109 109),Z1088,Z1088⟩,⟨Z1975,Z6734,Z1975,Z1975⟩,⟨(R u53 Z2762 53),(R Z7389 u13 13),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,(R (R Z4727 u60 60) u124 124),Z228,Z228⟩,⟨Z1299,(R (R Z5840 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2151,Z6912,Z2151,Z2151⟩,⟨(R u121 Z2937 121),(R Z7674 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z529,(R Z5362 u90 90),Z529,Z529⟩,⟨(R u14 Z1517 14),Z6142,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2413,Z7109,Z2413,Z2413⟩,Z3331⟩,⟨⟨(R u65 Z845 65),Z5541,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,Z6390,Z1796,Z1796⟩,⟨Z2611,Z7251,Z2611,Z2611⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4360 u60 60) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1122,(R Z5757 u106 106),Z1122,Z1122⟩,⟨Z2013,(R Z6769 u13 13),Z2013,Z2013⟩,⟨(R u53 Z2809 53),Z7455,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z5107 u109 109),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1358,Z5868,Z1358,Z1358⟩,⟨Z2221,Z6941,Z2221,Z2221⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R Z7727 u46 46),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5401 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1583 96),Z6210,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2453 u79 79) u109 109),Z7135,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3427⟩,⟨⟨(R Z938 u23 23),Z5571,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1833 4),(R Z6478 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2692 u60 60),Z7290,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4577 u60 60) u106 106) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1173 87),(R Z5784 u106 106),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2038,Z6823,Z2038,Z2038⟩,⟨(R u64 Z2868 64),(R Z7484 u46 46),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z5156 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1393,Z5998,Z1393,Z1393⟩,⟨Z2264,Z7039,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7788,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5428 u60 60) u124 124),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1646 96),(R Z6266 u13 13),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2487,(R Z7179 u13 13),Z2487,Z2487⟩,Z3527⟩,⟨⟨(R u4 Z982 4),(R (R Z5664 u106 106) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z6578,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),(R Z7329 u13 13),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4662 u60 60) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z5811 u60 60) u124 124),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2073,Z6872,Z2073,Z2073⟩,⟨(R u57 Z2916 57),(R Z7535 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5317 u90 90) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,Z6070,Z1476,Z1476⟩,⟨Z2388,(R Z7065 u13 13),Z2388,Z2388⟩,(R u64 Z3220 64)⟩,⟨⟨(R u15 Z725 15),Z5494,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1724,Z6326,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7200,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3585⟩,⟨⟨Z1023,(R (R Z5705 u60 60) u124 124),Z1023,Z1023⟩,⟨(R Z1950 u46 46),(R Z6658 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2744 117),(R (R Z7358 u13 13) u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z5714 u60 60) u106 106) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,Z6682,Z1962,Z1962⟩,⟨(R u117 Z2751 117),(R (R Z7366 u13 13) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4682 u60 60) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),Z5816,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2080,(R Z6885 u13 13),Z2080,Z2080⟩,⟨(R u57 Z2922 57),Z7567,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z5330 u90 90) u106 106),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1496,Z6090,Z1496,Z1496⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z7077,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z758,(R (R Z5507 u60 60) u124 124),Z758,Z758⟩,⟨Z1750,Z6342,Z1750,Z1750⟩,⟨Z2576,(R Z7223 u46 46),Z2576,Z2576⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4178 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1100,(R (R Z5740 u60 60) u124 124),Z1100,Z1100⟩,⟨Z1986,Z6745,Z1986,Z1986⟩,⟨(R u117 Z2783 117),(R Z7419 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z251,(R Z5084 u90 90),Z251,Z251⟩,⟨Z1311,Z5852,Z1311,Z1311⟩,⟨Z2194,(R Z6921 u13 13),Z2194,Z2194⟩,⟨(R u121 Z2943 121),Z7688,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R (R Z5374 u90 90) u106 106) u109 109),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 Z1530 96),Z6162,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2418,Z7119,Z2418,Z2418⟩,Z3351⟩,⟨⟨Z875,(R Z5550 u106 106),Z875,Z875⟩,⟨Z1813,Z6418,Z1813,Z1813⟩,⟨Z2639,Z7258,Z2639,Z2639⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4476 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1127,(R (R Z5766 u106 106) u109 109),Z1127,Z1127⟩,⟨Z2021,(R Z6776 u13 13),Z2021,Z2021⟩,⟨(R u117 Z2834 117),Z7468,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z341 4),Z5114,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1373,Z5954,Z1373,Z1373⟩,⟨Z2233,Z6982,Z2233,Z2233⟩,⟨(R u57 Z3013 57),Z7749,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z5408 u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1592,Z6226,Z1592,Z1592⟩,⟨(R u64 Z2462 64),(R Z7154 u46 46),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3458⟩,⟨⟨Z952,(R (R Z5581 u60 60) u124 124),Z952,Z952⟩,⟨(R u68 Z1848 68),Z6502,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,(R Z7299 u13 13),Z2704,Z2704⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4587 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1179 87),(R Z5789 u109 109),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2056,Z6839,Z2056,Z2056⟩,⟨(R u64 Z2879 64),Z7513,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z378 68),Z5176,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6018,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7047,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3158,(R Z7833 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R (R u14 (R Z676 u13 13) 14) u46 46),(R (R Z5461 u60 60) u124 124),(R (R u14 (R Z676 u13 13) 14) u46 46),(R (R u14 (R Z676 u13 13) 14) u46 46)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z6282 u13 13),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2498,(R (R Z7184 u13 13) u46 46),Z2498,Z2498⟩,Z3548⟩,⟨⟨(R u4 Z990 4),Z5675,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),Z6606,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2731 53),(R Z7340 u13 13),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5719,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1966,(R Z6715 u13 13),Z1966,Z1966⟩,⟨(R u53 Z2755 53),(R Z7374 u13 13),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4719,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5829 u60 60) u109 109) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z6897 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),Z7586,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5336 u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1500,Z6110,Z1500,Z1500⟩,⟨Z2403,Z7085,Z2403,Z2403⟩,(R u64 Z3266 64)⟩,⟨⟨(R u96 Z803 96),Z5528,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1763 u106 106),Z6362,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2598,Z7236,Z2598,Z2598⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4302 u60 60) u90 90) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R (R Z5747 u60 60) u124 124),Z1108,Z1108⟩,⟨Z2004,Z6755,Z2004,Z2004⟩,⟨(R u117 Z2787 117),Z7432,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z277,Z5088,Z277,Z277⟩,⟨Z1342,(R (R Z5860 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2207,(R Z6925 u13 13),Z2207,Z2207⟩,⟨(R u57 Z2951 57),Z7695,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5381 u90 90) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1553,Z6182,Z1553,Z1553⟩,⟨Z2432,Z7125,Z2432,Z2432⟩,Z3357⟩,⟨⟨Z887,Z5558,Z887,Z887⟩,⟨Z1817,(R Z6434 u46 46),Z1817,Z1817⟩,⟨Z2660,(R Z7274 u46 46),Z2660,Z2660⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4509,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1161 87),(R Z5773 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2025,Z6790,Z2025,Z2025⟩,⟨(R u117 Z2844 117),Z7474,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z351 4),Z5139,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1379,Z5970,Z1379,Z1379⟩,⟨Z2238,Z7006,Z2238,Z2238⟩,⟨(R u121 Z3037 121),(R Z7759 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z5413 u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1634 96),(R Z6242 u13 13),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2472,(R Z7163 u46 46),Z2472,Z2472⟩,Z3489⟩,⟨⟨(R u87 Z961 87),(R (R Z5585 u60 60) u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u68 Z1857 68),Z6526,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,(R Z7304 u13 13),Z2715,Z2715⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4604,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5795 u109 109),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2064,Z6850,Z2064,Z2064⟩,⟨Z2904,Z7522,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5187 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R Z6038 u13 13),Z1447,Z1447⟩,⟨(R Z2293 u124 124),(R Z7056 u13 13),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3204,Z7840,Z3204,Z3204⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z5470 u60 60) u106 106) u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1689 65),Z6298,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2505 u128 128),Z7192,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3566⟩,⟨⟨(R u68 Z1006 68),(R Z5686 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1919 u109 109),Z6622,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2737 117),(R (R Z7349 u13 13) u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5724,Z1076,Z1076⟩,⟨Z1972,Z6728,Z1972,Z1972⟩,⟨(R u53 Z2759 53),(R Z7385 u13 13),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4723 u60 60) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5835 u60 60) u109 109) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z6907,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),Z7641,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z5353 u90 90) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u14 Z1508 14),Z6130,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u15 Z2410 15),Z7096,(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨(R u1 Z817 1),Z5533,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,Z6378,Z1787,Z1787⟩,⟨Z2607,Z7248,Z2607,Z2607⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4311 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,(R (R Z5751 u60 60) u124 124),Z1116,Z1116⟩,⟨Z2010,(R Z6764 u13 13),Z2010,Z2010⟩,⟨Z2806,(R Z7449 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z304 u23 23),Z5104,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1349,Z5864,Z1349,Z1349⟩,⟨Z2216,Z6936,Z2216,Z2216⟩,⟨(R u57 Z2955 57),(R Z7714 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z5394 u60 60) u90 90) u109 109) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1572 15),Z6198,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7132,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3393⟩,⟨⟨(R Z915 u90 90),Z5568,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1827 4),Z6466,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,(R Z7283 u46 46),Z2667,Z2667⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4544 u60 60) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u87 Z1167 87),(R Z5781 u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2029,Z6803,Z2029,Z2029⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7479 u46 46),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z5149 u106 106) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1390,Z5986,Z1390,Z1390⟩,⟨Z2242,(R Z7031 u46 46),Z2242,Z2242⟩,⟨(R u121 Z3041 121),Z7782,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z5417 u90 90),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1640 96),(R Z6256 u13 13),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2482,(R Z7176 u13 13),Z2482,Z2482⟩,Z3501⟩,⟨⟨(R u4 Z976 4),(R (R Z5660 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),Z6558,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),(R (R Z7316 u13 13) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4612 u60 60) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1212 87),(R (R Z5804 u60 60) u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2068,(R Z6859 u46 46),Z2068,Z2068⟩,⟨(R Z2909 u128 128),Z7528,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5191 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u13 13),Z6050,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R (R Z2319 u13 13) u46 46),(R Z7062 u13 13),(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5485 u60 60) u109 109) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1706,Z6314,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7197,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3577⟩,⟨⟨(R u68 Z1013 68),Z5701,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1946 u46 46),Z6642,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2741 117),(R Z7355 u13 13),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4151 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1090,(R Z5731 u109 109),Z1090,Z1090⟩,⟨Z1976,Z6738,Z1976,Z1976⟩,⟨(R u53 Z2763 53),(R (R Z7392 u13 13) u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z237 14),(R (R Z4728 u60 60) u124 124),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1300,(R (R Z5844 u60 60) u124 124),Z1300,Z1300⟩,⟨(R Z2157 u46 46),(R Z6913 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2938 121),Z7675,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z535,(R Z5369 u90 90),Z535,Z535⟩,⟨Z1518,Z6146,Z1518,Z1518⟩,⟨(R u15 Z2414 15),Z7112,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3333⟩,⟨⟨(R u65 Z851 65),(R Z5542 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,Z6394,Z1799,Z1799⟩,⟨Z2613,Z7252,Z2613,Z2613⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4388,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1123,(R (R (R Z5758 u60 60) u106 106) u124 124),Z1123,Z1123⟩,⟨Z2014,(R Z6770 u13 13),Z2014,Z2014⟩,⟨(R u53 Z2817 53),(R Z7457 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,Z5108,Z334,Z334⟩,⟨Z1363,(R (R Z5869 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2222,(R Z6942 u46 46),Z2222,Z2222⟩,⟨Z2999,(R Z7737 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),(R Z5402 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z6214,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2454,Z7139,Z2454,Z2454⟩,Z3430⟩,⟨⟨(R Z940 u23 23),Z5573,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1834 4),Z6482,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2693,(R Z7295 u13 13),Z2693,Z2693⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1174 87),(R Z5785 u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2044,(R Z6825 u46 46),Z2044,Z2044⟩,⟨Z2869,Z7490,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5162 u60 60) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,Z6002,Z1394,Z1394⟩,⟨(R Z2267 u60 60),Z7040,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7791 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z664 14),Z5429,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1649 96),(R Z6270 u13 13),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2489,(R Z7180 u13 13),Z2489,Z2489⟩,Z3530⟩,⟨⟨(R u4 Z984 4),(R Z5665 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z6582,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),(R Z7333 u13 13),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4664 u60 60) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1221,Z5812,Z1221,Z1221⟩,⟨Z2076,(R Z6874 u46 46),Z2076,Z2076⟩,⟨(R u57 Z2917 57),Z7536,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5324 u60 60) u90 90) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,Z6074,Z1479,Z1479⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z7066 u13 13),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u15 (R Z727 u13 13) 15),(R (R Z5496 u60 60) u124 124),(R u15 (R Z727 u13 13) 15),(R u15 (R Z727 u13 13) 15)⟩,⟨Z1729,Z6330,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7204,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3586⟩,⟨⟨(R u53 Z1032 53),(R (R Z5706 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1952,Z6662,Z1952,Z1952⟩,⟨(R u117 Z2745 117),(R Z7359 u13 13),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1058 117),(R Z5715 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,(R Z6690 u46 46),Z1963,Z1963⟩,⟨(R u117 Z2752 117),(R Z7367 u13 13),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4684 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),(R (R (R Z5820 u60 60) u109 109) u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2081,Z6886,Z2081,Z2081⟩,⟨(R u57 Z2926 57),Z7576,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z5332 u90 90) u109 109),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1497,Z6094,Z1497,Z1497⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7078 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5508,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R Z1760 u106 106),Z6350,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2581,Z7224,Z2581,Z2581⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4179 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,Z5743,Z1101,Z1101⟩,⟨Z1995,Z6746,Z1995,Z1995⟩,⟨(R u117 Z2784 117),Z7425,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z264,(R (R (R Z5085 u60 60) u90 90) u124 124),Z264,Z264⟩,⟨Z1313,(R (R Z5854 u60 60) u124 124),Z1313,Z1313⟩,⟨Z2195,(R Z6922 u13 13),Z2195,Z2195⟩,⟨(R u121 Z2944 121),Z7691,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,(R (R Z5376 u90 90) u106 106),Z546,Z546⟩,⟨Z1535,(R Z6170 u13 13),Z1535,Z1535⟩,⟨(R u15 Z2419 15),Z7122,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3352⟩,⟨⟨Z879,Z5555,Z879,Z879⟩,⟨Z1814,Z6422,Z1814,Z1814⟩,⟨Z2646,(R Z7261 u46 46),Z2646,Z2646⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4480,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1128,(R (R Z5767 u106 106) u109 109),Z1128,Z1128⟩,⟨Z2022,(R Z6777 u13 13),Z2022,Z2022⟩,⟨(R u117 Z2835 117),Z7469,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z5128 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1375,Z5958,Z1375,Z1375⟩,⟨Z2234,Z6992,Z2234,Z2234⟩,⟨(R u57 Z3014 57),Z7751,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5409 u60 60) u90 90) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u87 Z1594 87),(R Z6234 u13 13),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2463,Z7158,Z2463,Z2463⟩,Z3462⟩,⟨⟨(R u87 Z954 87),Z5582,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1851 68),Z6510,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,(R Z7301 u13 13),Z2705,Z2705⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4592 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1180 87),(R Z5792 u109 109),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2058,(R Z6844 u46 46),Z2058,Z2058⟩,⟨Z2895,Z7516,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z379 68),Z5177,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1425 96),Z6022,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2290 u106 106),(R Z7049 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3171 64),Z7834,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R (R u14 (R Z677 u13 13) 14) u46 46),Z5463,(R (R u14 (R Z677 u13 13) 14) u46 46),(R (R u14 (R Z677 u13 13) 14) u46 46)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6284 u13 13),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2501 u128 128),(R Z7185 u13 13),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3550⟩,⟨⟨(R u68 Z999 68),(R (R Z5677 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z6610,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),(R Z7341 u13 13),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5720,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1968,Z6716,Z1968,Z1968⟩,⟨(R u53 Z2756 53),(R (R Z7379 u13 13) u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4720,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5832 u60 60) u109 109) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),Z6898,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2930 121),Z7588,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z5337 u60 60) u90 90) u124 124),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1505,Z6114,Z1505,Z1505⟩,⟨Z2404,Z7086,Z2404,Z2404⟩,(R u64 Z3267 64)⟩,⟨⟨(R u96 Z804 96),(R (R Z5529 u60 60) u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1764 u106 106),Z6366,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2600,Z7238,Z2600,Z2600⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4303 u60 60) u90 90) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1110,Z5748,Z1110,Z1110⟩,⟨Z2007,Z6759,Z2007,Z2007⟩,⟨(R u117 Z2788 117),Z7439,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z279 u78 78),Z5090,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1346,(R (R Z5861 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2210,(R Z6926 u13 13),Z2210,Z2210⟩,⟨(R u57 Z2952 57),(R Z7701 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5386 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1565 15),Z6186,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2433,Z7126,Z2433,Z2433⟩,Z3359⟩,⟨⟨(R Z911 u90 90),(R Z5560 u109 109),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1818,Z6442,Z1818,Z1818⟩,⟨Z2661,Z7275,Z2661,Z2661⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4511,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1163 87),(R Z5775 u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2026,Z6791,Z2026,Z2026⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7475 u46 46),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z5144,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1386,Z5974,Z1386,Z1386⟩,⟨Z2239,(R Z7018 u46 46),Z2239,Z2239⟩,⟨(R u121 Z3038 121),Z7760,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5414 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1635 96),(R Z6246 u13 13),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u64 Z2473 64),(R Z7167 u46 46),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3491⟩,⟨⟨Z967,Z5586,Z967,Z967⟩,⟨(R u68 Z1859 68),Z6534,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2716 u124 124),(R Z7305 u13 13),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4608,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5799 u60 60) u124 124),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2065,Z6851,Z2065,Z2065⟩,⟨(R Z2906 u128 128),Z7525,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z5188,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1452,(R Z6040 u13 13),Z1452,Z1452⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7057 u13 13),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3205 u128 128),(R Z7843 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z713 15),(R Z5472 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1692 65),Z6302,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u128 128),Z7193,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3568⟩,⟨⟨(R u68 Z1008 68),(R (R Z5690 u60 60) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z6630,Z1924,Z1924⟩,⟨(R u117 Z2738 117),(R Z7350 u13 13),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R Z5725 u109 109),Z1082,Z1082⟩,⟨Z1973,(R Z6732 u13 13),Z1973,Z1973⟩,⟨(R u53 Z2760 53),(R Z7386 u13 13),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4724 u60 60) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5836 u60 60) u109 109) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z6908,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z7655,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z517,(R Z5359 u90 90),Z517,Z517⟩,⟨Z1509,Z6134,Z1509,Z1509⟩,⟨(R u15 Z2411 15),Z7098,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3317⟩,⟨⟨(R u65 Z840 65),(R (R Z5539 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z6382,Z1788,Z1788⟩,⟨Z2608,Z7249,Z2608,Z2608⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4336,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,Z5752,Z1118,Z1118⟩,⟨Z2011,(R Z6767 u13 13),Z2011,Z2011⟩,⟨(R u53 Z2807 53),Z7450,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u87 Z317 87),(R Z5105 u106 106),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1351,(R (R Z5866 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2219,Z6937,Z2219,Z2219⟩,⟨(R u57 Z2956 57),(R Z7719 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5396 u90 90) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1580 96),Z6202,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z7133 u46 46),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3422⟩,⟨⟨(R Z916 u90 90),(R (R Z5569 u60 60) u124 124),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1828 4),Z6470,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2670,Z7284,Z2670,Z2670⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4552,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u87 Z1169 87),(R Z5782 u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2030,(R Z6814 u46 46),Z2030,Z2030⟩,⟨Z2859,Z7480,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),(R Z5153 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1391,Z5990,Z1391,Z1391⟩,⟨Z2243,(R Z7037 u13 13),Z2243,Z2243⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7784,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z5419,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1643 96),(R Z6258 u13 13),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2484,(R Z7177 u13 13),Z2484,Z2484⟩,Z3503⟩,⟨⟨(R u4 Z978 4),Z5662,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),Z6562,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),(R Z7317 u13 13),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4620,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5807,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2070,(R Z6865 u46 46),Z2070,Z2070⟩,⟨(R Z2910 u128 128),Z7529,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z5192,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u13 13),Z6054,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z7063 u13 13),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,Z3211⟩,⟨⟨(R u15 Z723 15),(R (R Z5491 u60 60) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1712,Z6318,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7198 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3581⟩,⟨⟨(R u68 Z1015 68),(R (R Z5702 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1948 u46 46),Z6646,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2742 117),(R Z7356 u13 13),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4156,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,(R (R Z5735 u60 60) u124 124),Z1093,Z1093⟩,⟨Z1977,Z6739,Z1977,Z1977⟩,⟨(R u117 Z2780 117),(R (R Z7393 u13 13) u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u14 Z242 14),(R Z5074 u90 90),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1302,(R (R Z5847 u60 60) u124 124),Z1302,Z1302⟩,⟨(R Z2159 u46 46),Z6914,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2939 121),(R Z7682 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5370 u60 60) u90 90) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u14 Z1519 14),Z6150,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2415,(R Z7114 u46 46),Z2415,Z2415⟩,Z3335⟩,⟨⟨Z859,(R (R Z5543 u106 106) u109 109),Z859,Z859⟩,⟨Z1802,Z6406,Z1802,Z1802⟩,⟨Z2623,(R Z7253 u46 46),Z2623,Z2623⟩,Z3671⟩⟩,⟨⟨⟨Z88,(R (R Z4410 u60 60) u124 124),Z88,Z88⟩,⟨Z1124,(R Z5759 u106 106),Z1124,Z1124⟩,⟨Z2016,(R Z6773 u13 13),Z2016,Z2016⟩,⟨(R u53 Z2818 53),Z7458,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z335 4),Z5111,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1367,(R (R Z5870 u60 60) u124 124),Z1367,Z1367⟩,⟨Z2224,Z6943,Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z7738,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z5404 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1586 96),(R Z6218 u46 46),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2459,Z7140,Z2459,Z2459⟩,Z3451⟩,⟨⟨Z941,(R (R Z5574 u60 60) u124 124),Z941,Z941⟩,⟨(R u4 Z1836 4),Z6486,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2695,(R Z7296 u13 13),Z2695,Z2695⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4579 u60 60) u106 106) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1176 87),(R (R (R Z5786 u60 60) u106 106) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2052,Z6827,Z2052,Z2052⟩,⟨(R u64 Z2876 64),Z7501,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5169 u60 60) u109 109) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1415 u32 32),Z6006,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2268 u60 60),Z7042,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7819 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u14 Z666 14),Z5430,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1653 96),(R Z6274 u13 13),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2491,(R Z7181 u13 13),Z2491,Z2491⟩,Z3531⟩,⟨⟨(R u4 Z986 4),(R Z5668 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R Z6586 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2727 53),(R Z7334 u13 13),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4672,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1222 96),Z5813,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2077,(R Z6878 u46 46),Z2077,Z2077⟩,⟨(R u57 Z2918 57),(R Z7553 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z436,(R Z5325 u90 90),Z436,Z436⟩,⟨Z1481,Z6078,Z1481,Z1481⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z7071,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3237⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R (R Z5500 u60 60) u124 124),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨Z1734,(R Z6334 u46 46),Z1734,Z1734⟩,⟨Z2560,Z7205,Z2560,Z2560⟩,Z3589⟩,⟨⟨(R u53 Z1041 53),Z5707,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1954,Z6666,Z1954,Z1954⟩,⟨(R u117 Z2747 117),(R Z7360 u13 13),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1059 117),(R Z5716 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1964,(R Z6694 u46 46),Z1964,Z1964⟩,⟨Z2753,(R Z7368 u13 13),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),Z4696,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,(R Z5822 u109 109),Z1235,Z1235⟩,⟨Z2082,Z6892,Z2082,Z2082⟩,⟨(R u57 Z2927 57),Z7578,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z459 14),(R Z5333 u90 90),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1498,Z6102,Z1498,Z1498⟩,⟨Z2401,Z7079,Z2401,Z2401⟩,(R Z3261 u128 128)⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5522 u106 106),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1761,Z6354,Z1761,Z1761⟩,⟨Z2582,Z7232,Z2582,Z2582⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4188,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,(R (R Z5744 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1998,(R Z6748 u13 13),Z1998,Z1998⟩,⟨(R u117 Z2785 117),Z7428,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z5086 u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1314,(R (R Z5857 u60 60) u124 124),Z1314,Z1314⟩,⟨Z2196,(R Z6923 u13 13),Z2196,Z2196⟩,⟨(R u121 Z2945 121),(R Z7693 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5378 u90 90) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1541 96),Z6174,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u15 Z2420 15),Z7123,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3353⟩,⟨⟨Z882,(R (R Z5556 u60 60) u124 124),Z882,Z882⟩,⟨Z1815,Z6426,Z1815,Z1815⟩,⟨Z2648,Z7262,Z2648,Z2648⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4502 u60 60) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1158 87),(R Z5768 u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2023,Z6784,Z2023,Z2023⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7470 u46 46),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5135 u60 60) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1376,Z5962,Z1376,Z1376⟩,⟨Z2236,Z6999,Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z7752,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5411 u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u87 Z1597 87),(R Z6236 u13 13),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u64 Z2464 64),(R Z7159 u46 46),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3467⟩,⟨⟨(R u87 Z956 87),Z5583,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1853 68),Z6514,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2713 u124 124),(R Z7302 u13 13),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4596,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1181 87),(R (R (R Z5793 u60 60) u109 109) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2059,Z6845,Z2059,Z2059⟩,⟨Z2897,(R Z7518 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5180 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1426 96),Z6030,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7050,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3183 u46 46),(R Z7837 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z710 15),(R Z5467 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6286 u13 13),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2503 u128 128),(R Z7186 u13 13),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3551⟩,⟨⟨(R u68 Z1002 68),Z5679,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),(R Z6614 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),(R Z7343 u13 13),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),(R (R Z5722 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,Z6725,Z1970,Z1970⟩,⟨(R u53 Z2757 53),(R Z7380 u13 13),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4721 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1274 121),(R Z5833 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),(R Z6901 u13 13),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),(R Z7627 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z5338 u90 90),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u14 Z1506 14),Z6122,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u15 Z2405 15),Z7089,(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R u64 Z3272 64)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5531,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1765,Z6370,Z1765,Z1765⟩,⟨Z2601,(R Z7244 u46 46),Z2601,Z2601⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4304 u60 60) u90 90) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,Z5749,Z1113,Z1113⟩,⟨Z2008,(R Z6760 u46 46),Z2008,Z2008⟩,⟨(R u117 Z2789 117),(R Z7440 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z5099 u60 60) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1347,Z5862,Z1347,Z1347⟩,⟨Z2212,(R (R Z6928 u13 13) u46 46),Z2212,Z2212⟩,⟨(R u57 Z2953 57),Z7702,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5387 u60 60) u90 90) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1566,Z6190,Z1566,Z1566⟩,⟨Z2435,Z7128,Z2435,Z2435⟩,Z3373⟩,⟨⟨Z913,(R (R (R Z5563 u60 60) u109 109) u124 124),Z913,Z913⟩,⟨(R u4 Z1822 4),Z6450,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z7280,Z2665,Z2665⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4520,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u87 Z1165 87),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2027,Z6796,Z2027,Z2027⟩,⟨(R u117 Z2846 117),Z7476,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z5145 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1388,Z5978,Z1388,Z1388⟩,⟨Z2240,(R Z7023 u46 46),Z2240,Z2240⟩,⟨(R u121 Z3039 121),(R Z7763 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z5415 u60 60) u90 90) u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1637 96),(R Z6250 u13 13),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u64 Z2474 64),(R Z7168 u46 46),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3498⟩,⟨⟨Z970,(R Z5653 u106 106),Z970,Z970⟩,⟨(R u68 Z1860 68),Z6538,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2717 u124 124),(R Z7310 u13 13),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4609 u60 60) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1208 u32 32),Z5801,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2066,(R Z6852 u46 46),Z2066,Z2066⟩,⟨(R Z2907 u128 128),Z7526,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z5189,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,Z6042,Z1469,Z1469⟩,⟨(R Z2316 u46 46),(R Z7058 u13 13),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3206 u128 128),(R Z7849 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5478 u60 60) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1698 65),Z6306,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7195,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3574⟩,⟨⟨(R u68 Z1010 68),(R (R Z5695 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6634,Z1937,Z1937⟩,⟨(R u117 Z2739 117),(R Z7353 u13 13),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1087,(R (R (R Z5729 u60 60) u109 109) u124 124),Z1087,Z1087⟩,⟨Z1974,Z6733,Z1974,Z1974⟩,⟨(R u53 Z2761 53),(R (R Z7388 u13 13) u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,(R (R Z4726 u60 60) u124 124),Z225,Z225⟩,⟨(R u121 Z1280 121),(R Z5837 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z6910,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R Z7669 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z523,(R (R (R Z5360 u60 60) u90 90) u124 124),Z523,Z523⟩,⟨(R u14 Z1510 14),Z6138,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2412,(R Z7103 u46 46),Z2412,Z2412⟩,Z3327⟩,⟨⟨(R u65 Z843 65),Z5540,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R Z6386 u46 46),Z1789,Z1789⟩,⟨Z2609,Z7250,Z2609,Z2609⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4358 u60 60) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1120,(R (R Z5753 u106 106) u109 109),Z1120,Z1120⟩,⟨Z2012,(R Z6768 u13 13),Z2012,Z2012⟩,⟨(R u53 Z2808 53),Z7451,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u87 Z323 87),Z5106,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1355,(R (R Z5867 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2220,Z6940,Z2220,Z2220⟩,⟨(R u121 Z2977 121),(R Z7723 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5400 u60 60) u90 90) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6206,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R (R Z2451 u79 79) u109 109),Z7134,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3424⟩,⟨⟨Z917,Z5570,Z917,Z917⟩,⟨(R u4 Z1831 4),Z6474,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2691 u60 60),(R Z7287 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4556 u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u87 Z1172 87),(R (R (R Z5783 u60 60) u106 106) u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2033,Z6820,Z2033,Z2033⟩,⟨Z2865,(R Z7483 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5154 u60 60) u106 106) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1392,Z5994,Z1392,Z1392⟩,⟨Z2253,Z7038,Z2253,Z2253⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7787 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5424,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1644 96),(R Z6262 u13 13),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2485,(R Z7178 u13 13),Z2485,Z2485⟩,Z3505⟩,⟨⟨(R u4 Z980 4),(R Z5663 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z6570,Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R (R Z7328 u13 13) u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4638 u60 60) u109 109) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z5808 u60 60) u124 124),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2071,(R Z6870 u46 46),Z2071,Z2071⟩,⟨(R Z2911 u128 128),Z7534,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5313 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1473 u13 13),Z6066,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R Z2321 u13 13),(R (R Z7064 u13 13) u46 46),(R Z2321 u13 13),(R Z2321 u13 13)⟩,(R u64 Z3218 64)⟩,⟨⟨(R u15 Z724 15),Z5493,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1718,Z6322,Z1718,Z1718⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7199,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3583⟩,⟨⟨(R u68 Z1016 68),Z5704,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1949 u46 46),Z6654,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2743 117),(R Z7357 u13 13),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1097,Z5737,Z1097,Z1097⟩,⟨Z1982,Z6740,Z1982,Z1982⟩,⟨(R u117 Z2781 117),Z7402,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u14 Z243 14),(R (R Z5078 u90 90) u106 106),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1305,(R (R Z5850 u60 60) u124 124),Z1305,Z1305⟩,⟨(R Z2161 u46 46),(R Z6917 u13 13),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2940 121),(R Z7683 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z5371 u90 90),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u14 Z1520 14),(R Z6154 u46 46),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u15 Z2416 15),Z7116,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3337⟩,⟨⟨Z864,(R Z5547 u106 106),Z864,Z864⟩,⟨Z1803,Z6410,Z1803,Z1803⟩,⟨Z2634,Z7254,Z2634,Z2634⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4412 u60 60) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1125,(R Z5760 u106 106),Z1125,Z1125⟩,⟨Z2018,(R Z6774 u13 13),Z2018,Z2018⟩,⟨(R u53 Z2820 53),Z7459,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z5112 u60 60) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1370,Z5871,Z1370,Z1370⟩,⟨Z2225,Z6944,Z2225,Z2225⟩,⟨(R u57 Z3011 57),(R Z7744 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5405 u60 60) u90 90) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z6222,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u64 Z2460 64),(R Z7141 u46 46),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3455⟩,⟨⟨(R u87 Z948 87),Z5576,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1837 4),Z6494,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,(R Z7297 u13 13),Z2698,Z2698⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4580 u60 60) u106 106) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u87 Z1177 87),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2053,Z6829,Z2053,Z2053⟩,⟨(R u64 Z2877 64),(R Z7508 u46 46),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z5171 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1418 u60 60),Z6010,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2273,Z7043,Z2273,Z2273⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7823 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z669 14),Z5449,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z6278 u13 13) u46 46),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2493,(R Z7182 u13 13),Z2493,Z2493⟩,Z3546⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5669 u60 60) u106 106) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),Z6594,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),(R Z7337 u13 13),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4674,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1223 96),(R (R Z5814 u60 60) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2078,(R Z6879 u46 46),Z2078,Z2078⟩,⟨(R u57 Z2920 57),(R Z7557 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z440,(R Z5326 u90 90),Z440,Z440⟩,⟨Z1487,Z6082,Z1487,Z1487⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z7073,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3257⟩,⟨⟨(R u15 (R Z729 u13 13) 15),(R (R Z5503 u60 60) u124 124),(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨Z1735,(R Z6336 u46 46),Z1735,Z1735⟩,⟨Z2572,Z7212,Z2572,Z2572⟩,Z3591⟩,⟨⟨(R u53 Z1043 53),(R (R Z5709 u106 106) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1959,(R Z6674 u46 46),Z1959,Z1959⟩,⟨(R u117 Z2748 117),(R Z7364 u13 13),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29267 ok29267)
